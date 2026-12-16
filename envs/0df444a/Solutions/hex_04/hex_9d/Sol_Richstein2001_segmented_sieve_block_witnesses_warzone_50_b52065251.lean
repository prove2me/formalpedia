-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065251
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:58.492848+00:00
-- url     : https://prove2.me/submissions/e637ecf7-f3c0-4643-890a-5aab262ca0f4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065251. Every even n in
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
  0x809f2f00757c807608000f108001bb01e529000801cec8007c084cb97000030804208065b9000da480060885c0003c08010af002ec880320800209014d4c80220824cef00006080860807e2b0003c4800a0801127003780801208000fb3465fc800e0800bb7052b40801203449c008a75c17800300b4e98058208000e305ed24841a0288d0001808017e110e740806c0891a6300002880226c6c840030127134000608021d70130c880068c394c004208014d53629288020080af8b000ad880581d7888001208003a1010d94809031e83400124128f00002085b2cd00004c802a08022630548c8800402c070000208022f7008d7c802ac95318001e08000c101ca2c801076cac400740920e4007c0800bfb002154800e1b7e400028080c0f10001b0802008131290000d0804c080d523000438801408000bf05bc708022873edc00120843b0b0001f8800608008210057848038082c5090000bc960a,
  0x8030cb01bee0809a080086900a89c80320801837008d58802e08001a532dcb480d208000650800139087169003c05aa50029601cff40426872a38001808055f30008c8807e1bece40046100002927f1e0802488132800bcc192a000480800d817222708034080d829002598805608649df0000d4802e0872b75000120803202616400d61128f0000c082c8c900007880200802b99001ee8800a08fc4c005a75db3000d808001e7080023b00858101e2030e6c005802ba04007e08000710509708008080c047001c00803006662000220800a8b06153c80720801565056958805a1a2ac406c61e01c8003e080374f001a1480120800a5700ac28801e080044f00e6d4806c0801b47014dd480160683b8003207bdfc003009c16c007816eeb400540999c7b00001c800406e694000c5b253400206c8c8c002a080058110ed88803006a628009c660f100036,
  0x211ce400ee080006708001610aad49023c0804b130007a0809408002a113e4f8800e080038f04fbf481183000003833e748204080091d97eb7c80b601e908006017c7c80024123c500040285cf0002a0958bc0068349c94001c080166f00291c8134080b8d500035c801e08001d3033a90801e08042830003d480340a5444002408076c00540808d0b00095480c0080001f0e6c64815e0570200060062de000c60803307007a2c802239b550001a02b94c00420800137016b5883c6b4dafc01ec0746a40064080017b0168cc800c13e9cc00261466480016054f54007e0800f95003660803e56fc740048081321f0001dc80b80800e3500ebd4807a03773000220800b570523a4802c08183d90002cc80de01de48000a3ff714000c080b2bd00213c803e0833953000610806408018771dcd188018a1c6e800b6703ec4003ad96428005c,
  0x8017e903627080323834dc002408003c70045d48084084e6d700026c80120800f170a590880360287d400e203db78014a04452c005c07f5bc011203652803a80800edb202e48802a08151e50001d4806c08024c505f2448030086351b00009c80fc080042d0bd09c8216071298000e0800af10046c4800c0804c930138948030084cf3f0000bc8042088af6d0000e08012080d8e900057480420800257101cf880042181900008340ee0003008003f506854080100853edb0001208038051b300018080236b09050080100800337006ea0800e08001853f15dc804e1c7138000c828f1000a80806ddb000ac08096821944027408001d312e814815e04d17000f408038e10306a8804e0a6fbc004408081bb000884806c0800da3002efc801e0803637001570807008000df080010f0b33d10002725f0c004e2a7330001c080193100ca9880f0030018005c080013300f28080ca080143b00351c817c,
  0x8015f70048488006080107b0010ec8032036688000c20b75000580801ac91009808014067378000a56376c000e157cb8001298b28c0190080b5bb0001a482de36f2a8007810cf780022609a4400a2080099b00f2d0800c047b68000c041880006803fd3000400801e4d0d25108020c3119000720abe2c01ce2693f00118080161b040ec081f40601a800223debdc001e081aef3000558800e08000711a1214805e026400007e08001c10800257008fdd00321746a0016c0709f80042059124002002e9dc009a0801a5105bb90803808013af020620804e080198102a67c802408575bf00002c80760816a59002eb083f208013eb069ca4813c08019cf0097ec8002080016f02887080400801d9f00e55080380800a13ae1640804008095050096c0801a0800761009614800a08001330b6058800c08025ab03bee080269462f40046080010108001fd032209000c,
  0x815ccd001ac080964035ac0028080036d108ce4806c080268f0343bc806208217b7000118805e08042b501f53c800e46835001b40802519031ae8801a01e76c009408013c3001b548018080050b00c1448044663dac0046080059500ab1880200d3c18000c20000073a0e10801008000472f1570806e01c0fc00460805ced0016f880840800bc3002be080140808909006058803a02153400200801fe70094b48024bd259c005208006070043f8804a08013d50083248280080557900f9cc83da086385100019082dc08007130024588046080db250018fc802046ee2c004053597400480800eed005514803023124c000c0800cf1003c3c80181041b4000e0f8fc80024262f1000d801a1800030080eec10002208006080121d023b64801c080018501f86c8048620c4c0006121ec0007808001eb1af8b080124c3d7c0024080037702d804802c24131c017212e89801f8,
  0x1d4c70023a0801e8f010334814805cae40044080247d00073c800a01bc90000c08002873b305881387e69a80048be0608015c080052f36cc00824209d464100001480180825e5300016c801e080017503d3d0801e02679400280802405004cd4806208003c72238408042033b74000c088808d0000dc80e40801a7d005dbc8064021bf4001809fcfc0078254994002a03a6e003960800f0b0bdec4800608ae44f000018800c0ef3d0008c7c99a8005208017c9008bbc80c00807f33001224808a65c58000260800a6f0022c480ca0204600002080048b0046fc81c204a7380078080e4f5002f6880060f6734001808ef677000034801e088bf5d00007080540b3be8000c0b44100036080177704edfc803a08005f3004170800808001e7133d00802208013870070ec80240800f590023dc812c0acf44042c08128bf00041480f6080481d00baa8807408000956be1308018,
  0x8c0f40018080a87d000d14808a080017f018d0880440826437000680806a088e23b000114813213909801f2100001f91f1648374080130d1396f4800633533000060b8857300000480100809cbb00506480021e2cc000c4072c78000c08023450320a0801209352d500000c800e06d760000a08afdf5000054808008d3add00001480de0801d3f045c108268073d400020b894800048176a500042080142100115c80043a002c004408011a50130248076080028109f0908020068dd0005e27bfac00cccc1164001a0812f350016e8803a080c0650001bc80a80800241007314820c0800cb30248a480ba08010bb0021e8812c08044ad0165808016080015b5ba88c806c08059ed0176c4804e0800f29352620801a34b974001c08117670000cc803c080127d00a49480b032c1a4001009ac65900000c803c0801faf015264803c0806c730009b4802c5ebcac00283c7f8c00723bdf0000c8,
  0xc04c8900000481ce0525d003480804bbb03b4208012080f30b0001b4800abd20e8005a01e27c00e06c926c001608001c10800241008d49001223655c00120803a4b04d1c0801e08000352a59048072684f6000506db0800088080095f02607081c215c624010e2953b000a808029d7018780800e19820c000a9650d0004e08008c300218480121f7370005009298ab000010802a085d707000154810208036e900671880840800581016f308160050610029c0804c550058e880040814500068080045501f940807802507001800803ca7000e9083ae08033b90007048088084c8df00003c802c3e7cdc001008072430017348066838320000c090501f00001880180801cf300bda880380800277017648802203acd40024a82904003c0804261001ecc80180e1324000e080097101db58800c13e5000060080004916ea4082527e1744018c01fe64001c,
  0x6e24400540800ae501bfcc8050964a84005a4c0d18008a27a1d40010064674002008005d5005a8c801601e858002a1cb234002c083dead00031480060802717001ee080300800829a3f580802808024850009f080200823e8b000250802208000970800107825325007408000590800067027f5d0042c0134000309a622000402fd8a0001e0813b890008dc8048080085f29ef2c8230034a24010c08012b50c6b1c802a0803c11000b588044080118d0137c0804e0800b6f35dbe482c408003b303ccec824a0800cfb001c0880625910d4006a087ab9f00003080020580fc00222194c800360d422c004808008e904e8f480300f579c005603f920006a080002b694a4c80e60823efd000a00800408070c70035b8800808b8a5f000058807608000490cb28c8012080b91b006bb8809216792400f40c0414009637f4a000e00800eb9001420809c0806ae700170880c0733318004e,
  0x15450c00a80805bc90006548032772388023e08032ad0140ac822a080085d009d18807205460400a008229a300093c800608049ab004e7880240823c95000090804e07caac00300801edd05f5148018080314305d45c8038c715b40138080025f0129a48006047578002208002cf00a92c801e08000ef00f1f88096080036d006b0480d203f3d8002a080568d00072c8060080033d031524802a02d720001a080492b0004648016b3f880005416dec8006808167f90025b880a6080195b000f9c80c80f38ec010e10ae90013c080008901e61880803813e80028880788003c08008830209d080200800b7b0069508012080e537001e4480881c3d7c00063a8bd002be38055c02b20802441001ad08048081d7f10008a0803608003d1016c2c80b4080eb010002c480202308fc001201f868001808000b329a898803c0800191258e0080160802ba9002cdc8018306f840138,
  0x81eed8000a0834cc700033c805c081fc15000c94801c47d66c0036559ba800f0b5a7d800560801a3f0ac2a480101ded3405120b08b8001c08000290fca80806c080cb030001c88038a0df3800040800b5d05247080180801b3b002400804e08001f7007b84800e5cb55800280800095055e4880729df4c4001e397c38002008007eb001bf880400800f4d0041e8800604ba14001e080022d156030802a0803ab70064448116d15970000a0aeaec0018b4252c00905663c4002a1e66a800081288780010244968001804ffc8004802ef6800a80807e55002bf880180800277cf070880740985c0001e08040610004dc801802f11c00460400f8002a07f8840044080101f1e9c94801c4153d4006608b7e8002a0818f590000fc801e1f7b98017c02c7a001aa03da2c001606d4a0005a,
  0x8000b305a3f080a808002a525e900804401ed28000a01c2e4013a1fee30003c080052900b3f8843608001370380f4808015fa0c001602a4e0001e05d9e40020487444001c080153d0013ec808c07547c009409d04bf00000c801e135030007e086244008c080594b0135dc803c457ef4013008012c1005ae4812219cd8000b8280110000802f800010202a8d4008202c2980356020c8c01b408116b30005ac8014080015b8bfffc800a08111bf00376880200805e13018e48805e05933400180b8c44002c03dbdc0016545aa80054473eb00036080069d00bd84802601a5b8003c080c5ef0019a0801208019fd02f2cc807e080003b63260080100805435005460805447d438009cad340000080800905ba2230834e080006708001750f87c50006080167501ae78800a08ad57900003c80260c9bd800660800a7f93b8cc8012,
  0x801541002a68808207ea14005a08034d304f5c0802601b8cc0030325b2c0072088a78d0000d080062eca5c00169e66e8003008008ef0034f8800e082313500007c801e6da440001008002e7625f20802a59ac84003808028bd001bd48004026d3c002021c6ec00402bbdd4002a96ec40006e0800283321784812005185c007834f46c000a0800d3d1d6b2080060800c2f0060e4803208034a50265d0804c08000df0206e88174054930016a0800dfd01e82c814a0a874804960263ac00600822a87000ef480080825a63000164803a11c8f800120800b2901bcb480560800d8d0240f880103160c80020201ad80064059520001a033104004808c9de10000148052080089b05b668808c0800281875b60804207233400280806ff50003cc802a0805243009b2880c607643400140a8f8c001608e21b300007880789f4188000c,
  0x394ea8019e05d09c037a034a68005e26742c00082c824c0136080043f305610800c0800bdd2ea898802608000e9063e8480360800407003a6080300800049375ec0800c080045500aee8802e08000fb05a74480323f360803b405b88000540a3a08000a08005cb004e9c8014080efe1000304801641c070003603732c001402fd1c00be0806e7b00e2208050081a6930001c080100406e0007e080009501c3a4810401af2c039c0800d8700247480f601f4c8000c0801e6d0102a0801c08068d10152e88048080137b00d3388008222b080058080bc800482358480054080332b05dba0804e32a714001208000351b84608066082338f00072c803cbca05400061fac1000200903feb0000508036081f4630016ac80be08e158007202de04006e08039af00deb88072039c1c0222081d9b3000380859208144c10000cc800e08161210009408024,
  0x1c43c00482397a4001808115d90025dc80780800b03002804804078d4c4002cb5d66c004e3bb2f8006472e070007a83e48c01603d0cec006e08001df871ca08060075ee0004008009430dbde08078080487902a8d0806e05acec002e0800fa71b0198800e8c7c94008856eb5401ce3c1cb000321896bc0006c49700000a0800493015e4c805c0804b3b003dcc803a0800ac1001bc081a0040280007665558402d83d79e4007237670001083d6d900016080034700c60c8014217bf400a001b0e4003c0800191015d74810208059210055e0800c081947d000168800205cfb4007808004cd0e1ddc80e23aa97002220891d8700009c8024066ef40020021d84001c081846f00189c802008071590023848006080c119003040802e05ba6400bc080128f072e8c8096ab59c0000c01a1980028,
  0x800f07001be4806e034a80003c92aa1800400344880042080103d01e30c80140808c39001964801e04cd600004080106902e098800e05bb4c000a08002a5b30928802c051fd00058080772d001fe080b4081fd8f00007880c008003a101630880380800a7b023c78811e51f81c005a0876a800b008199390016588016080c2bd009b34805024cbd4004e0801fff0117b0813e0e92040052080585b00177080080800745125f608004080323503cb288008081e1670015b880ee579d5c0084080013d04b8ac84be01d60802020410c400180bfa24001416d614000608377870004c080100c492000620825cc700050c803c0812c8f002b5480786c27c4002e080074f08986880b6081d7a100094c800a0800443034e18800e0318d40024080199913ad1c801844fd1c00101e22ec0026051808004c08000e3056880806020000058a624080aa0a0a44b00001480a8,
  0x8a647400180800acf024da48002350f600012080177b001a3c806a080c7f90040f88006081784b00009c80300800a81788424804808017c900285c806008349cf0003fc80663f6d2000740800e09009f288024080065b08141080060801a110008d48036da32a8002802b038005608009a30ea40c805e2dc60001764e358400960800b29009e0880780802519077ab8807c081e5b7001800800c080082100be9880da080399b00728c84c206b710003a082644014c0801a4d00319c80460800925232ff8800e0342ac0060080020924f6948004080a6b500045c8014227714005a0801bd904b7888010752f8800141849d0005e08001f70194ac8006080230901d628800810bef800220477b4001e080e98f000498803c0813b2b000240801442d9b800100800f5909325880d8080004f08000c1047d79013419eb60039408054110262088308869b28001c0800047080016f4536f1000236e89c0088,
  0x31bfdc007608152a10004e0801828b99000300e5830001e0800f530149c48084080028d1a5584804e080011b080033703aa71002a080105115135c803e08001c1023720800608015c1053bc48124cb3c4c002607f30000304ed2a000060802197009c34801c01c044008a080467900052880120c8124002a084d51f0000f080784cda60000e08049e500820c80040812f8f0006b4809c0803307009414804413dee401ba080018501ab688008080006708000fb10bde902380800371018678824293cbe4019c080ed370017ac80e0080095910087c8042080147506263880c010000df014128800a080188500c7bc8074182aac002a1ba4180078098098b00002880400812ae7000228802605ecb400640622d4001e08010b1001bd8802608001cf2e322c8022dab6f80030930b88003c0628b00048080010708001bb0e0b81000602736c006c174294012201b9c8017408000f101351084ae,
  0x1a336c026e0800a1f074340816863def0024e1f6d7400340c9c6c0014080438b003b44805a3d1ef00004080051535f388801e150b64007e5bde500068080210d001700807837bf1000960815fcb000b0c80ac084937f00003c8018080691701a64c805001fa3c0006045a1000e4d22c480028080217d01f93882940801f67002e50802a080c575000294800e0804c57004700811808002390092d08024080019934df28808a0b0cdc02e40802b8d00140c802a034238001e05cbfc003a03ca9800e619fb4c004c080875b0079ec802408002f9883074801803afa4001ed4aab0002c465cb8003408000ef0f78f080265908cc0028297e0400f608000892d343881402ee80800100820cd100016880800802ccb067468802408a01470000e0805a33c8d4010008018430482c4804ab4b73800f0061178045c080026500a280805a,
  0x80170f000f6c800e08006070041d8808e1bc2f4008678e1d000cc081a6ff001c58800a0802903013aac800c35a5340030080551b00cce4802c46929400280819b0d00009c801a0e79d0001052fbf0006008002410d02f0802a080015d0d9c2c800c0800f59001404803c08000c519884c802c945adc00d6101928006c0e1e1000a27aeb8401161c016000a2080442300292481ae0802ba9002c40826c21e8e8011e0550a4003c47505c005001f24c000c08006a100f6f4803408047990032c48078086ce33000054803008412af00003c805c2172a4008e4a511000ea06f5ac00020ff988000a080184d001e3c80320800e210069a0800c01d1e801600801a0503fc18803808062dd001d38801c037da0002a083d0030000b4813e08019c7004050801a0802ea3005954804c080015d054bdc8014022f24002a01e068009c0808851000c50811a,
  0x8001f30415848066194f3800160800dd50b5b54804e08002bd0a91a080180800f0d0023d0801a20eacc0004d0b4a4001e046b48004a23bf1c002e080259305434880c2a870040010080059909afa4800e2d9ed8003454ace0002c08009ad00c868807e08032cf07d9ec80040800a930aae1480080801c8b003a54801202b57000dc08001b100b298803008007ed01f5d880900ac608004408002cf019e1081f808007cd06472081d4081f1270018c884080802ddf001448802408004b10087a0803c03a408007608005cf27353480380802bfd000aac8046080061105868080300800a21020160800c0801a7d1733b88044d14380001208018ad000d8480640803c9700099c8096072a38001208093950012548054080496904731c801a0801e3d000ba880525cb3a4001808bbcb700009c801801b96c014a06189000f29363f404d20807b7700a548805402d36000ec02b018000a,
  0x80166d00e3b8800608b5dd500003c804e1470f0001e080587b00183c8042ba89100068080a3c70001a08010180c00003c100004f9f6b28803846cf5800588f75b8001a39c8ec0006080457d01952880520bcea4001e0e5818007aac735c04ea08000250d5780829a08020a10e49cc80f617fbe0005612bd1c0118080037179a34c802c0802d490012c4804e080062308f0f0803a0800185137004802c08001a50ac93c800412cc3c0014080063d5b9f6c80d2426a10002e033eac0036080011b0d14d880200dc4d8001e08001b1066b84802205c0b80006072c54002a08003772e64e8803e080157d027b84803a01bd6800bc11972000364bc98c009008003d108004c1004c25002a08083ed0017c0802a02ef3c01200bf82401c003c264039808004cd04396c831608000970a28d0801e08058ff00770480060686b8004244505c0008,
  0x80e5a3000700801208004fd039bd48070080b80f00015c807e080430702e5008050080be15006820801e0800dd507c904802a08029030005f0801608034630007a4809e080292302feb880b408005770e290082500cb6a0010a08048550482448484080f3fb00177c805a080a37b002c70802408004690036d8803208018c7001e64811802c0c4001808004ff0d581c80140806a2b000e5c80120800cf702b2b8804c08000f1080017b2bd161001e08357bf00008480cc134274001404e91400061b581800482c891800162ac51c00202bfed4003a02ce68003eb2765c008aaf85c800787de31801180800af1005bf8815e019db4009608009551277508222129e6c02b60800301b021a0803001ba800014062db80004730830001a084ac3f00008c807c080021d3b3784801a080017b224e3080580803413004440801ab26a14002401ccdc01024546c000840801b37007a088130,
  0x5acb88008a0800101032724804e03cf78002614ab3c000608001b108005fb00fac100a808010510b23d080125a689c006c2d946c00180803f0d019274831c17913c046a0805aa100b30881c61cb60c00020222580010080bb6d000168800e08554b900007480040813e010033e480781823f400781db464000c0cffe4000e0800b4701a410805a080363500059c80280800281155844806e086c2b70001f0804608007cd0c50648038084301300015480300800a75010d6c801808004450041bc8006080830b0005388066021944001e08058d5009dd0801c08002dd02bba8803608004550eb98c801259251802ca44cb74039826f03c02e0aa1d74005047c44400289d96bc009e0358e8005e03cda400242d52140050026ec4007e132368003c080068528cfc08004080085d001a5880180800e5901ed08803208077e100091480b208002810f74408020,
  0x8003f1006c2c80040803d7900252c801803e5d4000c080034756cde4800608004090c8cd08036080018d00cccc801a09e750000c02948800b408080c9000710800a47e9440042080cd670003a8820a03807c00b6055ad80012044ad4001c0809f2f0001bc805a842778003808000bf029678809c1fdce003ea08a18ed00003480480366bc00100806a3d014b2c808008071c3000b748010083745d00018c803008005ab011e5c803c0ede4c001e051b28009208006fb0102ec80f40298a400200c2c12d00000480300836dcd00043c804c05dfb4002a0c87300030080060701533080200e35d0001c080075101c428840a02237c012a258c3000482baf40024608046130022d4801a08001c900c58080180364f000460809ff50007ec801a3231b000360a933c003ace4ed000082ccfe00082080134f0305ac80de080076d0c0720800c,
  0x801d410035a480d808004cf12ce74800c080071f00a6e4801c080074501f5548120081c975000a4480a40825f1f000584821008079250105a4817e08067c10041e88062094124007c0800a49b87cc4804e080047f038b20801433126800be01a214000c0800aed0040148012080143b0e6040808c08031390034488066081439500379c8010080010f21233480b408002c508eb0c812e08002e7365278809c081c98d0001c0819209753cd00001480a2be9978008a08004c106870481a818db240012080025f006c90803808069970095e0801008002ef08004c7014f41001e037c2c00180aa6dc00060801de1018018803608002e7080056500f5c5016801a0940128080101f0342d4801e0df9000162080e837000184804216844800540789d0003408021131342c8801e067d7c000c080013399f9cc805c08026830b93b480940b445c0012c974d002fc0829e7500027880300800abd002b78837204412c000a080036d04110080aa,
  0x800c110c2d80806408047bf00994880260dce34000c0803fdd000c9480280837fa3000384815e08144950000c8819883a23800d20969aab00001c800c07a74c00720819cd3000268802e1eecf4003e077da000960800455215fe4804c080ce7b000864802002928400be080136d031ce080842bffc8000c0800bc300150080300800da377fee0806c08240fd000258804a086f733000044807608001673db8e8804e04491c00780801bbf0570e4804a0c5d9800428e187c001208ac7db00008081e499d278009c0802f0503a680839c08007cf1fe9a88026080570b0008fc80046c0bf400e00800923d3b05c801021354c02d808023830096a4802a73f0d0000a06576c0012080006d5c53388062080fd67000bcc8012925d500034080244103c07880a808003ad006918802406729000260800b4710793c8024080281f01e77c802a0800059028438802204808400080806439000524800c,
  0x8004ff70a8fc805818e46c006e1435c0001c0800ce300370880180d291800080800823044408803c068fb000040812eed0001f8801208105f1004944803e2976f800ba081c30300008c805821381c020c0803d1b0003ec8078091a01d00003480be0b1780003c420d680002142eac002419ae4c00f41405ec000e0804751001178826213f854016408001fd080064d00e0e5005a30da38000a08016ed0acdf480380814ccf000cbc80ac193b8401f40800c61190a6c803009b1f400280800959647f1c80020807e61000800803a080e1ad0001a4807a08273f5000158828008001c900fc4880380a89dc900000880220f2844000c080028d008ed480121d34a8001208000c5017ebc80d2080042d027420802a080023bbc0e748080080a8c700107c800a08002bd01c278800c08004eb1c8420809c01db68000208264e50000648096474938001e600644000a08007551c58b88014,
  0x425da800426f861c001408860050000a48048100054000a03adb8008c19d2a0002a08059db00326c802808000bf66b754807e08002e79ead808020080023308002b301d9c100700800527036c6080125ab1e4003e7cc3c0000c05d748001e0820c4b00115480e208002771d017880bc08164e9002db08442036cb4002408000c5023b7481f2083d7e70004808378150db0000ea822fc00063855b8000a01d394004408d65c002429b25c0006080023950f168800408005cb04b09080321c44440012084851500003880a0310878001a0800fe93ff104801046bb7c002408c2bc005a0803e33005118806c0800595002e80810a0806a93000fec80d008163f900231c82f6247660040608001a500d9448080080994700043c800615c96800220809b9f00020480381d6e3c00040803cdd004f1480382c35cc0060317c84002801b9cc0020,
  0x8153c500030080560800d1f002c6c804208ec30001215342403281ff2840062080b07d0002d8805a46f2ac0090027854000a383df0002a0800af12432c48006080c39d002850800c080010703481880060442bc004208008e1027b588006042a2c002c0bdcc03000004801c0800df3001e6c8074447f040100021e6400060305e805520605ac00020800a9f006790802408001bb008b88817207a3dc00860805e21002a88804e080018d32a454806c2faf4400ea0838f9b000610812c0801433001e088004080fc4100315080180800757048d20800602f15400780581ac002408000b348314480120801ec700097880ba0800f43602a3c80024a5d80000c01da08002808001f708002f500e5c9003801ba28005a08253401c60800acf004fc8805008008f50aae48866a71670c000e5e47b8004c081213f0006c0806008001e708002c503e58100500800d3d003f2080ac,
  0x80d9f7000e8880080801cb5002e48802e0802681061cd4803045f9b40014080f4ed001d548094083e893000294800e0443f000226ad904007e1126b0003c0800653794448800e262d2c00240eabbc00720800b7b00797080065395840024038aa400b4080012543ea7c805a08001af2c4ac0804e0808fab00ef3c801e136f8800284446a8003c08000e501d5e081dc080a58b006b68815a08000c5080050b0272f5031408000c502324c8082095747700001881880804a89007e6881360800be1044a84800c04ab2c00020807d0900ecf0800607948c000401b39c008c0842c770000948096022658003002ac28009c634a80000a08031c30010ec80240805c0500b04c80320447400022081bc5500017480660800095023af0807a08009fd06e98c823a9df85800bed848240044080038f080091d0043e501b6082a9eb000728800a081f9f9000e0480860212480094080007108001d307d1910048,
  0x2e87802941469d001d408003df003b8880200803b11064d68806a02370c044c06c77c00520800d2b01e7f8800c0800f4d0039c0806208012c1000fdc800c0ae5b4001036f06c0006080050b01f848801408024f5008290800607072400301083a4000679d6180078079f48001e7226fc0010102e94001216b738005c25517002ce07a58c004a0820efd0007c081902767e000200522e000d208029a7004dcc81da08010510086a88004033c00000c0800185012f18801a0813a5700049c801e4a1de8001c01efc0011a080045500d674802008033b90028f4802e0800b99a188f080fc0806a37000348802a4165ec0014080d3430015bc8006065c3000820803f5f026acc80788c83bc049822d82c0006148d4000aa0801381000e74800c7c67cc0042d699f0005208005e70e63ac826c08005a702b7148136,
  0xd097d0002c080259f001468804608005c90da904805677df20005808017c900bd90840808001bb02a7e0828a65f99c005a08006b9002f68802404a8d0001c08026c9006d68802a0672b400260810b9b002ed880282d9228001a0b16a4008213ebd00090080013d080017f02efb1008c0804ee9022958801608006f7028b54800c0a029c0044d2d0ac001608056f300c18080380a1a6310000108016080187d0506f480800800511018154807008006836d0b3c813a0801e0b001610800602344c00360e3308018408105830039f081d60800a7b011c0c827c035ac400040270fc0084dba5e400720f109800b6bc609c00ee118fb00042176d24000e0800463180430804c66bc5800120342fc00020818d730001d08040080245f00183080de12681c002668e978000c0900b0000c082ad1f0009f880a0080096b001db880204eef3800d0,
  0xa73b2c005c080035f005f44800c0804625049f6c80128ec7f800520802851012114801e081c277000e58802c0804ad500d67080540801b590a61788084080006508001a30abb01001808000a7378770807c05fb98017c08013f90035e080ee0ec1e4005c125f3c002a048c68000408003299601b08024351738002c07eaf00052080026b00a35c8068a0798c0022080643900733881100cf00801840800eb1118950806e08001070b990c82ee0805ced002ab8802a080019108002a100adfd000a0800b5109f8d080180fc3600054b81f580050080176300104881a808058a90002b880020803c710249948082080009d03a380807e08007db1ae01480f2027b6000b208007ed003174800c08002c54fe45c800c0801ea100f9fc803808006bb00319c807608007270317d080a4081a26f0008f880ee0807a1500120c803c3da2d400140800e2f13bcbc817e100001d08000590bc971006208032c90795f4802a2ac908002a17959c000a,
  0x800e3b0049a480122c9da80002080098f48659c802e0bf3880008024f38000a09a2fab00000c800e2747680078080036d0041d8801e0800869160edc80120800c9d0937d880120e9ef4002408004250a3e3480420802f290019288066082b7930000d4806004bb9c04320841d0b00012880f03c94b8000a0800527002e748080080011962555c80b49d69e4005817cf94011408006c5084b0481ac0800aa92a1894801091ea2c0018088cc6500006c802a16ca58003808005cb017228805406187000100815d250002d0800c08005c90123d8800849d8d8000a0800ad909e4e4805a08032e90360608068099e06d000010802401a6a80064080004708000a323604100500e7fe0003a080007f08002950370d500022c8828005a08004fd008df480b408027530023b4805e080fca70003f0806223d7240114512edc0022080082903b76081320800e3516707c83fe08026830008c08136080016701110c803c,
  0x688f0000c08394e7000118800c0801a2f002d208058080efb30022b080360816fc700078c8116080044368f2e88082080052f003d4480200c0340f000004801c35124c000808002392a3e7480280310ec00aa08000471d8fa88052159cfc0102ad124000d408018b9023c68822222dcb400c006b0e401a808001b7009d5c82900818daf000424800a08004a3da54d0800e08005510547fc8018080cab5001c4c806a0802f75028650800855c5e00028023f1001280802d43053a808022080006d44de94800c0803a310015e480240800517003f8480020ff2380118080345700d5d8803c08030fb001230816e08008ef0199a4801a476fe00024088c5f7000028803c0800d6906da6081300800101015300864e0808cdd00858c806e1833680040908748001a1f2fdc00a003480c000e08000e5080033d0233690010080856f001008802c019d0000480801b2f0701b0805801b5400020059c80000a,
  0x803437001158800e088e1fb0000f4807808179ed0000c481020a51959000008804c08006bb012330808408013c303d428805c7d6d50017a2c2cac004681411000140839c8003408001b7d4514080f808108eb00037083ac0800175080042d013999002001d0780066cd767400060ad3e00084080058f016c7880a001c3f800060b297400cc081e3b90006fc80140804bd9000634802e08002695b91d0800c0800133080064900c649002a0800445231f8480601d958c0018080079d001df480123f66f00008080003d1e8ba08006199ec4006a08123df003c00804e082909300006c82301e560c01ae080205100a36881bcc897f0001405c01800421a191c00480800527023b7c801e09458f100002880544b161000180803a63001ca0806a080080f001d1c82c026b61c007e86bd30008204797c005a08222d300040880181fac88002a080299b00a974801e08001b70945488044,
  0x801b59000e7080180800833002fa0811008046270111808058170010003208009ef02458c808a080d4590001b880300b3b30b00000880220803469000c5480c00800d1f059b2c809203589000a2080055100d57480a259de98001c03cc900012080037701820480860f34a002ee08019ab001664819e08000bf08000ef03620900040801d750ace0080a2080004f080005923dd7500e408009ad04afac80de0840d590000a881440817585000330808c27b03800341bc8d0009039b3d00056051d2400dc080fa3f0004ec802a080100f21d5d8808a08017ff0092f48002080307d085540800610e944000608003f501cfa8804c0800bcf21147080aa064ce400840d231c00c40815805002b44816a082a6d70002f880a808016f9004b388168081e0f70009988004080b61b00039080f2071164038208008830021d8818c08000ef191af0806e0395b4000a082417300054080480825f0000c08001911676b88012682734001e,
  0x80061f02d6d4807021daf4004a278d10001e02ce1c004e7e6d58004e08042890003ac8018105974000a080134300aea8807e31d1fc003c080314504743c8050081b16700010480180f408400363698380018080011508001251d9e19006c01fae00084081702d001058806c08001df0dbb00812008124070013c08124080ef800aa0800c2f00c0bc801208008ef00610080248857a8017208026f50368dc80aa118b80005421a14800820800a6300912c807805b14c002a080813b00339080080800d8528b98080be082303500008480320800cb50112a080460863c400060818fdf000228800e08239870012c48048311014000a08051b9013b7880b65c86ac03b20800097b7e4a88188080016108002dd0577d901ae080022300675c81620817d97001278800e033134001e0718d00022c53a6c00200198940024084c3f700026c803a08001330b4bd080d408000350553e8801c,
  0x11b5e800ee0947ac00a408028810099dc800c0467fc00060408d0015c952b980028080d23b00022880600868b9d0000a880260800257080026902a7cd004811b06c015006962c00ccb57164016640cc0800ba08028df01353c802a08002570b9dc08044100010d01a1e880160800af100288c805aa3fae8005009fd580022080067f00540c815028d8a4031a02816001c608099d70005ac80140801105100f0c801008007bb00900c80420800de70035e8802037d6a8007008006fd01eb88801a01af540186561d78002a080007f03211c80580800335019f14809e0818653000e0880360804f7b00d1fc808820a0fc00d408007b500652c800c082e0150004fc801002c904001eca98300038080103d000fe0823808008bd035190825e080e7f10068ac818c02b26c000802aaac005808f0ca900003c8078c14cc400ae081234d0015f0806c025ea8001a,
  0x4aa14c0042080614b0005e0802201a6ac003c0800223bf982c80f60808675001ae881da043b3c01880a67fc003a4479c0000e0801a05000b4480100801ae315099c805601fdf8009c04aba000d608002c504ba5c805a0807fb50018c08044071ed80046080451100063c801201a5680014080001308000c526ce61005a0962f3b00001480ac4b5fc400ba08002bd00d56081b202069c01aa033d5800cc21e5f0002a08069bb000274806a8ec038002c0a2b4250000108076683c94021208002f548388081b46d10e800360801aff1dc4fc80120bb3c800660800a970043d48002082e1390000988006080059f00588480bed1493000b6204dcc0060081d4ad000274801608001991d26f8800c08ae4000a808005930656d0803c080003509eef880de01ecfc02fa080156b1e2538809c08007610395d0802677332400180804f250250dc802a08796570000408024,
  0x3cae980024080410b000be0802a1df564000c926b3c000a08005fb3b09a08068080085101e790824408000e91be62882ca05232c000803dd7403c0082c5e100024480040e8d1c0086080010702749080881cda000024503958006817c2280090145e28000408045410492c0802008023f3000f80805a080214f0229f4801e0637100094080051b4e0618806c08005a7005cd0801e03bde40048080b639000e6480b439b9f400500800d8502c8cc801e084ec47000080804e408e2c014408072fd016e5c82ac080082701355c809a2851b000020800eb1001c3c8060052d8c005a6e6f1800700801d1b08ea88801a08018b90016dc800a080035f00957080f208b568700008c801c0806b0f0071dc801e08013ed00bc2880480814053000168800e080040f0043348010083cef500012c8050028c940036080501d00070080a60800e090560f482663a34f8013c080510b00e9708026,
  0x2163800ee03d13400900cee2c003860fe8403587e887400aa7924d8004c10950000541e41e801dc080049d004f60817208000ad02ad8c802c7d33240006c86e28004e080399b006794805402864c003008008e9006694801815ed44002426f714001c2de5440014082f85700009480160802f4b000c30804e08043eb0017c480060801faf0007c8809008206510000a8810a11ca44002e08471890000788068029b28001c787830006208003fb036a248292299e9800f0080f49900019880204ad0f80048196bc8004c08117df003b408032183f4c006a080280d00082880600809ea100dae8827e15d5f40214082072f00128480ae08009234427e8800e0804409001d0c803408000470382d4801808adcf3000024804e4783c8003203a9c4000c02da3400420474280004080004f08006c50309910062080783d000b9c80a2,
  0x88bfac001003450c003c08189c100020482900b6d1403840803d03000a3c814a01d30800120199940016377d78000e080cb9f003f4480d60800565228a2080420892afb0000248062348aa8006a081c42d001d9480a20802479090600803610161c004a454d00000408009a3001ff8803c0800b5101758080bc020648002889a558000c08007c90055e0801a08a1a850000bc806608016f701022080460800779020814805402a8340036080002b08005f30534010054081f9210003d88294103cb003bc0803e630006088024080aa57009b3080fa0808d0d00b0ac803c0e8d34005a08053ef019650802602672c002a0808bf7004f7080a83064a0001202f134005202d9480008080042510a2e88046534e04011c08656b1000044804008006d917e02c8002080245f02ef408090202ee000180804337027530805208e65c0020080229f017eb4801c080047f0049d480e6,
  0x8587c0090080050b12603480b2080023301c6f8807a08020c507b08c806408001a5016fd4816e0804a0f00a8c0806608381bb000114805c37ba1c003c3ade4c004e08038d70030288010080be21009648801e08000f10cd95c80b401b024001e19c488015808003df012c8880ac08019cf0157e080380801db7003250807622d3c400200807fed00116c8064080035900d2b4804e8d02a0015805d5300060082a34d0000d081d20781ec0008080f7bb000b248010083b36500008480720df7e80002086fffb0000a480104be22c02de080d37b000c88814a08015671c7edc82c2080007f08000a76db001009624453c00260331180004629280000c080abbb0025388032019ebc0006081985f000208801e08524650001cc80120800259010b688022c36864001e130f0800806d922800160855df50000fc8092498808010822221800c62383040022159f18000e,
  0x80295d0092c083ee799f1400260fe5e800220800f4f0079ec80080a03ac001c0801dc500d704801e08b350000e080049d02404c80c41ce6e400b6080026900dac0803a69444c0018023e2c004ec3ca8000080810811003950802808002a5019ce0800c08008e119d958808008019ed021aa88016080010737422c809e03fe200190080003d10e480821206fb3c0034080655300cfe4802c2a3bd401140825d890009ec8084035594030c4ed88c0028083fb9500006c8002080060d00520080a8090b56f000010803a0800125145f8c801e93e400006c0804b0b005718802093f8c8006601b1c4000c0dadc4001001c5fc000c08027b30487bc800605ff40003c0800c0b03c40880842798400084409b180048a1a28801640807f5b00172081420802cb700057c806c080721100aadc803c08314b3000564818e08000d308001f302e1b100fc40d198010e,
  0x8005e7c71f048036102ff0003e0805b490005bc80041642a400180d1d24013e07b480000c7b0a3800aa080018d00aaa4803002885c005e08516b50000a88006080087100e31c805004081c001203e7680004080701900462081d408000bf063a3884dc0800a851234408012035a94000a0804d05003bb8806004d98800840800ef910a7c080501b0da000de092524002401b17c000a080094d0055088018080007108002950213a90006b31e9401be0801d7502ad10800a2bba5c005a080016f12c9788038080081501001880ae62da4c005431b6940078080110b001a9c804008006110053f4808c01aa64022e08013671dd0d083168f52b4006254784000043180180098975148001090ad5800080800cbb0aca98801008072f500fc48804a08407cb00031480340814e8b0000b4800c080359900078c803c1ff29c00260800907062b608090,
  0x1f8a4004205de48000c08000c10374b0807818d3000040080018d059b808006080946d000474801e08050ed026ef88030080055d25e078800608016e505c1e4801e08024b50af3b0802402e8d8001217dbac00180800035080004305088d003008012370024548032510c70003472d068006c080061704ba50800c01fd58001e080f445002d5480060807151001cb08020080f8b70045b0800c080161b05a8c880643e0eb0001208006df08f4e480180802cef0064a483028ee5f800240800a3d17b33081ba08432310002c4803e0800b8d0070a0811e08001390399cc803610000590387a8800e080420701051480180d79a400d806b80c0304081d699001734813aa57040001208000ad02af34801c01bfe4004803e69400204f1954004e892d78001e1a7dac0010083c5b70001ec801a05abc802881d4b080052065724001e0800b999363488038020c380076,
  0x8006d93d415080a0080090707a0708062080bb9100760c801c03b5140020083324001c080260500176482700803afd00609c80260819481001810803c0800a3105fca8801e5c37bc00460800049bba850800e0801a6b00092c80180800fb30023ec8016080005905f1188014080044f2848d0804e02122c000a31332004640807c8b0118d88096081943b0002cc814220f26800f6080095901b2c48170080025708006fd00b5b500060b93b0005e29a36c002a080032b632f40809608026810058d4800811512c00100801a110303b4801a0a4fb00040b9319000780ceac000380804f07001a90801e203bcc00540803ee101c59480100843efd00003c802c0830413000314804008021e501c56c803c42b28c002c080034707fdcc8060080219700358c80d6080300d0009188008229a48023e080006d266ae480aa08017cb13577885765e033400c40856ad30002f4801408000e9080038f04c3cd0004080ba610009e48014,
  0x8010f14fb210802c209348001e01b64c0054080277f01bf148060080267b0041e4802408001b70819ec801c083f7cf00006c80060fbda800cc08001fd0812d08198abdb00021008006f10059a0801813251000b61a54d40006319e08004804f568003021d748004073ca28002608b4b4024008078e5007004819e14cec000060805413015f6480242a4e7c00124f93d8002e0319bc001808092f300315c805a080269b02e9988008080119b0010b8803a2d88bc009c01c86c0012039bb80026083f97300008c80a0080008305d3cc805a0800c41052d28805c08092ab000e90806c0358180034080268f01c470807e09fb98500000c801a1b7ac0006c027ba80094766ec000c6080174100239481fa08009230e93c082bc08023d5000b8880cc080019135a27080d22d8694007209cb8800141bcc8000663ad5dc0012,
  0x439b9404d8901d34002608038c90017f0802a06fbe4005408633d100010c800a080062b05d60080360771e400480d0c8c006808005650488848018080136711f6e480420800e710d2980802e118a6400660803925002b0883a4157370003608008e1d11a9c801e08116290000e8800c035e30003a0e52fc012c0801b230124ec81e689a2b8000e081caa500032c8070080152b025d64819a0dc9d80034080457f03ed60803808006c500e690800a093153100000c805a0ff6a80020080251902a9b88034579e4000c830a850006c080038f055f28804e01c04c002a080b4c70002a8807205eb1c002e0800335058ea88018080704f00c76880381000025549688809a09078c00aa43088001aaa95a24003432778c00ec0800065035edc80ac0409d4026a0d17c00038081326500049080a60802fdb043b8480b6084ba5b000098808a12e774009a,
  0x1338dc0022133608005408013bb004d10839808000b308000fb19c1e10114080204700c7a881b40801d95000a5080027a535400960810a11004c60801e032c140030088e18f00010480044f39bc001a0a07f801540abea0000208912dd00004c801c042e64000c0e826c004208007eb15667880065a6f24000e080166f0036208022080d3a5004c5c802008000fb08001c104c21d03ca08008e9001c0880260804e3d0174a4803401a63404400898fc500007480600bae9c000c059f9c0028080c811001554803608000bf0483c0802c08c7e830000388034080c091000780800e080156500473c802208003df01f3e0803608c40c012208002ef03a9f0801c080031d00d9f88014397f10000a08005ad00d9bc803c32481c0032258e600046068ed401ca082556b000100802202352c002428edd4001a5921c0001c065cb800dabcaf34010c0345b40098,
  0x817f09001f9480be08031ff000de08060080735b000360800608019a916e84c802c09817400b20830df700049880ba03ccb4007a08004bd0424f0814e2d21b400440aae840042080ddc500621880cc08006558aa970802e046b6c002a08000491d22c0800c0964c8002a08011fb03866480320800685d14770800408044c90121688002867f2c0018093a54004008017e1000b1c809201b230005401ec880420ca4ff800367a3674002e080db11000120806c02b398004244d45c0048057e0402be06c618001a1baacc0010067a1c006e121aa8002e3479ac021c080064709621c805a1c9f80000e02599400240b9a64003c1c712c008e08006fd78d218802608024d904d594807231c4980040b3d4c8005c08071cb0024e080180800029056ed08004ae8928003e08001b102db5480300800815008c448048,
  0x5f7e0000cabeb2800720c4a5c004808277d900008c802a0807c1b000380813208ebd7b00002c80060c197002e208bad3900001c81b0081ca0b0008b4806a01e07800308f67d8005c0aaf00000a080eed50021fc806c08011d1035664802a08066b5003840803008001df080025f00c5a100140879ceb00005883e4062c30001238a91c0058069564003c881bd4001255ce00000c58d1a80012080052751690c80600800cfb1d64e4801808749150001148006ade0980056025d8c00160a1c10000601ed140078080514702028c80140801d7501f21c802a0800ddb0013888016080013d00b88c8066032b8000ba080015d0574a48012089d18004a027fbc001c08004fd01467c809e0f3aa00070080085f3d3b0080540801f9101d0588056081141f000334800a080c55100160880480800107210c1881a01481c8000c6d5fb00228080017b01a6208222,
  0x803d4301f344800e083a6e5000040806601a72c02da0c9e4000d2080016f01473c80c6226a7000500800a499509f08084080795d00090880767a388c00de080024108005cb0125410090080ae4d0002a08138080004f07215080840375d800141258000012080a397008174808202a6480002082b17700098c801e9d1f18003008517850002088052080392300a68c803209711fd0000108030af933001800800b231e0fd0828e25f514002e08014b70074e8804a0800a6331e01c802208001370d12808030080091d0097e08002080682d0011d4808a66cad800940f13e000200802291000e60803403c3a8006c02d96000a4043fb80040077f28035402a990006e04018c02b2080025915d5b08028085d7c70001e080182e137000060801f9713ccd480780806b9f015a2c80ae0813339003558804e080073702316c800208010a541fcc88042cfcd6c0022080215b01eb708008,
  0xb660280008070fd800160805111000324808c3cf3a4010c0801391009c3c848e161080004c2434080008080a52b000748801e0801f91075a9c802e021b40001808001c175ba3080380800445762da080061585f4000a3d278000bcd425280006080202d015fec80100b6fdc000608007370937b0806608092cb00abe480320197e0003a0c27cc006208047b100464880068c6924004e080037702ec40840c0304c8012e024554009602ada00090080019189ec0080105285a00096080c881006edc80201e424c004e0841dad0001b882d0204d88006401fef0000808010f100f6a080060512a4004c04589400020806faf000868805808a463b000078806c0836e810003908002080006708b024800408042c50098648030225954005a0888e61000030806008005db004d70806e052fac0174025634000a080189b060108804e,
  0x804bdf0354508088b3c280000203514c001c08008ad001fd4800208001c919064080c6a5b1c4004c0800ab5030b64803205d8d8006a08000e501b3b4801e025878002616e0d400042d5184005008000b308002770c3365002a02e2e00004080033d979f38803c1015e0000c081a9bf00025880021b8894001e081c1b700023880340803e33015de0805026a3800036080881f00ed648042080021d4de7f080580e54a0003208dd98900004c80d008fa31f00003c8078080ba5f000a8c82dc080044f005ed480500800623aac1f480dc0da1fc021c6387e40362080014b0556a08082080160f01a8bc803808f648d00005c802e080003d080016129865100205f61b0007e0800a93001624800608022bd0f6b788024080661d000280801e083284b0008fc801c30e34c001e082247b0011108014099ab800240a25e0001e036784001004d79c001e0249780140086890b0000288220,
  0x8b8048006287e3d4035e37708800da594064017a0803d79003f20801e08291650000648016088e9cd0000a88030a065180030a8ac38000cbc66a0002020aa60000a08001c12f5cbcc0260800f7f00d700805e082d8d7000414800e460af800489250b80166080454102160c803c08021e9001d648266080199301c7a88010157b48000e0813451000c04804608114070015c080ec08004693f8768839008136210002f880fc84ef30001c0800bdd002328800c080010101c380801e080738100546c8008082b04000abb81e0000c0a375800080801ca50f61a8804001c518001a3fd8c400be081e7ed000438800e4917ec006a08004cf0a0de88068080f8e7000368808a17776400dc08009c7001f8c805008c43400160803401013a70804e081479d0018fc801e08010f316894880840802e930005d080300804c010113108396080002508000892e593d04220565c00018,
  0x83463d0000448040baa17c00ce3513b0013002949003921c103c001208000e308002390be89900160886869000054803e0885727000020805408001fdbb007880ac194a60000e098d940010137c34008455632c000c08007ed0034a4800e0df2f800280818d57000b2880b6d44be402320806b7500b9e880c64d531400b64efef0006c083456d0001188012080284900fe5480284f26fc002a08007cf0aa910804e0800883005094824e0800c6100333880f4080ed070029708134023e88003008004930c7d18800a08004a9381234805c080006d06278c803023a554002208068990002e8800c080051509e58080060800a1f00576c805c0864dc001c0811e4b00021c809e08023f3051638805e08076c300fabc827801f8ac01ea08afcbb00001880ec08015110096508058167f40000e0946b6900001c800608ad39b00005880342629b00018b93b80001a3cd91c0022,
  0x86dd8001208005b300288c808a31bc900066080001362b43480360c32b800560801c8b00f1048078080041b01cc3c804807f90c00069c4e4000281132b0002a031e84005a0803e1d006b5880f20800779065b9c80de0814f3b000238802e08000d3034b84800c080b467008e1480601392fc011a0a19a0004a092dd4000636e8400084080c39d008008801e0809ba1002054811863167403d25a91c80026080d0690002ec80a208a2b41000028801208c5a31000034805a08091270077c080100800025114a2081d41dede8004e0804c8d004164801e080312100b5e08026147394006a02430000680800f6b39c7f08024080e4530016e880100440e8002c584ef00030034610002a1b130c00280801d7d00293480a408021a10193b4805a157010001808002bd40d54080480806d7b002870803608030230010dc803c0804111006e74823e02253001e2,
  0x1f980006619eb64003279fbd0005a35c3fc0216080a7ed0003d0801e032af4000a0a362000420806a930096b48012188838002a080bec00260acb36f000008801008001bb00c97880060800551435abc803608002e70906c080300808851000ae080aa16f52c04f21e873801360fd3bc009802669c00165cd8a000240804723000978805060ab280004a4f250003208034af0607648076042360003c08001af00a938802a08006fd36bf1c803c0800175080018504e1d5003871425400100d149c008a08009f700da888080080492b041618801c08406a9000180802a08002cf08003590068c5000c05892c00060801a69046d2880140806947006e60800c0801da500804880220805dad006dbc800809fc8c02640804945002614806011bf84013e075c5001c608115cf003fe48134082f69b000514801c75e3ac006608004d5004308801808000f108001eb0383290030,
  0xc6834002608012af1e3c5080ae0ca3fc002e14818800c810ed4802c860e4780014954d300070080ac63009e10800e10000df087ed4807208010a50025f0803a08001390111fc802c0be1c7700000480601cd2fc0250080274d0196d4810a4462d0016001f3b0005a1c479c012ed18a60006a08002d708003cb007525000215e398003627277400640806b9300e3048012605670003808004e1662c008018626cb0003a022344000808a0c7500004c82ee08024a10df030809a0802ba30a566c80140269b4006a080023904c140801808000950bdf90800c01978800920801f1b000f64800a03f0c000b69f7b7c000c08006cd099874801c8b9dac006e0800e4b0025888258089b58034e0800407081e14807c080327500414c80120800985bd09c080301bd920000e60d7840034097311d00000c8060080007102d9248018081202b000e1c8036,
  0x365b400ee08008ad035a48804e0809b4500dadc807e080018500930080c60800b89014bec808c1e8b94000a1652b8000808001150a46c8801201ec2c002a10000254978c0803a08013df02c2ec800e0804f81000bf080c605a334004608137350003488014080a97f0007d085a00801ca30082f0806c0801b7309246880520800e5758bf9c805c08002770061cc80582e0dc4001e03b9700020166c10001615a2cc00627dc5a000d806b9f001da0800727a8672480340804c1500a164804a08002f500d9008010080018d0bb0e0809008143d70000c0800e69496c002808006d90022a48002029ed0000408002cf164da8800e19ae64001604410000241251d8003c08f340008a15ca7400900807dbf00705c81dc17d304016827100c02260804a2300b5f8804208000c1d2843c802cac0fcc0016080066503c870801401c4f8000408018350060008012,
  0x809f910003708054080018523e7d882a6080012529c9ec8168080153d0016848028080127900375c80560a1b47d000010817e0b780400180802923080c1c80c231ac0000107ab860002624cfc4000a389e80000647265c000c096c6c000e48c7c000ba083fc9700033480e410814c01544501ec0038106b2c003aaa5ff8002abb5b94003ca5a8cc00ba08026830034088068080064d028268823e2d42e4001e0803607031a70809208041f30015948144080de8300049482940800653009f5c805408000ef064d2c801001baec001a0877dc50000e08004a0ca2800840800dab0665d0801419287800280800b47126b28801e08021130bea64800808340e700031c8042073478021c0800d1f00b4b0805e149904009098cc1c00200809ef5001814805e5b62a8002c08001b713cca081060800151080024b0d3b85004e0800bfb002d1881740805bfd006a50818e,
  0x82bd6b00062081a8925fb0024e0800b6500bcec80f60804ccd03aa388070100001d080003b12649900300812a370016c8805a087ae5d00018c801a0ffee0000408be37b0000a8800c08438950003c080140865b3d0000c88084080e97b0044f0805a833f8c002e0800101080015b0b7901403241d934011e080038b6ef76080ce048bfc02080812f05000564801e87acf80030080032b00f138801e0c39fc00c86533a40040080059f28889480de0e901000264191d4013c06201c01b80800e7d001364817201f2a8007e0d77b4009c0800b9300c6848002619e400042080085f021a548060da89ac001e1879c001f008024170032a080441b05980016080006b184b2480201596d4001c0459fc00440eef54000c080294704bcbc825c42662400360897900032097189300002c80f0080c0d70016fc8040080696b0032348030606d8c0054081fb3d000504801a,
  0x802d4d033b2c802e048e2800180c400800025fa64c00120c088000c60800e2f00fa3c819e08003fd1454f8801c080032900b580806e08000c7055534801208024f502cd8080ac7ed6080078080a5df000378801e0aba14002a08005994fc098805681afc40034d0fe84002458266c001806b39400486a54740096080011529be608006080246b02e824803c0809f6d0058d480080d6a2c000a080010d069dc8801a2d848c00940809a4b00171c815c08000d30175d4825208000b37f5c00816e082f4dd0000b480b4081aec002008057a10014e4801e0810dc50004c08078080044301dcf08016081a26f0001bc80540801aff14cfdc801e0803841003b40803e22dfe4001e0b213800b8080017b055d58808002d748019c080083f01ede080ba08028db00e40c80124b094800b0084ae80036080283f09b96c806608001c90800281026b11001ea71d5400121a1a700078,
  0x803bb901cc44802a567f780038084b4800123594ec000a49569000380895c5d000020815c0828e2f0000988204143aa0055e08004b1050684819608025bd011868806008011c5017a788012023e140006163368000ca5f0f0008408007eb5b288880022334340010089b75b00003c80320801ddb001ea08018aa46d0000405d6480002220f24001c08003290dbabc80663dcb60000808029210dc5d0800c0851f250000c8803c19550000783b73100090cf5cf0000a080039702d1d4802408020a104f68c802608003b900e73880a6080269f0009cc81aa080358103c34880c08fdc18014008026ef0019a88012080048b4c151c81cc4627ec002608bf4d100002080160812dd300012c802c2f921c001c080161900b9f48008173c5c001e021868001c0a0ce0006e0815c950001dc83e80801591004eb4800c3147b40158090e4d500002c815c,
  0x380f3c0016065ad8000e0818e2900016c807008002930c321c8012080d09f000138807208001e7008ab482ae39888800dc0803a2b00c2a08078024330002415f46800a808006ad01b4c8800caa1d80001a080068300bb9480040252cc001e08000c708001510f3289001808229c7000468800e72dc1c00340800565018e1c804a08a8c000040800409023718805030d17800580801a230034f8803c08001a5103470802c065ac800c60800ce51663948052080013d01d8388056027574002289c89800080801393005128807008002e700f4c8802c0806d27006d3082ac080034703ee788550028638008a080006b083f7c804a0803d97000c508028080068304d4c0801807209000240808405002b68803608099cb0002dc800c08007e1003f84808606c428003a080114507ff5c803e08012410354b8803008001b7096808805a38c1ac0048040b34000a08144250001508074082f78008e,
  0xa71f5100000c803008008ad0072fc80de08114f50012308026080cb53001e7c808405110400540802dc7000c14804662278800f0080002508000d309349900ce49ea24009408013c301425c803e08002830420f8812c094dcef00001080c40832a530008e8802a0809deb0027848012080014b88f1d0802a061e3c0434a5d43c008806fb4c00120800dd50345c0801a08019c703843480040803b03025ca4803208003f502dfe0806c08041f9005c0880720ff41c004008025730597fc800ebddf480024080187d021400800a080753d00020480380801ce1003974836a04cf9800aa054afc01b002d014001606dc98001408003b90b55a080340801537205c08800605292c002608002390284e0800adb0f0c00f608017f50013e08080080092500af60806acdd1fc001e080010d0394508024084b89b00004880080800dc901b658803408000e308001b10c76b100961010340050080c803006dfc80300cdcb403c0,
  0x8a2821000018801a019db40028021dbc008c0805e1b010e44808203c9180050037ee80004b69b20008a080496d000b04800c081609700174c805a0800c311a3d0080140a739670000088024080050b006a70802202141400980810c5b0001c480040805c0901245c807e080023b012558806008000f1660198800c03ce4000ba084d59100005481e60d5600001808d394f000030804208078850059f480560808c0b001720803a08ae7c00600804d1b00132c80420a8c78002a080002f08006b908c7fd003e02e8f804d8080022332c7a880800800f0b031558802a6e93fc005e080338300226880b4084c50d000030802008001d30c2470806408019490052f8807208014992045c4801a08000e30f6a90802a088574006602be1000360808a7900034c80ae8395e8020e02c61c00aa8caff800182fcdc8001029d708005408013ed0031808060d68b40003c367e18007e,
  0x80013908001670313750006243330001e08016f90356c4800e099f58000612c76c001808007eb001ffc8004080085f00e2ec80f25203f0001e0800cb50731cc80ac08000710255cc8050080067f01a14c84420804f250003a880a2139ac4010208039fb016a1080084b9ce0000a080044f0060cc80800804f6703096481900801b2f09d71c81fe0800e870ce670803230a2c4003c08001df007e8c800608003c7033fc880240800ae5b3e34080284ef390001e08000a306a554803608008ef00cf78806202dd0400120801c3d000aa0816c081fc030000d8800e04184c00c008f30dd000014802a0800425073c7883040314d0000e2ccbdc009c111eb4002802d4d4008a25fcc8003008030fd024e28801e08049730006cc803e0793c003d20803cf1054f4c80582c76540036080008b0cd98080022626dc005a08e498002e08062ff01db8c800e653cf00082080dc0d00039c8012,
  0x8004ff051a80806619b63c0072080c02f00147080240e539800081448480024080163d07f81080060800fef002704807e0516f8003c08002d7023a50817a0806b59012784816c01b23402a6080a3db00d36883960ae7bc0006080006d04a820802403bf880012080031302486480b625b688003c720dd0001e080486b01e17c805a01bb200028080158f02e950800eca6144001054d0440086080107b0511b880188afa8800040800101080017f0d227100080800a63282940801e08001c985e224808a0337d00042165d0c0046080025f149b2081d408003710f556882e208025b10ff474800edb2188004e04fdcc0012086a5a7000028802a228c0400120802fd10064a080540800ffd2f8868808a152d4400f608007d3022928800c243a6000ae0800eed01231c804c08009eb0cd44c806c22ba2c026c068ad400b408003a9061564800a08007551bf9c08042,
  0x8008150c41e0805a2e3c64000a08002f50103c8802408003a970ebd0801808016d90034e0804209061db00003c80500e7eb4002805742c00020801a87001028803a08006cd059664801e08000670e9a488078080085f08932880fe4bdcac01540810fd900077482aec0adc803b410000178df7a0802e080050b00483c804e0800067080035507129900140801db711810080168cbf14004208008833e39108008080285d064ac0802208008ef9edfb480026bacc8003608031ff009c1c8004080047f0c82d480262e4ca8001295b86400360960b8000c032630002243455c006008490a3000054814414817c002a03d3b00018080074f28a880815e08028970071448012072860000ac92ab406480804d8d00b9dc80a204d17800380a5662d000008802a1d66cc000a108f6000502399c000163bc664007a080038f11a3e0802208004fd0496d480a4d090dc000a,
  0xa10d8042408058b5002bb0802008063f500041080040b7798009c6144f0013a1c38bc00760800133728eb0801e0723b4002408002a53eb7048060306054013a1eb90800660800af10231a4803a053f28007e08002ab03575480181c95fc007208000a3080020b02ac79003008071830007088012080096b004b84800208009a99f8c608016495eac00080802ea5001324800c675484003c5ae7dc004601f2d8004408001df18fc40801e08d1e87000014803c080013d00fd84803608044db0180e0801008003b312840082d256e96404de0859ccf0002a0801808005a703e9d08002080896300b77c802e0812b81001b30807208243d700096c800e03b0300064080086925de08801a0c474b7000004803a08001cf008a6081be0c274400ea08001671aa35080062e1cd4000a0821c610010b08020080026508002a101e5f1001601d2ec001a0800f670037d0800ccfa6e800b2274d64001a,
  0xc316402880808a23000a64800a068e200012080997d005304803e3a7140005408258170003388022083db5f000504803287df300024082124d0006c8800404d2e000382712b00046081c35b00008480600801bf70cf954804a0800dc90fd5d0809008033c10008308046083be0d00048c8200157b4c038e0802c590a96c880300800985792a68805a2318dc003c2c8f8c00243e064c006e077138001c080b819004620806e0e61bc0034080715100db0c802420ebe4004a08000b308001cf029f810028022cb000960800065080016709de0d00800819e1d000214802e026088002c0832a9500011081d4080645d00a3e8800c8b9510002a01e4f40046080034701011080788c0ac0001a2fe39c001608017a50134a08020506f600028183ff000620808c7b0009dc801c0800b29003c3c805408e7f4004408039b3007bc4803c065854005808000e9655e3c8152,
  0x85306f0000a0802208001a501af9480140800905002c5c801c01a67c00320baa48006a080103d14a84c803e085d52d0000288324087a555000100813c61f2d8003e080006d0498748132080794b001a088066080229f11fc9c8036047f30001c0802f4d055ff8800c0cfde000d807cdd0002a092f84b00000c802608003a1012a70803c0802cdb010b58802a0bc3d550000048016080082300e508806c0800067080016f023401004e0800239018bdc801809792c01ca08088850003e0804610f7040014080b8c100af9c814a080201b002668820815a458026a08001e74cefb48186080094f00d458802c0800e09004910802e083d88500021c80aa0edb2000360800409753a54808a080266f0053608012080006508a32c807808005bf0eca04800a3b7d380014083abbb000050801201b5cc000ac11e68001e08003555a4e24805c0805b3d011ef4800c081941b0000bc80700809d31004914801208029d505b81880800806d2b00110880a2,
  0x8007793bbff8801e039eac000c0812be9001fa480cc083941f000084801a081a9750014788040080a56d00544880240806ff1000ff0802c08010510033088378082c780190b2fe78002442774000020800a499c3704800409daad900000c807403c8fc009408000ad080022d0e9ae500aa0816c7b00263080220826ecd0001bc814003ef5c024c53a0ac001e97d858004008769c9000108800e08297a30004e4800ad33488001e01bc6c00387cb5440042080002b05dfe88004080137b0180f08024080009d08005990304f900ae08003ad004aac801e0800fd903b91080084465a000460af284001e0800f6b00c4f8821e2aa8340666080008b080074501b111002e08006bb014994803608004b1017178808a08004a90079a4801e0803cb500106880020f695c006a28f7a0005aaf0aac003c09b5d400420809cbf000210806e08007c90f751480060d9148009408000df083be0801403cce8000c,
  0x80015d073514801608007618a184880840800175064ad080080d7900005a08007bb02599c80f0027824000608b8e002141340e8000e088013700005c821a5d1158008c0372b0001608016e10049a481b222e140004c0386880024080115f0010e0801e08674590001a480bc0807b9b00034480cc08092c3000c5c80ca0801b83014e80801a0c0b84002808003fd024fcc801e0297c0002c044528002209aea0b00000c8006517a880026080155f0396a48096080836900dee0812a08004635e6e9c805a0800e873bbed8800e03bda4005403537400520800fa300ed3084a0a66d3001d2080002b08003710b8d1d000e0243d0005e080b4f700015c800208022e1001810807c10000494a30288008047c78004c37e9f00020082e18100055080b81e94e0002c085e2790001d880c0080e5a50020a88012080068302c17480f60808423000268800a1b21cc00e0080a1a50007b48046,
  0x3275401c208001190800355027b5904bc3c9330001e08000b5016044800808007ed2868dc8018080723b0042bc81180802c810042fc81740801c990c7c448018080016145552c80140f0bfc001811c11c002a313ea0005a036ebc000628f1e000300af60000c008029ab000c80800c11cf78004c25c890019a0800c5b00d51c8022070d88000c01d1c0001e1cd244001a028870001802c320004c01bfa800020801e170208f4802a080024b01b6d0822c08000ad0263b88264019e900236080166f01805c802408000f1054a3c8036080fe7b000170802a0263cc00f00cc77c0018306eb4001008208c9000564802c5a11840012091b41d000010803008001f311251080944358b8000608170150005348078349ecc001801cb6c0054080091d05bb9c80b6880aa800820f546c00740800dc90dce74802808038a70005dc8014,
  0x236c4001a03917000280801cc902832080f00801ca500474080660800101080026b011e5d011608043eb000ed88094080191b0a54e082ee08002390334ec8024080783d007a648018080045503f1d4803c070efc00a403dffc00420800af30f7c288024af9f40003008019ab007360802a12f2ec0054287834001808002511988e48136080657100bb38806cace81000fe0802f8100175480d25db9b0009426b2d80320080398b0109e8804808039a10034b8800a580104000e0d58980024044c60002422215800169518f4004439603400a0084c68b00021c802a07e030002a0800b8d0c6fb4803c0821ce5000ad480265a84c800480e6fa800e40800f4d10df20801c082998300007880cc0801d3f0008d08006080006b0220ec800c08b76d90000548062389488000c93fb3001207348d000048ff7d8006c2a1350002a368b2c0108,
  0x8004a9053a38809408062a5001c2080b411497800cc0804d6b0331208092094b9ab0000148040080529700ca5c800825fafc001208003b90e7068801e95a4fc000a0803fbf0151f8800e0802e330218b4803a08008cb00feb880320ad3bc003a0ac350000203aba400660800a6f3dc78080100807d750023a080a208107990004448026080cbb90045b080660f7d2c00420800df301ad8080420c3dc11000004803008090c100022c808208000f101a8c8811608000290800049aa18ed02f802484c01d0080085f1c5cf480420801bbf02c678800c080b8eb001340802a08031db0006ac80049e6c340002080035fb022a0806c080a54300030882580800313018c98800601dcb4002e080e93b0008708014b1a8c8007c08052c9001b90806038289001340bb168000403c7e000de02a0540060080243d002364802c08075d9000214802e08002e700a230806c0d03c8001e133fa4005c08001cf0873ac8040,
  0x8083e9000348802a08096fb00e9f4801a08017a5000b308054080c091004c7880101761a8000649422c001208002c51d41f8801497cdf0001c080030501e168804e0800049080020903c7150066080d6bd00069080500803ec9002cb0801c09036c9000018800208013bb02ca4c801601fc38008a021d2c02940807a7d0116ac827008000170a473c800e117eb0001808d8a0f000080801608008e1806d9c80b0c2ff240066081ad49000448802e082fe69000354803e080305b000b90805839d9e0012808004630044f080a643236c003c080395b021ad480260800e27015140800a0801ef700483c80860a2ca0015c08971a10000c8802249f98c004e03bf28002608227690002bc809002fd2c00960801d3504ba9080601fa81005f8639b40002a3c8e44004808258310000cc8002d4ca2800185fea78001eb791b4000c08004fd002e7c802a080028700ab80800c0801ddb0016288030,
  0x86e4b4006a080033b329070801408087710111b8802a77d5e400220800dfd1ad810802c026f68000c3cad2000b808005f32dcab080780801d41029a00806808077cf0013d08082080321d0005c48020080072711176480160800e9518cb4080b408001fd08377882041e8cd0003801fbe0006411e1b801e008042b5000ee885580d2f48002008088510053088004080160f0328e0800e0c28fef000004805a0800c5f0038f08010785850004a08080bd002f0c805230cf4800620804d2f0006ec807e084eec90000e8802408016a900b4d08018099a00005a27f50c0004080005319809c8098020884001e080e0d70002388094080015101a85080140351e800821bcaa4003006516c003e080204d0b48a880c6080eb0100076c8154080032b0061bc813e08102710025c880c8085aa2100008880ba08004a902e114817a461c0000e40808d23001838812008c0c1d0000988142089454001e,
  0x80690d0128fc81b6080018d0eb460814a1c5aac00ca080279d0177d8800860a388004608004b1185c048018080013d06e5bc8086080059f003860801008073ab00a380811653314c007614f3e800a208004630037bc805a0805989000b708002401fd4002e76bc9000320413d403820802af104ff68808408000470800139039c61000e0801d89001e7c801803ebf4001808a5bfb00004c811401997c00fc0803b1b00b6e481ce26bf480024100001313ee2080644a7b280066080214f02c84480180430ec010408000ad0800581023a1d01546b1684000603cd20006c73c0380024810a800008095eacb000010800a0800a49bd5994801a0665d8001e080f63500016c8004080bf33000d8c803007766400cc0804c9900087c84b608009eb5c508080e4080074f006a088074080136700d7b080b20669b4001402d0940024082a57500007c809608009a90f9ef0800c163028002a,
  0xbef6a4012225297001600800061025ef082a0081d36b000c9080860814cdd000d9c80180d75cc0046080009501a7d880120801ebb0ec34c808c05d05c00220800e3b56d4c880380804dfb0025a881a20801421207cfc81d00800dc9195ebc803c03cbbc008a091708001e080115f01f43c800a080332b080c288012083064d0004a4800e0801241000d88803c087cd7700010080240800b5100f7288108082270b0009f8806a080254b00ac5c801808001190856d48044107e1c00fc0800ceb32c5f481aa086769d0000d08226065f1c0002080041b066080801e66e2ac000c068c24002e0801b73021db080060805107006a14802408026dd0bc03480360802c390099308008c2d400005208002870b55b4803c20a99c0014a4fdc4007e08017b30283c081420974f401560406b000e023c5900090080071f0193f0801c08001b77717f8800808221ef000868806608006c503e1ac801e08023830cce20802a,
  0x99d3c000b208001b700ee5c821c02f10c00148d3b14005aab3ad802380b6808018c08018b90009c080ea08068090018fc80380605bc001c0803ba70203048042080268f0014408042080059903d08c80680817b850000f4802a0800655139b88801808027b9000ff880580801a930016c8801408000b308001f70289314024464fa8002402f18000060204f400ae0801e1700132880e208098c900f5dc81e26b7df0005a080032b00e05c8082613d88008a080675b00452480f208000b50800463038c6100fa080a75900bf4c82ba08051710066f8804817f588002a0dc934007ec92f98000a080030500990c8014081d86f0000dc8016023b5000480800061080015d2630a100d8041af0000e0801f0f017e9c80fa088085d00006080120802b990b80148012248268004e3c2ff4006808002512bd114807e311e70002e0800fa10f800481800801fb515bf64808c10000c1178dd480060812b69000490811e,
  0x800dc70b7710806a0218dc000602bf5000540adbc8005c2a11b000960262dc000405d1a4001e0801b47000c0080120808da70001bc8032080106900875880760800067048a4481200800e270035dc8032051358005a08001c908004490154c5008808009a32ecf74804a08002650432d0803656567c006c08080cb003bec805408098b1000b848036178fd8001e030d3c000401d4b400260800af116c67880f40800aab0912c08450100004366a02080b608121d9000154800a106620000c16d568000808004bd015518800a0a7724000e08002dd007a4880180800f4d1a40e880244cd570001e15823c004c08000df0e6a3c800808847400b4bb507c03880808ebd008a3c801408041ab01ab0c813602fca000620806a75016bd4803408017630136d48002a21a50002208012bf13e2f480066b09a000c2080017551eef48204080b0530003a480221628700068,
  0x345d9800060861cd500012c8062082f40d0001d880160804c670043bc812609b8b00008021c2000600800161080040f03e0e1011475f1d8000a3d61f4004e082c30b0001388044097f400028080715d00069080503eff300064101b9800d4112b200048088c8eb0000d080e408133c30008d880b2bf89d4007808019fd01271480e4667554038608008410d822080760800607006c6c810e30000035b7988c002080229d001a2c804006ad1c003808043a90003ac80220236a000a408f7580028080561700031880240818c97002640804207245c00aa25b4a80084082ed530001a08192080110522cebc800a080205f0061688038080b6b1002eb880364e4bf400580800b5d001b0c810401d044001e08d23830000388198083d2530005c880340802f4b0a8e4083aa03f7dc00460801c4500b9a0803e080089f011c84800a080f7630003f0800c08007cd24c168801e14ed4c0026,
  0x34219800780800b930028688068080153d004f18802e4afe44002c08cabaf00002c806c0c470c00a2080b28b000c68812c080094d0ba97081667b13bc003c0818d090013ec8002082dddf000058802408004a3119840800a05f43c0060080568300492c80420802b6900b56883d80b89c8013208000ef68ea3480a808002f9040e3c809229c8a00024080008b08000b325a19900f00800d55006e788018469b680010038ec8011c020570006408000c502281880a4080076d003fe080360800223017af480240800aed016f7c804608007610316e0806e0801c1314b9c480f6155d980028080062f006b28800609090c00320ea35800900801da50028e880881423c800fc2f35b001462e2fc401da08934250000b0815c329768018a04956c00063d7e0800720815fc500069c8024080007f020ea4808a0804a410083288084080127d002490803208003710165bc807003eebc002a,
  0x80018d12bba4800802c23c006c08b915f00001480ac11fa9c0006080199305b7588020080040f0042688054903f20007808007450027508060080187101081080400800f170270f0800608027af032a3c8044080ddcb000b44804c0196ec006e0800481cf224880a8080763300029880f00800f47000f588078088858900003880a801d76801420819edf001c8c80bc03d3c4005a716c680528b240a800160800581080061100612d005008000c508003c7014f5d006a0801d09003678802a0928740012174ae0002a0800edb002db4801e3149d000440800b890035c8800a04e51c002a08017cb0041a0800c085e17100004880780c42a8007e09e154002007538c00a206792800420804735005a04800408025b100777c801e21f690000808001512e61c0801cd55b08003c2f57d0000c080cb63000168800c0e0460000c0800133046c6880080800b290016e880be0802051070bb48042,
  0x2795400a808000f101665c8066036cc000026b4ca400100823d1f00030c80260809445000a10805228b7d40008053dac004608152b70003908042dc0a4c00e068a79c00720800dbd08132881840807a59005be081a60800f7f278104800a86958000080803a6306f77080346326e800c608037d500047485a208323bf000218800a01dc1c006208001cd080050901a86100303c7a00000a08bb865000024801a3dbe38002203a1dc003c9a9314000e09076000300823153000c808130080ea85000c60811c4057d800780800565003ba8804062c8080042080bcab0058ec8068080142f21913c8046095e9b9000018800608019310037bc801ad26d48001c080327b003d2080c030b52000b008003c7a832c086220800a7501ec6c80cc08480d9000174803803b36c001c036b340002113708004e0811b6f00218c80060805eb700533080940e8ab8002a,
  0xa2556800440800e5938fcc0801c0800fb33241088002232f6c0052614fa0003c20ffb8004408226df000820866c0800a39002818819e3227fc008808030bf05befc80120801c3314c928808408004c17936b08074080158300359880461b5bd4000c1944cc000608000ef080010f06dea9002a0800dd50aa244800e0803d0d0003f8804e086798b00005c801608011d109c9c08032081caf90000c480300851aaf0000bc80161b7ef000122d98c4005a08008c30b82788006042c3c008c03be640600094ab40006c19aa801a40226000034206b9800480814329002598807e080d12f0021fc8008db974c007808009c7008c748016080010d023be0807224222c00120296e8002408884cf000090801a080107b0042dc802e08001a5013b00801208569810001448014080047f011ad4806a080368b000ea08036082a3350005348048080065b004b3c803202b48000160800b570db30c803c,
  0x805cbd0055a8803408029a70b5590802c0800223099238800a08083290004bc801e090eb8037a080037101c54c800a08007eb53346080260674a400ee0800d79758d488242afedf40106080035b47254880bc956e700034082ccc90003488116080e4c7001544800419b8f4007aae6860000608000a31b121480dc08171610001a4809e0c2360001808beb0000a0a5232900000c8020080050b05a484803a08030d701bdf8802a1d8c8c00361d3208000608005c902793c80380804e6702452c802a12e97801140800f31008470806a0803a0300c75c83aa286d78045c0c3f1000060536cc005808004071de0bc8074080b60900220c80224c59d8004807a5980036080055d137ae48060027924001e2103f00068082278f0006a0801808001150a6fd0800a27657c0026080045d015590801c43108800b416e330003808000e31ed000801008000ef018ba0800c,
  0xa1490002408019b10008e880360983a9f00000c808a08021d70031f8812e08010a3007cfc800acacff8032a08006f1080078b002e5d02ba08003d70190908070110d30020412b358002c080467b00a4908018080046363cd00803c435e380004729180001209e8a400da107ed8001e0822807000094802228ae980008080052f00a3e880b22b5d8c0020069b2c00400b7474007408006ad006dc480524655e800120a5744003e24c2a8001608008c30025ec803809527c03785c43ac04f00800d1f025944800209e3eef00000880600806d3f0052a88034081542b000d50805c0ef288001c0591c0001a08053ff000a4c800c080010d065edc80460800b6f1452a8801e080013d08005ab02592d0036167dc000f028896000600439e000180eba70002c080b5ed001688800608437c00042d435c002008007c300238c803c080059f00c29c808a,
  0x8001cd12817c8130080035b09738c800c080007f1022dc80260800905042cd0800c0a8cc807203261680004080771d000210801408183110002c880b80800959006af88030080004303cd98800ebc650c006a080312700f618801242ef94001a0802969000650801804eb8000700d34a0006e04612c0004a213bc001a0800b6500575880acab9c90000c080ce8f0001f880060802a8904598480a80802c39014364800e099c23b000020801608006ad0021cc80600de0e4002a10000654132e08008080106900cad0822615857402be08001f3009a088452084b3c00064e5108008808358af00034880209d6118001e0bb0b40066080094f01fe8080040853cf90001f88018080d4dd0007688056210904001e080075529f1208018080003d079eb080f6081874900022c801001a934001a0929f0000a08015d70391d48012031e18000e0ba9ec0006abe8f00010,
  0x8012d10015e080ac227f8800d20802185009a5c820608002e70f7828837c080037101f020801a04096c002e0800125048510806208008590208ac8046081f7b70000c0802075fb00003c080b53f00b2788054080391d026320802408020ed00131880222dd59c0024080043f004c14808a08059e300b808801a03ed44004608000431b6e88803e0805e2b0008d48070081224d000ef4802a080121d02f4d8815c10a790003031a010004a10355c00548535ec00ea08013bb0036e08034080070903a00880320800d4f0023fc807e081d8bb00011880460800101011f1c81b208002b323e0a8809ca1f59003b4034e080004090900007809136650000308006080010f09636c80605d4d34006205a5800006036f8c01740800b1500517c8022073d580012ad8b54007a080358f000d10801c08002ef0086b8806c080751f001c2080029fc224001e0367600058473790000e,
  0x8175f9000cc0802c111898001635fc94004e9775e0000c02ad38001e080177b004dc4801809d305700000c8002080336b002a08802207ad6c001e08003f1007f68801209436ef000024803286d610001c069528008408016ed0d3e908012080294700bcac8012a0537800365a879c005c08030b90085dc804c080abaf00021c80a208001398a5508803c080543b00093080ba8476ec005a080035f004938817408006b901fe0080140803cd10004d88004da32b0000e5513bc00720800805001df085b0021e70003231b63400340800529008afc801202bc8000d208016750d404c8002080016106777880300da0f800a20804bbb0014148016080017f1fa4488026081e20f000154800a08001c11d2ba880a2086cebd00009c8020022d8c001e2c8718001c0801813009ff080140a21d80084080064901c1808040080c76300030080de080dd6f00021c81b608006f76248b8805c,
  0x8008ef0541a48020035cb400fc08179bf0002d481f20ab3b000300aeaf00040080020b83ddb0806608006c50022a4803c073e54007e0199b0002608042850046f4800408000c5015c9c8012080544100070880800800511357278808208005b305d90c801809000c028a8521f00178080009d0691808192025ecc0086096bdfd000010806c08001f30b22588048080028d00756880ae0b7a7e5000004824009700c001e0807c670005b0805a0829f69000164805e082cc51000360801e0d1afc009c0805e49003d148024b2e2c40036080187f0cbd48803c08001a56420c0801ea6e0fc004e0c5658000801c5980004080af0001e08005271783bc800e0800151015878810e08022f70067dc852e2b19000040808380004a080013757efbc802e080015b013c50800201aa7c00160be560004e082adc001e0801517031a88807826770800300800a7b04ce48803c,
  0x61adc01be3f757000120401a401c07344fc0008080642100ebe48018d7cf84000a5aa0f8007844872800926a0264001022a4b4000e0b883800247d0ba000220800283080033d005e5d00c20bcc980184080dc31006090803c4a8d28001808318c500028881404771a800d827adf8048a0817f9f0000e481160800607023348800c0803cdf0026608016082a1c900062480060801aad0403f8804a064f7c00044928c4001a0a026cf000008803a080207d01fb3c800808034a503aafc807c7319c40078043ca40068080031302e2ec8046066270000e080f3fb0008bc80a20801e6d0008908030091cb490000108058449ee0000808005a717baf080220800fb50f653480f003b1cc041c0845f910000d480120802b4b000c70803425a2c800a808b49bb000018801402a8900078080024b416240802e080051b003924802a080067901f7708012,
  0x8099f100188c80121931380030080234503da48801608000e99b607c80260801085006b508016080008b0a026c802608000e332ff98803408019b50563108098a1ec4000120800071080014b02bbc500d008be3c00cc080c5510074ac802a0810f000120800a7500246c804430d0cc0030147d04005a05c410003c080154309572880480800c5f0193e882ee0e24b400e40945ff700001c83c4080a3a90037a4803e08003cb0c80e08088080006d6a2750802608077b900b86c800adbbd90005c08069df004da8801e0800a61206cb4800408009d900afbc80e03ade1c0034080044300e7cc808601c100001e0801e13001aec80040801597000c3c800c0801c19003cb4808a025a100006080123703fc0c805008078fb0040dc80820b3b20003008000bf08000c1016381004208016eb19c2b4810803c9b401a40810aa50007ec81ac085edbd000064801e080083f0473b080960999327000014803439e10c007a0803e1d00bb18814e,
  0xab705100000c8060080033508006c5008f0500243ce1e400504bb444003c161e9c0078b4ca64000406636c006e08125e70001888028080085d003258803c020ca000181d29b00078452a00002a0341640050080150b000b5c801804de640072080050b054118813e080641502335c83d6080002f2d54f08080080341b01117080040806b5f0010f880080808c8100030880666287ec02400d86bc004616d820006c080010d0b33288002080067900634c80360282e8002e08000fb09c234803e08c7f5d000040802e191904000608177110001c88050080085300a1f88088080013d0afa28800208023090375d4800c080363b03fc7c807c02f1e4003e08003f501b96880580800593002d1880b40812347003900805a08023b100822c802a0802267001e788162082bd5d000c248162080044f9dd4f0832a16f68c036c025524004a08018c1027e508048073fa0000c782a28001e,
  0x75d64005a0800fa301c5208064080a105000258801e8ed0dc005cd3e0ec000a6b9fd00074100002ba8ed58800417c160004e1761b4001208001391256a080200801afb0029e080285e0290004e600fb400688307f4046c080063d323f1c803806988400164a91f0004e0b26740050080007f6d5b1480642179740144083e88500015c804e080011b0349c8800208079f3000524801e2723a8003a08004ff0e844c82a00803edb0266dc80cc0db48c00329b8018002287bbd4001a0fade0007e0800c83006b9c80060800fad269828801261c16c00400804f7b007c5c805a366fc00032080024100755c802a0c52280022147da4002a064b90012e08003f558b3ac8034080e2d30027548038104104004e080944b00d4e081ec081aa670011f882149d3020004413cbf8009a080433702c9c480080ae49c02bc,
  0xf410400020809cf1007948802408002ab083ea0800474ae88001a090ea09000014808a0ec4b00018077660003c7deb9800d8a4c61800d25e157c009a08006d9020e2081a607d5f40042080008b4a8990803c08b8b3500002880489492e8006a08002f900bea4800203c4100046095d6c001208167cb0000c080b6cbdfa4007c2840f400ce0801867090ec0812a03ef3400aa05c27800220800d81005e5c800616d958000e37d164000c0a8c4c003a081dd61000360801e021f2400120800529058d40802608002b30fe20c80f408368ed0000cc8362072368038a300334000675e2e800522e1fc400260cfe68000c080b8930016608034080179b0a0008805009d42b700000880c4120ed0001e08000e9022164801212b31000500904d370000108016080002508000f11cc1050096080c34f002508802a0801a35000e048008,
  0x8009eb0327fc80260c5ea8005a033a9c001e080a4ff0006e88030516d7800640801b3104d1c0805a546744005434fcd4000608000ad01cf98801408325ab00037080540800a9f479af8807c08633f1000090800c0800af11e985880b60804f6d01e0ec82100987cc90000148756a286c00006163174000a08001e7db036080140801e01000e0880240800cfb05a19080221144a400600801669002454802c1e7564000a0803847000e408012022284005ca26a9400300875d9f000044802a0800aab01a290802892c5e0001808000e3010530802c1abdd80034081d71f00153080240800043083fb880e4080015b122b20805a115c8c000c080011508003a9018ead005a1b0120021e0801807009c94800a027db00006082a9790001448032019b20000402aa9800a80807d53002c88806c0877efd00003081860800cb307908c8192080227f0012c0816808343d90000f0824c4c8ca80036,
  0x37c08c00200803871006fc4803c08012df000de480060807321005758804e10000493839a4801e07ffc0001002da20014a1f3ddc0030080007f1d514c8156839700020639133401ce0e1bd8023e080d4890001ec801e43c020005c080349106768880160805dad000c2480062c7e70003208e111f00001c80048be414001a0803f910021d08090080ca550017f0805a080023900e83c80e40c7f4c009a5826c00012080b1070035f4802428d07c0176a32688005883b2d8000e081cf8d00032c802e08004431098c0805a080217d028cbc84be06a0d001da0810f3700019480463012f0005008542750003108018181880002e14c7e4000c11b944000208074dd011d08801c0801e2b026f7080b6080002f0626e480280909caf00002480800800581169cac801c88beac0036080415900fb1080088a75a00030b3d400001e3679340010,
  0x5aaf08000601b96c00141fe30400100800fd100c0cc808a01b0c0003e68ad540226082b7cf0000a880060800059080048b04da6d00266074e000280804045000e7080c006081000f0080079f008070804a214964001e0918c690000208006080057702c59c8078447dac004604ed6800a8080782b002538812242e98c025e2a65780262d4238c001207da6000440321b8006c08033d3003f80806a08000df2488ec8018b03ae400020801d2100fc0880961313d4003c0803aa5029734801e0800c890041c8805e08003df00d254800608006230a6d1080265b48cc000a0800ce5298170801401f0880010080037700d6c881500827e9b000ac8803603678c0128082500900085c803c03b72c006caed16c0046034d70003282bb8c004649bf00011c08076c3000358801e63e6140046080003d0b880080ba0800e17016df48018,
  0x81df990000f0814002adf001c60214a4001a080058f31501080121ae684007cd8a65c00d204e0900002718b1400a806448400c6625570000a0803dbb0010a4800c0849ae1000054800c0800f9534ae5c808a0801d7516ac58807a0800c6d942cdc808808001c1080023302e89d037e0800d8b004a2880441c2490005a0820ad300106c81180800ed5069abc808c0ce2240094080090720d5dc803c0782940036082842f0000a8800e08008bf05a2fc802e08014d50058b08054032058002a080095f0086c480ea080018d012600803808006d3025df0800c080af0900027880780808fc9003208800a0817a130001bc807408002c504db648084080148d003a0c809a045b70002c0803b2301304880060a9f0c0096080017b04a8c08036080bc230072bc80360b5c22500000882d079e5d8043808008a5003488800608006fb0023448004d6e684000c080ef9f00318c806c0800dfd001cec80485e2d5c004e,
  0x6e41f40012023d38009c08450d10001a080405e1520002a053754068a080ace10010388006080f0a90025a4801234bee80002085c7c100005c801e08006ad004b388022081557d00027c80020238c000581800013121c5080567a5e4c013c0707c400b6081e63d000380803a01c2b4002a08028970013988008080db3100020880181ad748007c08000e304458080507bcd6000ae7d6f9c00600f6c7c002a0908311000050801c08141550010c8817c03a940007c08009f74cbc188044024040015408001915015b881880801ea10471e8806602359c027061dd7c0052025d28001808091c1007158804e08007cd04497c80b40804eb300341480301d9afc014a08002ab1041908014080017508004cd010b59001603c144001a86b9e800104ece580080025fb800d80242a8008408003b9047db0801c2ef84801500800f5b0014b88024,
  0x851bfb0001e4831801d984007c08000fb036f548032cc5eb8009a4f2a440018080594b00039c80440579f4002208002e70300d88054080254306ed90803e0805e7500035c801e049ef80046080564d01fc5c80200801f970c1b448042879278001608322ab00012c80361a9f1000cc080044900d57881460dc174001e085370003008003df0b3170801e1958b400240b029c0016510180001ea8ef1c002c092e5400b2157d58009e0802c39000e9c804832d914002a09c1a9d000008800a080d8fb0054cc809c0802333003804836602571000540805ebb0002e88168252648000e0617d4007c08000430361ec803008018b30e7b94803e08028c10016b8812a0800059028a6480200beaa3300000481ea08000fb18f180809e21463400220802e6f03540080260863cc1000074803a08ebc0003e08078dd0160b4802a080082900941080060801ad50f87148054,
  0x8c332900004081000806f530021c080546fc7080120081ec59000d0880c6afe89404aa081eb8021c08099850069c0802c119548001608d85a500003c80140bf8c4001e0802afb00a528800c08002b300c8c0801e03d33c000a01ad90005c01e928005a08006cdbd7654801052155c001e08000590800071b71219000e0808927000214807c33371400ec04039c0024080a231000b5480fa485d00001208032b70280ec801a0a4a4d1000008800644a37c001e08016cf056360802a08332ad00005c8060c952dc002408549af00011c8006080002f08003d11614f9000a0800aab00990c802a08053db035790803806cbe0007008012b5069b4080260b9e34001e110ed800180802185008b58800a024fe400240984d21000024803e0800be947d970805a0802b7b0074548052277998001a25c2dc001e041728000c552c10011a03afcc016008004c717f0948374,
  0x8033470036fc800e7f65800034237918001e55cb0c002a02c568002a0800935112554801a08012730b2c00802a1264cc001201ee3800460800ad90070bc80209f6ddc003408009490527ac807408002f500535c80361f1500000a034e3c007e15a9500036082d4c30001bc80680800851220fac852e0818b570003b882b2181a8400b8080205f00efac80069a1cb8001e08001b15426648006402db00030115e300038080032b441fe080640248b8001e0215c4000806e0bc003a082368d000258803621e5a4006261f6a8002e080058100c144800e04279000586f2e80003e22a3540006028178001649a37c005008007d3001d9c800c17f164000a83d30000bc064ac8000408000c7080010f080581001e0800955001d1c800e0a0b38001008bc4e50000a881801cfba8004a08014212eecdc811a,
  0x242ac00c03ebadc006c07efcc00360800dcd04abb08018080067f0219c0801e08004c711daa4801e085176f0000a8800608592af000174800e060560001608000291b240c806c0800481281afc808608024d700079081ce2517ec000608da06500002880400802e390092e88024080e9630001e0802a05253c003c0801e2b005f1c800808001df08002690088cd00540801e950018a4800408010c100bab4805408093d700174c80300832bcd0000b4800e2951b00082037bfc0012c130f8000c3909300006080208900173480cc0800dd528257c80bc0658b4029208097330042908072085d82f0000cc8030080480100282c806046b084003c08001af031284800c08028670167c4808c08001a37f9bbc8022081154500018080060803b7100495c80fe08008dd06daf880820800a6100b19c8044074e6c00120800fbb00584883d628be7c0026086a2b300005080040f2a48001a080829300157c801808002230247f48064,
  0x8000c50263308046cb2a1c00420598e0002638ce4c00460801a2d038778802a2c357400323908b0008208019b1232b9c802608001eb12f140835805be300326051d64003a7eb55000120530ac00980801459102a6c803a114f18003603bdcc002c08052130044b480820801279018b40816a84f7c4005a080036d005ca8803a0801517004ee4800208001e71b09408064080017f11668880080349d800161c596c00083b9ecc00100cff84005601cca0003408252530001c88008027448003ccb75500046080020b22fa4c800e0800ceb28ca4880429e19340022087797b000180801a08193db0018ec800a080033d0124f880200807dbf00c268804e99604c00a8080e933000d54814a08231cd000088837203d4b400a008006470042cc818808030550116e480300800d850cc22c800a025cb000904f2ed0003808004074a63c08046,
  0x80501b0053d881260347cc016e08179e3000680831c6c6a08006881c23800b808afdb7000048809689da2c003c027cfc0002061ea0001c08259bb00010880a208050930014048014080154900a534806008027370040c4802801da9c00f206bf68019222664c000a12d5f0000e08002d7009cc4802208342d10001b0800808014d5001360805832cbb00024080013912b868801808001af035808802002f7380022051b04004e081bfe5000108803c08000591132208014035b4800a208000df080023b0a33fd00f4080534b005c7c801808020a1000c3c80261480700058080b31d00426082f00800337054b00801e028c6c028e03e978025283cdec000416590c006671c8b000087e7a60000a08002ef04d0c4802a08029230005e880301582c8006c0803c0100078080200802635006c408076085e87f0000b480629d8650004008000532075d080b0,
  0x8000e908003d702f6a10030295c800012080a8550015cc801808122e700035480260c84a0016008001cf08005ad009a210108048c9001ee035e0401b60800db70159c8804e08001bb047024802a42fec8005e0807321005304801a1c17b8000c021dd00016624dbc00860872efb0001a8801603b13c005a34654800080819f15000788800408522f7000120800611ea64001a080143b00a8e08018041b3000ac080199301add887440801ddb007e90800208038a7000b4480300fa9c4005e08008db23c3d0804e93cce4003e080128f1124f8803c08035e70161608036081eab500122c800a08001d3080028300bfa100f02ebfc000d20805083000c0c807ebd0720000e034f0c0066080055701970880520e7bac001a08003f51751e0802a15ece4007008021490ab294807a59eca8001e092ffd100001c8046080037708003fb0091b100180804c57011340805c0805945017638801e080094368450c8012,
  0x3aa79c001e0534c0000608004cf011484801802519400560802221000ef8801e69d15400727bf11800340800355036c90805008033a10016d08012082ef3d00013c80b80800ce354558c800c155d54000818022400460802d7100c678803c08019ed0be8f080d80802f27002340803e08007130191a4829408013670062fc849e6209e0000a048804008a08017e128d2c8801e1966440096080efdb0039308090dadb10004234551c000c0aa7240012080062f603510801e080079f00927c800c08054a9000594801e03bd600042080107900465c801e1e1320005602a2e4001c19ae8c00ec270ddc0028080076100d824800e04de88001c0cd8c0001e0802a9d0484a4800e083d68000608010730018c480180828715000074803cb1bbdc006a214620003e24dc6400fa96081003b608ff74f000034800a08005570084f08048,
  0x802e9706ebbc800e2213d800421a7f8c000a02d990004e0800251009e948042080005308001e7082ad1008c0dbf08005e082b14b00041480300800119044a8480660806949000270833204180c00280508d4001408006cd126344800408d17e3000084801208006f70060a880240802f29001380803e080085f00637480120805c6f010760806615ffa40022080475d0012f0803c0800175074da8801e080043f006b64806008283a30001a480720800fbb001a288074080976f001db084c6a78944000266400000224b4df4002a528d980008875fa800101f2768000e080305b01a8b480288c63ac00600802e2d0899ac800608003a11d6a00802c0574e8000a08004eb02726480263499880024080011529290080460845c4030e1de228028e02621c007608000e51a5c50805c01d018001e0e548c0010cb954400660c55b0006c0800337004f38804e,
  0x966bad00000c8032080e6c5000458802e08000ef13ac7c81a61073b001ea0804e67000f24812808a189f00005c8006080599f002fc0806004ba00018008020c300110080600c8b40002a080a6ff000364810e0815f85000bb08286076af400060871411000048801208002e345056480120814a2b0002d0800e21b1bc006a080025904b78080660800a57046734806e08269d1000088803a080d0c100029480360648a800600804ed10009d881383a4d4803080800f5b002078805a33e38c001801f90400600805d79000c648174a758dc01ae080307100069080ea080421901ee648054081e911000324803206ab100006029d94002e0d7f28002008062fb006268803a6689c400120800b93064830803812d34000184f8190003406f4c8004e09dc2c000608000c102880080324c1ca4009609dafa7000010857c0803023001e98801e168ff40016080263b0051908036,
  0x6106802040800017149e8080020215d40468082a65300013c806a05fb3800602b66c8001e08014b703fbc48044226e2c004002ba7c0080100006b08b7cc8030019d6c002a43c060002a382f0400060805e2b0191c080246cb728000a0643bc0060b31a8c0002056ba0009c0802cdb00060880de080019101e0648036025f400028080017b0134d080080804be30003a0803408003f500f8888036080130711cff4801e60efd0005608093e50006bc800a02d33000e619bba40114080132d00493480b24e655801320a4f64f00000c84ca0800d3f1354c0801ed1ebec0090081aaad002014804608001330302588026030f4400240800b9b1f3e7c8042b432c0002408703970001b8800a080fa070001a4800c080006508001e705ce8d001e08001f308002f9055111006c17d6a80078311b68002c08003cb036eb080a8c6fce0002a0806a910006ec8028,
  0x57fb802da08003e50494648012080215f00acb0806201f9b40054031144003043e85c004608036ad00d398803808002a100e378802e08059b300d83c802608c63b9000040801e08027c5000d948046034c08002a0801b470022d481260806fe9009a9880d81e1f38002c08053f30003b080542de0f8005a0c6ea37000004803a08002e3c7f380805a07b9e4003c080051708d234802c49afbc007c0815127001434800e080049302dab88078c74e480034272cd00218080279b0008208016092937f00002480920801139085f10802a080003d0516bc81da08062e901f04884920800a130b222c809a08074b90005708024080051b038e9881262cd9fc00060809397000990800eb85a0c001e0803b2100159880160800b116babac800808000c70167bc80705196cc0018566304005a25a388006e08031670004b4801208000e308008ef0108f9005a0be33c900000480100802dd302520c803826ce640076,
  0x80238302fd24800e2db960004ca839d801dc09d850001e0813c790005b480520b3c7000240378d8000c0fa050000215c874001c080033b012804802c1f34a400b874d264002c080042704a0cc815a0429c0014c08023b1000c58800a0801e0105760c803e0803cc70015f880280800397005388805a5f09ac004208003770b6430801a083d0af00009480100800a973eb0d4805c0807a2700d1a481f20824097000460801223f9fc038e051ba000c20c2299b000004805808017f3000a8c8008082b15300055c808e08000b504b00081a601ee8c003a0486c0019e0804e5f00df74803008031f701a0c48060080bf8d0023048014080122300868c802407021c002808031db044f9480181a51f4000e080017b0269c8800c0adec000a00836cf50004808090080fabd00012080365aba0c0032d5de70001208030d70011e4804e081bd4500013080904219300354,
  0x810d210004f0801008094e7000390801a0288d4003a0c02b800540803dbb02a420808a0800b7b01b7ec80a23d67b8006606797400ea0801ca3155f58863c12867001b604143c001a7669f00066080259700a99c805a39aa30001e03523c0012080201b01b3b08018081f04b0002c080109f94e0000c01afb8001e0800095d2cd14802c031c84002e080c895000258804a7be30c002201c740007a080fceb0003ac802808002ef006edc80320806377002be8805a06ac8400846e434c001c2638ec001e08000130bc868801e08abc4900003c803c080b58d000bf4803c0800185031bb4800202d9b8000c0800359008ea08004081040b000a0880c0b5d71800440806209000f10800c08000350673b8800a0d86e40014a94f8400660801c8b1c3e7081ec0801a2d08049881a202c24400500a135401604c673403140804fff006bb480e8,
  0x80103f059320803c0813333000278802426e22000040800da30093d8802a09cc55900000c80240816211000744800e08001191533e0803a095573500000c81c4080835100e374830a080170f00bfd082c40802777008ef880f8259f5800ac08012310666c0807a081a07d0007fc804c16584c003c100000dcca40480020801a2f0705f880121eb9e4008808016cf03ff24801a0808425000410800408010210046388026080045d006e6c802e4289a000540800b930033d8806c46faa0000271671c003c0828d1d00005c80ba0803a31000470802a52abfc00520803517008418810408015b500c79084680800b6536a6a0803c23d59803ba098b6c00122cbbd0001c08bc41300007880320833d130002e4803008176930002a4800419a484000c0780fc00a406152c000a0807169000e28805c6f72a0000a08001b171ea1c80260804177000d4080220800f4d41349c800c084a41900005480060aefd80044,
  0xa2e73f000008800a01b96c00360803dcf04ca888020080024102dc58800a08001c10407f4800e234e18009008036d10024988186161d14003650000027b9bf0c0120801ce101960480287e479400120801f49002448800c02f850001808005d50085e08006080cb3b0002948018080368f0004d480320801bc51d9d80802e0800047080026507abd501b8080065500da5c800a0800481010860801808002f9019650804408004c7027ce883520803a63000aa48024080022d007bb4802c242f24002833e034002054e0b40064b41f74035628aa20015a08009d9007be4800e2464f001140804f6d00e2a8806412e0a00042082202500030c8014463bc40018044abc000609173230000288064080460300285080a208000670cc7bc8150080326b01023c8110081e359000dfc80a204efb800c005af98002e72f72c003c63450c00180936e400123df5c000140ca1a8003c,
  0x76b98003608362ff00025480426ebb28000a07bfb40038081c931000f748006080268303aef8800a08001852b776c802c13dfcc00220809fe5005da880540ea030000c08043c70013c88140080162503fc58807804fc4800042693400020029e0000280800fb501b3f0803c1263a8005a0800905041fdc817c08004cd043184805e02a9f007c40800fd91fd6a880240809bb7002b008016080024b12834c8002081cd0001c08000114a0538806e5a7594003a22b3a8001e080416b0004a4801a5f8108000408055850004508098050960006425f5a8002c080011503358080120821bd50000f48012019c58001c87840000362eb7a4002005a1b4002e0ab798000808001d3604f888046d0e2dc00f208ba06b000028805a0b5d9c0016080009702e1b880800800d8b0a8278803c667ba00106080115902a36c83f85192a4034e,
  0x57d05c000c02b05c000e0803be3000c50802e299dfc0030030234006009a51ab00000c803c176b2c0012419fb8004e02295c00aa080026b0cf0f880120803d9103a10c800c0820d670007e4802a03bba8012a091974028a49a4d00084080284900dc18801c2a6570002a30af8c002606b53000187b5180014a080a26b0032cc8394080055d158ed48168157f5c0036085c1fb0000d88060080249b0018d8800c08001fd01b510801a080363501f9248066046e1000583be8000006bf8194000801c51c00160800c0b540888801409e6f000240804f910088b8807202698c0012080035f0da9c08016080025103407480bc0805fc5013b048006080a31f00071080e20762fc007e080042d00627081ce08008330262a4802616ccb8002a080327707084c80240de53c00fa080032b013e1883441e44b0026808000291e000081ac,
  0x24e64001208026cb0f9558809c08001af202320801e0804bb301556480440801115000f448028818bec006c0a12d4000808011c300131c80061d61c8001e08011810100648004027b04000e3b20a800340801aa70508b080ae08000c70435fc80fe0802e79002b588078051868060408014d5055a40800c08029470041e88068100001d7b4018800a08000e5080085901635d000c08022e5006504804a0817c030011d88046080004f59d03c80860800e75013b8080702e0c20005a0374c4005401d07c002402646c011c08003550e1394801e2796c8000a370ac400120a2bd00020490c70000a080101f0182c48012080f01d004518805c0805c75000b6080ae080832d015e2c80520592e000140800e5901c9a880400803f67005cb8839e0803325000ab4837e08d3f3700004081720810573000bac8012080001709e5c8801212fcb400140829a710006a48064c4917c001e04c7e80012,
  0x8003fb2627ac8032080080f019288801c038d300020080043f0e79b0802408000711ce3288084080258100074081a2a325640656080264b0b8db08010b2a370001e05e974001a08005030a88c0801e3a9dcc007e09da08001e8cc83c002a081b6eb0005a8800641dd1c006a08000bf08003290725590054080d58b002af08042145e3c000e45151000a6080096b01bad4801a080050b08a250803a0800be9a2b2d480d20801f4b002d18803808016af01a1c8803c0d94f0003a05d03c0038080a44d0007b4800c080013300d69c80160a40e80048080058f0086b88032087186f0000f480a60b1a08003e186e540088286f8c009808028bd01b22480941bc0fc00e0080173300aad4806a08013d50292b083a4080e4710001188096080100f0020e4801c05a63c001e080006b08001910286f9007208057d10030e4816a08002c5005b1081980267200064082f29f0002888026091434d0000148028,
  0x4302c00360800a6f0624d8800e0946ac000c0802f75009f94801201b8c0004c026298001e26f9dc002a094f9800b4080077310aa90807245a104004e029790003202ba24001c08001370d5cb480c6493b480066080006d08004b1096a8d0026d61ef00034060e280032046e74001c080c9df00114c808c096f040034452bbc000c02061c0012080561701941080141c2f28001c0804555000510801e0800935970bfc800c0800655013f7480c818013c00301019fc000c0f3ee4007808302b100026c814476df8404de08006ad3d6bc081da3c492c008a32f2c80038080038f04b4488064081ab9f0000c0805a0a1852d00000c801a0804729005288800408000fb1992f0801a0803af3003bfc806a07d89800082cfe88003602e834001c08f99b500003c80020ef350000a080044300612c803840cd8c0010,
  0x6e0198006a0622740006080010d0fbaa880240810ff7000870804a08073ab018dac80100292d40014080082900d64c8034080727100266480020800b8d0039c8802e0905df900003c803208001f78f2ca8801cd1aff001ec087be83000078803c0801cf30014a080f27125ec020858746c026a0d85b800201db8280006055234007eadc47000585dd560003051f540003261ffe4001e01e82000180837a090001d0829a080538f00229c8022080139d001cc880140801d410152b08022148b6c014608008e9025d80803a169c4400445c766400700801d951530e48042927c6000e602a3ec000a0800029076440809c201e280080af30780060080f7cf00122880060825c2b0002a480040800f4d0211d480fc071d5401d00d4ce40490081efc1000174800232e11800240804c150108b0807c2c5c38000808035a1061bb88052,
  0x54d3a003a604b5f400ae0807e47006cd8832a080177b0df9ec80f654874800421a025c00260804bdd006968800408028bd0013e08014080524b0089d8801208f9bc0028a0a244002c080478300e7ec809c080187f0030d4801c215b44000e01d0e0001e0a888c001255ec40001e08002830800581008625001c080065b004974801404ff3c001e0579e800242e52e00060080585d006c20802a080ddab00073480d80800df338216c8310082736d000114801e081375100240080080cb930005a08007b502579c801808000a701ac248060030c64001e01f8b00004050e0800181e4e1800421f6a34001e5d8f28001403b2d0009408001b100979881220601dc001c022704005c0801e4900179c803a080013936b0a080681a36b00592080247f0599ac80320801e8903ae5880220802a73000abc804a023cb0011e08157c1000ffc818e,
  0x367d88002a0902ac004e036d08005c0812c530008f0803008a6b0017a0803ba503d574815008008db001f24801e36608000064c5b6c000a50da200018055c500006080e1010023dc804e1e70680054080089f007ce0802408001330b806880060a8e34002408089270002948102083dd2d0000c0844c083567d000088816e01ccf40040b00124004a4de238001c0818a3f0025808008080f377003970801027df500018080dc39000ea0803c0233b8000e4a6fa40034d1da8c000804668400a808025b1056b1c8034080199903be7480a83f0ad4001252cab8000602424c0054034c2c00ae08002d700d6c880c03c3378001208021fb05496c81200202740050091f3c00040800c9d0019bc800e0817a35000bf080a008019b1015c908018080d59100024080e4088e7800120800a6100546c803c08011632779bc803e,
  0x27ee00034addcd8007e03f444000c026cc4000608030670006a88042204c6c004a0802831067d00801608136b1000294804a251440007ece2d54005e2b8d9803c608000ad01c23c802a0800295034f68801a080018d063a048022368c7000440801e0100cc88803a977d0c007808301a900006c80f208002334359e0802a0801ca50962a4802e08001b7104df0803214138c003c08007cf027724802a08002bd06fb80811821e670004a0801db300491c801205fd6800fc81896000120801c270b4d4c808418133c00220800371009030830e09dd9a1000014828e054328005a08003ad329dec804e0805213001118800a72bcac004825203c000e0803c0d000cb880781051b80064607e90005a992f9400545c406c005a0802c810623a0801e2bef24000c09ecea500000c8078080029300ec648012080599f0003a880120d52dc001e,
  0x84825d00003c8098095263500001c825801fc5401ec039ebc00a8080cd570008a4804208085d300198880343b385000e00838ef10003d08042080398300076c80161fa340001e080032b0621e4800c080472f021fcc8072080003d05de88800601d16c006e0804faf0048208036082119d0000c4808e0805e2b000ac8800c02ca000030331620005a08087170007bc802c1669b401a208030590a419080c60800167080031301c32d00c8080468b00420480400802f8300351c80720801edd0c83d080680806da500200081fe08119ed0002248156739168001008313b500025880540b6d300018080011b0787e0801808016150011708080080b81900acd08046081bbd5000ec48084545e140096080014b16059080800801f850ead30801c04f0f8003e0434540004080012508001bb036b1d00aaa4c7a0000ab433e4000e08019b51303f082be080d8ad00422c8130091e0c004e03ee9800060801421003f9c8086,
  0x80107301b170805808003b91532a0800e04ed1c00520808f990017a080541bfd98001e178c14002c0805f99002c3c800a13e5d0007410af0800fa104fc402400806e3b00129c801a0c788000820800925004fec808c15da7400ac17211c00140800a6162f56c80520800425080061100444100440fe19804800a61d800a80e2538004608046010076bc804408013ed0c0544803c0dbd1c000a08017c900f618800e0848c6d000134805808000535ff4e4801a080a5e30004b880360802a9700cf7c807e0feae000c005eba0001c080103d147678800e080c3ad0002ec811a01a648017a0810c69000f4c8084080e0e300070c801c0800d3d0de38480260748d800b808018d7007398800808005d5045b38800a1666d4002a048a5000449eee380052674154003c031e9c000808033eb06898c805a02699800880801381018618800c208e60001e,
  0xf795800068dba1c003008062a50068cc804c080015d0c9e4c80060877d7d00007880120810363000594803e08006a30ad45880deb04b5c019c0800a97001dac81280804c010010cc80125851c0001e08000bf08000c726510d004808c46ed0000148034081306900122480aa080134900119880d24b66ac00604a104c00100805179001e0c820c0800bb9009424838a4ef748006a080b7ef00083480120795f00002080178d02d3ac8028080009508001b70908950036080065301c7108090081479d000630803ca34898005a12a91400500b8862100000480720800805113680811e08003a90c3e1c803e0811e2b0024b8805809f6d1100001882d208014b70028dc807808029e300850c801808012b50b9abc800a6ab54000c60287dc001e2ca9d800e608093c70003c48060080df550040e480ca08112370004388084286ad002e20fe40c00fe6e6fb000040801db3010578801e08018710cf444800e0824dc30002508030,
  0x3d89c800a008002e70bf89881340ac5b001d8081a88500024080440811ff90001d880a008007cf097a88804807ae0800c6080018d0569c4803e01ad20006465a25802c60803607004cb4827a072b880074080064700701080403245d000060818e33000234801808020630016a4803c022944000e049ea0002408002c52b6b98803c0825feb000160805208008290749648062082883500065881a4080014b019f3080040800355008ce880141ad9400102bcff84016808017e900adfc802208001918bc548805008003d70d9ce8804c080007f01db50801848fb40001208040a300152480502249cc00e201e048000c08089110010e080082c8d900070080728f014730806c089863f00001880ae0800d4f5369dc80240559a400842f583c0246081a0ff00012082100800035080051506e2810096082258b0013ec80481760ac0012aa4ba0003605d054002645eca80048,
  0x8003d726649c80a80800065080026b02492501ac2b3d2400122899a8002408022750aad40803626833c004818a90c002208368bf000180807e3f0b4c00120bece000140807151000808803c080059f0046408004080038baa1048806208004c104b80c800aac3aa000c8080001d080003508edf10012080279d03275c805a0800305009658804c086dded000060806c0800ffd06f228800c080022d019290800e93a61c04201a1eec010846a624004c08000b512d2248096082a6d100024080446b63d8004c08080770083a08036080783d00bd6c806c0802cb3002c4c80c60806377003d5080324a426c005a56ebf801f8bdb468001008011270112688054026a00002a20c6940056022100001818ad900024b13668003a08001f300cd74800eb6454800100805ae500073880540800fd900eaf0806c90e598001e08001df00e31c801e03be20007214016c0032,
  0x8005db0081c0802c036c28000c080055d01a5d0803631b45400b40800c730025f4802e0f2d6000267a48fc000a072540004e071bec005a0303900014100798005819cde800ea0806871000324804e0800293005c588026642a7c01c8205484006408003590069cc84fa08002770190308034080006508001bb0253c9005c0eea90004c0800493118f98805601c60400d6080032908b50080840e0ad800120800cf1003b64802c04331c001008697c900006c8042080010f03e4d8801a1390fc0126032f0800e2080352d0004ec800240bfd0001c39e388005007ff5800a26952fc001c0801feb07bd2c8014080386f018b3c80040a25340036082bb710007e0811a3b112c045e0b9bf002e6080025f027aec800e4b7a6800060493cc003c08031030023148022502e00004a0800b47008fb4800a0800eb10249d88042,
  0x8003b302b9bc80481ed9d4003e08031db0590c080a80802cdb002690807ea31054000a039d20000c1c7c58000c03dfb0001a08027ef002e0c807ed1bd8000c6080078b04582480100f4c1401a00800443004edc8004126bf402d6bc34600204080035508003fd007969003c08008db0fe2e0803e08001a317ce94806c0806b9f00053c800abce1e800b4080009d08000fb41235100121aec2c001a088e4470000588058024078003217e99c003008030a9009e8480223b3b8000f003c8a001340800bfb0250288030080348b01880880180814a35000f58803604678c001e0808bdb00790080182f60b0006008011150657b0813c1330980030080028708002f900d78902300a8a5801d43e2330018608003770054c4819c95d26400426c6c48002a1d84f4001e0801625001518804807b6180024242d0001440800427527c888098082bda70002688004,
  0x433cc008a43259800300806ca90004d880040802cb7051870803c080022321d728805416983000360803d7900749480300214bc001808008211ffd0480a8080063d08b2fc811a0198f0002c15fb98016c08008e9067bc0818e080040907441480ac0830a99000054829639836000ae0801f3906f22c806a08006170068d0801807d04000b6da302c0064082cfb1000294801208002b300bfe8800e027104002a0805b3d0290d8805808016e5126408807a08156830024d4801c03846c003c08329a50000cc800211afe000040800251006f788042080098f08739c8054026c4c00e00bcc557000004825806404c02bc0802573036b4c81dc0c7cfc01e6911000000a41b3a4001a08300df000118803475aef000060801acf008a6c800c557f94002a917c28002a01c86c002c01d96c00340800071034b0c801e080002908000472314c9000c08012311c7a308012,
  0x7e8ac00840810c030009fc80084fec5c002a0220d0001e0800b7b1f768481540801cc9147a8c810405e48c01120800337032c40850a11514c002c44d1dc000c0899d400100818bf3000f3c80025baea8001e8f39a400120800a974df828803c08005f3003d40800a7c87ec005c080026b191a9480341adb340012080045d0aa6e880020802c0f000cdc806c08282770000d4803c203fe400a2038a10000412ad8800a208011a700f6cc811a080658f003870800201a36c003a87dd5800084f1e8800a2020e3c00c40800e71006bc481b8080121f004b74803c0803c4300490480780752bc01c20df36000d8080349700107082402235d001080800cfb01672080180800a63001570800608023030123ac804008011ab0371ac8036080157d011298801208044ad0051cc80fc70ccd4008a06ef280036080b839007a04804e036f00007a,
  0x8f4351000044800408005fb013c44803e2253800012053aec002e0802221000900800eba1eac008e01f248003619311c01802ed3dc00ba0800c11006dc881824375c403d602cec80026a51dec00360811339000680800408002090112f880380806b230068c8801e715c6c00720802d43002b58800c08000a70eeb1080342dd3f800800800eb1084f5882320843e4001e155538002a0800bb706329480261036580010080060d6c6b88803208007090022dc8016080010708001a502d07900083c389800060f9db4002464828c00ae8eb8a8019e2c573c01da45ed380024080050b08006110063810010aeb2e0000e276cc4006a252cf0005a02642400380800761002c9c800c080385301bd04804c08718c0066080e22b000690800c3571c8001e0800a571238f48132137d18005a0800905002e8c801e466c080036,
  0x807f39000b9880340800301090390800e0802e7f00069480841f73cc005208020110201d8807408000f10925c080160403bc002a0800377056c40801a09a6cc001608002510104a08018080035f0b3e50803608018430444cc80aa08004250176f0801e029ac4003406f504000cb85d7401d61425380024080138b0448c0802e0801ebb0038dc80600387fc0066031d8800d4302450005803a38000c6080004905b464819a0804b13026fc0832e027e9401528c77400028138270001e0809f7d00081c8042903270000c1fe078002a0a32e400980805bf1002d1c80307aa0f4003a080004308000c709c5410032082f9d5000a6480365b3bb0002e08a61650000b4801e07e2e80096068484002a02a1f8003e080ae2b002374805e0257a0003821f2b0001c08a5461000018809e02ef5400c0087b0c005808003714b24cc8284,
  0x22455000ec03a5f801b40825081000c9081be030a0c00840800805006f1c805a01d2880024093eb0001608008bd83d9fc80180825b5b0000fc803c05349c007e080170f024720800e0800c73005044812c45587c005423a68c004c08002876805148120080009703e19c8066080006509bb20807408001a3009088828008010871c9f088012b2b0fc00366123180008090db13000028804e5d9cac0112080066500712880c60800d2d00d6ec8198228e4c01e008002953b75c48042080c739000d68801a08010bb00b1bc804801fbf40024080f8270003ec801e0812157000ad0801008003f104fd10801a0800d8500849480548776cc009a08003d753b620803206cb5c000a081171d0002b88042080394d01b7bc80560214a8000a080c763001a7c80140575bc006608109670002b0801c02212804a62162cc0372606dd8004e0800de70d7fb4800a08000df1b95b88020,
  0x82026700013880a2087fb40098412ccc009c08012bf0fdb8c81da02de98028602ccc4002008039ef000e2480f00c1da400340baf84000c0973e9700000c800662fca000f830b4500004080005908001670920590156080b4e50005c480420801c3300403880320a5dfc0084b453e401a203cbb8000c0f19b001a60c18cf7000004804608003a11eb1d88026080337900628c800c08001e701e4cc801e080017b14d718804c07fda00086080526d0150c4804c0fff3c00b408bc20d00003c80541a865c037a0800c91053d38804ebf7394002e25d4c000020807f33002b0c8004c58efc00560805ca7000898801c35547000240858a1d000048802c08093dd000a10804c080a4ad0025c8804e08001e7080048b01f315000c08008ef00356481fa08080ff003f70806c08007ed002c98802465389000601577f000ac0800df37a56c880745adff0011808002414fbba08018,
  0x80024100c0d4827a02afd80054080219703f0308042081c5290002f48018085dc9700015c803808005ad03985c80541013fc004646a4a8005008000fb0800185205a39005a0d946c006410959c001a0939c8003c33a2b000ac03a818003008479bf0000d880248c3b500026080374502764480420805aef0002c0802e0301bc0012080062300eac0806c0e206801940800c8302cbc080b20800c89083f4c826c08015050146ec83520226e00008029db0000a833e5c003c0645b400360804043000468800e155254000c080023908002f501131500583141b4003e0800d1300fd488054026f50003c08000c51be7b8801c0801d351c45208164281b8800880801a35011b08807e08003730447b4803208533b70000c880227dc5a4001e080078d0052388038413bd8001e087ff5b000064803c080c7190036ec8030092fcdd00002c803c084c6f900025c80a608008c32deb208054,
  0x80066500478c802841262c0024c8ee0c0032032c080012083b2550000a4800a4d991000480800aab021a20809e082054500098c801e08031f705120880420659ec001806643c009c08006bb70bfbc8046080014b29f430815c0803d1b00406880382c348800720801d71000b4480460828ec700049880020801fa5000ac4800403b9f4006e12f9700028603c6006fe080040705e7e4803c08b451700002c8018080038b008f9c802a9f1a980076029244005008271fd00070c80100808413001044804286a2e8004408332170000d0805808013690d6b00800c29bdb800440826b630000a080280800329040bf0808007ab90006a046314003603c45000fc169068000c0cc54000243b5338000e080f043005ffc804e14d5c0001802b7300088080005908000b515e28100a801cad0006608006f103dd4c809008008bf002034838008002ef006b6c81bc,
  0x1c87800300839be70002e88002207afc001008071690160bc8014216bb400160800029080006b1e97b1407a0f80bc000408001a50243cc801808012bf01c2cc80b620417800120d3394003005f80c002a12e68000522375c400862443f000e20801741025f5c82e208007130113e8849e08014e70047c4801e0a5090001a0805c7500044c8072532408000a2befcc00120800a7fbc808080b00fa12000540c22a8004c081e1bb001620802a05c094000208007c910a1e8801c08001850237308044081273300351880240801c8b000e80802e0814f4700012c8020081aadf0007f4804e080156b04283882c84c00f8001a0800449010264805e0800b2301c7e8804e087055f0001a480140b0a04012c08020fb0009ec8072028828056e05b59c00426d93680002080696b006c4c80100801c550015b480720801169019b60800808003f5004c90801c0803631001458801a,
  0x8001d3039f3c80f80801df5001054809a08b27801d6086c5c002407df3c0048071abc00421a732000e82d339000de08007e1063edc807a08e060024a08019fd001194808a0292c8003e05f0b400361924f0018005f570025008285ad000a5080180800dfd211200802635f20c006a08019990043208068353fb0001e081f41500167c80100800683002bbc803c248f64007208006f703808880bc08006ad004060800a0808f9f011544805a079c980032313e040072028250019e08001c101208c816e02a338001c23d18004b2080089b37d644801e0652a00060080006d080017f059ce1000408027b3004e1880c6259aac004808220c00600801c3d01d0c4801803b58c003608002f902766080c81454f0005208011a1102cb4804e08009d901971080363e297400560800f07003698806a08015bb0043ec801a080013d080026905eab100f4,
  0x234bc4002c1aa47c0016117510004401eda800240818307000220804002a2a0009c08da05f000048801805e7880126093b04002409ee1a900000c808405feec010e08001c10dee40804e0808f1d004224800e0390c800c624b864014a080006b08000e502e5b9007008000c70800199032359006c080033d00ad708194034ad80072080189b049bf4805208004c15f5c808014488c080030080285b000998800c080f20008404731803660828ae700022c8006422b00002208158c50002c48044022e5c0028935a6c0008081f82500097c800a0802e330678c08020080cdf100028080180391d0002808004090ae900805609febcf000014802808000e50a80fc8048425c64006e04b748034004a7a800d80800c5b04a4488036142b9c009208000490f23c881240809d61005fd0806c08080d700025880540801e2500cc30805611d44c004e01b6c8005e,
  0x80042d00852c800c080039700ab9c813213486800784976b804fe08008290360cc805c106184000c0811fff003874803408002390cd4048080080035b3c8a8c804808001f701426480180840ccf00004c80100271bc001238fa60001402d8f8001c01fa400020080238307888080b208000ad080028708c49d00c608011630084f0803808060bf0064608012080741b005a5c80120811e73000d48803c38e0a0007608012370b7bf483024e239000042d80b80008032ca800d246362400120816057000530800c0806ffd00345880160a3e5400f20800b6f012c58816208000f101970c8028080071f003864802402ffac000808062830006648048b1ed14001c0800a2100d31480f60880e8d0000a8802c6474100402a5928400160800655a73dc08012080138b000edc8002020008007008dc1801a08cc608000c08106510015e0805201bf9c00620f5de80022,
  0x8054eb0142ec835008001eb03d00480787e3754002a5896d80030164d38000a0df76400120800649067ec080022406bc000429b7f4002c53c0ec001056c4cc0018068ea4007804071c002046641400a8081423300032c80720b4d57b00000880a808441410004d88018206378009008032cf040b6880400c7f9802f60803bcb04be74801e08000430800481098da10034080002f05035880320800283080037101ce5d00160807dbf0057788012,
]

theorem S0 : RSFrame.seg 52065251000000 52065251997922 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414104100101105011554115141400014554100155505541140155555555454555555555515555555505555555555555555555515155555555555555155555555555555555555555555555555554555555555145554555555555555155545555555555555555555555555555555555555155555555545555555554555555555555555555555555555555545555155555555555555555555555555555555555555455555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065250991808 0x0 D0 7523 = true := by decide +kernel

theorem F : RSFrame.finOK 52065251000000 52065252000000 52065251997922 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414104100101105011554115141400014554100155505541140155555555454555555555515555555505555555555555555555515155555555555555155555555555555555555555555555555554555555555145554555555555555155545555555555555555555555555555555555555155555555545555555554555555555555555555555555555555545555155555555555555555555555555555555555555455555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065251 * 1000000 ≤ n → n < 52065252 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065251000000 52065250991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065251 <= b) (hhi : b < 52065252) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065251 52065252 RSData.cov b hb hlo hhi
