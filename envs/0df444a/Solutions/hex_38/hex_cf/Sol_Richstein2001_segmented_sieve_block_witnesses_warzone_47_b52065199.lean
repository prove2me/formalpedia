-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065199
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:20.644694+00:00
-- url     : https://prove2.me/submissions/0fca2734-495f-4267-b633-5d2ef6c4fd15

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065199. Every even n in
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
  0x49db802be080269f002fdc805a0803b45055e4880d20660b4002008179ed000704805808006ad002a0c80129b37000018956e50001a080097100e2048036080023900bbf0806008000d3012bb08012c7cc9c00880d167c004404e1f4004e08009ad0057f8803648f2b4001c02415c003808045f70004548018788a14007005a414002608070a500537880840973a000720800dfd00347c81ce0800101029ea080642234b804f405d8b00220080038f08003a900cab1002a0805f3302994c803608206f9000f3080d2099d4c700000c8020080065500fd348046080001d08000290e5b01000208052bb01191480241ddc7c005e3a63c80038089ac80028080092b3f349880360801b3b1701cc806c080014b00ff3c800e08003b9cf65a880460505a4005a0924e0d00001880327250d400062b36a8004801f3480034162cf0001a08004551c21cc808e0487e01634,
  0x80026503063c808408004c10033cc803e0c895000e2437544004208179590000a88006080023b1005cc8054055224000e0cc33800220804b400568897680018080bed900068880460290dc00ba0800061080013d509d1900180807f5b0002e8800208000c50f5d1c80ae08ba4800c0034d78012c090141f0000508162082569f00061c84d40ec02c00ea0f6830001208e63e900001c80600c2aa40054045154001cadc67c003c080267b0007bc804a08089390007c08028080095f003630801808001b108003cb029ac100420c64d4004a0320d80010056718001e0802bbd0494f480360853eeb000120802c0802e19033c588046081ecb3000abc804e080002bbef320803c0800fd1011238803c1d7bd000120808ba30028d480065df9c000241a038800080800a1f002278800a080064d0d8e94805a048720004a0802c0f00177481fc08001251c6f7483663faae800f0,
  0x1c5c0003e2ddb4400c608001993450f8802808bc041000078800c0827f2b00009080120801a7d083f7c8014080f7b1000cbc802208000fb6b13c080080def1000340801c8d066df88012153b34015025d39400e0080013308001cf0ec445000a038370048e1ae6fc005e263d78001203797400300e7e7c005a08061e100fa20802a0800665052ecc80489be46400140812c77000964802e5c6f58003c08000bf080015d07d9410066028f8c003007e4bc003208001610195d0802a159c1c01ea081257d002508800e080152b103f3c802e0800bcf0013b080201215d0000611ee34005e325bd80006d6113c00380707b4007c01a2440072151f5000300806b1100339080080c7dc0007e3a1cb4000476572c00180801f4b019f2c8014080481d000b74822e080022301911882262e82f400d20a2288002626ca0403ac,
  0x8009ef82a1e4802437a45400062938500042a70e2c001208043ed00e4a880060802cad000ef480180800329005c04801808030fd04092c804e08021b30e4a2080bc03296800160802e5b01e474801e20b9800048086fbc9000150806c0800923623568803e080047f02de5c80c6080296f01de70801805a4a000229fa7c4000e05e28000300801d2300f320803a0802c770006e48048080006105a654802a02224800c008025cf0729788008328018027c223b40001011aae002ae080d98b003a84831e068fc8002204d28c00200801ecb12f78480060a5f280066908c2c002e01c350003c088f1910000a88042cf6a1400ead35f000074081594d0004a8809c0b7f2000160312e400060a2798002a6a6b0c004401a42c001608028f70cb520803003c9c000180801e4f0071d0803808000f1028ee080400fc7e00030,
  0x8082fd0061b8800c0800067080006d08ff21005e08024fb0079bc803c04f80c009208007d3008d688064025800000c080089f05ff5880020804369009e8c8004080045d545094808c081f5d300020c869cda65c401ce5419d00028269d6000061ac40c000c0816b490000b4808a98da38003609e793700000c801e0805a0d0039c0801408002230607d880461000043db705c807e0802e97085dd0803e02c2cc0078080824f00268480184f6534002808003e581cf8480124e3000000213f34c004c080183b00e934802a0800c25020eb080240801307006138807401f660001c080014b07d538804808027730018a880300b140800f00800dc700c5e8800c08054e90015c0801405af88009a0801bd904a2bc804a08002650079308010080538301803080180800fa7266b808012086fdbd00012c801e143ca0004e0803761002214806808024c50006ec84b65e6d18023a07404400a203b1500016,
  0x83690000cbf0458003a02b3ec009c021954011402652c00aa080191b000b50816e08f63b300006482a60360280136101d84007e08069bb0085e081da0803001004be4802c08004a96f1bbc804c2decac0014080092f002374805208023c90031b08084b8d388000c08004c100abf0801a8de44c0016080417b004ef0802a080ed2f0005ac80e40b864400501969fc00a808f21f50000148018370ccc002e0800d03019c08823a02ebe40120500e2c013a8142b0003c0800f4700108880600801127024488805a0cba83100000480240886c9b00011c801e080016f03b50082ce0bfd3c019208059f5000cc0800e2344f4004279fca00018080b647004a30800619664c005e040d88003e080386f04a5248078080049d012b2480300802275000f448018992a5c001e0a6ed0002a049e7c000a026988001e098d6c004a,
  0x8001850105d880420800bf5047cf4800e09cafd7000008805a0804067011e6c8010080496900332480320800d55004450801e524e1c000c080123107cc048012080051101e3c88016080b951002cc480500800e950019648094081b2d5001b3c807206a8000168072570006e1421540070227154002c080b43d00022c802a0408f80012080d4c5000184805e6059e8003c298950016e080006d0cd86c80b0080059500554c81aa0204e001ae2e9f8c01e2083db59000040804e01e85c001e4f57180066175f6c004208011a50b2cd880185319f8001c08040b700de308072081cf9100024c801259d6d800bc0809d5b00f370802202a57c008021f2bc01061262a0017a0bce5c0062080046901f3d880340806ac90008408062080072745cbe4800428fb240026080392900d268806c080009d02d7d0800443ed08004e0801a111fec24810408112ed001334805a,
  0x802cdb00b14880b041edf8000cc1d6f00010115ef0001a0801387023b948042080064d080065500539900580819cc3001a88803e02cfec00160a89600030080b9d10021c080ea08002e701736480923d0ce8001601b1ec0012080153d08aa9880360806f7d01e204802c3198dc00105482d4001e0220f8008c9c224000d6080b7c10008048146873c0805f4027d6000fa039204004a08218e7000818801c08001f300df2080260a318400180800c1104c6fc803008000bf035a34801e9b43f800180801f5100f128806c1533400016080051b0ce5ec800605c328001208244390001d480d8083b84b0002ac801e081851b00037880080800d01002308804c68b0b000840800515004e4880180800b5104948880120803aeb006684802001bfac018c9fefd4039a7373b8008a08000951e378c81ee08067190023f882920800be9700b9c804e3fbcb80048,
  0x13f698002c26b3700034118de8008a08017270fa95c802037841c004608006fd039af8800e645224001e0800b1b069a90807e46693c0046751368001208021a100cf2480b0080080502be5c800a0800409080079d004d71002c080078d002548805408184f90000b0803a0861f4f00012c80080eb2dc001616e1800008080013d08001d311027100960802803000a3480700800869028cbc81b8080275f0c32e482be0801c3311958882aa08004695c34fc8050ac61e4000a08796010000308038080160f126b00806695150c008e3c11880072080071f00e6ac805408002e3018d5c8002085c880010081d20f000ac8807a70d2c40010049614001a1a8fa000ae0802267000c1480048439cc00122b9e18002c08233710004408082a9dc340006b8d670000c082b4570006788030080886700052880aa02b0ac014408004cd066e8480d0080141b11a63c8254080d2e9002c2c8466,
  0x791040056020558008a07a7f4001608011631f489880143dd330007208000b50f41e482046f0af403be080028d0e6718805625288c004014844c0096080034705ba70807202fe5c003c0804783007c8c801e08003b905afd88060c22db8002c084536d00004080460803d7500041480020c1fd0001208015c11b0014801c08001f30800281027ccd001e0805d170035e8800c08000f1080038b04b6010012080003505849480b60808353008b90806c080091d010c4882880801d4b006d28801805fcd8006a13104c000c0800dff1145f4800e0b8550001008026b301617080f008005bf0040b0800e08092150008b4803c0539d400d62277f000a46d08c801921f6f84002202cd60006808e0455000010800a0c43d4008a0800883382ea88020081c0d50001788010085549900004880cc08015d705a3308060261b1005040288d8010e18fb34008c08000b3052f348016,
  0x80048119224080960a656c00025e00d0003c11ff48002e0ab75c003c0800ce30b2b9c80bc08eacd300005c802208785800da0a742c04420853d550002d080080810445002cc0801008193450002a08072080108718dbcc82820800503718608819a08ea440034808e9c00740d9edc000c04a36c000a08001bb09733880020841eeb00032c80460800083080032902f0b9003808028510842a8802e08026270028bc801408135fd001b64804c08280c00080803707005ddc808e080008b08001e706b941000c02fd180026081fb010004c4801218be1800720800a7f49d54c80460cfca80104080823f00a4c0813c254a7801800303480140021298001c08007f70a90b0804e0802a25012d14800e081e029000358804601f6140020c1278400280803401040554801e13c380004a080247904ea9c80ac0804c150015cc820c5d2534007c15bcac000e05dc680052,
  0x800d13031e48800808002d70633c8803606a69c001c0853a40134377e0c00cc07469c0150019d2c00342f853c0050080069d007c4c806608005d105cc0082e6080f0c500342c80600a6734003602dcd8000e080045d00434c805426efb4002a080df1f007790805a080986b00179c804e02ffe002e60adb4400121e82b0001a17b67c002808005ad0b56748014042c14000a046350007e080004708006bb06eb7500da13bbc002d608009fd059734800a215880001e07c974001e045168001a08061cd0019cc801052641c00080359140028080230900ce34806602ce980030814cf800ec0670d001bc1cdd98007277b5ec00c47ba314000e080013d08002b306a611000c0821d85000b98802e080035b5d2ba4802a080082106c708803e0ea58c0004042d5c001a08029a703785080c408001670455888084,
  0x86d6030001508002080010d08096c801208000d301ab4880180fbe5800ac08002ef77a5a080121693140032080429d0094d880460801391024f0c80fc0801de10038ac802c089aa69000044803c08008417ad9a48078080059900fecc800a08000970732c0802a080ce4d0001a480a808053470038c481a4080153d0282cc85180801cc90a7efc801c08000a3080023b03a3a5000e470890003a0804531000b1c8038080a4270068bc800c0f8d040096075e68000c080051b00abb0801056d6300038080033b017000808a5798a400840df144006c4bf36400100806c8f000444804879f98c003c9163ec001808000610778d480c211bcd00070081ed1300069080c843e04000640803b11000f78805a5163b402a2080055701ab00809c08842750000c8816008068bd00046881ec080274d02691081040801b250864c8801c08008a557a7d0800c0801d390ebf98802c034b8000220e4fb4007808054130010148012,
  0x316aac000608000c70445688020080033b00ca5880d20814ee50003d4800408090af00054c801a080026b06966880700800b57004b18804e05931c0062040cd8004c08004a900c69080240a8a9800da08008150329148016080131910051880440243a000a07b0ae00002065b6c002a1c6048005ad193b4008808008bf25530c8158080215b0008a4833009fecc05460bb1780004080014b3487e0800208040250028e4800a0804b070006d88090055db800780830acd0004c8800603c2c400249569c4002a1ee3700008c169c00016080016709c96c80620b8010003c08000250800029061c89000a08058ab001af4803c02268c004e080035f0800517009f91000213fa24003608002d7376640801c08029ab02c74880482db1780024080003508000495eb0f100680a196000e220583c003c08012d120c40c814a08000830359d084c408003d104f3a8800c090a98f0000108010,
  0x802af1001ba0802208dfe400900800815087e94808a8ad9c800480808ee700a2d8810ebc81dc0008081cd4100008c808a0800b6f01568880460800d1300725480207d7cec02c40820449000224800a082c66f000390809008100b5002970801eb5d87400d208072c7008c1081b8080021d01364082aa08019a900786c802608049ab0202a0800610402400246ecb5400065599c0002a0800ae738152c802801ad84006604d7f00006341e44012608b7143000048801e1e8724000608001bb0953d080801e31f0007876874000c00d264000d62d72fc009c08003d1127f8c804ac7ead8011e080cd090015cc80c208021d7043f7881300b19d8012208009714db23480480808d3700dd2c8052080006109f2d08026043774001608049970009a8803e081a69b0004e4849207ede8004602eecc0030047304001208004491ceaf8810808003cb0190f88012,
  0x80134300d20c8014292bbc001e01ded8004c080017f00f630802008001cd42d1f0801e0269bc0022086191b000030805a0800277029154804e3d60e000260807e7d00094c80960800f4f00bb58800a25e93c002a080940900d2c0802408263800200800a75001a68809a1330ec001a026cf000ea45dd6c002802a54c00240800fd900ed6c80140805a29000adc800a08007eb60c318806825f1d8004e080390100c7ac815408231401140803c5300480c800c0805fb300756c80022817b000580800623060ae08306080138b002e44843808002f9083ab480180803f3700cbf4800e0800e1701206880a201f19c006c053a4c0012041ca8000c08011ef010000801c08000c508002cf07b0490026080051705e6cc8022080091d02d6488092026f2c00066aa218006c021fd0003008037a9001db080222a258c002c08179fb0017bc807e7f41c800e4080059f0038b08048,
  0x800f43009aa4808c087400500011c8030ab5d740004080017f02933480c6080003d16fb00803818b0b0000a29c85c001acef2a8000a0f73a4003c2b259402a80296d4055e01c190002208004ff003ec480120817233002238801817d46800540801aa70156f0802a08170ff000294803c39a1ac00264721c8004c08191710000c08044080109d014fd8800a08000e9012f248006082a113000288800c080009d5dc0008018080872f012630805a04841400140801c7302827c8010080f11b001fa480c281b030001215659c001c082295100120c800e080017b021a58804c0801e0b03c3c0800c080548f000ee880440a2760003c08007f700561880d60801b310036b480380800d010059ec80300ba31400e805661c01107752bc01a208031990009d8801208f76c022a0801a1100430080d81f37b0045cba59a80010080150b000e88803208d1d010000148034,
  0x8006b9460870801e096259f000014816811722c003c0816b950001cc80345e7d3c00b617fab8006a081ecaf00030c80a4152a9400248c60cc00349a082403de080049381111080920801ecb003ddc80a2af53e801ce0801c2700ff44815c08609c000c080357b000a7c803a5d6498005408000710690c0801e03cf6c00cc080026b005f7c8006239d6000500800065033640800a080174104614c80300801d4100b0c4804208062a5000c78800605385c000808000c501498c803c08006851e019c807e0800e357055d8808e026afc003e0806db1006460802808ab83b00003080d4c928a80078080624100407882040800a3d874970800c9b3c080154124f500012080023303e184818e071b30017e087f3c0020a2861400762ff4180020ac58d8000c080062b086ad08040020f7000f07d9d900036080025f0800277010efd0062150c2000ca,
  0x80395b0043808026080018501a9e48042080359b0092b0801008000d303b790802a3652440030080430f003b4c803008002650221f4812e0de9e0012a08009598e16ac828e03a1d001020426e4007231375800125aab0c002608098cf002878803abdbf1c011c0829f1b0000a4802408df4c500001c802e01f78800ec4a94d0003c65f10800160831b40066047ac0005412a8a800ae0800c2501a604800202fe780036080655300133c801808263f30001b48024080028721b39c8060081f7e90003a4802e0a4538002c08006d935dbe0804609aff6b00000c8032327e3000901d1d9000365e5f14070648235800cc080035b19dc4080440802b4b003808802e1bbd6c00320862ef7000278800a061dc400420888aa100012080360b7864000e080048b028eb8802e0802965002acc8006080026b2ade3080502ad5d000062bd464005a,
  0x800449087b708042022b840068082eeef00007c80a619eb1001580804a0f0022c080163cba54002008009a93e40748034a1dad400320800df31ab658801c61bc300048080130d0b4e4081d0040d2002c24f39740014080028308005bf0106b500a6080017b5f03e88018080083f133818801401a2d000400802e3f029850800208000fb20db2c81f8080addb00064480246aae3c000a0800b29070080800c08005fb008148817a08017e10d113c800e326618006401cb30008004dd70000a0802e1902e7dc8060080011b09cef4800613c7100056071174002806b2ec005c080ca5b001dcc80300802fa50070e4816808c2d4700008c8366026c0000c00d8880013208001990d8d048016080004306c1b0804e01cf74004a088e7e3000040802e2d53f400540520ec007a080010101b51881c85e3a08004008046f900091880187553e8003c080057700ce708048,
  0x73809000620833fa10005ec806a083d5a1000498802a080123102f10c800e0802d1f0045588030366fb802f808002c5005178802408a27db00003080182a63c0005008edf3d00002080165f26bc00420800815306c90803c0653880264080090500d350807a4e64f401b61d7df00274080657d001e78802c24a8d0000408169d3000198803203e63c002823b1040014080f2b9001514802a0800551005e88801c083acbd0000608078ccb0d0004a080076d0c31e4800c080d82500181c80101e585c001e0802b990262c880660809da90005c480320806d39000a4880664bcc9400180800e95002194803c0800bb9064b4481da08012410028708198080035b092ae083040800dbd002dd88030026b38000c062be00024047718000c0801633000b408012080033d08520c80140805b2500608c80460c6d3800560846c69000134802808091330009b4805a0800fe9172d8880365fced4001e,
  0x81273f00049c8298080013303defc804e080061f6ece208002043e34001c080249b046b0c800624ab78001a0800b1b031e64806a1cf6b0031807446000fc0800c732ee588805402e800006e04184c00c4093a0f300000c80ec080092387c7c48004b64b04005a0801619002088807408006f700a820802a0826ac70000ec800c08000b50800581015d3d00421129700082080032b08b59c800e082996b000310807c08005150031f88032081c8bf0001fc800c0312a400183b8ccc001c39be5c00bc0d799c01ae45a920000808f871700001085f2082d91900030c80080800089080014b190bad009a08057b50004988038c8603800820801253009234801a051f8000100800b030724208018080ace1000150807408010bb001d38803008005bf01eff880180802fcf0022188034080a02100afb080180801021360a20808c2234f8009c09139000060800ad90016e480460800b1b065fb8801208003b900de848042,
  0xa069d4002c9366040064081d18f00117c804e028848036808018b30026688048bc1668001865d66800360824bfb0001948196022b900002d5514c003a01df280002080092f0060f4805a417bc000ca0800137080015101a4e500f00800071080009713b75d0156136c20001e08029c30504e480300353dc00060800511004848802acef8740008786a4c00480824ff1000104802a1ec230006a080028108961c82641e61440014080966500134c80780913f6f00001480d208000e5016198823e0e12dc0018194f64001a0837351000158800608002e70336448040891cfc00240301ec009816a444005a0fa7c00168080139f00191081c808008cb067ba080040803c1f000b888014457f30004806bde00006081fd4b001694803a08032b7000de0807e08013911a90948012080aae90001808080080095f00a780800a0800745008b748068390d0400d8,
  0x4687c0174085946500010481860800139080025101dd59003408000df42ba00801e0801d69002514807e080067f34f42880b4082c23900006080381c9310004c08000b50ac87880180800f59001c3880120820a4d000084807808005e7002b2c800c16296c00181a8dac006008128d700081c806c02cc4c000608032e90663a88042c03c0c001a4a80d00028100fe0000e0800eb1088174801008000fb3eabac80481a9e1400200805315000304801c03b124004403eef4003a08011f50073e0802a08000df01bb348008080191b000d3c8010080079f433be480aa086f9800f00800b11016f2881860800f5b0e7ca4817208113570009a8802c163ee0001608c4240030080025908004fd00c0850024076e84007e042450022a087f4e700001c8076663b1000a2024a5c003608024d703bbe080860607040076ab1f08003608042cb00051c804a089b780138081e5bf00098880b2,
  0x7f65e00006083572b00050c80ca08309890003c080f208040f70014ec803a081127f000168819802029800de080006dd0f3a480301a90f4002c080b5a3002ce4803010e604000c0800d2b00115c801e0800c315d0df0809c0800167011638805408128110001f082b80382400018080011513b5908006080037100be4c8126080051b1e83d880f621c1e4008e038310004421510800100802eeb01bd9880060803127002ea480120801d410fea488050730e9800ca7472dc0014634ffc005e080881b0005408092080038b3204ec80dc080002907c524828208005773f0d20803c080002f15d788802a1d258401447b1c5c01dc08099fb00745c80ba20f4e00030080a4f3000880800c0830b1d000118800c0808e91000590800c1092280082080059300381c800651fd380008080e2cd00018880840801159108dd080120254b400226351d8000207af3c00220804e17034ce08302,
  0x8004436e862082f4074928015c08005bf03aec0802a062afc002c080ee7b00356c8018a2172c003c0e7a1c005a0803d19001328802a0801273005104805ab06170005a0800c410643848012085d0310000388022a566fc0012080a421000a5080141c8a18000c0bb0100028813de0001405cfc8007e06bb94006008000c501d15c80460823f5d000090805673164403dca230fc002408314270006248012080510700a1a08050080010120fe0080be0801b4701004484440843a0f00024c800e08000b508002ab062d2100725c3dc4001c082d20b000384809808007d30058b4801c059844007a080094d00b468801e08379cd00038c80120802da107be08801c080486b031d10801a08047fb00127c80120817077000128802808006d301a4d88020106ef800540802635003f408060081485d003280806a080335b000a14801408007c31b360480ae032828000a03a884006008002870076d4807a,
  0x8a0f58006c07f5a000280c3990001e08003f100b19c807e37d4d8002a08b831300003c80c80800175080037300995d003a082bc0000c080034703298880440800b29024ce080106bfb8000180800dbd01a1908002080097700422c80d6080042501bde0800e4cb464002a21e350001e0d9abc000a0800ce50b27a080660808717009c6c804e0d720800ae18cc6c017601c370045c3b078800d80802b31000fc8818a8e41cc004e08002d70059e8800601db5c0024136194002608000b31692688082b3c484004211ea70002a0800137087384800e08014cb061e8080f410ecd8000e942eb40066082ecb70001108006b39584005208132ad0006008030080096b001fe080080803ae100047080180535a00078080023903035080840801d69027548807c080017b01c17080ea080003508000c504b1ed008a05e3f800840802e5709a68081020801faf001c5c828e,
  0x862dcd000094802808033a30159fc805c080154300988c801208002a10c5348803c173ec00124119b9801be28d0d402080806631004efc80bc080392300781c802a05b36000640800737247278801e08000df0800233038b45002c080529302cc5c806401adb400081f1dbc002ec7df10000c03a09800020d4254000a2696a0030296485c00be081794500042080842452c80006080128f002db4802648ca00002a48308c0180080071f0513ac82805a91ec019a080013908004eb014e2900d20803857003c5c80ea0800af1002500800c9116a8008208009050a1a548018080004706477c8054080336b089ab48036077220002a5d4d4c003009b051500000c80260803c9700046080e44f10d8001e080485900731c800c05529400be0801ead01a8388030d3546800180802f41001c38805a023bbc003c08295c00260802683000a00801201d0cc04f2,
  0x80074b006a3c8064080021d4cad6c801e2a19680012083af2100003c80e408003d102b53c80240f17dc00b009cd24003c08487cd0002e4801e08001b7080026901694100280977700044059cf80064080dfab0028208032a50ca400480922b2d00001480646357540044080095f0020a4802e0806661014b80815008000df080015b0bee61019e080041b005b4484468c07b800162907fc0026080686b00ce20802a08f174001e48ba70004601b774002c0800593348b3c8028084ac110000e480240800ddb01acac804a342e00001003912000f80802ec3081cd081180b034001560802b3d011e2c8030080c3ad00807c805663baf8003c08005d10896f08024080035b00c2d8804e1e3634003c080223900469c804c08005cb02a62480c80800e750159ec80400800c8300357c8042103d2800120445a4000662d13801dc1345a0029e0800d8b004af480540c4584002c,
  0x2c6058000610c0d4004408006d900308c803609feeb1000008804608007095350ec802a080b8c100019880240800013237300809e088eac000c094c3c001e0800b1b07bbb0800c1fb0e80006483ee400601c08440072080d565000838802a0800bc3002f6c81a29bbc5002c60dabb4007208002232b36a0808a08055270017d4802808ac15d00003c80780804d33002a6c801404638400b80b9b7402ba9836c000660800907009d9c8004080073719328480320acc91100000880042031000020091e6ab00004080408229c0002a080033dd8e3ac802a080007f08000c1076939002ad96cd4012c08006113083ac801841c28c00600800ae51236fc80060808785013650800803392000420252940006080008308000a7083bd1003604defc009a083367d000150865005bcf000180844d850001a080100801d9505a9c08072080051b01a8bc801a08001cf08003770371f9000608d4e690000148048,
  0x805d950006c0809c080655700c1988054080094f0fcd2080680606b0002e0c93b4003c08002930088d4800608002e301ce30822a08e0f0900001c80541747f4000a0800bfb3ff36080180801c33142d10814085d2d00046036ce4003206bc000012371234002a080438d00063880420801e490047d480100802065002a5480120800d0f00f9c0804208883c100005480601d2e2400b4887e1400aa08009d9041d408028080357705eb9080120813d470004448488080060d013c0c8052133458000608008a54edfa48002080412104250880100cade800147ca0c00010080beb5003720801a08052ff01348480ee0851b65000030802a62fa8400664ecc90000c2e4358001e08012af176ea4806e0800509072f40809008108df000ca0800625a69c0042080a745000d70806c0802807005f38810e08054710007cc8142b47ff8049e7ef21c005a4b4de800b6026044000a,
  0x800a7b51c36880580872f6b000048807881da88012e091906b00001480640803ae50004ec82969840e80034080c9b5000150801e0cb1e4008008c41c500002c80240803bf500b54c80280b43b40038080031d006f3480041ca49c0014133a5c002201ca28000808006c5093b48804005de2801d00800a49990b988234081033700250080883e13f000ea11eee4000608003c72ba9708084328bd8000e0dabf4002e0a05f0009e035374005a0507a000700800cf70369c0802a08050c900069c80020a61e27000008809c0802ae30122f0834008001f3009750804e0804f87002f948036080658f004368801a39628c000a1e50a0000e08001a310e9048120080244d0066ec80a60811b310006a8803808025010062d88012080134338d71c80120800c6d001400800a02cde4000e080153d021bf0804208003f1006e3c81620801a2f001028841410000df053620800a0c68640006,
  0x8005ab027478809607dd8c00104343340012087fba1000108801a08023f30015c4803608022db046d1880160801d53156a8c80360801fb5022aa08038481670007608018b3111d4481527cef2003420814bb100049480180802fcf00074c801808415c7000044801e0802e93000e00806c081d42b00020880460800d2104ef84803e0d9ea0007055e3c0001808016930495f0815e083f27500043482460802da900066880220b4864006e0820e550000b8800a08000df080011903ee8d004a080075103be0080220828cc900036c800c08007cf01d58c808ac10770000608003350800611004795001808035170015fc80380800f590245fc80960801ea1006b4881aac17854002808033fd000444801808022310152c480061c9e78004e080c64f000edc80660801bc5043050801217ecbc002a24ee680014080efb3000950801c080178d00bfe88042025464003c0801f4b0140f48032346528000a0802275000984801808ede510000248026,
  0x8001cf0800239012a2100209feae0002e317a9c000208001151dc900801c080043f004c38806e09e3ec001008013ed00b19c811c0800cc7011e9c81ba0b54a000800fc820025008000530c288081923cf9fc020608008716bc330801619e5dc000608006790112c8803881e24800240801f3900ef60801eca790c003a026a30001802d18001a06e3540003602f9d4004e2433f8002208005db04458c80140804d2700338c803a0800829001cf8803021af9800ccb887e000321494740108080576d0015ac80ca047bf801882c0698020808019cf1563d8802a0859d40006256728008403cf90001e6e8f74004844d744004ab6ac700024080224b1403a880062e25fc005208020b9005148805c0842ab1000340801802ad3000ca08006651708a4840e08000f1010920803ebe9fc40022080006d080020904bea1002c,
  0x222c00000c08006fb08ef0880509f06c80004080def500054080540801c4f035c588006081cd2d000b4c804a03470800a208003770290a484ae0800301011e08801401ce50001e0ca48c002a08001b108001c102c7e1001c080046300d5a880de0b05a4000e047c30006404cb780036155f64001e0c2b20003829d5300126acb074024608030a90070a880360f71ec000401f62c003639fe580012275f4c000c0800fef007f148042c95028001e080006b02a63c80600805873002de4801460ea2c00c60a88b69000008804e080004708000531075ad001c0889fd700005480423974d000a8080615700e820803c2e66c8009c0803d1b00de90841c080955d0012e8803408042f1024d50807a29067401266828d000e80803dcf00078080140800425007f58805815c2e8000201e6a4000a266f10004a08008bd004fdc801c08000c102ac6c8012,
  0xd24824005022ef44002e08000a308003fd01abf9006c0804ed100612081440587b8025403bb30014a02cf54005a0804969002a888018081d023000098801c3b178000320485bc0156286cf0001c08013453a46e88012268cec001e09f0241000018802a09b424002c786f64000a023aa8015e080c803004514804c080276d06758482120ca120008201a1e4006c0a3434004a080050b080062f0045d1003a08001a5081204815e08003df9cd60080ee0804d9503c80480860227780052080074f00267c80120845ed50004508078082fe6100012080c6857dfc025a1fa8a0001008006cd2c3700800e080aa57000754800c147b3c000602d14000840804453002c1881062a384c0026080035916276080121ac2dc000c0d317400a20a23e00300056560009c681b980016080217d006b1c80140800b510097cc80640800cb938d9fc80c6,
  0x21d0800060b36f4000e01fed0001008010fd00a590805671f7ac007e08035dd000e38801e09d1d4003608009c73032608046095e44001e080045522c638800e0800ab50047fc800a0475f800320800db703fd4c808402e05400720800223135d1880c608001af14884480460ed180002a0800959002d0c800821acc400160800283053130800e41b76c009c080b7c1003ab4806008011a7002314851c49f8bc01fe3679e802640802a830073a08036080e585000f7c800a0800aed11aa20801208d81c0002130558001008000710800397042a690048080232900b6e8801e0815be10018e48024082f7cb0005c4803c3a4fac00a2080025919aa788032080022d03ea1c808a08002cf04559080160810aa5000bf4804a08006a1891b508004080963d000408800e01c4cc00460801069097f2080600db1e000cc080139100c8e8801e34dd24005c08031390020fc82e008391b70001a48090,
  0x8004a302fc48801648df8c00022e086800d216a5240078a51a74001c06cf8400ea0816cf30006488162428454007260f9900008081392d0024e0803008004190cfdc080480800d21008e30800c161888003a081c6df0001a4802605f1980006080139100185c805408054110074bc824a13b930001204169400020800e870026f880f608006d30ae7cc800a0801349001ba8802003857800b4031ac00030080215b001ae080720800139080036d00b8550120023f6c0148083809900012c80083a3c94000432802c001a330ee00024934358000608000bf054b3c809408050ed018b348002207920007c0cde7800bc080086923a3d0819008019a3063e1080d20802519001494800202d148001c08006170252f0803c08023e30321788020081a8c30012f8804007fd88003c0801bd903894082640aad4804261feb1c002012493c003a,
  0x80031d237810800e080990d00187c80780801a6900175480de08ffae7000058807c08080f50051f080503d7a1000225dda640008083224f0003ac80040197c400a8082afa90000848024080e4010014c481460811f6f000d9081f00800a6f013fb0830608048590007d4806801e25c0010080441700084c8018080009d080042d02aec500380802a6d07843c801002d474005c7066dc002e08000e301c0e083da0520cc002408023270127dc803a038a3000020d91d40034082d81d0002f48044080fa51000794801e0800139080050302bc01000c07e988004630f33c001e0292e0002008008410090a0800634b30400640337d4006602a0c000b0252c20008408051070051b882e608033790005ac818608000651f0200800c5bdaa8001a08008bd001cac802a2f23a00006080055d00b4f4802e080366100085880860800b4700158c8172080f280228080273704d41880020804efb0124248006,
  0x8058c7004a7c8012049d58004e080004708000c15acd15007814bdc4005c0802fb300119c822808294d90003f485e20800059080008bacdd21000a539db400182ece9c0008a54c6c003a01e9d8002a08c7cc001e0853bcd000138801e0db4bc00302dc33c00b602734000a008003050800493008d0100f0080136927ea60805cb7df48001e0814ac100156480122adce8000c0435700010080862f0004b0801808016d3005ee0801e041b1400060800223148ea8805c3227e000a80800b890016d0807608005f30032ac800608098810002888194024e3001d808003f500e880807a05863404260805c2900274080f62b00340028381a44003008006f102bc2c80361f00080062080bfd5007c24800a4a60a0008002d92000641f8f18001ea044cc003c7cf824001a3a94b0001816b580000a0801cb5017b8c800608005990800623003f610018,
  0x284b8008c0bc770009408000592cc74880860dcf4c0054080037100af04800601d57801020e7854011ab8895000be0812acd00011480360914a5b000018801884e4a800ce0201ec0082080a213000f18808c0800905011020842a57228c009e050ef00030080062b6752f080360309340004080011b02f6f4802a0800665540b28802a080327b001014821e0b2078001840a8d800040801d230280e080623524ec00e808081590031d4808c68aeec0010470de40006080c839001398801a0501f4001608cd363000018806c0804dfb006f9080300800f0b06dcb08014080009704feb8820808033a30283c880f2080fa6d0002e482380be22401c401af5400a8171f5c0018455404001e0800115044f60804c03d45800060807bc7007d4c8036082c1c70001b0801ea59c6c002a0249000002080083f00262c80060841071000170806a,
  0x804327000634806c439c0c001e080277702da7881120800af19060e4804a08069e30026f0805e0800cf106aa1c803e0802fe70027c8819e080061f01896482400800e7d0035a480b8080092f21ac2c801ac746c8000608003a903a8f4803a080a3490004c8803c03b82000cc080bbdb009738809218a0e40066080045d00c5f8800a08003d100adac803c08098b90008348014d1bdfc003c07f4cc003402f2a40008081370b00143c801808001df0089248010d5690c002a19b51000380abf200214041898024c0800115080015d2c106102d6163fd4014408000590800137119d3d002404a214008a023f7000060800eed365d54803e02a32800a808071cb0007288016080173300ad34802a080028d01d65880120802ba30125ac80260a0d380078080189b00a928807e08010790038d4804208001b701191880540803f5f00a5d0801208002bd037e44802808025f90bda8c808c256fcc003c08007090048ec8082,
  0x80092b569af4804e080075707f6c0803a2ff25c02ca0915151000018805c08137cf000580801c080275f04ac2881a40800b1125aa00833c081a0990019c880c801ecf8002801c818009808001eb168db8802808035710011e880020846ee5000124803c081cc970001c4802808001af03df44802608004cf054170801210e1f4000c0800347018c1c801e0842c8f0002d8801c1cc320002a0801a2d000d7480140eb35400340225e401fa03eff8022808198eb00051880820804205006bf480480f705c00322c0fc000100801f01001c20802a0c0dd4004808006f100c29480500804f67002764801208dc7ef0000388082a11624001e080067f01a9b880c005c98801320fb874013e0fb088004a26b2340030c8c134001808524ad0000ac801c36a5fc000808040eb0019dc80343f5ea4007a08009ad00293080100307500248080134f002e60800a080242900b3ac8008,
  0x815fd7000190803608048310015bc800608055670037288016080061f052c5c8030042aa40068084fd1d00004c80b208000c1071748810208021b312af5c82280829a710000e4803208004630040a0805a05a04c00120801de1000e3880300802b8d03ad98802208001fd05f484801a0801a2f019e7080060802e93008a44801210f84000a6080728f0002ac801a3865400126308a6400520800be9347970807a080094f008b54802a246ec8001208031c300315480302aa79c0016080074bbeb078806c080010f0511808054080629f012828801e08018f51c2954804a03d448028c080010d010590827808000bf080028d048e0100061001273000cac80400800d0100c1a4805c249a24000a08000e505e8788062694a5c015c081d15b00008c803406315c004e0800d87028ed88044350ae0005408002810800593008679002e0800dbd31353c8024080021d38334c800e1cb8680022080082902e32c8006092cc7f000018802aadb0ec005c,
  0x211c4001e0802ff9019a008022080130700c5c48038be24f4003408bb475000054803c08000b3034884806c080002f08000c70d8415002c17323c00280813f07000444803608006fb7f5480805c0838dd70003e88054019f60002403afe803a6dc0e6c01fe0ad0d00012035db40006080299b0025208068080016f020a50804251cf74000a080011b014298802a08015370029f480d2a15e00000e080271900371c801e0805e1b000f088004086829100006080980800ab5001c7080d208001331d43a482820804859000748801c0800df30618f080200800ad90fe2d080240801f1b000a58802408003f504e640807c04780800f2080018d01246c807608007f70adfb8828408004e13681d080660800a3d0227b480d0080045d0c34bc8066676908003608016c002c08474fd00004480066d1d3800240811ef30002e0804c0fe8f8002a0574140138080006708001670f2575030c03f564001208001e704bd6880bc,
  0x80041b0e6c00804608009a338a69c801808003a1027744801403a7bc003a08004fd43ba98806e0954457000014800a080001f08002ab215689002685e9dc0010080137b00258c81d008131cb0005cc82be0804ccd03af70802a08121e100022c80100521940006305f10000613680c001e0802735056748806ea47cac03b8080634100456c806e081ee4d0001c081d2081895b000a5c8006032d30001e0c8b44006046e90c000208025cf014db080120803df3028bf4800408030a3003504801a05b27000340e5cf8000608016b50045fc801a122908003608026c9001f348036080121f1a7790800c0800be9001cb880100806b9f001068815c080014b020c408038080008b08009f501add1011e9911dc025808006df008a0c824c08005032d771c8090080036d00a58480260721a0002a364a24004804c87c001855b7cc007008019fd02d384800eae4c3000c60801e4d0461bc82460623d8007e,
  0x800281005cb880060804f63002bbc805608005cf06f7f0805edb18b401ec54ac2c005c080041b004234837808010f100229c80120800b8d014ad0804604755c00320801505061ac08006080af3300014c805e08fa18001e08437050000848024c2abc40038080051705f44c80e808032f30007a4816a088cced0000208018082c90004c140088000e4d3c5c004052bd7401fa09cc2800dc023790003c062298009c13dbe000060bac84004a080062b006580800a01ae74007806f33c02060ac1f00006080de9d0054f480040846fc90000fc806008017b3000ef4800e0804e9b006e8080480866adb00007080542433c800460802a4f0010148074080337901bc8c82ec03ae3c01b615c39001b26ef92c00220800c310029e8808408037490050a0801408004eb004bc88046080d0a3005dfc8080023a4c00240800cc7006a6c800a080006b3e5b308068,
  0x8007f707f62083740b4d7f5000008800624334400300230bc000c08ec4c001e65a51800a208955cf000044804c086f26500002481220284f800e21fcc74010a0800e9b1a2e80808407146800941cd6d000120826f03000264800660fc60002c0806d0d00068880040234c00002080150b003f44803008008db00dc2480160826ee1000ab0801e0800df300336c8024082e92b0001a480142c8d3c00d0081c6ed00144c80380805e57000ae48130b2713c029408007bb2b5bf480b6069c8000166db7ec007a080d8a1000160800608053f300067c801649e5e8004209a438b00000c80383124040072080098f00b0b08016080067900551480f008000a36050f48188081d93f0009f482ce0d036800c0256c98000608003d118f03c806818ddec00120800d85317c988036080014b0364c4801c18a04400020800c830096b0803ccd03b800120800d212a4fc48046,
  0x578e20001a0bc6ec002811f3dc001496cf1c0016b4a7b8001208001e70417e4803c08000a305d084802a01acb8001408001390105508052236ba400420219a8007803c1680020acf688008a01e67c001e4eedc8004e135afc00040805c8700afec80320802c0904fb8080300801bef003ca0807c034758003807b86800b2883d4c005a568b60002c1cae28007008001af4b4ed881262e0d1c01ce7a9b80017417a5b803e60816d75001cac806c0859bab00004c804808000610800407044df5001e080006d080025702181900360800b5d011d948030059c8c000a0806917000a68800c04b63000067e48fc009608008dd7b013880020806ac901c0b480160cb358007206a7f4000c081ca7b000474806eb21290004e12a6040024032594001008004554676ac803011d57c01760993ab300002081c0,
  0x25f29c00262b1de000340f9678005479c770004208002b300f0b48036081596b0008a0804208979c000ea4a080001c0e9e68005a080254b000aa4800c0801e7100519c804a4d1a780084c4b760035a04f33c010008001a50767948018081e07900138c803c0800907095ba480369541f8004e03512400300800fad0032ac805c080004705e72c81b008125c90001ac8046080008b586a58800c08000bf0284a0801208001330c6dec8024bb8edc0068080558502dd3c805a52b1f000580f9240000c080214f000738801a080ab190025ac80280804eb5002cdc80425383e0001408008690315b8800407abb000ce08169d3000df48022adf790007808009c7010aa080d808182a5000510801a08001a308002f500a8ad000a080827b000708804a06afc40798081b0b30000c480180868d230000d480300800239020f6c802808001eb01746c80305974a400364608d8000c,
  0x8032150027c0800e08044f9000814800a09c5700006080303701923c8032174b600006080463d00823480040804847017db48060094554000e082808d000070802a080015b05a3348034080016f080017502cacd00665505d8008c0800097436310800408032d1002388861e024e04001a01a97800d6081069300018c81f20f91f8006e18d624004c064e840050913c7c0064080004f0b0634806008070f90006fc802401a34c000e08019b10018e8804c1dd7b000022e5d0c00120801e89036448802208035090034ec800e0817d110001488046080078b00315c80d408260a100017c803008002bd00f52c8036080e8bd000458845c06f9100222048464019e1a4bb0000c0800679272b58804608000350bf9648030c59cdc005c080123100427c801e08021590212c880400801b2f00e508801a01a1bc00d2080050b003f20803a0800aab0027b48054819b04005a0699f00012,
  0x8004630040c080360cb783500000480ee08061b500043880b6086ee4008e1000017080004f0ee77141160806751000ac480820b01c001c401bab800ae0e2294015415818400980809f0500071c80040800269cad1fc800e0379a0001008001fd7ebc408024b9d048046a08019a300314c80160826423000138805617d8440046c31d400074080107b033a4880120804b3b03ecd4802e10d7a80006295e84004e08018850523b0803018000055e2870809608000590e3db480e6080036d004f88804e03a63c00067b4570000608018b9006c5c808a0800e350bce7080b8080b7c100042080de0800d2107ca7c80b437e5dc000e0800c5f2c0360811437e848001c867600000208030d103754480120707980028080b25b002568815261cc040090080c7d5000374802208005036ae18082001a068002e207cf64006008001fd018cec802e01e960002608000e3080041b05a3a5000a,
  0x4866dc002402fe3c001c0813799000324804e08019c70b2b6080302478c0003e080079d006be480ca08000c102f6d081be085567500016c802208015c125a0108098080991f003ec0803633131c00c008005bf06af04801c080079f00596480d208024b5004068802a080061f002d3c802001a5c4007051b754001a08066eb015770804808025ab0493c0802408020c3000d2880ac376c2000620801849000b448004080ada10002ac80245050ec002008c8821000014800408040eb00447c8008080026b2699b480a008001b10982d480300365c400200483a40028081c40f0014ac806c080078d024c8480aa49397802ca08010a50235f4824065c26400ac080074b19787480444a270c010608574af00004880300802947000bb88026252f04000a08003b901e828807a63838c003c01f75c0136069b400002020494003c08022f7013a0c801614c0b80006084912f00003c8026,
  0x3e6a34004e0e94c8001e02791c005e089f45100003081681ef4200020081fbb3000ce080600800f673061a0800c41d6280010080064d026988807408014b11daac080f408036af03a5a8809008005570089288002130634001c0a88c4000c0802a1d00e2bc8054080303b00878480d4080065b3695d4829457ff94015c9a159400280800a1f00a9a48230056dd4000604c98800a608029e301ece4807a080074f003d78808e08152ef00015c800e08030790554808052094944000e080279501394080220866f40006080016100c5708008080052f3cb2608058bf03100050080651100a5508012080fa13005b6c800a080080f099be8800c08006ad13e840803019446000380800df3003d708076080cd51001b54806e08003a110755880460b640c009c2dd98c00de29ecf80018d451b8035004176802c24f6344004a0800b2d0047c0801e11ce540024,
  0x8147b300067480b80821f530002048002080878f0141508006080006d1458ac808408019c700212c805208007db03292880260811fab000194808207b558001408001070ec26080520496140092050398002256d8f400420a041000141918d800520b85cc0060080010703d41c82b4525f9400780800061403e2c80aea6be300028911100001e025b54002408088930001a4806c08004cd3908048240082f591000504818c08069df0003fc80a203c288000208047bf0045a4804ca44f84006c08170770014048162997dd0005613b54400367710b8000c027160007e6c21a4003c085cdc00360800359080069d00878100220808105009b1c807e082cc6500024080140b2e003000008810c08002a55388008050080008bd623a0846c080259d045d388132080023319da0c80ae08000f1080016f0823c9004e108b94002401b294006e0804115004aa8800c051e500096,
  0xb70198000c08000973ec7908012080bc7700051c806866460400ac08c55b10000548038679684000a0800907d5b880817a0539f400201df704018419ece402b208224710007e080140807fb5000878831020cf2803483c550800140800e571d7a60802a63c3dc000608009c78252808018080035b004750800a080191b160c4480740803f3704b0648018c203ec002e08001cf0272b8800e59d1cc00102fd4ec003c085c8c0018d174a40060be790400800c2c84000c0814d73002a1c808208001151894f8804e080179b0010d4801a049a1800300dc4a8002a9de23c0010085210f00003c829c5d67ac032a080065b0408888028db3978000e0852d400640faf5c00020831f0d0000e08088afe6f0007a6c182c0016137cd0006c5987e800240821e2900063080aa19abb400704dce5c01ac,
  0x800a9700549080420aec3c015e08087b300065081e06fa970001c028068003ca15140001e62fe2c0060b97f0c00fe090693f00005883300b38c7d00000882400816165000d1880180804dd701e2c8800c28da2000040837379000048801208008590393e4800c30675c00ae08001c912a500800604e6e4004e08000f15791988032080bd8f005c24807604f1280014bddc60005285f6a4001e080035b732000804e0b1d8c006807f53400280bd6e4001208001cd011820805a080ecbf003ce48368081792900190c819611751000182febc0002c08002cf080031d0274b902ac6eafd000480804f2500b50080100800a630041a0803c288e5800140800b0300a3c08016080a47500204c80240800c5f0126cc80f008cb4d1000054800c044b74004a080220f0095c0803a0801d6301c98c800c095bf9500000c80360fe6b8001e0cd83c00a421887c002e,
  0xb9b7e8022ed34754002453c7240134086ca6700009480c40800b650fc9fc80c0080149f00245483240800d3f001efc80140800a6f79f99c802481e4440004088a39100008480500823d1f000094803c080035513454c801259223800242ae380003603bbe4004e0800649075788801208028df0576448004080004708000e9070c5d0092862fa8002208004b162c094801449de4c00602e978c009a7c5f780318aaedb8013e40740c00200213d40030080079f023c0c802808075b50034d4801204d058002c0827deb0008f0807e08019ab01390c805a0884000070024c6003320885a4005e174c00006208a67ab00001c8142bd589800d220c094000e61575800180a9ee85000008801008000950a84388032089c26f00004c802408050c9000a9c80423c4bc8003c0800049059b00801e2d1a5400fc0846e0d000034800c08003055800f48022,
  0x79e2400320800e7d0236c880284bb4480074080163900dbb080582368e0003608002959fb03480420800bdd03bf70800ec1492400280800a610028748002080194514c48081a408010f10046a8831e0351f40012371608002223a504008c083faf90001ac802e1bf12000aa0808f1d003aac814a0800dd5001ce882a008001c902d388802a080ac1500b8ac80220a69e0003c08003c7005bf8800608043f101592480120804f19009bb8805c0803e0900a700802e080a099000ec4803003882c003c17655c00ae083322900033080f207375c0022867708001a08005ab00496c800a08010930d800080600800059080018d5de1c101760816e730001dc82680801951011f1c80021fd9800010089688d0000608032080050b00bccc800c3bd47c0012080010fb8a8c08082080006b083c64804808007b5080fac802001fdd4002e025d10006e080008908000c504db9d004008000fb18d07480f6081c4270000a88138,
  0x14ca84003e0a69a0006608801f50001648012172190000408001f303ac08802c0804cf1000490802e0a3914005624db28002a080095f73726c835e08006df1686d8820c8d9920001608003d10da55c8026080017f08002410306590024080103d000da08012079eec002e3c4260001808000e524b97080740967e8012408049df0003c0805c08031db000d18801c0f429000140fcd7801da08269b10000c48046c12fa800260821d8d0004f480480803661030fec80f43f651c00248a4254004e032940008c991918004e08002e30800377010c850028168c6c001e0800af30ade808050a023a00078080051501121081444915b803e2080083304aa3c800637537800128171dc008c31c384003a08000f10ea3a8832c01f1b0003a080015111a24c810402d26c000c6104bc003a42f888002c0ae9500024023de8005e,
  0x802987008b38805408002f9055710801408003b300422880a00808563008f58806808079f700579880e867e378004e748554026608001190800419046de1002e446a8400549816b4001a0801c0900dd788048080136900a7f88016c8448c01e802894c03ac080001122e534801409aad6d000014804e0801085025a00803c080043f013528804c0835a6d00009080bc53f2d8000c0818a4f00062080460f11c40012080480b00075080600803d6f012d50803c0838baf0001388032080160703f1dc80520202b000a2080015b067cec81880803d3f03eeac810eadfe0000d205a36400300807735003cac804617aab000120f1374006c0bf8a400b635e6e801f20805beb00c46480be11f928000c0edd50004808150a7000900803802f69000b408001a55b235882c8080042502b458803e0805c0b008a4c802851cb0400300800295023e74805a08023f900e53880a2229554018c,
  0x80303708a6d88356d8e5340022080577d0004f8801402df8000240800359135b488024080014b0b5f90803a7a93040090081095d004eb4805a08a505b00001880140db080003a01b06c005401bce4001a162f1000400299d000080801021000fe080be0801c5503407480aa0803e65007270826413a9c8004e0800139014b3c803003b90c007c08009857b1644803c06351c0014080028708002f5021e75025e0935397000028808208340e70001a4802c15356c03d80807dbf013d2c800a57c0480060073368001808001c100c108802a08000b503da7c80120bbc50001eb4237c00247eb51400fe0800dff005d10812c032fd8000a0241d400060808909001de8803008014e31f2be8803c08038a7000f608096d60b9c0014080210d000904801e08006a1004db080764afed4016a01e3d0004e080d26500058c809a08018c10126c0800e377b3c0016,
  0x827571000d9c805e0803d1b00832880920804e5302912c801808004a35b5a3c80ee0216d801b20876c7f00016c836420472c00020d6418001208024af082abc800c2edbfc00420800dcd043be8801807097800060296e400123a2568004c084ec43000120805608033eb000a6480de3ff9e800a20226ac002402df8c007c0875713000144811c01c06c003c01b704000c590b3c003a0800757004ba880d80800233006df8803008071630012a8802a0af23c007208000df37be708074080975d006178812608049d3001484804c080006d05406c808a1649700012080422f001194804e06c8d000020801fbb0031c48004098c940086080058f0950a88066080062b0076848052080a837001ae8824208066890007e4811208e33cb0000608038799c30005a082541700076c802a08021b3019fb8800c04d890002815c78000f803349001c0bc6b50003c,
  0x8004cf22c66480520804bb500a84880020800bb70072a480280801d5d0266dc802a0800355d399e0804204437c006e1df74000407b60c0001a080654d000244820208000a70800853017a19005008344c300009881a808020630025c880188a2e0803fe088cc7d0000d4815c080011b122b648006067928008208002b3009c6c804aa99f30008201fb54000c0208d4004a64f8e0002e08004459592ec809c79f284000e0801ac90018d0801008008db08a390802c0a89a95000008816ecedefc00840a2bbc003c080074b0173fc8184ca9af4002a08003710be800803c501c7800020bde2400100801e2f006cfc802ad6809000063d41b400ae0813283001278805c080503500107080f60800c9d02d794819c08019a905bbfc82b860f72c007808004bd014e5c807408042050076cc806c080017b36b9bc804c09411c0006266d18000652092c002a0986b8001a,
  0x8016690740e0801e33b83c00360801a5100a1f8807c08004ff06af80803e08105d9001b4482ce084606f000288801e08139c900015c8002ba5e780066087d9d10000a480160801e2b00c150806808002410fb2608006081ce7f00133480181b9dcc003608017f3000e788118080099b0079f883b4080044914f8208018080078d051390803209ed4c006c08010bb0016dc807e2f1c5800060804df90004fc805408001bb027eec8042080007f021b80802e073d34011c1c54040040080012506489c800c080079d90854480121aa990005a0800c25001fbc80021366b80066c11d34038e08075bb0088b080080808047006b80803a083f55300005480a4082c05300007c801c08540bb00029480022de13800662efc9c00a86d844c013e0800a850167b081c0beb1b0003e0802c39000b2c806c08a467b00001c80d806532c004c1a5284000c080022308844c80bc1787fc0046080007f08000ad0564790026,
  0x83e8a3000040824c05b328002402cc6000100abe400072049a4c000c118cbc001208010e7001f20807a08002dd004eac80fc0e729c037208002c50400708010100006104065080b60803611008e848010910fec001a0aa450009a1ca1fc00420ec958000e01c18400d208354f50000f88048080021d17c578801c08007db2160f080600800a6300bcd080240800bb93289088036359e5c004e0803d9d000420807e080052f0037ecc00e0800907001eb8804c02bad001da080026b15194480ba13bdf8002c0804d510091d08046080025930798c80060264d8001408069c5000530806a08134d70004a4817c092ddf300001c82b80a26d401d8be8a2c0168045ef400626a9550004e08000ef08002c501933d0006300218003a0a2c1d100000c8024b74df40024c637ec00622aacc00094101c88010e7bd2fc006c080035f0da7848002,
  0x1b7c0004c2418480354031b0002f0c9652000a20801ec1001cc4801c08003734e5e8c801a02d070002e4bba6c001a30b920007608007c907305c80ae081b761000be8802408009490372f0806e080082306ba4c80360801a3f009fb880660d49bc00d0080c72d0001d4800c08007450030b480264aca98005804a358002608002ef05135c801e08004eb210100800a08067bd000e34807a080045502e97883b8028ab804a4080004708006470407410008080619d000430806a10f6a400243800003d18db48090be377c001e07dc88001a0827857000064800c080b477005b0c804e080010d1c36308004082f3570000a8802602591c007e15bd80005408083ff00f3888048063758007c01cdd00066081d59f00120c8020029d040028080179b06e43c800c6f6aec0044a1c194000c48889c000602d19000a8080010701f7e0804801c3900108,
  0x87978f0000788066cb2854062008ec42900001482388a99b4002a08142a90001688026098e9c009006efbc0078163e8c006a2b7238003c08048cd01bbd08006d3d9c40008067c9400120c8d7000340e3118000808008a514e538805e3fb964003c957774001408020510084a4801e08020c30cf34080220e357400920802345117068804c0803571039e408072432edc00502f968400220844c750001c8802408003b902e2f0800e08008270ae9c4801e02c708000a48cf3c0392080152b1137e0800c070ce800b40faae001fe080a26b0001948054080260b00b29480520a59d8001e20a60c000c08019a3017d2480a208274000082fcc30026e082fc9f0000cc802403ebd4000c0e0cdc0008556f7c0018040ad4005a0801297009080802e080b70d00b52c8020245f44007e285b380054,
  0x237cf0007407a2e8011e080429100db24824c080566b00590483f867358c00900fa6dc00062e2ed8001e01df54006403c90c004e0801d7d05473880c8022ac8004c668430004a7cc27c00820800b11003ac880260800e4b02b82c800a08005f356dc18803e69901400160800ce3003ff0801e0974b53000024805a080028d006c008068080016f08005e700c7d100e80800329080035901266101d404e2e804ac080364f0007a0801c0805e130142688044059f60001e16ca24000c2446b4001208001df01187881c608013910091d480aa7a15f80030080d4050003c880063fc8bc0022d3f7b8002a02a84c003c04b39c003c4a0d5400721ec570002a0a0b5400080808041006d84802208064ab0025c8802a0801867005b1480246a1ae400302d2a3c002008096fb00a0dc801c0d86cc00420ea4b0001a10000f119076c800a,
  0x80095f00549c805c0d91b400881539b40002085c4e9000190801c0812e05000af8800c080001fa5b9a080a23a4574009608012af0c957080120800d3f02252480f27412c8002a0803a4b0007c4802208083b9002cd0804a024674006c080279d00080c81061298e80008080abf10001b880a8170a080162080552700047c84625a5cb0024018691000163b6e4400021594c0002e0b610c005a082c6ed0002d080c015f390000c0802507000c4880600a96c8003627b8440012080add100b028808a59d6fc0012045f30002a0800611011d3c807a05dcb8000a0325a4001a08005173b5c00800a08011d7018294802a898ed800300802329044808800c080d5970001e080485f8ad00008c02d80000a080636700300c80080c8954002418e8dc000a0516000146080082104f9348136080010711d61880300801087002a48803c,
  0x9120b800280643c80056080055d0f9f4c802a9e8028003009a768005e08006470188f4803cb9e11c0060086c3d900003c80085a9aac003c58f9b4003c08069df01574c810e1429a80064c90de00014085bbdd0000e8800c08169b10000a080660816da7001cb480340800d3d085a9480180371c4008c1c9c04002e50b188002608027d100208c802405c144002e01bac8002645ec2c003408001d301e9b48060080275f05c97c81e8080481d0003f4816e09b30800060801cf3064fdc800409cc54004eb597e800421013ac000e218a98003008008db004a38803c8df590005408006df002ba880d8080038b0800409016be900041016d000320803979036d4c80580a470bd00000c80780e6afc00024b6728001c080222500a6b08060422a90009043377003e608005cf0751fc81ae0800f5305b608808a3e6b5c000c,
  0x2de740066080d76b0017608070675780000e0804e5f02c78c801608002b30066a8803666834c00540ed48c0192080004f08001b1040b0100c00800035225a8080020374d4004208123bf000118800c7e236000100bdfc00036c377940024286404021c080016708001c10a3195031a08917a1000020816808006cd892d5080120800557d692148016082445d0001808024080074f0457f8804a08000df1e6efc801207f58000161229dc001208021dd03093081040813c7b0003e8805a0719bc000a0803c850041a08014049a480084035fb0005a08089ff001ad482860801625024750800c080016f267f7880260801ab90015c4804808004d5032564800a082f515000078800c096930002681ed04004e0865773000038800c0800047080006d095bf10016085d0fd0000848012100001f08000611563010066080017b244f748012606d5004c42f58c8005208007e133eb14814a01fa70008a081640500030c804a,
  0x89874300002c8076082eca9000078803c02b7a000aa08010b10029a4810e08001df0e1550803438a348001208009f70977ac8062095c7b7000020800a37a64c000e080281f00187080584cd880005a2817fc0086080296901264081d2080903b001464841a3343980072080397d000b4c809c08010af002904800e3e7ef000b20902a6f0000248096c547e0000c393fa800080800d85003cb88076080018510395c803608000250de1e08038023e10003608006ad008e4c8012080035540e0e0803002b0c00012037954003c0803299002f9c80a20e1fa00066080037308007570078d5004608001f703d9688044cd02800052046ddc04769dc370000a08025190079ec802608028ed00739080a001e33000500804bcb00e23080a8a7d6e000640800fb5000e88807a1287a4001608000c708006a30196090074853e5000480800c5b0ec00080602d46c00042412b8c01c8,
  0x49a91c00080b8e94003c0800af3002b94807808cc72100007c816c082d6b900054c81ac080753b00053c80fc45562c0204085bbf700020c80240821ea500010c800a080017b01221080540801a170022c8800c08027c50078f08014310538000c0802f7d000e50801e026c5c02b8211d8c000a0f97b000140820c770006e88004bd6f6000080d0390003aac548c006049844400ce0816f51000dc0804003b7c0003802e8100076921ce40078046e3c00420800a99007a10801eba3cb400600800025080011b5d4405017cad672c00587d1f6c0018080481901f95c800c080550700342c8074080161b1128bc8040d079040134052edc012a081ca530001e0801208001f3054e7c805c0de224020a0a1ac7b00001081e6080009708003e50652dd000aaf33b0002a04248c000e0b68600004080042d29e128800608001334dbecc8012080033d0073088032,
  0x21937c001c0a8f84000c0803c0100fd2c80805bdbb4003002900c005a031d180010080245f002fb8846e39d19403f20800a31099178804c082967700066080a8beb2d000200800a8b0080f0801e19334c002850264400080803df30061fc801002e4ac005c080071f27d5448016028710002630bd44003a0bfcd00024083590f00040880140813d0500020080063042c40054a004bc006408004a9015654801a08001b102305080de66acfc0016081978008c32f8d0003a616b0c00d457e564022c0800115080012505e43501ec05acfc00320800fa1196160804e154dfc0004080016167608c80241bed24003e0e4c8800241675d00052080618b0019148012080007108001370aa17900b608001e766727c83ac08008db16443c80120768c00024080006d080016f074089002602249c0046201c60009c06c468002a,
  0x8011a12b2410805a040bdc0102080026b29fdc880221dbe0c0092080159102b2b080dec8918c0030c1876c00420801d95000fb08184036558016a0829f93000454802208001f300f15080180803f9100330080480813b25001e30800608005c9002cc480180804fa901478480a40907fc001608015170030c0801208077c5010fbc805a081f819000eb880f01c0878002a080026959a81c804408a6a6500002c80f608006b9188cc0814808007731f557081dc08000c50430e8802e3d2e7c001208467ff0003d88006080061101a13c8020063ed40070098d8dd0000248078028bfc003009059cb00003c800e01dde0004e080346d067fb48052080008bb851e0801208009854f6c8c8032034d68001c080003d0a95608014096c0800be0835b270000b4808408051710234cc801a02a700005203bd6c0036104250002408de280008081d5db001628801e08032ed001f9c800a691d280086,
  0x2bd280042d5b73c001a08022f7078d0080460815e0b0003cc800e09b4680022080cd3f007df480389e19bc0016211e4800985028680012235294004602d528041c24fb2000340800c5f002e08801a080017bc01ffc800408002e717c9ac800e0800419096e2080340805029000438802c080dd87000ce0802219e6840048036c54001402b37c01984cefec019658beb801d408065a50052e080200320200040028fe0000672645c007208c16f3000030800e134d4c001e02c9c8004c2013c0003c080385700076880e003ff380030085b30d0001b880040800d8b1b132081400536e00018080079d001f10801e0810903000af4808206f330001419da38002a02cbb4002a08078a101966080280800c2f03fab080260801d99002ef4801c08008e90acc2c8018d7889c01220ae598019808003970c90b8812c,
  0x801a890a286480121a0aa8001e076554007e0814a35001a108036080587b001d9481560806439003228804a27c72400360802c410006e880161cac64000e07cd900024080023926c16884263ef374007e0bdd000070080015d080021d0565e1026c1a510800040264c0000608000c101b9cc80622b8050004008005f3025c5080140b7c0800ac080058f123cf080380802c590028008012080066500608c8016110c10000c71aa08003201a1f400340e69dc0072071718011a08021b503deb4803c07146c002c318d94010c080b26d00024c80800ba37400120800d87004e5881260bc8b4004608001f700dd10830e08003f501eb14802804a244001e0800e5900157880241000035cc6d20804a0de59c003a5758f8003008004eb005118802008002570e15a880600a77ef100000880de06cf34043c07854c008a08006850028b0803c,
  0x2aa5840026080043f005a1080760b241c00681f1dc4004e0800acf4f6f48801c081f6ed0010e0814c08000e309cdb882860800761009c9c8018080019108abdc806205a398001c08b4d000067d79fc00500c6ba4001208000fb08004bd010881002a08011c303eeb4805a06d078006c08000bf1bd8e080160bad8c0044178fc4002e0854cb5000210804823cd0000ea0461dc00140800e8f192e14800a0303300056021e6c00306bc26400ea08001615183b08052081d003000414801a085e36d000028808a03709400c0084d19b0001cc81d408001b100d31c8144027aac007608001d31a6058802605b994005e08007b5941e80804261b1a4001a01aea8009a046af400661408980108868a88019e3e346c00c052aae400320805d31000a2880820800679086a248020081d377000304805a0801a17013c608120229660000a,
  0x9977ac000c08013f90d271480060cb610001e080069d00a08c8002033ad001b00800e75003b90800688b63400160801db30258a8804808a05a90000188024080025708002770120c100120e1b94003608007eb0070b0801a0800265029b8480540813d8100021481cc0ab60c02000818d8b0024bc804c08001331cb984805a3385b0006c0390d80084080334708c73080180803a790035a0836c0800a7f0055c8801208014e70a434c8002080011b14726080161f16c4003c02562c0030040c2c0012040188002008812e10001188036081fb910000948010080015d14ab0480140800d0f28b07c80040800b6f02a8ac80b011f92c000c0801d63001d3c801c08002bda9ecb480aa081adeb0010b88078080018d190988806403b100000e1f3a8c001803d394002423257400060801a6b02a3a080e47ce2180126080116900e24c806c09f9340172cf585002ac080049d02c2c8801e,
  0x800071032748802a892524000c0801e13002c1c801e0505b0000608031ff00eebc800208028310058c08004082e0010004c8801a08185870002bc810c01a2bc021ea354300012082e96700007480347f7f4c000c081314d001a4c80480803d9d03789c80140800665014e84813e28c92803a8080bd190084b881123d086c008c09191a900002c80704cff440074083587300062c803a08009a30e5110800601d424005a080038b010230804e6752c40026080394d000578800a0807589003a5c800e139288003a0804fd900033c80de9c004800500774f800f6399964002208086d100a72880863e2b7c0298080127103072c81169f7bd00046105dec00020d33c0004237577c0010093453100000c80189b031c00c874aaac00de08000e50119e0801e08095b10072ec8016d8e1a80002096f00100001c800a0834007000120809c080ab9d009fd8802a,
  0x4bbec005e271f8000141a1f88006484e2b0004223505c004a0804e53019558808408375ef00053080d0080142102f37080fc080576d00d4e882ee831bdc002c0ece9c05b602aeb800120b9c4c001e583c08002008006f1003638800c080137b01ca80800c0bddb8005a5593ac006a08001f32c0e20803c08006a1119bf8802608ed5a500005c80220283f800143b02d000c61aa004000c08030fd00344c8006458f0000240801d870049a8801012fe58002c080051157004080120804e37001024800c01ff4c001c028c5c0048080071300bc4c804e0d596000605ecf200006045a2c00380800065039db480cc1f58cc021608007bb02432082e80801e4d0034f083e408003f1113c388060080560f005518803672fb2c00523f5e08001408000bf01e050801c0801b6b167b68807e088014001e0b31600054,
  0x598c402f208011c502fa9082640809d270005b88006030cb40020089414000696fe90002a18d724005208017b9008cb880240abc90001a1b39a400241ea99c000a08000676c2a0080200b74c000060423dc000c080002f080004f1af3ed00b808001f7233b5c80327cdd880022026094001a0f3fd00010080031323fcd080e40800b51003d3880060800d212b254c801a26cbb8001e0816fc900010480040db30c005008233ab00007480243bd7c4002208001df00c22880080819457000308804e0800ce300701c80ae080296f0139d080be02c514015e0800065080025f15168905cec0d794006c080f7eb000b94803e0803aa903f908813608037c900459c800e08001af1b5e0080300c3620001c3e3028002a0601140020147b74002476307c003042e39c00160a8c00001408019a30022d880460804fbb00b07c80021004f80006,
  0x8003130fa5dc802805e52402c004611400dc39846c001208008cb0129008008080013702e270802a4fe824002401a53c000a3783c0000e080151f001474801c3198cc008c08067bd023dac800a152340000836f6d0000a107814000c06dca400200df09c004218eb4000280809a4b0012f0800608008c3001b5480ce0bd4e8003a08001f71cdc6480540b337c02646f8b2c002c08deec005203883802600801aff017b2883060803199000db4808889c51401141751dc004a08005090220708004cb4d98003c01b810003204e0a400462ea3a0000807661000120800b6f3334f4802408040df001eec803006f9ec00100dd82c000227bd20000a269f940008022714001e0808ed3005f8080100278a00038080736100d430800a2006ac003c82314c03c8,
  0x7f52000226b07fc003249977800de02aa8401300803307034284802a17b8a80062c0c85400d611dc480002080489b00e1ac803c93a124008a100004998d338811a08024b50038b4833a0813e370001e0802a080035b08355c800807dc440022d8b268007408002510da930801c0800ffd040d288038080d0ff0084288022094201300000c80725a75c00204c00f78003c8d42c000b001c4e00058080017f4dadb0819a0805387001fc4801c08012730c20c4807a019e500012c5e84c0048088ecc10000ec8016080299b00777080680800925001ba08016080033569bff4801457f6d4007c08223bd0009cc80441b008c00f60801609022ae080100800b03042840802408fb38003e060b2400c408017230012cc8246080085f00ebc883e6080049d00306480040800f47009d2c8056080e789005bd8801008005930418c8801408591490001a08030503ec0008a,
  0x81108100433880982508c8021c0804bbf0154a0821c062e58030a0800c5f063a5c80060806d0f0004c8803601a60400025721c8000a08000c7c3765c80260815eef002c98801e15cb54001003f3e4002c0800a1f002a3480520b63a0009e25731400284c3ecc002a200000d4a13c080780e745000c2afe8ec007e0805347000eb081200800175024350821c06b2180016040524000c0801a2107fb6c8006080098f9a32a8803c080035b2fc490802c08984eb0000588034080138b000cf080600810675003cf08020048fb000461a910c00120800241018f608084080188f005838812e080025f080aa4853a080010f08002830116a9005a160d240034085b6af0000548006718c2000fc08008ef617b68801a0806fe300f004804001eb64000208005290440f0801008003d700753080440da5a80004084325f0000c0801e0804f630122948060080811900243c800608009f5001c68802c,
  0x8026d503db14800a080029501a340807804d5b00026080040703daa4801c080026b2986d480140dc40c0004080083395de1c80080801f9d046fdc800a0803ad50041288030080062b0f370880ea30d8cc001a0818aa3000bf080480a0a000028080005908003551619d1008608072cd001c0480f412723c003c0800097080037702bddd0006a37838000808011ab02bdf8800c04eef0002808032c900eac0806c08008ad051c7880fc02781000ea14ad7402eab54968001c08012cd16911080a80cb340019202d63c0122080157d331ce8802a08006bb003bfc8024080195b022b8c801208005153eb94880880834480062b778a40102086fbbd000140805401bf88003ad1b8cc00300803f410035ac806207438000a2085623f00008c800a08051f500115880320f3e6c009403c69c0024130a94004208006d901ce30808016fff0000a23691c004a08038650004788010,
  0x25598400d4080ad81001db480760800647005a18800c08005ab00e3408018476010007208000a332181c802a0800061080025704a3290038080064931eea8835a480f340462748150000408003c700772880960801091005ff480600958bc0036080575f0014d08044160b88001e5d3fac001c10000134e85a480201a9e04003407af0400242ca024004e0800bdd09cd088068ab2c68000a02331c00122848800066080669b001c8c803c0800e6b1929fc805a2c8398003e2d7e44002e029c7000120809af700255c8056046a200076b8377c001a33bcc000e2080154101590c801417cdbc005e08001997b73388042080020b080025f04574500123df8f0004e0802ba907b5ac802a2dfa8000200802a2500b3c0804221e9a400900800755105a3487360960f000360802cef0062c4801801ac6400500802af1042fec802a03ec600066,
  0x1a1f00056085f3e100014c80060975b800840803edb01b1d0801c041a78001848559800440802605058760806c1a871800360d95f4001e080176300292080100800a6f5bc980806e0908bc0046019a28000e08016c30769fc803a0800bb9081ca8806c080006708000c70d98f100201b1c30009c08015f70dd8188084080079f00b3b0801e290c5c00400800ffb00cda480bc08a0c15000034803a080024b00868880020800ac1009d2480102b26b400aa1a1e3000280800d870ce940816408035dd000c2881f20800a990016cc84f8080448f006d34800a0288f00060080021d06c1b0803e0800b290017448064c12504002402e8540086082ab1d000218805808008cb008c28803008072e30008b8805607220c00180563540066059600002a040d8c00060567e0000408006a110900880120803e2f04976480540805639000bdc80140f28cc000a1284300012,
  0x800fe90030648036084cceb000038803408009a30b90a0801801b39000420bd90c007a10898800a65461ec007208033a30010388006080035f19421480600887f4000e080076d008ba080780802fcf003010807808000d3132200817803be50036615276c024e0e4e4800360384f4006418f8f40020080991f0001f4801243ceb0003c0812b87001718801008004190079c88026081c1b70000f4806408001eb00c00c80620804de1000be08046639ad4003e08024cb066598801011d1f8001a080230901607c803a0874533000090800808418f900014080e80804b4900eaf0803e080102100ac8480dc083c90d00006c81040811b8100056c801e1405b80030350b48000a03ebbc003009a8e4006603a518007e0819bb5000114830802857c004208141d90016a8804037a088047c081e0d30002b0801208047bf02f51c80b2080b8a5004428802a080017b41b6448012,
  0x800833b76bf4804408009ad002dc4803a08023c90d8a6881da071d0c003c9c837c006c08001c18cecbc804802085c006808009f500212c805a093d70000408005ab2684b88020219c0800e408007d37e604080c60a170c9000014807202da1001840812e690005e8810a0803b4504fc84807e0fb938012c083027b0003e0803ca04078001201aa7400b4080033d08003e5007a75002e08004b102da8081c895841000081d4b200016080121f001ac4809e080577d001558801c4734c0000c08154930033d880120800ad926ecec80480800f4f2a80c4803208a710001e01b3040052080e4550028b0802608971c001c080013d020904802008033fd00f2ec81a2080366100b838846e0803c9700e3ac809e01ce50000c13ed78006c745420007e4e3c9400042a04ec0044029af4001e08032b30014c8800c0810ccd004e4080300b2ca00022080051702f5748014,
  0xb8dd0009e0801e2b001f0c8096080838f0002388006721e7c00100801bd7002274802a080cb65000b28806608000e9080043f03c36d0014064954004e08004cd031d38800c2791c000e20801ca3004ac4800e042260036008011a704bda0802208000f1032ff485ca0800f0d0dfde880140805897004a20801cd4d82800082af878001608511db0001d4801209dc38002670dad4006055a00c0040ca10c400ccc588cc003006f66c000226c680001c08007790329888014080015102936080040307680018154698003c0801dd7000810801e0ce0940018080029300a1c4803e09b00800420808293004b14804e0801b2300ddc8809a020f64002a080018d6299a0873e0804cf1000da480f008038050059f4801808f949f000054801409d8d4001208008ef00e4e8801e0f6e8c005a0801ea100be28800c0805471003500801e08000e3102c4c800a0810a110001508066,
  0x71aa18004008dbc9d000048801a058c240028080137b00efdc8006080061705f2f8806e029284000a0800083030318801859a918000808003b9018c08804208b7db700001c805e080c919000e2880080805453025d78804008003e5080041b00c109001a036a240040081b217000114803208302290000b0802e08021d705a74480024a2e10007008000e501f650800e306a64007e08005ab052028801c080044f003b40806c0803fd3002aa8801e2ec41c006c1b965400140800649017f7480068b252000040845473000498807a1a1ecc001202450006e4acc078032809b898002a742ac400020801ab1001a30801e0a385c001e146cf8000a080249b01710c803c0801039000fe4800e0800061040a508010660db0006008018e502e3b0808a6f477c009c0800f67200f7c80367a3fe8001433d130000c104668001c0820af10004e0803880b1300010,
  0x4ea22c0024080006d02cfec8072080512301d77080460800b5d009e4c8008064bdc0048080e2c10008e4803a1d9eb000300818c6b0002d0801404c798003408005db3c64e0806608018d101026c8036080016103181880064c869c000808023450218b4800a080146f005ec8803c080b0e9000a80800606981c007e6f3258001a08000c108000f1048ced003a17547000ae01d34c017402a5c400ba080618701b288808c0800337026c008142080657d00bcc4812c17f274018c115e0c010e066e10007a02a56c000a08073f300fd98808008001514358a8805e080006b0e628c807443271c004201bac000880800cbb0269d080bc08173f3000808800c0800a1f004a60800c395438003008125150020a8806c4269b0005e08085d30018cc8024080bcb7001494802408001eb0531848008080021d06ca248046055c98065c0800ae51f45f083400212d0002a4dc70c0032,
  0x800b89222040800424c82800240800dc9003390800e14077c010c03e00400020803857005588801c0800c6d023700804213907400068dfc30000e0800d1f0885dc806a080121d0274808018257cd00032044684039009cea9f0000148246b92b40012c0c7e3800820801bd11432bc802408000bf01448480147c1fa400f40801e6d005b1480600800329007e9c803c0800a67021684802008004490039bc8052080010102d9f0811603d5a4002208970000780800a75001e30800e281654003c08067790027dc80102124cc001812669c000c08002f517316c8012089a5cb000030800633bb8c003c083442f0008dc801e092af0002408030d1014e3880085de818000c0825feb000640803a080178d000bac80fe085ff000340800de5001098822a080065510c784839c01c5c400160c13500024039dc8005c08004d508006ad0031f101ba7e3a140050,
  0x5927c00078080220901b53080be0800fd100fe4c80180801529005bec8056b8067800220804fff000b4c8018038604025adc0eb003ca080683900065481043b81fc00400610ec0026080016108001b7020499001e037354004e08ffc23000050804ed2cfdc001834c2ec001c0800d21058c14801201cf080060080206302c6e880ea080006708de4c802cd372240028080022308003d701d0f500560800449015c80800c08009433752f88036085817100012480766bf73000c0062af0005a01c4640042019b18000c0800dab64c1408014065078001208bf6a7000014800408002ab0a3e0c813a083a8e900021881d808009d9003d6885ae080e6ef00016c8088080074f015b94806c08c81400200800301004eac801e08000df0508e880120fe654000c0800a7b091d84803a04e588000c080049d025bc0808458f7580044033e50001c0271f8005619327c0006,
  0x96e5c5000024800208000c508773080760803f5f000bc48348697df400e608ee5800ac080044f007710807a04e77c0064080470f03696c823a05b62000ecdbf4880048100d38003a08005f30f74c4800c08002e7624a448018086b48300002480380805f9500265c8072080d4630004e8801e026e0400360806157018dc0801002cca00080150ca001901aad800012080062300ea9c8050020404004e0801cb5018b608054080100f000e1880b2080044304b294809e08010a50be108802a02dbcc00521c3da000c857839000520fc4140006b153a0008c080658f01317880d608012df05f4cc830220a868015a07452c004e0800aa901b258801e0801a2f010fd4804ac77b88003a08022670058d48030083332b0002ac80060801c7300c3d8805476e45000cc3f133800b008ee08006008186cb0002c880063bbce400360341000060,
  0x8720b4001c080e76100020480020800853a8a72080040800463004938801e080a4ef000eac805008000fb080017f0163f500363ebc3000280801f490138c0806e080222b03f9c4800a0808c17001230803208017ff000fa4801c080100f25515c8044274d440070082d589000924800c0800fa7004ddc80260800ffb025c88801604d754001e0813adb0001808060080057703e0408038080eef10004d0805a0802ce10049f480400801e950027b4811010767401060744900020080139f017710800a080b795003bdc825e3e7420027e0800d8b008c5482a4081834d000114802608011e705d3708048081720700044080241e3f98000401a01000142270a800580809bf9002a18803808002770800685006689005e040df4008a1f74a800080802f7d000c9881080893d8002e0800c070b2a4c80424703b8009c08001070169e0805a1a511c0030025a3400c8080275500112c802a0801c8105d098801235dea40028,
  0x3338800128322a40004456a4400800805cbf008e9480460805c5100a230801821348000240800949076ea880121d9fc4005408085b70008648012023e3800720577a40018080045d3ac5cc80600802209007fec801e0800617080071f00346900080fa5e8004c27ff30002c083668000c08004d50035e0801c10c6c801340800455078280843805fd700136080ac39007ddc803602fdd8000e08024cb012964805e0307200066121a1c002608005bf1aa66880100800ddb00cdf8800c0842a850000f0808c0436e8005e0e18f4004210000537953d88026a1eae400a2113c0800fc64b350000c0803463060d4880400948a8001418f9b0007c08009fd0019f8800808001910a3f48808e08018e5003dec801a08004e1008d98806a08013933619bc802608196f700026880d00802da1027ee88350087b7802dc08007ed00e6008066080061f064e7c800c,
  0xf4f800080c9a180004810000c718c850802e0804b3b000d2c80d8157c74002c3f3b14004207e0380030085606f000338801c05cfd0000c08000b506661880260800851013dbc807201d9c8001808004bd2431a88028080089b14a318803e0edd6400180800bcb07d714803c080050b02e7cc810c080df730020ac835c0800bcf40678c813608554c500010880e408017c901428082340830880012c4077c003208003c7087ad0802a08048a10003f480240813735000154801e08021dd082168802a08060cd00139480120e4d40005a0879c40012081dee7000d5880461b0294001e3ff5a00050080013702c900802a075cc40016061380002613c7d400be03fb88002a8d2fc400480802b55005c7c829024205c012608a68a700008880c408020110907e082000807c69002c2081aa6860e4007208013910046b8801283f374003a0803a2b0007b080d4,
  0x8008330731288006081972900021c8030081f7870002dc824e08019ab003290800608003050180a48012071620002a8f5f0400c63e7d400052080018d08001a300c0fd00600805491002c4c800e085eee50001c08012089145f00007c808405f714006404137c00fe080121d0328f0809a0603e4024c0484a400c6080004708e398815e08504d70000ac8132086d807000038804ca03d40000e01e2a4008208123e90016208014025dd8002406eb90001222fc9c001e081646b0000b080369433e4001e0800e1d01eab8806a0699e4003213a75000160800ab505ad5c8002143a40004c080164f0058f88092080065500434c818a08004d501bf9080840801e2f02a37882fa6d188c0312083e15b000150803606143400740802beb00811c80640801dc50008f480380804eb50005ec80180b123c0106080022d00c28880320826b63000064802804106400020554f00028,
  0x898cf90000fc80a808046030032dc802a0804de1000498803c639ab000800805d7900091080180800bb90d630080c4279b880174080cca700213080261fd024003c04a1dc0022080276d014bc88170046c180006081a0c50000a4804808008ef0f88548012080026901370880be080080f01e5c48036080015d626a008192041d24001a07cbc800949f5e80022a0ca75350000048118080ddab002cdc818806e62400365489800010067e60000808002230dcdb080480faf40005808001c10306908218080159700cfa08168080cdd90003b0809a0951e2f00000c80060814395000ed080060801b7f0016ec80620800511008b00807698d12c004e0800e8f12d8a8801a2be8e4000a080189d04f5f0808008000c1056290804808005770053e08166049ddc01fab571e00016080531d00128480300843bf50001bc80b0084c17d0001c48204080078d521ffc80c0081a1f10004b48064086199100006c8066,
  0x804b650205e4803c83c58401f20c1238035e410b2c00261095e0000c08006a1cdd368801c08000430987f0801e16a5ec016a08000171214c08136057c9c01706d537400160d29d8003603d59c001e11cfa0002c08005cb5080b8806408000830bcb808056486ecc0094080109d0112a4803c11cf04002406bbbc002c0801f7b00315480845575cc0310045144010a0801147000da880400800b7b059748800e81d5dc00760c6570005c080489b000658800689dcac00ca08312b9000708802c08003d1125ba081360686f4000e080022301d6988048080926b0006b881980800d550063c881c64029e40078080161b03003c801a72d5c8007c10d73000085b49600004cb8ed8003608002e300b0c4800208025010374d880ee114b6403440800ceb0024bc811e0800665040038804a0800e0902165c80422bae300052,
  0x8000e90271a081cc0800b8d001608800207285c002808024cb0c891c801290de900066081fc1f0000cc8110087b57100004482b2038600001c08011d1001728809e25eacc010e08e9d1900005080a808068390185e08016a1339400180800359089034800e085d77f000188802a080028d0434cc805a0802c9f0096a081ce0802f570347b48042080016f0a1c80807c08002571021c8800c080e71f000cf0809c0806689008d188018084ee41000288800607b35400180804f7b00554480060a53c0006c0377e8005a080017f9d019480c2198350047a08cb64021612343000c008005e7110cf080040805dc1000678800624117c0042080c4eb0047b8802a080ebc100015c800808007db00a03c80480801471000c34803a227c7000180800e75341ee0801e0804799001f5c80501934fc000408058bd0004bc8018080058f3080c480480dd6c400ba050a7800c00803979073c98804209fd740020,
  0x285e64001a080089b630808800a058b9c0014080c07f00015480160b8f20002a1736dc004206be68001208004070b8fa48032080bf7100274080100dd8e0003c08020a100b98880d208009430109ec800608001d3204d3880200800115022ce8808801e2b800b60800409059efc8054087a1d300004c812a4d4840004e08001af009204808008010210c19fc80460800d03005fb88024111db000ce0809fe50005b48142087eb15000030818215cbfc003c02098c00281df2d400603fa07400266fe948035a6682e4001202ff00004608006b9064374801a08447a7000040807c08000710348a8803c080b0b10065708068039e0000b208285f70000b480c008008db9a130480020801ec1001d6880b233adac00980b88d5100000480b834728c00969e20f800240800fb30e7de080183adcd0009808004c7002e40805269894c00020813379000958809c,
  0x85383d00006c80140804fd900398c80100800c8340af4c802a080017f024060808cb4fad8006c162a1000a808047bf00052080b408eb88000a080a3b700060c80246b88e400240829daf00021c80f008002cf006dec808408436d50003e480260800eb9000fa080120297ec000a0800b93008268802008236f30002f880b40813df900028082ac0a5babd000008804e02046401b62798e0030449c6f8001e0801ec5063e9480f0031adc001a6a329800dc4ce630001e08000a708002f5024e7d00361086d8003c080017b08001eb0b5e91002a080006508003730435fd001807db14001808117050008c4803e080011901fc4080040774d800840807ef7000a50807802ae400008080011501f5d080060243440040080033d4415ac800208018df000e60808a0800b511280ec809008005db002ce48006088563f0000208492c700b402d60a210bd00001081260802a2f00905c802a2b1fb0001e08198af0000dc807c,
  0x86650f0001508014aba468001c47919000680320c00196073adc037a080116312b5608120080070905056082f408004a9058fd8802e0801d5d001af48078080269b00693c808c081676300058c8022847ad0001e08026c3027174802408005771962848036066f600072129b64001804128c00320807e7d0091d8800c6530900010370410002a0362ac0008026c8c002a081c7fb000598804e029554007619a0d00006069cb400300688a40042080580003c377a78005c086ee55000050800a080017b9a8bac80301864bc002a493608000c08024c502be90857e0800161080018503353d002e1a059800380803fdd000c08800408001c1125fa0803808005d10037f0805e080f835001944809e080401b007ca88024080057701dc3080f40a7748010a08020ff00863c8016074568002a09076ed000024804408004e12e0a54809a0800b1b006408801e,
  0x800293053d3080f806ef200016080001d0b0f4c80422cff10004a080055702558c804c08005cf070ecc807a3ca1f0001c080020902a19880b40803551000e10800e080100f2e81348030027f2c00940800053030e1c801e080038b01d790804e23699400360800043080007104c66900980802a13005c68807c0804d830007e0815e083c7330000c4802e025cf8001426aee00012022aa4000a08046cf0012a88014082e4b10001008010080351d070e60801a08006a10065bc802e08001850eec50800c09c8529000018805a084dfa700008480a80803c0d006b1c804e47e788039c08bf03900006080ec0477b800a608007611018ec8038081d08100060482520800f470014f880280804efb00b178817a8f80bc00240801e2f00af5c8020a4b3fc004e08faa71000040802e08002d75935d4801a0800c7341ad70801c1abcf8001a0b5f84004e07c598007808024af003e688010101898001a049cc4003a,
  0x801247008d7880681000029445718800c0e1730003608003ad014abc807e052f5800160836b1b00009c8006075090005c0e9c78004616cb3c00b4039f6c0008080396b000b8480360deb18004c2ae730000c080b2630016f8801408014bd000eb0803c08001fd00d3b880342be39000fc68fce800184c1958001e0802cef000e048054041874005c0317bc01c80d1b640016080025100a170800c04d178003808032cb023528805a0211c40120080017f0195ec801008004c7969864803c080095500cc0c8018b016cc005408001f300eb44802a034410005008006f7002d70801008002810f4470805c082616b00008880843bccf003e4080093502b68880360808d710007f480228a295800060a6074002408000fb01629c805408016bd1ddfcc8030080134339d1c4801e1860c00020080010702f0008004bb8a08003e0800d8d20f1d482b6,
  0x80137b1cbcb881ba086138b00018c805c08013d904691c803008027af001204800608003d1376e80805287f03c002a0e8c08001208179e30000b480680801b6b00ce7480040801cb70042848056080399b00056080286e9730034808000a3080045502fa0101326e7abc006e2ca4c00232080020921380480380b1b6c0018098f5400480801b25047e9c80762e6a40001aa9affc000c080021dae7f7c808208018f50069f08008087260001e0867cbd0001348042170120006a0800a67009b64800c0905940020038d940054080050300650c80460801aab00c840804224eb5c0074befdfc00282b2384001808138b300039c8062080095901c3108570080486d00949080d6474aec00fe24cd28001c080016100ab90802a080074f0f7a34804e08000e5080010d025da1002a0800d2b001614800850576c002a0800c952de008810c08001a30114908018190fe00072103fa40042,
  0x8001f34a743c803608065fb00b32080760801e25005cc4807a08000b575e80080040800305155958802c082d9f7000a60809408020fb0044e8808002723800640801da5000c90801458dca8001806143800460229ec01160800f17002c60801c08024f5007308801e0a48c9b00000c80380819bfb0005ec8042080e095006428802a142dec0028080001d146dfc801a08069e5000b20803610000297f7054801c081eba7000a8c805a08003d100aa2880780807a93006798803008027170abfd8843843b79802b809f978000e0807673018bd48070173e8c009873a5fc005a3fa5c80060080075700f698800c0211600028080006d08001750485d10002081ab13000674803024dde400180b97d400280f44f4001a020eb800ae03233c001e0800a813168e0808808207cd0000f08008080099b030d00805e0800edb00818480249001d4001aa491c8001001add8003e080217d012cbc808a,
  0xcac2c0056080048b004090806a0800301004e84800e0803653000bc08006080016108001df01250d000a8f1ba0003c05ee4800d4131e0001245ba538019e164bec009608001192e5e1080c00802f09001770804a06dd5c002802b4c40042080033502104880500804177015d8880540e5d60045a621e1c00980848f19000334800408014590dbe94804e08032c9001ae8803808003fd008b58800c0800ae70221f08012c10ba4002a4889d800520f15b400300801ecb00558c800c4cf74c00c608003b90649b080260806c5f000d6c807853d014000a080285b000ba0800e3b3d4400d806741400ca3528c000a4080015d410948806009ff8800a8035c380142080007108004a306c1ed016206de60002c0800e9b0028a880220814db500042c81d60800c410211b883fa08b59c00360802ec300388880060803173004fec800218000117ad428800c2aaff00042,
  0xe378c028801b55c014a08007e14370688282b2386400940e98d400420dc518005608006fb0cba4c801c080158f069b4c8044080150507894c8004099edeb000024807e082139d000168808408001e7018fc0801208000c14e4ddc800c4570d4003c2906c400480800ceb04dff4802408006f101da24801436dc9c0016080016708001bb03b3a10066059c1c00bc0935d3900002c80160226b000540cfd68007808021fb009198805408247f1000090801e085bae300024c80120800af31be3108018a7dde000380801ebb02cfb0800a0804505010284801e080281b008520803c081414100223880080edc28004c0867c0006c0800977004ab88056091d59500001c80ae080fe4d000160888608002c500504c8072165c30006e080abf10003dc800a0800029080004319788100020800f5b00213480040ca6140014080075718850c8040233e14001408a77d700007480040fa0bc0012419f88004e,
  0x80452b0032d0809c08006a10066a8800c080069d39b1c0804e080006d05feec803601bd38002c08001eb0a67e0802e0f1b5400620803d19009340800c08030fb01f05880180800d8b001c88809c080b4bf00494080a809faf2d00001081000807fc300417080420811fdd00017480060805dd701176080023f8cbc008a080268f0012e880160803ee7031884801a08038050115e8804001b7c802ee0803e090005f48024750f240042080e9510006c080ce0801115005d5c804e080a0ab006418800c080296900bbd080ca0800b1502d6fc8288080118d014d0c814424f89400723d55a0002c5eec680006107474001e080030501b740804c082becd00037880080800f6b000f8880c6cb929c003c080011b1917d480780802b5508f50c801c01aae400600806e77013ecc800e01d6b0000c08ced0500002880465c621400e40800eef005f7c80202dd91c00ea080071364ed7080c608002ab0947cc802ed64f8800ce,
  0xb5580002202de64005c08000612f980c805431016c016e118d000012092d87700003480340e7fb400c6080434f001d58800c0802dc70066f0808008001c908002b305d491001c085aa31000078802a0307440044644c2c002a0ae898001c195ff0006c08001670278e8800c020940007208024b50023f4804e080041b0057c080240805c4d003d0880180996fb70000188048080183512c1f8809c08000891cea80803c08002f9012228812608006d99623ac8344080127307d794800408002d70c122480265c96e0003c0a4b5c9000008804c03b1900002ab8aec00360800c110030a0800a0811a1f00036c804414687c003a081e4250000f080f8080102b01c9608016080127903bd6c841c80876c00520cfb2800320801a2d0327048006a7c5d8005a2f01ac00340b046c004e08054370154508008080587b0105a08048565f9000d0080045500e85082c01482d00070,
  0x8cb380008080440b00098880483a03280034c1fef0007219f2fc0048082975f0004ec80200802441000ea480700801ad70f5784807e29a360006808000e51608108012028e2c002a1a08a8000408050290020708006080840500147c801e0505f800e649196c008a07029803d01b3c78032608000df0383a48094a1b7dc00840ad00400420800e8f02fe68800e46e65c001e0905f0000a2edc940044070f9c005808008e90030fc8098081843100021480d008050ed0020948048a6ad0c005a31a9d00008080013308001a50b0181007642b25c003c04857c00200804f07002e7c80640840e0100012c80200801ce1004f54801208021af046cd080b808003c700f840801e080079f00ae3c8054080011b080015101077d01e2080107b002a08830c080653f000280803a08000171190c480060801499005700800808006417237f080a20eda0c002408005990d413481f2,
  0x809127003f54804a4c9cb800060813d9b000124802e080002b68f0408042080260b001a04805c08248d500045480dc0862a0d000054806205bce8039aa68534034a080026500d3c0806003e800000c0264c8004e08018a7000f648052082371900037880b608210eb0002cc80429e44b800a20806857000cac800c0800c73034d6c80280810651000c9c80420806a7b00859880200802287001508806a5dcfe4007a068d80003408016d3001218801208300650003fc805c080045571cefc80341f1c64001401b4b400463ad7600024405ee8003c08014590596a0800c0829c530002288006220464003293351801440840b0011e58853400d8080010708001153663cd000617671802a201fa8c04c208d370002808004070072c08026107e6c00220828b2f000090803c080cf3b000648804a4c6aec00040800305271734803801ef2c00341462d40066,
  0x800443009108838c1e8fb0000c07bc9800720800fa701763c80600804c0d004804801008005b3011ea4805c01f4a4003445339c0024080001f1744a4802a08060e9002fb88050080be8d000a58800a080207d00123c818208005bf002de0823a0c97e4004c0b7ce400ba08006ad2864a0808c01d2b800728908ac00420801cf9010220808e03a3ec00a827359400120813f03001c50803808016bd01f2e080220809a9d007f2c8014080014b08002d7035025004205255000e406744800461407b401743e5adc00920800727668ff0808a08017f3011f248064080042509ecc480780aa1b4001e08000e518fc788074122f6006460801393008b7480444a3d34002a083f18001c08000bf08001190228c100600800295037e00801408004e1003bf8801208032ad0011cc802e080014b0428b8804809dd28000c0800209080030101b751005607d1bc0040157f8c000802696c001c,
  0x44a984001a0800565005f98819808015bb02685882101ccbb80052032c3400f20198a0020238748c000208008e9008728807007c878001226b4ac001208018d7002d30825a0839d75000064800a12748800080800f4f1a4e08804208311e900011c80280800e5d003984806c080d2830051b48006282ea00050109e8000180858d0008401cfd80130036ac802c608274d50002fc80b808005d54cb0cc80141bd844001c329934003e09fb1cd00001080129ccf5c004801a78c00340800209008d0c80080c541c0084d0873c00640805a7f0054548042145b900084024468039e9952240048083c0fb0000dc8066080143301f610803405bb780008080b6b30003b8800c080e1f7000860804008005f301b5a080900806371000240802608004ff07fc4c802a08005812e14208024bd49b8008e08016c304905c80c6080035b005b508114,
  0x80146f02762883600801bf700d5f880100801ac9029a18801408005a733be9080046c0528005a03110402c00801ebb0009348022080240b004a708002080545f0143a4804c0816439000654802a0801a03008640806208d1e4002801e474001e080062b0d7eb0807808003d1034800800e080018508001e703cea500220806e81004da080067db65c005408010a3001614800208000e9072c68801cc8ceb00096080028703a9d48068080b8bd0005e4801c02ad14001e080001d080006b09e3410078080002b20eef080725d0aec00ec08085400fa0800f59003de082d22548ac000a080260501a4a8808003ac780136080195100281480260801ec101fb1080063deed4013208023450026c080640800529006f1880180800b2d003168803c043b90003202cd6400360820b5b00158080e808405430000f0811608006230422248124082edb90000b4800c08d06c700005480060804831000af88038080041b012068804628ef3c0018,
  0x3d0d34001e08cb50007208429350001d48030080006d03573c806208c7a9f0000888036080aef50001ac802427edec000a08020a112d8c0800601ec9c004e08006f700a4b8805608002e300b0ec80460800cc7001320810844af9000140800cf70121b880580804eaf0273a880c0027828003c0800943047d008074147b38002a037334025c101e14002c0800dab3740148040080c5d700192c802a0800293009960800e0baf5c0004080007f06b8a480560f7db00078080246701ed6080600801a2300716081181d6310039c080090570f9c880cc0811a4f000660801a0236bc002e080004f1a7f90800863acc000520806ac102127c800e0c3d00001e10d0e4003c1f8b5400060800c5b04b2c0803a080022d01f0148084a4c0ac001a081a53f000410801c08013af001e1880020804c4b01aaf48052081fff300021080320912dc01f00806a8d00138c80c26e03680198,
  0x1b9840012085a085000108801283d894000e4f3118004c5a7f80000c08038dd000558814a0808551000234803c39933c00021b31d8000a080430700e4b4801e080025707ba08807e0802c9f02484c80cc080151702c16c817c10001330aed04851c0f100c0088074a0c00180800869001c448042497880019e08012d1014b14800608005e73af428800c0fea600026080009553ac1c800610bbd8002208053ab000e348020082a3a9000064806605f21800d00800871102a9880180801ae30907f8802c0803eb901ef708004062bc800380baa580088075c48001809a48800743029f0006a140d0c002008019330014e4801208247310004d880781040780004a74a8000360801bd10ebd1c804808002b3970284803645be98038006c9f801da080050900b69c8078a4ec0c01aa408620003c0b8538001c022a7000d2,
  0x80560f000950801c080445300430880142db3b0001c01f728004212353400749110cc002a08010730451b88006398554002e01aa3000740800107168668804608027af0d445480020800ad95f9168810c08010f300aaa0806ea92b6c01241e483c00140ca9dc000c08d869d00001c8012059bd80028080c8a1004e78800c08000a708283080060800e5904455c80860801fe10017d8800607cfc40018079804004e082d32b000080831e080013305c314848008021590df484806c086e0e300006480160800a852c7fc080060847b1b0000e4801e062fb8002405c250001ad4b91c007289e5c8007c080065500ebe08006080066582298480cc08086a700e46c80180a81a40042043c08003cadfe5000381944e0007c080025900f048800284128c003a08969cd000090800c080018d03b44880020801d530bdd64802a334a80007ea709a40004,
  0x10366800aa235304007e18d5f8000c08178cd000ac0807612edb4004408021dd0b46ec82be09a51003a203c9ec001e080009d01d5108004081424b0000d8803ca59bd0004e084107100024c800c0803b390005f48030080fdeb00096c8096080010108001391685d1004808001c108001df055981001e0965d7f00002480080800b3f01d3fc80d003f80400301d9bbc004a08016390022a0802a08002a1007d5c802e080138b0b17b0802c080a2af0013b8801c08058d300a920803e080cb17001124801c11cf6400f008004550e474480a208001eb05fda880623bbdcc003a032910001e0826753000c6c800c0879dd7000024801e0df8c00030080012505f820816827beb0006e0801471010004801601f038003808013df00954880062fb6dc009603c520013239adb4068e024f60006606e064002a0800175080032b010141004808009251dfbb080121317540020080075500a09c804e,
  0x40abc00340f7674002c08022870033bc80060ce6500046080511700108c803008001c100ba6c80300800c77005ab4806e8cb5b8001e094e67f000014804ed4d7f0004002f79000500800e5708d190806404da78009c0453f0015e06e82400ea0f3820017a0802e7903758c816c08148d5000d14804404db7c000c0800ab52cbb5c800408030290157ec802a46cd2800900800abd08341880e0044488004c0802fc3010020822e1475ac00c05d16d4001a08016f7076930805e0812b110010bc80620801cb50063508082080387106528c823a16af28013208004cd0bcd8480140b8b18f000004801802d11c000c082dd8b0000a481c6c888a8003658bc0c000c080023306294c8072080570b00fcf0803802f2a0000a080327500066c805608002a50800347019fa1000c3421e80024080031d33f4c0800c0801d89002d28800c038d70000c08009fd01b2a88028,
  0x54af74001201a3a0000c198b8800181f0908004e080577d00c26480240802629033a5c801a8969c0004c08014d515c228800e5f3b34000a44026800120807ca3000cfc800c01b9fc000608039bb000a50800e0805cdd0068bc8006c1c2f80048081627d000658801015f258000c0800059b52fc0800c0800c9d015b88808a080052900830482de079eb801ae0e0ba40140478fdc004c82eeac002a038bb000120805f3b02934c804e0274b0001a0807e7900082c80600610e4001c0801fd300813c807e0afc3800540800c89020880801808022ed04b33080e4af8c78020a08078a1003d5c801e080d5670005b880620bea14000c64e034002807bc9c00020b6818005403f9a0005a080dcb7004244800402319c00322168c005bc0807c6700e5388020037b0800300800071bc27f8801c6ed510004a,
  0x800335527f90800a08e644004e080328d03cfc080e6080519700280481a40364e4008802c0ac02fa080070900412880fea4427401aa08009c71d7e78803c4af7e00016034d34008c01bd340010052af400060b0b500006080eb01004434800806c60400780ff2b400281e54cc0024080bd95005db4805a0412380072665b7400321762d0005215930c001808000c70219cc800e0800abd026fe0800a0800821022e548014ba9fec002e0d3548000eb86fe4005e0800a31002f708398080024b02504080d80800c1100a6d082e806b8c001500800c774fb5208022055b24000c04ffd400120800bb70f0ae080260323fc00403b7e7c00149df73c002e080137b00be50805ac747b400181a88fc009608010871446c0802408018df00fe88800c080051700c660801e3ff6e40006028f38002a,
  0x8006f1043860800c08000c503b1d8825e08012cd07c61480e00800a610039dc801208001cd0128f8804e0800bb900440c803608011a108d3e0806c0440c8004208007cf8fcfe48004082554d000edc8024080038f1b6504800208001c108b79080bebbb714012c080233302e82481b2080083351750881cc267660000e0804135000b4480480804205024824803c1ae21c0004080425b001c2c80181ab98c0038080031308003710168950006080702701b5a8818608006a11e805c804608538c30002d080300800611066cf0801e6b67cc005410c7ac000801bae4008a08078fb001258811a0921bc007c08004ff7a86ec8240080b9e700030c83b00804a8f02de2c804c08008050b64cc805a836c10001ecdbfcc003208001eb186af0801c0a0368000e95639c003c01d03c004608000c724058880500c068800de080013d0d01d4801c08000ef5c877c8006086ea250000d8803806045800241476200018,
  0x41266c003422c9a4000e834ff80054977ce0002e080c02f007e24801a05de50005808f5daf000060821802f2d00280b1e07000ea082aea500036c813e0835ae90001e080200813bd1000760801608031ed0146dc80323e929000307c9210004e080016702579c8034080011508001cd02b405001a080baf10050a8804808001b102127880040800cfb213060801408036cd071528803a08006a11cd6ac80bc0800a8501d254836a0800f5b02953880d84b7878008c080067901b710801e080119b354314800c928e1c002406673c003408a7d170000b4805a25da780068830728003a0800bc3012f54800c33f96c000e0800757069400809c020818015405e6e0029408001c11217888062048d6c00060800b5d015868800a13e03c0054080da9f00101480140d007c006a02e2f0009809b3c000120803d91002c5480163efdf00018072fc00030,
  0x20ec8004808011832081e880900d9cf804a620be8c001e020020000c7d77d8002a39c19c003a08000a30800427016801013e081d75f00068480b004205c0024081a8f90004c480300aeea4005408016b50231c4801c08bc86f00003c801e08003b9187fe0800e08009f503dba48012080227f0008608046019cd400d2da4c30005c082232500014882da0801fbb15216c80364cc0f8002a080097128698c800208010a30331c0801ebc891c0096086adad00008880100801c1904cae8800e08001f7040034801c114dec003c0800151080026b01b8dd00c84a575402700bd47c011e08fac000bc243ed8003c0917751000010802e0800a63146304813a080096b4ba300804008004090094808026082089d0006a48004035d3c00420800bfb01c368800c08109b7002610809e080a0010001cc805a080028108003fd00c621002202cdb4003608003cb00b6708048091aa001d608068ed0033048174,
  0x70709c002804b4ec001808001fd32ac5480aa08000a30168b8801ca632000060080092308d9c0801a023264021c02c3840040087b17500002487ee0800b8d018e6880242ea470001c0802d4901d5988006117234004808005fb03a8cc800c0804a390005ac8002080931f0001c080040800a99005508801e080045d148074800e839660002e08011c5015174808c0800d3f01e63480340804a1d042e64800c25f164001e099c9000260800cf70af7bc8052080037101ddc082f62b21040120080189b1cee448010046434003c293f3400260800503004c10805a16883c0028080bee5001df4806008076630023c48038080164500d75c806c080b8af00accc81560a3b28027a777c3c016208003fb02e7408078992b5000080c5440002208013ed00168c801e2534400086757e740052197a30006203c5bc000c47fb6c00720800d1f0014b0801c,
  0x7e34000ee082bdb1000414807a08021c106b63080286c07e00158afaab00078025100006608004cf0164a4829808004c708004d50070d50026123e48001e080018d080048100adcd005a50f51801c0118fc800fc0805a5b008790804e080151f01818c81f8080008b0c71c48038bfe0dc001c0800e09003a14806e51efc000060803a5b0093d4801c0800665a56fe481a6040450002808395e1000420805008089810001c080360809cd700146c802e2d85c800860801e8900142c804608007bb0083a080fed5152c001208000f10526c0802808007cd99a110803eb66b7c00fa080139300138085840811069002d08802e08078530003fc80442f1874001008006d900360c80120800aed04b1b0803004cd10002009a7d87000010801c080135d00bbf8803c08024cb000f008008081603d000ad0811e08053e9020244804a01f1e000960bc2ac00ca08040bd0180608044790be800360800dc706509c8030,
  0x79b38c002808ab90d00003c80180867a590000fc8014082382100009480d0080e25700027c839008009231cd8bc836c14efec0098182c14001c0801169001194803c0801a6b0017ac80440800581143ddc811808019fd0661bc803c08001fd5f8014801e043d40000606ac7400080800af3002ce4802a4c5cb000240b9bb800dc0800853053250805c12adf800068def74004808023f9052b5c802a080963d000908802496c6a0010008006bb0034e0809e16aa7400c064dbcc021a0800e3b214bf081c408002816f5c78805a08000ef080011b01a32d029208016db16005080080812253001400802a01c654001c0a6e3c00260803bc3007d98803c080268f0008b080543c393800160804a5701b75c804ab7b6d800360aa64400a6080078b0081f080b408001cd080028d023fb900ba05d12c004e080d1bd00448881b801e868006a08001c900d7048078080013764632c8072080006d0426008020,
  0x80184d00cb90801c0801e4f123108801e0804b1300102c80086182fc01000800c6d0014c48018080f5cf0000fc807408007dbaeafb48024484e64001608032a7060ba0800603155400324e757000fc0800095181028806c080b2bd0001608054083fc6d00021882d604f85c002a062ea8012c0800779003f2082e20863a9f00012481e008079c9002b4c80045698a40078ace24c000c02b7ac001e08003c70097b080420800ae7004344803c08002cf0eac54800e5a2f98001e2ae074007602cd90001274421c0078081699900030c8008080205f0149d480520caa58001e080591b001e3c80720800c610356588030097278002409870000181b41100020032cb0001c5f7e280026da1ca4007c2267dc003608287b3000e288006080020909a974802405d8f4003c080177b017304800e08002c591e940804080fdc00002108d940078,
  0x12f68400180804e95007704806608285df000630801401cdd800220800463236f4c802a08003351fd7908048080096b0305a0807807dc10015e02da4c00842238a40012080061fb8ee688024081da19001ac0825c0811b6700037882120804ecd000764829a0800869049490801608074fb00972c806808016a9015d6c801e08006cd014d288010080118d06b5f8800e7bbe7c005846f5840006058b000048080003d0a05f0809e52647400460802f09041b0880c20a6594000c080014b08001d300bce50046080002f08000a306ee81002631459c00e816059c00360bfc58002a0804dfb003e1c802c0804faf0009348028080565d022fbc804e019da000420d97dc003c45e2d402be080076d00ac08800e0800301015904801e0e43d0000ab567ac0072082fdf7000288800c057a8002840c9b48019008000df022b188024080094d030ed080540871380074080150b000c808048,
  0x4ca2800da08653a50001cc82440801c13000a8c8134084b3850000348016084558002008548150000e8802e115cd4000c080ee190006cc807a08000251a2be0819c080205f002dd8805a08010e702004c819a0800047080012503ef0100d00800029088aa0805007d9c0006a1ce2ac00aa0802e7902b3488006080ce2f0003dc810008004cf00bacc8134083d8c500007c809008014750019848100081cbaf00026481e608024d901e40880780801697055ae880e00a2fb8003408005ad3845a080a80802f7d010410805c0552f8001602b79400020827c79000a48803c629270001e01d884003c0272b4004647f9d0003008001c10800407012031004207e90c006e0802c5701a750811808001331ac7c0838002374001c8a08bb0000a2aeb44000208001eb0316488034080049d48fcf08086035c24009a04b6f000b6081d93300022c8030490ed4010208012b9008b6080282a70b00012,
  0x80027700e040806265a2a4004e040f60000a0800a75071e4480aa96ce680022080025103b124801808297cd000114806e08003a10616d880880802a5501bee8804a30dcdc0006080046908005bf0080090006080599f00472c803a08001a500e148807a3f72bc0028100001753217c808015cd4c0132097393f000010832e1976dc016208000df080038f03a65102f00802513000d90800a08033670013bc801e080004f6a8a80800e0800a31001d5c80600803f0b022afc8054028c240022021498001e059a6c0002145688005e0344c400960802773000cf0807e080e90f00114c807408005c90204a4803c0803a310016e480841952ec006417b014026408003fb00df4481fa080008307758880120800c95001e048018c60af40052100b900024080175d000e8880840baf60027e080285100661c807c08238c0032347168009009ff98018a083775100069c8008080074fb94ca48016,
  0x824ac90002f480448e7c14002e0800c25074d48808c0a06c0004008abe110000c080661d604c005608024670e0a8880ee0800dc929592c809008001b101425c80080800a1300422c81a802e5b400a408005b30ad4c482be08104290057f88138080232f0125f8800608005cb020614800401a7e400e40807dbd001a0480360825ef7000ab080060800e2f00182480186f9b6400ae080184d11ad388014194d70001008623b7000210801a08112ed00076c801608003a100fb70822808013450136e0801a0804643000b5480120818e4b0004a880280827af90002b880560fa63c0006103600005819e7b000540853f090000488026084a1c000c0801c8d001e1c80103b3e740048a9b21c02fa080010d017fa08006081412f0017dc80d214fd900270080124100495080066fae0c002008054df003fac80780853040090caeae400960800b23084cf8801e51b45c0004081a9c90009e48042,
  0x3631f4049221d5f8001cadfca000f0080003b38b8008002080139305830c80c0080b80f001ea4802e256020002689ff9c00c0778db40108080ac4f00038c80a61af388000c080388f0128a0800c1b90d8001e05c0f4003c0806727000c8480420800095030cf0801e0801ef7085aac801e0341e8002a0840e3b0000cc80b4048a1400442e5cd400542481c4001e0a1890000408001df026118807a034d8c000408066b901ac648054023874001808001cf3eb4f4804208012bf003ff080ae080020b080092b00876d006208000fb08001c90faff1014860bfa000c06e226000120800eb7002b8c829a2248c80026087ff5100001c80a808177610003d4800a080362307ab98807a026ef400520809c67005f4082c6080254301e77c815a080051b1cf980806803a69000540843e7f000278801009d9c80054080028d01a6408002060004003c08020ff000a3c8004,
  0x801a7b001ab880441fb220001608a7d8b0000b480080baad53000004803408000c508001750e4f85003e202a8000ac0805d410278e8800e08002b30061b4808808255130004bc800608064c100bc7080300803df3000d5080c205b474000a080276d004de8804e080035b005ba480140803cdd00805c801608010e70c8808808408006cd0036008036055c5c002c084c4510000448016080136700351080382a1ca0002808008e146f5f0804e0d94dc00ec0827c83000d7c812a080060702293885c402400001625b8bc400380802a010058dc8016080049d1e366080500c940000040903d8007293050400240a824c00189c6354008c080220305554c805402e9e4001e05a8e0000c0800f0b030718801e0b621c003009745400760f4b000020d6f840000c399c88002e186474000ea6e0100012bc057c0016080010f3900608080978ee000d2,
  0x800757651d0880380214e8000617656c000a0741d8007408490ab00005080d208024fb04798c8018080c51d0007c48054080919d000b4480184cbb140042ad0bc00040081f741000fc080420801bef000e94802005765c00520803feb0051d8802a2dcdd400320804a5d009520803c08010f10319b881000801d4b002aa8801813471800380800eef017ea88066031ad4001c0834f570001a4804408020b9001804802a0383380064080004908003ad0e9ca1003604022400800800ac100c8ec8048178ccc019e462548019e9497bc013e097130037e08016d300cc5c803a0800043143880807e08011a50ac884806e67db48002208015d701dab4800c280be4003c52d484000633c5e80048079b18007e080becf0002f4801e1e360000b408035a1000738801a0992ec002202e9e0007e080060d04e75c802405eca4001e021a20003c,
  0x85723f000128803aba462c0014bc66b4001205cf3800363d7e0400122458d800d2082c89f0001048018080042d0322b4801e47c068001201a2b4000c0800b2d0140ec80ae2bee000034085575700007880b6230584001c0800329080040f004c2d00140daaac008a3104f8000a09c694900000c806808183a10004e4801e08018b30515c8803c080b98900662080340811f3900280883de08003ad00b63481687df4cc028e0b043001c225f584003e08006fb0090b0804860e0800010082df250007e0800e0801bc5000f34801c02ccf4000e5308d00012034d84006c08012af00759480360800517004228802208060e90002ac80180803335039b04801a06ad20009a0801f3901b9e48008052274000c02494c000a1106d00038b75000005a25e62c01f6094b600444622ae8000c03e640001a080112704e19c8052,
  0x810d53002bf8802a0806415000ec48110080107b001a14802a08ed4c90000208006080422300035c807808019cf0009c4801c3557f4004208092a10005b88024080443f0014a08018b5299000149b4848001e2b4f3c00d608000df08001c9196f2101b841efd0048008120170032508004026c88001a26b2f4002a5d85a0000c08002e3005978803c1def90005abd4dec00100803a1302009480360801bf70196b0805003db10006c080096b010058801c08052c3011ee080020808893014af480ca0800985006ac8804e2aa3d4006c01a8ec001e08411970002588036080261502316c805a12b388000e917c1400221c552800d208056e70180b4817408005a7005fac80140371fc003a080006d034410801e1566cc00fc08adec008a02740801c25f42c404ce08052c9012be8806608015c11eb3ac800658f2f0000e02af5c0004096ffc004a,
  0x9c380000607e2e4003a037b000008085750008a08088eb004a8c8034080314302bfd4804a08009eb0044e080d015e7c0000c0807c81001ed88074080061f0314c0800a03393c001208b47310000188018035b08001a07e97c005a2e2310001ed9ac84001886ea6c003c05a56c000614a80000100800db7005160801e080015d1441ec807408023531247248030a44874006a080047f006c7883c00800c89514a5882ba083794f000044801e01dd8800766b547c030c08010f306291c80480804061004a64803e107b480004d6bcc00072ad301c00020805aa3001dc88042181c94001208000f108004090294b10024080ccd1001ac8803c080077302603080360800dd302f09c8004080095f448e5480080823c57000154800c12c40c001e3fba6800640a5c90000208039b3002884807e0911d73000050800408388cf00004880f8c67c480178,
  0x109d6c0006048a480052080022d080051b012c3d001e0845c23000078802a16b81c00120802e0700b9a0803e080637d001624802e080260b0a078880180800d1f0379f880122d51540008080881b00084480060804c61001408804e0800821190f948012083a135000118800c129e00005808000c1080029501e691000c11a798006c08009ef00d7a0801e0213cc010808158350025d4802c0822bef0001ac80be080056500894080c20af784001608001bb02f6d08006080004f08000e9041fdd00180801ca50068ac800e0bca88006408029e30076b08024082595b0000d8813a08006c50cbef48088199dc40060046f14008cada4e4006c080724300028c80a0090b6b5000024802a09f7e0005a01a2d400f02cb80c02e4080127901cdcc80220800a8107bcc080c8c3f4300036c24d9c004c0ef2d4005608002c502be80800aa4c5a4005408010a3015d2c803c08054c500465c816208005151590a88104,
  0x8000c509ff248044ba07f4007208018ad001528809408016c3070170805008000b508002f9046191000a0436d40012080a9850002288066080015d755454804e080129702f73080d86ffa80010408123730013288298b0200800c0080af330092b880ae3a4a0c000e1e5750000685b8540094080127d00a5e481c45b244c028e029c3800cc0804ffd00c8208030080008303ef8080120819b8f0002d480040fdfbc002608173210002a8800a01cb24000c021024004202ef080024080c97d00015080061990ec0008080336700778c8022080111502d5108042080006b16c38c801808006ad006cb480983078c4049c080103d07f89c8026080007f024e3880160801915002de4806c082c6fb00024c801e74ec9800aa0800577006434803a07cec0003008097510013e08032207f9404d8082ccb10000fc802c081a7d70005d4800c0800de7021e9c802e2b02000018080222b0a91108026,
  0x8087c500f0b0838e18138c0002080546b01363080040802033000a0880681bc2980076080179b01a96480c025e0fc000860f4b4000405a504006c08040bd0009e4806e0801c7301a9e08042094a18500001c800a08a4767000018805a0803dbb019fa4814a08056f3000480814c08000830800125027e4901660800509165ec4800e1000011816400800a031f5c00140803ed7015eec800c30efb40028081561f00050480683b62b4002a080a18d0011f8804e08002f5006a84800604c39000461b4d0400da0838d490000b0803a4e2424003c056e1401b0080039706662484f412677c0018525cd4003608005d1018c80815a0800067080009506f8ad011c0806bff02018c802403917c001c080450502346c803808004cf07fb1c809c082376b000284801c4f497c002008001eb08005d5007c5500300744d4002e36a93800542b85d0000c01d208001a0a5a64000a08013813254108096,
  0x442e800047789b000420809161001ddc80740808f230005b4808e0853c29000048801207803c0002029980002408545770000b880220800641395ebc8006c77508002408001fd021360801a03b7a4006608470e10000e0803c080288100b67881a2080900d00b34c800c084246f000054827c080199702cbec83a8080041b229e9c80f6080452b00a398800c14fe800020080099b004b40805422aed80054080035f212c50806c0813cdf000a28802a01d42c016e9f087800820a6eea100000c800e09e218001039c8e8000205e8bc002808013690017ac800807830400240801a7d080344802e054f60001408008e14a6398806cb66860002a0a6414004058092c01680809b59000174802c2bb07c03400800139052a948012080027701f80080560f4e4400e2080011533c39080320800199080090700aab5007c02364c008608020b1031fe880ae02dddc001e,
  0x8020ab0141b48050c632ec002e02427000140800be904e9088018080279500e1b8802208005c90048248056080298f04992880ae08021410214dc80b441e58c008208006170031e0801808f1f0007a080142f00cc44816c08076c3013f5c80060800d4f01fcf886f008007130036d8802c5ac4a0001c08052db02bff8806e478924001e0792d0001604fa3400080c4594001070098c002c0809a4f000e14801608004a9493710803c08c3097000018802c0802e3303736080a01fbae0003ea6500400a208002a1005b608084022aa8002e080908500ecf4802a08c7aff0000188078080008307f998804408033a30005508030080ae1300067080520812c6b000654800802f63c006a080013d08002b3061c6900300803c01027648809208027a700398c8066a0f2f80256079ee401c4097b17500001483ae0ebbf8006c0800ab50074908028080079d41e380804457905800420800841002f14801e,
  0x8006550170e8805c080ae9b007d2080460802e97001d348012978150001408009f70031888162080064100ed04827608001010f12f880580c970800420800a1300342c80200472fc0052080535d000c00800c04d65800540800481361ec0802008002a504b50080842a1ac800244ff13000520806e9f004fec805408016cf183414803607d238001408075a7001df0802e084f7a500036c80120800d2d038af080020800139023a5c803a2b2468008a89e8240002087119100004080280b8770008a080085914247c80200806db1002edc805a04617800a008002d7006ca8802428de20004208004091db134804e08004691062c08050080034721fd608064044cb8033c1ff0e001100800a7f00cec0819c08012530138d882d82c64c8001008023ef03dcf8802a0800017080015dccb335001208001cf0153c0800209475690000148036059f50007c2aaed8008cb70740005208000350ebbcc8018,
  0x228ba000200802b7b026a20800c080011b049c48805208001371a1aec801e08007276b629880aa08020c500444480540802f8304d8c4805e5c3d30003c04ffc804a61aacf40070195bdc000e351d90005e053f04002a0800167030ba080800812deb003ee0801202d3d400a07b44f400cc081da17000204810e01ae68003c0800abd0192f080800abeb000c60825ec5000e9c800a01df10006808006d90c142080c408012cd121f38801408022db00df7080540a479c9000008801c08000b308006c50141f100300805f350002d08018080092f09300080382698f0027a0285840122661bf8011e080486d00b5a480362e9650002408001b1234498801e0800ceb01395c80020803df3002708800a080038b385854801429635c000c01ad44004208010f3000d70801e01ecbc006c5155dc0042080e071004c88807c107040001408000f108ffd8806608420ad00008c84ba,
  0x3a8978021e58561c0016080008908001f72a27010018080902500c630803cc11478001e0802363002a84801a0800043039188809a48506400a24d1930000278a72c006c0801f99005b04800a0800101036d80804402340800ae08003b314408c80128be90800300807c3100cc6881c8080ea85005e488384099280000a080042500ba0c803c0801b59000ffc8050420334000a01a1c00038080029308002bd023871000402461800540803ed70080a0802c020ae801240800851001f808284081367900018880840804e4f021250800a0801d6900300c800c15579c00c80800e5d00eb6c800a0800269061f20802608018550021ac8048029d140010080c3070006e4800c076c14001208230f9000408819e60f36c00c6080ae4d0001e08270080471700084080c8080016106a7f080240800f4d5dbf3880480800ae533758880120807f79003aac805a08001f300b180800c08017f5000d58803a080016700e22c808a,
  0x8406e50000dc800a08006df1d5a88803059821800a23397bc000e024c68009401983000d80b72400018540ed000ba0836a6300006c80500801b83078fa480283bfc9400660800eef031ce08198080013379e2708084139188011619ba6c01441c9e94008408025ab0340dc800a23f148000e080463d00075480549e09ec003a08000f1094f208090085a443000180806c0801bc5016398816a11656c0132080109d11ce70821cc4b0580078081cfb5000118800c0822b2b0002b0805211f154004e080179b01edb0804213d70c00064250a0004e080277f0014ac809c08389f30000e480420803d0300196880780800191080048b0220c9003c01a8e0000808081af0001d08010332c700032080b38700047c8082081c6d5000228828e0e6c64007403170c0178080079f01bc6c806e0801d5d0bcd28800608d3ff10000148094081ddd10000fc805a0f09300174,
  0x80156700b330802439716800240420400018080425b000590800a0800ce50ed624809e0819cb50004c0800c058be800f4205ec0020089fbc0001206c89c0064c4ff140038bb0f6400c469936c00e408a45c003808053990009648540085f1170001ac80221b52e000b0080020b224380805a03a1d4000c1de9e4002a1039a0001c0807efb007968802a0808c99007914801208042dd000e10807808005d11b24c0802a0806c190043a4805608525430001c0808e08477e900003c802608001e70d0df88084080083f003bb08028080036d0800745004b0100f20a92c4015a0801f97050ce8802a0802da100560480080cb0b4002e0801aff002fe8800e12b87c00060800277080031300ad81004c16d6b8004807d8c8007408018070a171080fc08013d9063c6881920800095080009d01ca2d001c08017330204cc806801a8cc002860870c000e2f82a0008408031d50004d88276,
  0x8009f50b439c808c1309b4011e08082f9000b108024393258000e0eb73c001c1981bc004e086292d000168806804d9f8022208c88403d22de48000240497180040915408009802b0e80004082285b000180801202affc00320804c67028958800a080016f080024b01f8fd001a1a07d0001608002770229d4805a080023b30b7908020093093d00001081e0382850002a274ea4002e08006f1003de08018080fd0f00033080500a30fcf000010803a0fe10c001e0800fa7002820803008007510558c080720399b403060800f4701b81081e20800e17002ddc832208000fb01ee28800c2774700038080e81b000140801e080e52500373c801c06125400ae08013eb00f63080304d319000142b3d38000c1e30100046109164009c1a6004002a082ef7f000168807a05933c001208642250000a0803a0800517007e24804a2402780024,
  0x3a65c001e2e0ff8003608007ed188fc481a008143cb0022cc82460800329029f90806408024fb0fbfb88012080006d0c641480060ccaf8002c0800f4f010060800c080127d3112a8808204bdd4004808001f326d24c80240278dc005a080076d0049088024086b78b000210805424cc1801583f7d3801140800c73006bf0800a03bc94002a50df48002c08017b9006c10802e64eeac001e046b1800300800c891034b8803e154f64001e080025722330080160581f4001208018d9000a50805c0800d3d00224880640800a9306819082d80801537001180821a0800a850797f4814c081cc5100125c807c080f8f90027b480a43a11ac016c080006d25152c803c08028ed02837480060801a210465188024020130003c080e767002f88801e0a6144500000c804a0800c915d2338807208026b301d4c4803008004cf09c004802a12dc90006c22ef9800720389e4000a41706000ae,
  0x150a68000ed0ec2c0012d492a8012416d0d000140810337000ad880ae3d550c001808074e700092c804e5e9c00001208028df039cac80dc2de3dc001a067310004008020ef00f9f0800c254568002a0c599400140810be50014448012a92f68015432e4700176080014b04624c841a0801f7b087530800601afa4001c08301c00427b2b3801d0b5050800a60825caf0003cc8050080154107e454800608c2d0003008001fd0a73908004081a1e30000a88030cc3648000cb1ce100006,
]

theorem S0 : RSFrame.seg 52065199000000 52065199998064 0x410504104114544155145115145041555515114555104145141041150044011104145141545145005454555144555505115115154101141455414554554545115145140155155155555145545554145545145555145545545555155155145545555555545155545155515155555155155555555555555555555555555555555555555555555555555555555555555555555555155155555555555555555545545555555555555555555155555555555555555555555555555545155555555555555555555555545555555555555555555555555555555555555555555555555555555545555555555555555155545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555155555555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065198991808 0x0 D0 7675 = true := by decide +kernel

theorem F : RSFrame.finOK 52065199000000 52065200000000 52065199998064 0x410504104114544155145115145041555515114555104145141041150044011104145141545145005454555144555505115115154101141455414554554545115145140155155155555145545554145545145555145545545555155155145545555555545155545155515155555155155555555555555555555555555555555555555555555555555555555555555555555555155155555555555555555545545555555555555555555155555555555555555555555555555545155555555555555555555555545555555555555555555555555555555555555555555555555555555545555555555555555155545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555155555555555555555555545555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065199 * 1000000 ≤ n → n < 52065200 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065199000000 52065198991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065199 <= b) (hhi : b < 52065200) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065199 52065200 RSData.cov b hb hlo hhi
