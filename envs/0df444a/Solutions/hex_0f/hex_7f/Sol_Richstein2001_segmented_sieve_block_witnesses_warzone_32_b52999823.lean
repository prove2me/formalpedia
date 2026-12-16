-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999823
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:11.710484+00:00
-- url     : https://prove2.me/submissions/69ebe220-9e54-4d11-b4f5-763204185dad

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999823. Every even n in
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
  0x1a9d400240b9b611000004808aa62170008a0641cc000c0815ee90016cc809c08003970c8a7c80063646a0001c080033b18e47880240801727053d60801a026144001e08028030088f0801c0845c910000a8805a08053ff02a1ec805c02117c007208061f1002078800c023690002a1c12b4002801b0fc004e2e99b000b408b1c8f00007885f008669430000c8808e08cd9db0000548044c50224007008093e500042c806e329cd80094036d800044b270f800281b9dc8000203c8d4003a0800481008010801e0c4f44009208e7359000010801e080021d080059500c9950076080149f01daa880240807877006ba08074080fd85000628801e61021c0022048c48002c08002f909e360801208010c10120ac808e03a620002408006850680e8801a0820ed3000db48010080005308001eb03e7250098080d42f00019c805a118de000a2119a14002e0801fe106a2c09564,
  0x80061724e80c8012860b88001008a888003602168400900918f0d000024803209dac800104362d8002a0802da9022c2c80840800b2d039b1c822e100860000202f50c00580800dc7094494802c394d8400fa857d600006080647502100c808a08000a31125008020603ec000280ece5002d20980fc017ed85cd00054080319f00ac988002080269f000794803c082218d000244805e3c3810003210289c00300805a9d0032d4802e0800683012450800c080120d074a18801e08003d1009a7480200800d2d0028ac806a080040901ec4880020801357360f74809608001152f9158801803aa680006080243d00968c80180800a8508a454804c080139315e334801208004e1022e908048080006b299280832a08a175f0000b484b017f5d4006c0ca5cc0002080124701699080180801d3500e8c0801c0800cf7006ee880060805bc900a89c800617b8900030082a1450000908092,
  0x80258d00ce10802c08001a500cb0880100ef388001e05451c000ca41a8c00081550e40052339c300054dd64a80206080507701c79c800a080004f0b62f880b4268aa003360800b51001c8c80a4080e76b000a0c801608100f1000780801e086b4f50000b48098081a4f10003c4804208029ed0008508090080024b014ad0804c08034e1026358802408ca0f100003080540802e3701417880180802e2500202880440802ce90016d08004080015b08001cd04ca2900260bffe40016023f10006c1b133800381af908000c0800047080006d0480d100a80801eef1546008054956138002a34080400062bce88009a0803d3f007dc4808a080358d001890801a081a33b0014a4809c0766e4059a0809f610007f081440b2b680048c91478001c080004f08001bb062c41001e0810729000cfc807805d66c002a08021c7000e408030086e2f1000120803c081d06b0017b8804408018eb003ca080400313e0001a,
  0x26d78005a080900d00023480501acaec02e8a42bf40114590ee400880802c9300f24c812208056330008a88004080037300d950802c08016970a6f88804e08010b1005104804e048680003408017c923bc9880203ead1800e4046a5001f808017951c4ce0805e08b3a4000e0d7978001008005ab0495d88024080095fb4516080240864423000078802a0800dff0db42c804e4d62c8001e081e31d0004ec806c0800cfb025fa480d80805db90168fc8038080006b049da4821005962c018c0ea7dc00b408001f7007d74801c0f333c008a080138701a658801e0d7d84001e887bb0001e08005cbc6e9f4801408024af0012d4804808593db0001e480160f33f00024081b6e90009d8801e63a16400120802f4b0006d880145ed02000220800b8d6a45a4804e080d8cd000b408066544af400780803c5b0110dc80140c5c2c002a6bdf88000a1bc6840072,
  0x99e24801180800469006228830e5ec15400060801d7b01108080164199dc00d40800e4b0015348040081d71f000d74800208019b5000b18800a24570c000208835ed000070802a080246702458c802231b3d800980862669000028801e08001b70ca06c800401c9d4000806e78c0016661ab8001a046514004e99f718000c08001a30348a080fa0801ea10e00c4801e082daf70000f0803c08008ef001ba8801444b33002340808ff900407880c408013810010e0826c0809ebd00165881ba0800d550126548060028fa400a242a3b0000810000299c6d408028065b500036085be4008c04d93c005a08020ab0346d880946ac6b000cc0832723000408801a24fc5c00b479d3bc0108050b1c00300800599081184800608005bf004d6080640de858002470ad900030080b6e30012f0804e080092f00a974803008350e10003e4800e081316f0004b88010,
  0x80059361e3548020085a1c900024480040a371c005a7e50e8008008647e1000188804c0291c000c008000ad088a40804408072d7000ce88126080079f23381c80c60802821079ea083ea067a1400ca34baf800120800d1f00417c80060774a8002a080179507911c8054080060d00c894807462c1a4006c0495f400782153bc025e0932bc90000208004080092b0020288018081b2d50000d880300800b7b003d6880486342480026080067901a48c807c022854001e4f804800740b3a100028081c8610016808026030454004008058f101b66c8006054ac8001e0838440054080199914b38c800206d540001c080346d03aba8801a0800dfd39c7c4800a0800bcb0531c080020827d8b0003ac801668409000de02c1e4006e0801e130033e8800a5e9b540014080001d0a6dcc801c150a5c00ce080d837000268809a3f675c00e4133cec034a,
  0x80dd5f00714c801a0808777001d20816c06cdc800d40800b650051a08130080150527c3c0800608000e307079480080803fad0005248046057d0800f205a50c01800872af90000ec8004c33cfc00124a7f18007a0800527635914800a78cd80003008002d70100e080201c3ba0000a083a0df000234800c411d1400120802ac50237f080320c22957000004803c075b1404721000029615b7080840801c2d0027a88006080c49900309c8002080098f18c608801202f88400480e836400541ca4ac007c080a04f00795c802a088cdf10000f0803c08089cf00ade8849e080006106bfc4801a143498006a080120d4060748014c6b2240046080048b003120802c0804e3d008fd8805408a47e9000020800c030758001803db3800066e2444010e093d7c5000010809a45d4dc007e080076100210080e4069498009c08007d312c600807408b4ebd00008880062a6bec001c,
  0x802c3901920c800e080c7a50001288058080031d01c188809e080044f28e37c814e080011b0800607020e81003c2e10b8000c080b465004770805a0800bb7083634807808122ab001efc801a08057890005c8801e08000b3047eb4805a2bd4280076081cd2300009c8108080042d48921c81ec396fb4022a106a00002e0800a5700414c8074080291100062c803a77842800420800fd903df8c8044080015100bd1c801208025bd03c848803419eff0000208028df0281fc80828d8898002606785c00600800a99002f5c81ea5f3478006004bfd800440802c1700d780802424f1d800a2080035b00bd748084080139d21250480640803b89018354808a9eb650003008041ab0106b0805c080010d0255f880708f76d8005025e3980052080e56700027c80a88a5d84006008008db3b8cbc833e080068300987880ae51163c00d208007450463288046024c6c000c0804b3b000a44801a06f4f0008e,
  0x80277700f0148004080107b009e4c800e080017b014bf08046090816d0000248002080002519f0a0800c1af8b8000c080116301c67080940ce268000203d6b400ae06b4e8001608065fb0174e4804a080008b096188805808089450005b8806008005bf0b323880b6080819b007b34803604f5e0007e874cf4025c08004bd024fb48008085a1ed000184803c080592100fc2c80c6031df801300298c801b29d0334017208004c72a7e3080a2080019906abe48014021854003c0993181000014805e6318f00006080094d05d1ec803e0c8b48004c01f3500096080072701848c8038085a89500002c803008035650006c4801c080210d01acac800e7707200022028554003e0fc9e000ae330d7c00240a63c4017e64f08003d40e70380042026e0c0006070b380012081174f001264803c0816127000964801e4c20b00058075e40004e,
  0x952e6d00002080c0080598902c1a08078080035f178a90808208000a34259dc8014243e840048080108709be6c804c0813a57000a44807a06b87800580b73d80048082425f000d988062081bfe50002248016080188f0303188020620198029208010a300d49481522ef07001d8035e80000c92893800600807051000378800e0bb2bc004c080150b000f84806e0806b41010118800a03d1f4000c2d6cfc006822690c001e0800fa702bbe08024028f7801445ca1d000ba0803c0d007ea481060800ffb05511080aa20ac440028080066501f50c802a5aa458001808011a702dc78804a0803923011ffc8076023208000e0801c2b005a5c80220319f8006e0510d4000a0803841075c48812208001e71a92dc80fa080055114b920806e481c4c01244af7cc0276100002b21093082d008000ef08001512b8f9100020bfbdfb0000048046080010f080011501116100060800b8d01425c8020,
  0x9bf170007203d51400420800f7f03e668803a0800265022104806022155c0048080001374cc6480200800925001b8c8060d37a4c001e0b355a3000008801e021904006a080004307225880d802ff580260229c48007c0f7f500398080363507f64080942c9778004a08056ff0093a480365d9298002402e55000f6082d40f00026c802208025130083a080180800b6577fdf0805a08005ab00540c808c080007103f17c8028080139d13418480020800d8b001a90803c0800ffd065158800414d870004e08003cb03ebbc80020dcf1000a851fb60014a08013bb000d2481842efa0400a205b380003e7f4884007607cea80002094ef401d257c150001e09a254017408001a300d1ac81c408c29f300003480363b1158000a14db7c003257812000286552300018020fa0009e0a03840094080084101a7b4806e,
  0x4b3e4002c08134d7000d1c80d2072890000c0800e2700de08803c08002cf085a20809608006c534a4a4801208003350a6ed08034080003d826ab880140800e1d0660808034080028103b118802652466c019e052930000a036bf40062168ce80070775ed8011c0801933096520800c0375c8001e8fc80c000a6615480008080100f051128806a0c2964006c0800db70029ac8062bfe5c8000c9b2ea0010c08000c702104880029b3a14001c08017ff003534802608019fd004f0080820800bfb58cbfc80b60800061074770809007519000300804a450475d0803c0801b3b005f4880340800f95001c508024080804b002c88816808009ef0bc688800c08001f3504f00859609466ab00002c803407b5dc002c0803029029c2c804271f9b0001c2d47e800242aa050006008090af0048f08080b957b0006a07d46c000e021460000c084808003c,
  0x800d0319734c802c9ccaf400580802333001a7c82f65aee18032403220000f003eaa000100801fe7005400800c080830b008b388102082166d00009c80143a600c004290240800464479e4002403c99c002c10400c00e208259e7000168804e01f4f400aa920eb800040803833000510802a0909e40014d346d400040800a61022ecc80066fce400032cb37040036ccd55000461edfa4003605e878002a0818c2300084c801e0813561003828805408000bf054b40811a080556701674c80f838ddfc004c056d84003c12930c010408003d1005ca4805810d61c035c0806ef90005748010291aec00ae46fc20007836bd30005a43050c00d801fac400720b6b080056080204d004d548006393c1000060800a3101488480360261c8004c080016151f720811a0824ec500020480c0,
  0xe4494049c080061131c82482a8080c4f10007e48084080011b00f184801008000f108005db00f955000c08018d70035348036080027701b2588018080178d000c1880d252ef9c0084c52b3c00320800515019e38804608094e1000b04800e0320600030080006b0323008006080063d49ff1c804008003551f84a480240e6b44000c088c21500003c804a080247d023a808030080085d012ce080a6080328d0142ec800c0802e7f01476c8008080e2ab002c44809617fc80007c0800a4902b8a881220451ac0042c2354000dc3f8e0800b6080032b0763cc800a080044900caf880fe0801b0518b72c804c0a82dc014a0800a930eef2080ae080098908a81c80c80800119033584807608231bf00013880260802f830010cc80340801e8f0c3624807408060ad01197480fc0800c91002e5481081f9acc00b43b93e4003a08003291c279880263deab4014258ac88001210000478d6864805a375960000e0803db50036f48004,
  0x805a11000350800c07c9e800121d9ca4000c080015d0177dc805410498c001c08003590053f4801a080a8b5006b6880280d00c8004a080b26d0002d48028080949f000ccc80300804eaf0209f4803c081ebbf00102c8032223d78007c08023c900a080809c08005ab034008804499f4400042115bc4004039cd14015ec0b90002b6080017f70052484880800a5729f9cc805a1e4990003a081e769000384800c099ed5500000c802a0215d0001a080062350fbf480168e2750006c0800907084eb8801816a3b80018a04328000c0800269c5b5c08012040c8c000c4d5ddc00141cbac40096501770006cbb94d80082090ce400140802be707302480240802acd00e054802208001a50098a0800ea19404003406c60c00542c6664001a0b344000c608115a900023c801c3a866c001204d17800500800745004e2880de,
  0xda1b58002c08011e7100b40801e08004498b00dc800c35c4bc0054031b44002e2e34b800300800b2d3f3ac88012203dfc00480806305000264801e63907800b608305b90001e480b208458e10000a88150b0c508000e65e02406d807780c00240800ac101974480160803263004ae8803809bb880036b7b76400240810c4b0001ac802e8d3eb8009e88e1340064081e137000114804208004630ada60801803ad7000440910cb700002880340800b1b008640801408001e70810f8800c127400000a08000fb0a61c480061663e0000e080329f00950c803a1280d000266b254c002208005e71ac7c0808a0adb8c000208471b9000068801008009f70026e8801408093b50006e08016080020900992480321576d00030a7c8d001ea08023f304554c80360802a7300cab08210081e33500009084a6b64fd4007008028f7000edc802c0cde7c001e,
  0x80607900039c80480801efd003bf480080805b670012a4807605e6c800d4117b80003067c460000a02eeb400200800b93005dc485ac080042d0062a480760801f0d0918a8811012cb9800100809c2f0008e8806c08006853fc93080240258a8003c1596f00030082483b0010b0800c5c84e8001a1073a40040088651900002480120800dab0017a080140dc688008a02ce34002a08001df009bb0802808019310010808032b5ec2c006a10ced801044762400040080352d00f0c0800cda8b78006c136a70001a42968c0064080003d04131c804266f8d0002408159cb0007f8800e365e04001ea3aad000240800053080006b5743d9009043a7c802680800a31001ab8828405cb100190080080501deb0804a2f495c014a5d9cc8006434f56000c26cd0fc0030044944005e0800d3f0087c0801e74823c0036,
  0x8014b1275d38826a0801cf300632c80480801d410023cc804cb666c400140800b512ec37c8046b96a18000208023c900103480160419580012080d4ab005904804e0803d3f011418802c125120005808b10c5000030800808026ef031e20802808001f74b681080141c950800403fa8780008081247900342880165b0d34007e080067f00b31080081c4d20003436283800900442f80060047dd8002a0866c3700009c818806848c00305b24540076167da8004a07def40060080002f0800377063d95003a080019906e5e083921925540316be55700060080004f2d9d5080069dbb94003c080266f016bcc8012083ec930005e8809e0800419044cb4803008e30c0006080061f00dc4080104fcc200018081b8bf0003f0808a14d83400141f20c400640a094bb00000c800808001cd76415c816008008f920ee24800202ba68007808089f5006718803a,
  0x55e4980068023128000608006114a04348046067f20004e501174000e021c08001c052cb0008601b43400fa08036e307d070800e08001f70095d4811e0800751002a7887082af9a800d8080001311f238800205a1b4002ad79e00000609d9040030080080f00446c802808000a30646d4809008004cf003b94800608035170099d880020950a0f0000148012080038f01c5108028080049d09a62080140800d031e9058801601f7ac001403578c00580800bcf04bda4800608001b7017f58803608013d901f7048038091108300001c8072066368007c08020b1010a70804201ade4002008004b10048bc800c028ebc00480800683002c84809a0801c450699308018080028700c5a0803c08005e70033d88096c00bc40038080015b087f7c80460812173004140801408010f3001ee8800c080006508001bb13f60100d208012b502248480523cb6280218208dd8037c048d50011c,
  0xb6294002818adac001e0800b57011bc880c635487c013403695c061c0807c4901272c800e0801cb7144230801608010f300210c80148fda7c003c03db1c0058080079f003f9c80240eba1c00060804c8d010a408068d698d00054082ad8001608019a922fac4802a08b66c3000018801e0a22ebf00000c805c09bc93700001c801008a96c001809ae3d300000c801a028730000a080127935442c80663cd9b0002a09b22ab00000c8074080535d0026d4809a081ff01000a80806831d690004019daf0003e0800805054694805a080587b00bf0080ae2502bc016cd03404014c0b035c01781dee6c03aa0800b1b9249d080280800aa95d4aa08014080b6630072c880242d5a1000040a594800180800359d664e8803e047ffc000a08002dd080038f0131e9001e08084ef00063c80260803f5900efe0806c092592d00002880120ae01c0004c7f9bc008a,
  0xed28c00a00801a11003fb4832408005577c45a48330080118d01260c804a080028d00aaa8804c0d97d00030080300100075080442921d8000a0800b4703339c80480a5d8c001a080052709d5108016081c1b7001464805008039af04c48c801e9db188009602308c003008043070004548054080335b00289c801c08198eb0003fc806e08009eb00bae080844cdbb8009c080263b029320806699019c000c09b27c002ea33aa00072bbb864003e01da80003c080052f0e1ea8801208038c90014848186d412d80148c6013802247dcb00027a1bbc04018208008cb011228800603f8ec00040800c1100435c800e35ed68000a0810fd9001134802a4dec50006e08000590c7d5c801e0b1a78009a025cd40042023d6000620d9d9c00069f9850009c102f0800280800e215d244880060800b9900927c8018098a840014,
  0x8002338c41a08048510dd0001c0810a2d000168801e01dcf40062080024108004d501d07900100518b8000653f4e40008080078d013e4c816805a47c013808000434d185480d068375400b61b229000ea96c4940082080161b0212b883320f4c240058080056500da3480024518a0002a03b4dc007810a9d400b2193578005a1a028c000c0836adb0004a48006081a53f001860803603021c0006080011501f428803c08000c7291f3080c03bd2d0006c486c78001e080363b001eb4802c4830ec0018080077301404480240803653000f2c804c080297500dc8c8072b852d000140f3a7800123182b4002805efbc00c8313ebc003c0d6294003c040afc00302882b40066030b48000a0800907063d8c802080362c001c083904001208001750fe44880200800a9f001d18800ac2e17c0020,
  0x25c600064080003508001c10aa7a900540977d000301112700002c9a094002e057f30000208040b1000a0c80880806d93004314803226693800b80ae4080300b5c728008008141c5001e08802e04947c002609173fb000020800c021658002e0ded1400540800593193d1c803c1e2a3c0036086f46d00006081580bab50045c0803c430034e8800a0806fe90064a4802a0801ca3000a508008083440004224c334002208009430651488002080003b080012504e9450004080094d1e797480421f5d380020469a78000a01cbb4000c49b87c001e08046e502eec08074101a08004e0800ad903d6ac802a0264f80454080002f08000e93f4ec1400e08003e538b5ac804c08f19f70000248074080154300109481b6075ba800d01b8e38005c0800359012fe080823bcfc400066dee7000240805441000828803008087a90104e8803c648c900008,
  0x8a357900002c82700800c2f30c77c813608000bf01c47080063a163400060801bef004d588032094444001e080078d25c80880120ca6fdd000004807808028c100083c806426bc4401be0807bb3000ce0812a092e44001a05f788005e021d74004e08003fd01680080260813c7b0001348018080303b001274801e1ba5e800be08011e7000cb4800812fafc0022080085d570618802627e434033c02e2ac008a03ece000f603e9ec018c0889dc0048080163d016eec8010080fb0f00017480182b80e40014dabf6400160801795004cc8801e08907af0000cc809c080024100873c801e08008cb0a4cb88036080f4850001448030269034004208005a702b3388024080016101db208038080092f01577080904020d003008bacb00010080036d0041d0800608002cf0d0cec804a0800779024730801008000e549daf080420800cfb0c3c6c80360b85c0009608013ff00159c801a,
  0x37a87000300812eef0002b0800cc0ad7800221987bc001a0823de9000460801c01f758000608000a3c226a480300a7982d00000c802a563b0800080800eed06a288806c08de00000cd419e8001c213270003c08000470a11a880a201c4ac000c05cba4000e60574000880805c5100aa70803c0800d13004fc880242f69d00036081111700123c807431bf8c0034c40a34014c08006b90ddf2480100800751100dc48138080394d00e034818608023f3069c0080e40801e71003318842608001b701283480260801a3518baa0801887b4d000243d9258002208001af01b96c8042080055d03d0e0801408266d10006b8801608002a11dc9ac805001bca4006a02f0280032034f3c0034023fdc002a0805189002fe880200215c800424f8bfc0030080033511b16c80061627e800280800f4d017898809212de1400640800049080005308e4f50068,
  0x80006daade7481320804813001d48800c080038f094b10808408087710004a88064080079d2eee40802a0809b95007254805495985c006e09b728001608023d5001fa48008248aa4007e094626300001080303ac810002e04fa1c02b806429c04ac0d262c0004133734001830ea9c000c080007103dd4c801e08000c5013920802c0816a5f000238802208121a5000144803208002c572b060802a0816ed90016e4800a08039a7005f28807a47c614003c027bcc002e080295d01a7308002080f4630001f4801c0823729000264809608003a100826880d202f07c001e08008adccbc28802a080023b013bb4802628d1e800340818ce3001c2080c80801931241a3080480802acd0599008042047cb4007208004630814b88028026c88001a09d0f400cc081a6ab0001fc80a210e56805c4356830004608004d5006a2c804e080094d0045a88020080011b17ab388012080ae050078ac802a,
  0x2cdd0011a08063c101d2fc814a080003b08002dd0ac7f900ee080b1b3000b7c81a6081495f0002c080940867d51000078805008001250160a8801c084e7090000c08038080203300aed0808808003010e1b40812e02855c02500800481d6db44819a0800b7b007750800608006fd003c8c801cbe86e40006080015b7446c0801268708400260838dcb000370803455bfa80110beb4a800061a0be4001e080116300a2808094083326f000048801a07b2cc001808006f7004f84811a08000830f49c0810c08058bd0211688060ab919800240fd3e0005a032dfc011a08001f308002b300d6c9001a097384007e08016c3004988805408189a100016083d6080067f01091481520801de1016e70801608001df466cd4804a080101f00e9908006081591300107c80be08001fdb77fc8807a08bc71700001c804c08009d9002e8c80960802089001230801a08003c7458414803014ea440006080005308006ad05e7b1000c0800f432dd9a88064080017b03db308002,
  0x801c2d077e8c807e08005fb0046e08014080017f0ab778802e08005bf1e1734801e08008510785a080140802681003188801c080009508000bf027f0100780848533000390800654f774000808c8a0b00003480460804067000918800608193df000174801a08092a10019b88028080361107d0e8807e0800f0b0201848030089732700006c801a16c5f800640800043045780804e08005a7007bb48002d70120003a08007f7002f7c802a08218dd00031880606bc628011a03081c02280fdaf40122036050000408002f50369d8803e08120d70021ac8082100002b2b2ca880440800f6b1977808048198250000a3f933c021c17021400ae080a6c900b508800e08010e70255a48028080050b217d94801a2d64b8005808006fd002448804440b5f000184cae400004643c08007e3455ac004408002f508ec7c803008017d50011e480760800c910354d8801408011a5001b40802a087636900010480120800955010208800c,
  0x80080f002f6880780809b77002c688052080051503a494802a119970003e0814def0000d480247f9694000408006f7007f5c802c085b39100002c80280800665007cbc8290081c4630006ac800a0f2a1805822fe32c000e0ab151b00000880f60801813286e7c801c080006d03acbc8062080015b080017b1614810046080001d19cb8480360801979000fa880080805d5b00201880240b1d10006610a234007608051710003d88038087c1d500006880880800de70025f8800c0800cb5015120804201bb4c0090080bdbb0033b480441985fc0012096faa10000108004080539f000d088024c4164000e608062090006bc80062dc0c8002e08032f3004ca4802a08005cf0dabf881823631e402b80622cc003a264690003e02c98c006a080049d0c3780803c0800f07035c28804403ad80048c080271700149880640802327000720800c086e14300004880180848c4f000108800e0801ab1051584800c38162c0004,
  0x28570001c080047f05cb9880720901f41000054804a8815600022080028d00ae0c804e0684c000a208070ed007464830234aba8000c249ca000724a70ec0070080be5d0003fc80320870dbf00002880ea080d117002c0c80be080358d002838811c08b1ded000070800a081447f00015c8018080013d22578c80142d3dfc007009da640012180000d3a5e40801a080f47f00016c80886fac140038081222f000d84809426562c00144d818c002e022f20001408230a700008880a6167ed40044c8b54400dc67f8b4003e0342b003400358b000480806f9d002be0803614a684007acf56c0001c5a3c18004a02215c00a217f8f0024a0800f595e5a748122080116f24c9f88004039510001e080021d00c6b480300a34fc100000c8020086fd400060826a8f0002a88004080120d3ba36080320802777002a64805e080009703a1408014,
  0x800b653fc8f4800608010a3000e8880122324640038070c64001c01ce8400260801f75001e50803a08020c510f56c801808009710c465c807a0804229004ca880460800067a96eb4801a08011d70309f8800c1000029d7e18080a608027b3011154800c0800047035fac801e042720008a097949700000c80720800f170e287880501d663800960d99c400a663735002580800aed0941a083360daa0c002a08003350065a080080802a6b04ae70801c04e708002a0800b5d1c17548078321c0c000e08013d91a3708800a02b5cc002c01e00401260800f590cdd00821c4457f800120b2994008e0800e3526c838801a080011b98611480061316980010080d1e3005b6880140815cb9000500801e04c25c001c080276d0128c480d41356dc014407319c02ac0bfa1c002e05f058002cd9b2b000d60428640078080026b0780fc802a0844200008,
  0x8000a701e3c0806c08003375947388072080006b17f5bc80f20c052000dc083fe800380800923002af880280800241011058808c2dff50003a0a3b04300000c80600801c8b11ed7c80620805c0b000428803408000b3054b1081226a9dcc00220801a3f0f72a880060e58cc00360801b83007a70805c5a76e80012080041b006104807c06b9c40170080078b007f94802817b4ac0116080b2ff00020082f80260d0017c1949680124080035b031bf08012082c94700006c800e09c4d000061e344c004017d564002001b0d4004608003138b96f880740800a930032508048a76cc000787faab00034687b8801760855bfd00002c8082080d2110002e8801808233fb000108803c0802a130030f080240a9ed8000e08007bb0ffbd4800608005f3004b208016080554f012f8480625aeb70010801af2002820241b401720800d692363b881280800dc70094e8818a,
  0x6a40b8001808001c906262880200807d8f000208800c2c4290000a0800059065154806208007cd02b22880580575e800a208005d101613480d4439f1c001208031430041c880ea08003550aa8cc805e231cd8001808248b90002e8803e13294400640865dd700005481680807ea70026c482e80800c5b095f3481dc0801df503c4b480040803f3b000714806008000df919374807e080350900589880020a09b400125a36b00078080069d0087a08036084975d00039480a0080065b039024806e08032f3002f1880040455d0005c08066b900057880960377e401200cbce40070080028d0da0ac801e08007db151e908032711934005804d0dc00ea080026501a35881f40a0fc000060b80a9700000480280b2074006808010a3033d3c802808061c90049bc8006808ae800aa0801d3900296c81f80802db3027f2c8138080378d0048d4802808008e9021924805a08021c100108080060800d1f049c8c805a,
  0x24ac8000440827283000b18804e377dc400220802a65002ce880026200ec006c08015292a64f480660d8ad0008801b12006b60cb5fa10000048034142224000e0802bcd0056b0805a05b6dc00126c2f9800160800a5700183c801240c9680002080eac5006ae4809a0807eeb000ab08002080253103479c805408039dd016d5c8028532be400ea50b5c0005401b8e80012080220f04b654803602b068006208699f700016c80300813b0b0000dc803408005ab00420c8026083d8ef000050800408016690012d8802c0471b0006008134c3002590802e0314ac002a0803b530160e0800c08004e1002e3880b40b7360010a08054f7003584804e08002f9048a908042090c1e300002c805a06bf1801a20e571c00a20c2490006c08016190812888344080006708000831e7e7101680805a3b004cc0803c118e9800402cbb48001e132864001a08002230292b88010,
  0x9751bd00002480f008000a70b6c1c80260536b000fa071b74030e080cb63000d60819c080cdbb002b6880aa080df73001984806a080ea6d004ec081080870f33000030806e330944001c034b6c00320801709000f38800a080010d39f81c80022337e00024080290302ebf8803408076690002108014081a7710004e880d00802abb0275888054080013313e60080a81beaf00050d666d00012080023b74002c801808de51d000044802231bc78000c15d920000e17d24400461d1dc800686cbf48002407b3200202087bec50000848258097a9bb00002483204431d400780c90d40046080062b23bad080361121ac001408006df2a4d4480060802f450755b0804c0803dab00df3880320800fd921b57c80040801fbb004884801a3fc458005aa1653c00a00293ac0056080101f01bd78809a3009fc001e080041b251748801a080006105623480300800a9700842c809a,
  0x8029210006f8803a5af30c00140802acd00c01c8036347b700024080011b080085f01182900ac1c3e90000c081169f0007988036082ce3f0009b480020800a1300237880b408001bb009ce0801e0800233018b1480360500f80012168ee4003a080143307242080620571e4004030db9c023a868a880102032ab401862ca858004801c6f800485d7788036608061ff00089480aa06e218008a032ac4002e9e0418003c08007270415b0801407ac78000c09bb90001e08b1ff10000148066080399b009158802408383f90000e080d2080026908002e3008a95001e0800233591e0080180805399002bf080c40800071093a98801a087df210000948012080065300ebd0804c0800eb7128898821e0f1b1c000c0d1b4c00100800f0b3c25748002c675a0004e080012540ed84804601b888000609a7ac001408241430003a4806c0803ec500860c80160800e570352808012,
  0x8006110136c880264e55dc000a1bb538003603f1a4001e0800905005f7080020803f650008cc802208aefc5000018802c082d80900043080460801591009e64801e0804f63000888801e0807441004e54801e0804135007ef080301b3a5000183ed24000920a8854017208010fd04e9a8820c1e0da003f6028084001615d5d800660800bf503cc3c801e0800119014b80804e02f09400120ebec0003ca6f1e800480de7380020084c561000068803cae1900007602207400302206ec0014032e6c00b4b2f57400100801ebb02007c803808008410eb67c801e5987d800340800ac16b6310800203b4740018080f7790004b480366bfb9000d00959700080032b10016c080e0450011e882000801cc90150c8804c08001cd04ca4080a808e77001b808b476f00008080220b00c4002a06dbd801ac0801655002e70812c,
  0x801bd907dbc08018080044304e130804008002d7007f5080440805deb001658801612a20c0104083f743000284803008001bb080031d00c9f5000408001b70147848024048a440048080a4c50001d48008080183500aa14805e025e4800681a049800822a3bdc00b00e7de402e20800b030080508012080046913018c837266d3b800a6112a7c0006080143b014b50801e08017e1005934807416068400840af7cc00240201c40048080217d08294c800c965cb400ca0800dd5041c40801214930400380801ae30050cc800a08006b903b1d8800c882c00008008000ef0521008010080067f0043e0804e27822c00060df218001891fe18010264698c03142a820403361e799001f208002f901e5848060080017f07e92c8024080571300409c800a0800c9d73c350804e1f998c009608000bf052308804a08005a73c7b8c80d208003d708e870801208001df01cbec800a,
  0x18b574001e0802c59071af0802c0803991000658804c08019a90161a0802008002770077608064080043f00caf88030d5175801080800d2b15b0288062080015d021a84800407dd24004e0807e61005e8080069b32bc00ba08001af02c40080c62ef68c018208002e300a0d0801808001370800337052ac10124071fb800720c49a402fc08fe435000034803c0803929001da481cc080118d159b4c8012080127d01a6588026080181d08f894804801c0fc001c0800cf143089c8020081cfb50006a4801e080083f06876880220814053000c54801e028ba8001e1698cc0024bafe64002c080213500cc44801eb13c40009a065bd400180800d1f08e6ec81740d8eac00ec72edf402920800647015f4882220bb7dc0008027e14001c1beacc00320802e03004448802203405c002c8dfcbc00fa08004d508007cd004ea9001408057050076108040080059316539080300271500158,
  0x800c070026708062452c8c01ba6b9a18017a0837187000054802c080263f00128c802e0800ffd0143d080de02970c011a01cce001c808001670832b0825e44b0a4008686c228002408050ef011cc0805a0800805010304801208009e3002428800a448e84001a0801693002360806608006492427dc80b20801edd02835080d204515c004a04952800300801df90010b880040801e7102547080380505a000480800dab020db080a608000ad023034800e0803bcb000e78803c901b5000e203252c000c080022300a26c8002022e5000342e162800380af6b800303574a800400d3818000808254c90000c880a0080095500f43880aa1b99140570bbe94400be0802737000dc880029c91dc001c21498c007ea66320008c01c718001e0803e330274dc80100800eb904629c803c0800511031a7c80240825e8500012c80140800af1016774801c,
  0x80ce7b00481c8004185c340068080091d09f7948054080238300594480be08013df0010b084da0a2c02500000c82ca0a60380024121aa0000e09636400400800a1f062b2c8038085ec0300005c801e125fd8002a0805a950054ec800a0800683051450801e0800ed50026ac805c0800bdd0024d4801208020b900f5c880a2081ded300019c801e1b8ba800068566040034080010108004eb0136150050a0ac44003c0808dcb00238c82da08001cda9030880020808ff90007648084080083f001afc803a0808f53001ea8803e080050b0078c4804c030c3c00bc08000710cdcdc800a0809f430014e8803e08002dd037244839c080006703788c814a080312d017690804c0425b800300815aeb0002b8800208079f700aab48004b5559400260f69200006081d13100027480281ab95c000c08000530c5634806217dc2800102a7b48004ecb2c8c0050080bb3d00250c80346a8e64008662c3f80034,
  0x2b56800480b5fb8003408000a30392d08006143604007a080570003a06f86400960440100128080214906cc80804e07636402260812f97002e9880c808119e10009b8802408001a5a324c080041904e8002010d978001c03d140000c081a543001ea880081d48080084080163908e3d080300802c77002330801cc1a0e8000e0b7fec00062799d0003a080393d001c2c80aa9cb138011e24db6c00240809b77000fb48032023d2000340599b801f208003b9523974827e08110410001a8832a0801eef02710c804808d34c003608020ff000c68805e092fa6300000c802008000e30d594480167c2960008a6e508c00080bfbbe7000004800a080236300f828803688aa6c00060326700024084e9d90002b880b40800551015480800845a630006a08000adb64ec4801408011270164b4800a08007cf002fa08060080069d2bd160801a,
  0x80038f061f2c803e3fff68003008021730029d8809c0800bcf11e0d08022081a9d50011c4801e084d3e7000090815208009239e215480c00804b1f00145481de080128f00d2f0808008b722900007081a8080dc75000420804805bfb000d2085e84005a0868a550001c880080276b8007018cca80054440b2000b689128c00a008001390800295042c85001e080008b019a28809e081e92f00098c80240802b3300358c80289aa81400060800eb900769880861a4d6c00127a0c4800480dc9a8009c08560e30000a081c0080215b0a12e081220800185080031d00f39500d8086193d00005c808a059cc8004205192c000c1a028400d6080023b5454f0809670ed8c02121816c000180755f0001608000470efa248066477078000c3a8f00002c08019db00c84880102923080054b264a00246082cc4d0001a480ea0800059080019103ee81005098342001260801e7103f6948096,
  0x1ba4c800042d69c00006080009508004e102417500240802c350044dc802482b75c008a082209100063080ae29ed6403e608be61500002880660d63dc021008010e7045a2480220251b80014213d7000640803ff1006138807428ad2000ca08007cd02387480f20df74800067ffc24003608010f31da8508042080a3ff0039bc8012080094f0070888010c6c468000608003350065f48048106a0400060803109007b00805401dd48001e06b07c0066080055700a8f0806001c89000365f58e4004a08003b9037310c2320ed5940068039e6c003062d71c00d008017b918fdbc85720ed6380018084fe4f000278802808003a1030e288060080009d054a08801e08000e90193748062323788000a081177f001c8c8012c23d000014062b88002a30d724004808011c3018dac800603a138007660a9440072080013d01d118805a,
  0x80dc9d000234801a580a600012080158f00bbcc805808015970c4a04802a17368800480800b51001c68800e127844000c08001250fd64c807c10203c0222081dae3000078809e08048ef00d7a4805a2c59b800280811be10032b881ce080005308000a3611e45011c08005fb01501c82ce08085e10003a8813e0a1e8c003e080013701c030800a0801c8107bd14802404bef4003c0800dd3075b1c803e025580000405b458002408007574c5bd0800819c5a000480956f0003a08092ab0022a4800202e56800fc072f20005a0268dc0082080029500eb9880b6c99d4c0082087125d00004880c20677fc00a208011a5470f90803c08000bf610c8880aca246200092080013709e9848040082ac7d0008f480d4b2d894008208000470800503084b1100682096c000a208002571bb0fc81720a8408002c0ba1c0012c0249e80004080028d21de6080480800139044bb08044,
  0x80016f009ed4801c174e64006810000650fb33c80120216b0000a2acd440090a9a3c4006e08004cd08ca20848408000e317fa48800e0c68ca3000004803a080c5950001f880560a26ec00b408003cb0245fc802a08001b10c15208004227628003807b59800360f8744001001d2a40014165a6c00a0058aac016a223960007e080137b0014e4807c0279b4006052491c0002080946300a028800c03a4f000160597e4001805925c002a080000d1f04a0806660c57c00260800751241d78811ab5cd3c03ee08002f900e118801e080051700d92c806008035ef00584480420801c730712c8803e685cdc005805382c00660808a6d0009c080484b49b00032cbd904001c08111b30000e480f20805675016a9080e40200180064080023309a8608024080f001001038804810002570129a8800e4f185400767aebc000f6,
  0x80247f002524804008ee240006080021d008448807e08003290d6164806c7ee40c0002579b30000c080358d0004288070080354100073880e03547b802c22818a40026380f380012080010f01e1f4806602bbf8001008012b30033a8800c0800ac10342608002036a6c001608056ff0170108006081e83300065480800805a9d0031fc8088085b6d30001ec822208005172b683081d003779000f4037788000c01a310003208012c1002594801228db180124080009d2ac7e080fc08011630046988014080008b044e0080964ca1d4001208002810f36b0805207557c00080800d85003584805a0d7848000c0823a71000310802e0223d400b4080085d00a05c812804f8a4014822611c005008001b108001e702160500b408152b7000f74805a1eabb0002e18eb1400420800e0909e4f0805608002bd02fecc8052080da3f00462080300f6cc0002c0803c1f00fba88006,
  0x8001b1080050900d1a10030080b93b000480800895fc9000361ecf7c00462c5518004208038210431ac805c0809b9f00a7fc8016814bf0003808045d902e36080184fc7b000f632f4c400340800d210019ec80140a4a340070243fe4003005d5c40080080116344726c809669a208014208001e7080024105db0500666ada78062c6316a0000454a8780002035df4005a080008b080081502a3a100160800e350020f480245193e4003201bfe8000408314350000c080023c9044004e080014b0800175140fe1001208063e90042a4804e126f20000608021fb002164800a01cbc0004e08001bb025824800c080252708562c80720cec280002053e1c003a0805f11003450805c08001ebc5564880a008019b5001ab8807802aaf800620c8254009c0dd49400280804fb7000b1c8086080adf3004070802e0800d6900852c802628c1a803dc08002a500d89081ee,
  0xb213fc000a01e49800aa0852d6b000074800609c93800ba9034cc001e08003730f29188046080018d93132c808a080093511b8a880de5c60ac015eb08ba00216080f563002f5c834e080f19300269880e4236110000408032cb00e3b8803e080003d0406548004464244002a01eff0001208005274e309c804208a1b25000018801277affc005a1ea830003c0806e9f0010c8803851bea800d22f069c004808bf881000014803a028860001a02e394002e0800dbd1d3df0800c08010f11616e8804208f5bc005a0b9580000c0814d0b00034880a8080b03f0011b8801a36961c00460804b65004ed880a8080037700b778801216a01c0048080077915836480c0a8d44c000608000430421088062054fac000422fe54008c30793400820800107016ce0806e080036d0194b480460ac038008c083785b0001a0816e08007b5012f1481d2,
  0x981d64000c08263cf000124804e080236b057a28816e0804679016784843203a1c8000605a16c0082081653d000228803c176df000200800f67028e108034080d70b00013880f207cd14000a0956d15000030801808003b9078de0801408051c1015598801022e438006e0801085003ecc807c080001708000b5551275001e02cef800b00b583ff000008800a08052970063fc804e02c208002ababcf4005643c58800cc019ea0005422e56800340800e7d5a4470800c080a0210001f88102080bf5f0005dc80260800c95128d58817e08004ff228d8c82100801b4f0288248342be0998004e41e95c004e08002f508eb30804a08003f10096a4800a0cc138001403b5400006089f4a500002c80c408567790001d480081bca7c000a0800cb9009f788002d9c4240082080353300468080080800cb5004e50802a0d312c004610c7d000bc080510d013e288006080ec5d00136c8078,
  0x113ec4005eb586d8004e08005f3a53d8c803c11967c03a47845040064080686b00ebec806208012b500214080301fe460015c0803a1f0005688150143eb80042080011b2b4ecc8004080013308001a5063f6d00aa080368f019378802e08006bb004074803e0e903000161db50c004e0800dab0034c8802408003d7009cc08032062e3400a605817001800a5b1000145927c8008e082a6400180801bd7001404801e7da72000183391b0000e0805c8900c1e4808a0800dfd00208080940800d13147a388336091e9c0138a5d4dc0014080181d11e06480240800b2d0085b4803408020ab00fb048018086ee270001148092180000508000718b7951401c080741b005ec881c80802d8906d608804210773c01680a63ec002a73d220001a0804799000754803677b540003c8393680012080078b003b74808a080344504c39080222394e4002608007b531d800802a,
  0x800a21022cb8805a08001b10416548310b15484001404651c0024cdabf40096080035f02f1e881b60c260c00d805b17400cc08006bb62986c80180817c57000b3c80e2cdcdd0007257d92c006c081b9170000b4803208005150985d08040072d500006080045d1443e4803c0801aad102174800c080067f00d68c80aa083190f0000e0803404f788007e08076c300c6fc825a464228001208010790254a480220293a000380806e95004f10815c14546802442473500104080029504c55880520801b910ca5e48020140d44001208017f500226080be084ed9900003c800808007eb9989ec808408180410000dc80521357c8001a0800083030f7480102e32b4001e080025f01bc788054037e9000a40801c45002a388012080006510e17c801612c73800140e0c5000060cdc7c002e0b39b8000608010a30b313c804e1291e001fe15e9940020,
  0x803f7d002e788042080014b080032b01c4bd005459f194001c0800713002dcc809e0d833800340806949011fa0802a04a28c00300a9ab3300000c8006080fa51000720802408596c50002b8801a0801b5500097480b469724c008a034498003608018430040ac802e7dfd6000ea080a06100090c8182080110b004e68802a080011901edac80300ae73400400800373075d7480de08007cf004488815e0858c6300005c80c40802c6901820481680803a0300cf6c837802e86c00140808af5000dc4801eba2050002a08173e3000b2c800439ec1c001a813760000c0800a9900d5f8800c08039e5000c10804202fbac005e0689d000f6080148d000bf4803e97152800348899e0005608000b5051964800a1672e0002c2b95e8003a0805a4d00318c80380f9ff4009a0800e5d117cf0806008003a1022ef0800e1306540030c1078c003a08000671d0e8080240800fad152bf88038,
  0x32de34001e08001c907153880620588f400300858140004080365900152480260c5ad0013e080074f010a8480102bd9f400540800a57be6a34802c18eaf400a6080e423000138805008001a50ccd1880520a98e4001208007e10300008066080051503267c8008080018d08005c900e285002208039a7005ee0801277accc00ae080009d048ea080364e0204024e1f908801d8081731b000168801208058ab005bd480c008000e342f0cc8014a53df4001c197d0c00320494c000ae0800f7f08da0c81480354e4000237f1f0000608360e50000a48046911808000256ef64005e08017ff06715880380b63780078628dd800540818b650000b08042080025f2fc254804608001c101932080c00801a69179be0809ca328b801649b5b20002e080035974ed34801e08003ad08003fd00c0a901ca0564f400e20403b00224792ff802802765580020,
  0xe5b700036081d82700041c806473c53c001e100002f053880805c38fa6800781adf88001e01efdc00360801e3d01d990801015aef0005c08003050bfc688034080677900027082064c58bc004e080183b083c98801808008690029c8800408019fd0e7b7080328e5e74007e6a39f0009c0823e9100129880dc121ec001f49f3c880082080305b02d12c801e08108c10029b88054080094300cc3080c208023a7000cac8016080163d006540805408349af0003d8800e1284c4001664e6f0000802aa4000420802db30043ac80580801f0f000a5c8024080fe41005454800e9edf88006032e2380010ace22801220800d8b0025ac8046080abaf0005b8800e08030d700ad14808208027d10a0a88806008057af0029e8800e080085f023a7c800408003e502d5c4804808010210230ac81f4032be404f20801597002d28804e081ecbf0000c4800c080835300026c8064080014b9a0bb4800c,
  0x4a52e4000e0b3b300034080007f080035502e0990008033308002e02c7b4005a08000e9197208808c080189b015410800a08016d3009cfc8038142e44002e026d90007a02f20c000a204a08010a14c9b4000c0800cbb09964c8130216f3c039605d6f0008c0802c39000508800c02006000543441880022080a29b00051c8038176fcc0084033d24013e080a1c50004c0815419a59800020800e7d002b0c8036443c3800a008620b90001388062437e24006c21d41400360845b170001a08010080004308000b511e2c100361c75a4002608d3d27000088802808ddc8001e0841bc00b00efd3400a0080addb004104800608000d345f45080620800bfb1ecf34800c05368402a4049ee40258633e0401560bc31000d8d037a000ea206fc40060080683f000f24801a080d77b000368807e08001f332f9248036,
  0xa8842000061689c4005a1fbee000040818ba7000cd880ba01bc240018080051b1df6f4806209a280b000010811a08049b50005a4810c0802b33002ed480d8727f74006e1b615800dc08077030011a0807a08016190e162c80280800b5700e40c8066447b70000808009f70147808058464190005c08008ad0eb3e880040803d97065f70801e08002331d87f4806c08006df2b9a048020326a4c00780801bc5002c0c803c08a693100001c812a0800e276e3400800608bb745000024807e0808ac7000288824c1e6060003e153ea4006008004c11c2514803608032b700846880240802239029db080780800067953a8080280801a2f0595b08368bfc1a000e208003137ac36481561475d000320b02ac00360806faf0011608058080023300bd908098334540004208005cb01142c8030080017f0d00b4800678d0f0001eb8e3ec00420803b590007d0800a080612d0187a480980800bf50090348010,
  0x848944017401fc3400a21b1918005208003297339ec803208019930010d083ee0800581044ebc805c4e4cf40006dc49b000040800c95016ed8801208003770048e4802c08006b918c394805e0800bc301e9f0800c0800c5f03b448809008007e10039488078080193300799882ee9eff7c004a02e0d8000a08014e3005b7480385665fc00400805d190019ec803c0221f4002410b534004a0802fa50120a0806641143c003036a33c0024021e8c01146444d401fc18ceac010407112c02020800a130036c08002041a5c004c08154d3000654800c2059bc002008057ef003524803608079910003e08054080384b0010588042081f039000de48010305eec006227767000281d5e00004808005fb00a530803808000430d9d00823a0809bb70004c480fa076ea8003c0800bf5808860800e08011ab004cac803c0800125080015d0a77d5003008062db0079c48066,
  0x94400c00060802fb3000c80804e0800883b63e6c802808005bf24ac148018080023308700c805a08045e3000390801a080136d0f03dc80100a2c840054082016d000084818623dca800ea24c834001408099c700052c802e03b19000062145fc0018080832900ed9c800608006490a9938801ad35be4000c08030cb021a048010081c9c900045c80a208064c90104288080b4f268002e3c94ec01d60800949925d50802408041ef00b518805a12064c005808011f50030e4801a080120d024d3080a04bfab0001a0811129000f14809a080003508004b105cf8900cc0fd1d002000848f0009408004fd010ed8800c08010210075308018080214f002ac0808c080156b0e7d4880420802a65000dfc800a01ca70001208003f1004ee4804a0802149002c08803c081df990001a0805a0804789000e5c80520802c8704d658801aa696cc0046080141b0062e8818602dec400c80378ac00c010c8bc0024,
  0x2924800660802e570031cc804608083b900b88080020816af9001a748096060d3000e20eb6a4031808011ab2c0e4480560800685cba290808408009a901dd088046080149900119480800800a9388a22480d20837b1f0002c8827c8c6480002ec3b1e4004e46717800320800cf101ced48054088c4eb00010c806c0807efb000604803c08138ef003584802a0805c7d000388800a3063b4000c051e4c004e080804700033080c834c780002e0804111010e0c81fa18f370006408029c3000af883960b4ccc000208000e3d390188006087c2610000dc80400437dc00420800493008ef8802c0e8690002e08009490510cc802c086e7a900002c813e0806085000b608082b4b10c006c51a734002a27b7f0000c08013ed03ade880720802c2305d4a4807a04628000123ca84c009608010690010f08010080340f014670801a08002a5020ecc835a08000df08000e904cd99026e234a7400e0,
  0x431e7c00ee0ae510003c0241f8008c08001a52c2400800a2aa31400d42c2424040c095454000e0802fe7001d90803409a61e5000018801208000bf44df9c8026031fd800b808012790053588054c4b360005005f08000240a9890d000008804c0ad520004808000430a803082c440ed68005c0802e03003170800c080029300635880540800d0132f750807802ff20007e0800841010a3c80580800bc301d5bc805618cd28002808000d302fe98804840459800200bfed800c009dc1800301f92b802fe080008b08000e5b4d435012808026c9005e3c80360800e350f0fb080280800e4b0186c0800c080130d005988801408003c7003e808064080033724e2f8806e0838c33000104801801addc004008017f30018e480061616a001c208001f702726482a2081d479000128806a026ab400184b4404001808574eb00011480123b2e0000120803635009c6c8002,
  0x8018d100716480120800137024810803602e05c001eccf13800500c10d8004e552ca401c00b4a14028484faac017808012c12b3af480200804ded00137c8006035fc8004602378400660800097022470800803b900002e0c60b40018080013904f1ac801e0805c0f00811880920c01f403700800293080095f00609d0026027908001008017b303da588014081023b0012e08054081246d0004e8800c0803145004d608042300aac001c080357d03990c802008000f1080055d016ea500340c504c00d4448ec4048c58bfd400227aa7f8004208001c9008664800601dc88008a080659300147c80120803d03005550801e0839f07000384800e157798004e6bfc3c009c08030c70009dc800c08011d10048948084282dcc02da02ca9000b00800d13001df0804608009050046bc8002080013dc54040800a408f6c000e080012501f37080047679e8000e,
  0x8fcccb000060802a080359b00240c801a0805d95024fb8802a080015d080046302228d002e14ce08000208888ad0000dc8028081443500128480a40800b9300a0ac8088609f3c0014080005908005cf0549d5003408020c5005d3c80060818749000420800609598bd00000c800e088a21b00006880040514b0002a080001f2760fc80120d2b580092a158ac00ac0802fc3001be480264751f000ca021e1c006c2dbed400c804111c01da0800083053e40800c080244310c1488046ab4e54004e08001157dd00080600800f0d042b40808c10f3e8009a080a7fb00d9d48236066ba8007e08004450258ac80d208132cb001408803a5a3414001e2b36680026076cdc0034080b9990028a4801a08002ab8ea1d080288db400001a0802dc7006b1480ba08108d90005c881c20927ac0186089b3f3000028800a080602f005064800e08092ad00c6688010081196b000258800e30ec3c0082080010d00f0488012,
  0x818683000114802a0c964800682ea968007e03dc7c0018067e7400fa08020ef02335880c20800b99005f9c839a30ba000006080058f0f95c48014082b199000064800c080b2d3003d4c806c0456dc00048d56dc003209f234d0000108022080e1bf00045c80ce44ad70005e08916f70000cc80020f0410006408bf38003c631230006608041ef03bf1c803805785400600800a7f08430480a003ed6c0116025348037608017770014c4810e08053ff0096608216080016701704c800628dbc800381becc800360800ce500239c802a052af800280805243003138804a21419c005402b49c000c053b24002815005400680b84403000004801c9895d400622f6908003c100001308000e53a0e8100220827e8d0003e48042078438002c2f7fe0006c02c3d80318080546b00ee58856803fbe8001e083166300009c8036,
  0x1019c4001e038d18001e08000b3034884806808023270010e4803608004eb0086e0802484e31800d87eaa38004608003cb0641ac800e080370304388080060b1dcc00040ecc04000c08000e901244480368d5ad8003c0800f4f006b70801808000a3080019910c44100ba080630502657482520806c190009a8803606393c000208067370003588046084ddbb00015c81b6aade40003c08014990e3748806e8286bc02100b296c028e0801bf70e10b0800608007c32c8e7c800403176400120800a490202988002080026b01665480b80800065080025f04d94d0054080183700098480140acec4002e155f88003e094b27900001480cc0901513000034804e1cb23800ee080036d080037300d1c5016a080349d003308801c08010690099c080e008125f5002200800408011a103a4e880240800a39013710806c0802f83007b7880140801145002e70803408842e9000048801e080002b080064705bd05001802445c01e208348530001b8808e,
  0x806781020b00805e16c404003c1b5d540032080a2bb000fb880ca09a6f6f00000c804a0847f5f0001c081f8080179b006430804c08023b100f588804a080a37b00db7c804c080189b013284801a08005cb00749880120800c2f983534800a08546850002a0803008031ed000b40804e0444540470080c51d003b0c80101af5a4002a080395b0005d08098198e20000a080011b08003df02334d00360f3060000e0283c4003406e52c00080801bbf00182c80100830767000684802c0800c250bcb3c801c94e1d400840800be9001b24808008001f7b7064c802806fb940002209380001e24d714005a0808c81001210806a074d54002a08000c705c7d880149ac54000183fdab000580801073012d2082543c6508002a08012412b8af4811808066310025bc81a433da4c019a23ff78014219da6c010408041cb04415c8084621794001c0807973000e34800608ffa00006,
  0x8002ef163c60806a0455dc005408016d301403480240800ce30dd79c803c0804dcf02c9948032080067f080e008084025738019c080721100114080260809395006e8c80300a087c00160af93800ae0825efb000144805684206000cc0803d3700042880e401f780042a080353b016af480200630ec015608005d119a8408024080555100b968802208004191dc484800c0801709052d4c808a26b398000608119cb00225c801e080110b0165c0801420cc0800be08011050017dc8032034528000408014bd17ded0801e13cb9c008a080123135dae0806202e87c004008006fb1d1ef4800c362fc400380804109006194809a080139f2e4220813a084bec00180801421000df4808208012fd139d88803809f238000a045b04006e08011c50121a8802408091330030b08256080052700a9a4805601aae80046119b2c00f06ec1b40078083d62d00033c801a080011b18ccf88054,
  0x80510b0004148006c6aa580056080bff300355480a80801a210012f480a2038368012a562974002408034c9001bfc800c0800047160134803c1694640120084294d0002f4858805916c001a08027af0021e8800c0800529b3738080b401a138008208011e7008cc480d808015cd02d06c8014d64adc003608010af0293908012080f5c001e23a050004808181a900106080240804c570005188090080c96b0018e8800a155754005c0803bff001604800408146e90009e480660801fb50016f880261b3b14009c0aa5e4002e031128002c109e200040440220001408003350075388018103118007607f31400660801feb03b310800208024cb0021148046416e80002c760198007c01af100098080100f004c00806ab9805c016a3b3e4800de0800377042fc4842a022d58004a057dfc001c08011d13ca11c804e08025970c8fa08020,
  0x800a61056bd4800606e2f800e0080480b006788812659602c014a03de580016080b051005f6480cc03f2ac00140cd4cd300000480120815da90009f8802e20136c007e4779c0001808003c7166a108098a11260005e18228c0030080142f059b2c8026bf56a8001c08018df001d4080c8083cb0002a1f19540028080a87d0060cc813a02711803fc27062000cc08000bf035588809a90cdd4001a1bcb200156080c3250064648162238fd000040800115a52a48800e025bf4002e67c110001a081015900121c802e4b7da000180800f4300303080061326e4001e08000e910f6f8808408002870127e0807e08069e301c10480360cebc8008c08006830057a0802e08e520b000054806e09e5353000008811204ddfc0012080046914b0e0803001b0c0009c0800f0b063048800808021b5001b388094080014b0800223087ff10066080ac8b0002048078,
  0x80e56d000b2c80ae7a45c8006008001e77b38d8808e0801ec700422480ba3e1d0800200800a619d037880121250cc003c080032b005c5c805a08001f700bf3880823e9214007a08011ab021a70802a0800641021e24804c08006fb0285cc804a08001610112f0800c08104990014f8800a35e9ec006208002e303fee0826e8883b403aa091090000c175bc8000a08000bf8163e4800601ebb8005a0800137167394803e080030500609880423c9f1c00041300a4003e0800053152f00805e048054000c020db4004807ad9c012008003df212d848012080125f000d6880020802969000adc808a08012fd00dbe0802408005d10033e8801006baa8003ca47540000808005090217708036085e387000254803c08125e7000134800608063c50011c08100081994b0000c0801229a084001e0800b1100bb2080443615c804782796a8003213a5b4006a31da3000ae,
  0x8085cd008ebc82521679400086259c9c012422e5ac001208024850006d8805c08002818a3590801e080004f08002c5114d4d008a0386c0023a03310c009a09394801e6040f4400200800265010f5480780802543012494803611c930003a080015d0151a4801e021d80001e5f8104003001e5dc004a2794f0009a239ba400021cb6c800fc027fe0006c08004b100368880641c8180003cc94848002c09338b500001083fa08089b900042c80120800b230080e88062152ecc00ac08001bb0b4b7c80f008000c73b7fcc81ce08000c102970080d808020e70209d0802c08219bb000478800696d86400540376c4001055038c007a5f27b00040087c9c1000030801a5838c4000c90ef2c0052059dc0001408009f507e0f8801e0806d250003f4808a3a9ec8000a08002cf0086dc806e08179fb000c6880520800da300150c8038,
  0x78810c0056080145908998080a608062830038f4833c081d8690012b4812c200f3400c2086227b000260800c4bbaf800360803d7900040c804833ca0c00a80800aab26158c803608016eb001f1080fc274198002e0800449008214805c0c49c71000004810c559d1c0102080e4b50001388006080089b00cb94807e4b2ee0000e08052bb009a0c80b80800b992cf3ac80020800b7b002d50801608038cf070dc48062080116f0051e08022c369fc00380802bf303abc481c2418d18040e08005cf0055cc80a024c66c000e0842c310000b0803ccb0eb800fa08005ad0041f480480809ce300366c811c4546ac000a026268001e0822a1d000144800c0800ceb0537b48008692c0c001008067bd000da4800e0801ecb001468804c0800ffd0d899080300800035074250802a5a91d400cc4313340036417a6800080800b11356c18800a02f5bc0020a95f94004e18f7b8000a,
  0x8020ed000da0809c0800241028c1880880800a630bc2c880181147f800440800a49054fa0800c0807edf007208801e0c5636d000004804608371a10001808038080059f02fe90805208a6dd5000024802a03652800260802abb000574801e0833551000070805a04037c001608001b1009c30808a080065b2d852c8060081cab700051c8048080002b167d6c805a081b28013408005290034708072230c0c00a210158802042f260003fc08007550101a8803a080059f003b948006095fc2b00001880143df1e0000423d4680054080071f1b20708020158950006a0237e4001e08029750d12e080c0077160004e080079f017c64805a03813000ea08b83db00002480082216440012285d4800960800359142c24803c54608c005405c57c00aea245a0002e08000c11b0924810e080366100082880380808ac1003f98807208101f5003f948004080061f07140c8014080260f00914c80dc,
  0x61058001c08002d70086a0805632afbc002808037df00a40480962f059800260800e8f210f4c801e080a99300d150805a194d2c012c0801d8900128c826201aa6003f245e344006008053e900527c80488d29e40028080309101d9ac800e08002bd005380800a053bbc003c029ed40030080aabf002a0c803c08008050c0f54800c0bfdb4000610000950d72f880300678d8003c080202d06c1e0800e080011501a9cc813608014cb00db4880200957c80082ad676c004a0e78c0005208005b3392b8c8014119b1c003608086170079e88072080aac5006ca480ea020c9000280809d9f00018080121b22a400d208008e917095880260f81f4000420552400080806aa3000ba4807808062ad0014148018080ce65002c84801077f4fc003208003370214d081fc0827f710001f883a817aaf800741b1e80008e02223c00c605aac800bc,
  0x8004cd00c43880a808006472cf358800e0809e8700016c8060072c04001218b6a8000a08002650cbb148032087635500002082b60804ed70006e48128083b07700037c80ea0228b001360ddb5c00060817fdd0029e8801a0e7a840006bab1e800940820ce300009080020809cd90018c480360800269037400809c1ce7d8000c080049d0e25108094080f7e7000bb8804a08004ff003844801e0355d8003609e564004602a3c0005c08031db0135388016080b0050006fc8008083edd100006480ac02dd2c000c09d3bc000e084da130001c080540800ab5004c58803004f4980094081916900111080680818d73000340805a0a5cf4003c9d9d8400ac0800b03004f8c822e080179f00996082ba07be4400de08002f50800565004bb1029e0816b170012e4802408003f500879c8042080016102b3f8804208043a9016b84800e07bfb8007c080298300d170801e0a7c84d00000c8032080014b022c70800c,
  0x82b4e7000b9480620804193003ec0801e0806e1500f92c800c08001eb99e1bc804e318590003008003552a53f08094080139f0032b881b20808699001c4c82b808005cb28348480602b667c00b40285bc0010080132d002cc480362b8fc0001808002873f4890807eaeb1b400060825ce1000078803e0c901f50000048094080034701101c80320808ff900140080544d3ae8001cb37120005a02d414005c068444004608002dd080035b0179b900380926fad00002880280800f5b0080e8805a08ccb3b00003c80328d1c100070c54c3000320800359153e44854408056b1007404805408025930cecf4806c0801e4d0668c48002121a00000a096ebf900000c8054246b94000203df4000640805a2f00034880140800295027b50803016c49000048bcb78014a080048100e9948032080bdef0004308102173f2c0012588db800b80404b8019808003f5003c78807208000c5054d14804e,
  0xe53f8004a01f754008208003f500a0208128080432500b3b0800c0db0280028080098900fa98805c56087000220829bcd000bac800e11b51000ee080028330186c8080080022d0201bc816008005ad023eec8026cbde18013c51915000e03628f000f6030c2c007608009d900a9088044629e90010808000a306ee408004235008005c0800083080010f03f701003a082d7c700041480a208002c50c38e880120800251251e2c8098046f3c001e080067f03b21880186f07180088808e780162166dac0072080a65d0049b0805a01b2ac023c086974b0000dc809608000a30180888160a80498006006568800b00831ead0001a88040080007108000fb0a7a190002086b71d0001cc8012081d66b0000b0804008003d1080041b006a51005601aad400be080058f00409880cc092bb0003004a79000800800427060050800c3a91980012cfa6c400600800a67001d448028,
  0x77577c003c088155700003c8078080189b0049d4800e08061090034b880040800c5b0158d0804208000ef080046902b74d0054089e501000054801a598f10001205c0b4000c0801d950007fc801208079cf0172d0802802f8e0007e224a6c006615376800980b6ed8023208035d50014f48078080144d03426c811c0485b401c803cafc0028080030100bfac802c0800b2d01718c804640276801405741180004080023304ed50803c080028301cc9880c6081b9e30006cc800e080c3d3006a3080227fe18c0098321a040058058f14000c08002bd08005a7008a0d002c091ccf300001c801e0812c77000e20802e08000a72dd23c80200b81e4000a0801cf307d1308008080002b0800049101da100ee8178e400200808641000d84814a0837a210000508508068ee0002c08004eb003758800a080078b02918480660800493014f58806c080143b1a98508020080062f0c95508012080434f005e0c80160bcd000024,
  0x7f3fc006c08001a50f6e1480c601da80013c33bbf801803cf73802d2084b8b900044c803c085bec001c6457ec0036080098f010cf8802a08000c5080010d06603d002423ae4c0020080092500217c808e02a9f0022a081dfa5000844809006553c001c08002410800823007f4500860c5818004248c664002a0800d87176d40804c17f1180092080047f00b7bc801e29ed68001c080094f0ac05080960800f250020ac803e4656380004044fa000fc074a18008a080d6ed0030548056080346302624880240800653004a60808a0800133080025100ca4d007e1c073000be0d074c000e07ccd8002e080139d00fd8c802408001f70076d4802608001cf058d388130081afbf0000d8810408b09fb000020801edaf2fc0046080078d05d76880600803b21000b5880fc04bd2002a294520c00d24d99180022048d44006e14a718023a03b7c40034,
  0x800a1302cd5080480e4e8000040801fd3012eb88038080169f017458801809eab800220c43a400f60806157000468809c48369000b40801f4b012e5880200eca38008a12652400c612cb3802dc0815f230007d084180808af1000e40801a089c04d000044800a080246700eaa880140804e9502fab08022080201100075c805c7d69b400280db90c000c0800ce30019ec80620755f8007c08000bf08000c70cd8310036080170f007e84800ed48fb8003c08085a90026f08064082ec2d0001c880021b760c006c08008bd0156ac800a0801c8102adf88020524c08003c540f4000a009bd0001b608006850fa2cc81b6080008901c278829c0448d000420932169000034801008000d301f194801208027b30345788032080373f00109480243556dc00c403c29400540a5a74001408074b1005c2c8006077e4800340563d00080080017b7d72b0803456d4080032,
  0x800419004a8080069e3474003c01ca9c0018581a040048080a5c5004b14802803b484001208007c902d678802c0599f000667a122c000a0800d2d004ef0807408029830ce01880280811c77001428800c0803b8904824080966da10c001415913400300800a571453fc8012080ebdf00050880ba08038e3000cac800a0800277296fa08060080020b007260800ecdad1400122026600058080017f49a9d0806e04feac02d442503404aa08016af000eb8801ebc303400420a7e380038080933d0001b880480801253003088804c02550000480237300002a00ae4005a02bdc8008aa5a4ec002808002d709bfdc803c556e3c005a08aede1000078803e0800c074c8acc800a080b087003bb88006064fec005a08e31ef00004880320800fa30c9db4800604934800100809cd7006c488014081a60010802a3700096080013d08003fd00b8f500ea,
  0x61d7580004080684b01980080180800a99010b908078080011501db208066376824000e027b980018021ba80052080040f02c0c48084080820700165c800808079b1000e24801c08009710037d4804808269f9000ec4802c0a5a6c00420a6a1800460801ab902754c803208080230003e8800a052e54000e08060f50010e88024080015b0361008070080dae900042080420801ad7003f6c800e080170f2c758080160800c25621a5c80e6056b78002e6665ac004e024c90000c7d110800120803b23002ab4803804411c000a0800d3f004770801a08030ef076c648064080006d2b61dc80320967d0003a08a721900006c805a081a9c9001098811abb0f44006e0801549054cb880280800ae700fe88800c77bad000660800ef90eebfc8126080ddc50036a8834e087621d0000cc825e08002f50ab720806e08009ef52b2b48046092fb800200813ef1000158801c198480002003cf400060,
  0xc840c0014125594000669b818002e1c6254009ed0195000e2080f1b7004e3c80d222dd4800bc96aa90005256181c001208028130739f8807a10e304005a080a87d00c380801c0805fe700a6f8801a08012970464b4823a0935a9100002081260800c610013648030080024100b91480340a158c02b401e56c01140d0304010e5727e0000a080c2530084e480120324a8002a08001a3080083f00d41d004e29d828007804849800180802b6900c22880a20808819001434803c78444c0006080002b08b290805002e270000c570548001e0805a17000d4c8010080103d001074800208017c9000cf8800408e5f7b00003080060866ca900012c80182b074c008a35d4e00020080002f05702080061db12c0078080142f09e7dc800a033810006202518c00e208039a70017588074085ec0d0000a083ba08039ef0009dc82e208007c305ec288030,
  0x800d13115334802e08153b9000870800e08033d3004c6c8028080028d033204806e1580080076120594007aab5a98004c2b0c50002612f0c40042080add1001fa08004647a18000e037c040070abdbe400126fae48001a083df1500037c8010029904003608000b5017148802a0383c4002a080014b04ee1080c0080031d013c508030271650004e08061ff01b2c4801215bb5001080807ead0003608012100000d12474c80c2250bc800280802f5701def880749c7e800070026ee000420800905027fe480c808006531830ac8244080199700147c80f20800a9300e42082021647b4002408019a912ca8c801204c8300038152cc0003008003f1080041b0051210060080029500f7a0802e0819db300171c806c0800611017f94806c08006d952fb0c80960e1d9801e00fbec800320801fd3000adc803a051ed000200f0b9000164a75340024,
  0x8069f70018908008a520c0000c0efba8007c0838b6f0001508006080007f07c554801208008150b898080d4080d4690007788010080017f0716888002080045d02a1c4800a08008832eede080e60d80bc001e08001a500df28803c0838a0004c019e48002c2de1700048080f871000520801208ddf4004608008710059d080780a3b00016a08003770bf6ec8478266bec009c08001b7012edc80300801f5100327c802a08014a1006ab0803c080274d001ff8804208002f908fe44804a07ce4000be31629c012804ba64000c068f0c008e08103db0006c0800e35e00c005208016d9003c00805c0800139143258801c08003370dbe708020081c1ad0002b08048080003508004430895410042080010d0434cc80342b7a6c0062225d30001c08013930b4be8802402fcd0000808029e9004000800677c134008e0804e0500697881da479bec002c744d9403f60801df9038420802a,
  0x801e1703e258800608008692a6d24808a124298001edc6bac002840821c00020834a8700014881081485f8000c99ff20007c066bb800083460280046086e01500002480a208152650021788398080028709abb881ea08159970001ec80065be1680002080064101351c8076080143300cfa8804808004eb2aff18803e0800acf674b4c807c0fe64c00c2080157d061040803c08005810031b8807603d2fc006808044ab00065c80b2080015151d2a880b4080019108001af0f4441006c0800a97a0db3880140815295000140801c080f82d0001c8801ed397dc0014080ed8b004acc8024daeba4014403a78406d85e7e3c00280da5d4000c080448f003d5c802a01ab3800ae080042705c2d4800e0e7170000c0800a7b019288801808136330008f8809c31e0b0002808000e30da5e0807e080a2af00e40c8048085a17f000084807e1953d8000c2000005d51e008012080236300072c8006,
  0x82440001a044c9c00240ba0e5b00000480420328c0000412565800360526ec002a08ab241000078803e080234500272c80ca32d7f8002407b660014c249e68036c33cd10001e0801d2100790c802e080295d0e3478801202f13c001208000a702be308002089878900002c804246e5a8004056bb1800da08302c00ac01b39c000608001b1032c1080ba07a3f4004a027aa8000a08005db0117e4804805dad4007206696000360823641000e7c803c08000a303a89c803e0806e030067c08058080a94300495080f608002ef03222c80140800ceb01097c809c08000a727f86c803a0809167001530804208001611d22e480c613d640011a080b5870004d480ba0325c803ec080bcff00034081a803b490000e08020b102c2b4802a0800d69001e8080060809497001b44801208602db000110801808001b102be2080a60522cc00480218f40026,
  0x8007ed0894b48030083b89f00003c805a07eb580002020b0400d0080236b00576c815c05e65c005a0800c0b096b58801401e3a0002a0805e4900053c80ae27ed70003a080008b30027c8044082141f0003348070080ac7f00411c811a08a3c85000060813e080079f00ed0c806e080121f00279880060801aa701489481260854f710002f080a80800277037460801202365c031225134800360806571003a9480540801459000f1c8012059f600034089e26d000018804e020634008a0815cb9000a988024080262900df80803808150f100041080640804d6b0061f88062153184002208007cf02de40806c0800107035ef8818608002956edb4c80e0083d7e7000074802e0c06c000320801bd70872bc805a080bf4d000cf880b208178790028ec80f20800d8d0069a0803c08004eb01efc88012212044044e080040f0106f8805c7afa10003aae07a4006c0803b7b0176ac800202aee000301addc00040,
  0x1052a8049e0801d8913a7f4805208006d30043c88012080038f00f12c802c06802c001e0800425003da08006095efc0016080015b36a5788014080046919bd00800ad2302400260813dcf00032080642688d800360805afb000534801208015650897a88030036858000c59d510002408085630004f880242b26c00062046c9c00160292b0001207283400020413c8001c0800577003a5080660801367000edc804a080af33001bb080de782c2401a206fd500144d2f1f8005c08080bd004610801008008cb33c1b0805a0a05b40012023d78002404a7f004280f29c000f46422580002367b34005808009850020f4809e081c11d00110880160801db70009848002bd6148006405be30004401e088001608024af000aa4801e08010a300240080140805b4b0021b88060080032b61212881380a3fc51000008828c080059faf0cb08012,
  0x3e5e3c0354080033b97b15c80083176ec002a0800167010b8080124aaf34009a0805e85022ff8819a080138103b26c80520b99d0002c1f7d280028080161303895880b6105ff40012080dcb5003158807e0800061080065b03d06d001e159da00010451140000e7199fc00ae08001610804c88024635c000018081590007c080302305e4b8806609c30c001e039e100060080005903219080180a2960019867e810001a17c04400420327380328080360507c1e880f8080020b00836880fc081259f0043c082bc4375c800260800191050e9c802808000fb016b8480804f43e4002a2a104800040b49f000080547c0000a019e84006008e8b67000024801a029ca800a601d6dc001808001990de36c810e2f96a000140800a67003c58805808072c700e418803833b70800249e54500358d76d600134,
  0x817c17000228802c25f820003408006850383b8801802aa6800180804f190188b880da080004f05210c8046080022d0972488036082b6930009e48006080051b0032a0802a0800a7b0072b4806e818c90003a080276b00e6dc80140a119400048d2184000608238b50003c0803608008710038dc80540806f8f00080485720802f7d00ae0880120808c7b001234801ca098b4002a0806c83002c88804e02cd24002465ce5c03da080056512a70080ca93a0a4001a08000e93fa838801e080518f00e4c4802a08001c913a9988018080c0d9002f188010080009d0800397082a29002008009250108c8800cd47200001e08057af00079c80109821dc004e06598800603aa4d80044cb92c0003a05643c00660806cfd013c808042ba7254000e08001c105126080460803cd10472a4809e080038b040ee8800c0801273151c008064080071f002b088032080adf300a72c801e62871800be080015108002e300f87d01c8,
  0x718aec001608037ab006ea0805c028838003008001d30e21a880b811305800240818a2b000690803e08044ad010454800c080114700275c801e033d0000a008016af020dc080061a11d4001e083857b000618807a08010c100421c8012080187f00f46080ac08007cd370c6880743c6ee0036a0a7ef5100000c806c08775d900003c801e080080500331880440800b2d3050b080183a5c80001ec6b714002e5bdb38009208001910462dc82400812d55000f64807c0800151048714802408038ff014d848072082ad1f00036080420801697001af480a41bb3b400060827be3000988801cd522b00072030ce400060826579000060800e01a92c004e0800139094b88810896f3c805dc6dfb200060661a20001e13d42c007c60258c00360800029306840802408010390021d8809c0e04c0003e0eeb2c001686c868000689a68400680cd13c0022,
  0x811449002fe8808408000b50b21a08092080ef27003fac801c547bcc001e397b18002c081df890000d080340800f530039488074081ae990000a080180801e4d003530802408000ef0795b8809006ce9801aa08014d52f038c826408033fd002e6480581cd34c01587be6ec01aa037f2800040800f2901f530801808052eb000600801ea67cc4000e086050b000068803408006cd4aea40801a08003d7022f9c8016080432704da60801a080ba25000314805a0b2f5800c008063eb002fa8805e1879ec01a43a416c0060080476f02bc8c800c0504e4000208024c501b388804c08000252d6900800c34ada800c008018e50fbcb880ae0801c4b03e99483240800f4700512482061039e800a2080047f00622c8006080a9bb000178802208025cf07692c800898411c004e0800257017678805402fd700012080026b01e67c80040835b69000054802cdb481c02260800bb7009c00816808001df08005b300ab310032,
  0x80fe93000120804e10000132f844c80a20800d2d3c7e008024080585b000588800e945c44003c0550cc00100805917017b5c801e08000b51b99d88054bf59200114bcad080020c61588003008041e700167883f4c659d0028e0800f25002cdc81020800c0b008a90803008001190240908084054078005c0b6890001c08a888003208199f90005fc806608065a101e698803608002872c737c801e0a52600024a40d68003c0d5aa00028113a3000a838000034a87c08014ac9d48002a082cd6d0000748042080004f08001a505c6c1004808010a308d7f08012392d4400cc09f17c0030080c0910005bc80e80818ad90002f4808c08001a316a48c80103c8ebc028208000f13edd3881a0080017b08006bb00e6a9000406bf40004208025e105b17c800e987d60001e550a84002e145f98036203f47c001802978c00163358380044040220007c,
  0x875424000e5d8af8000a752364001a083fa7300019080160801af3060b34808a084a1710002d080360801bd906164480960801c270085f88092080b0870001cc81620802b4b017150819e2a112c004808008a5045b3c81626fb2a003240804e170003088006080279d000b3c800a664128005a02487c00905c3094008408e80eb00003c80362c4ab000723cca8c00020bd62800160801127001e6c8048080083f00ab9c806029ef8c006e09aab00034081721b000108803c1a03700024080090510a53880d401f5e000120c23140064187bb4001e080004303b6e8800e080089b97f9ac830c08191c00b208004a301e9608030080006b08000832b3381000c08004bd017e0880126ae00c00420800c310234c08122080ef2f00085480b4080097163dd24806a080003b09b64080480803daf001b9080b6020114002208000c10171008006a80b1c004a080010702bd208040,
  0x80698300063080200800e570048d0802208162c70006b48032080086906900880be08c3f4030803127c001808052db000d9c802e080021d3af110807a10a1f4007e080059500b78080f40ac6f800080808189013ad880ca080637d0129248278080001d0aa044809617fd88001808011e70eced880280800dd30e9d7880180829c99000b28800c106ef000c808d480d000080803a01fdac00085febdc003a3b74680092081f2b5000994803005cdec008208000f1153300802a0a55c40158082989d000a94802e080003b40e060830834d2d0000a095c7c002608000df080038b011b31000c027e48004e081a11f0002ec811208016d902a8e8801a208bac017ed3a0b801fe081cb7300021c803608010fd2d024080320d999c001e080374f05fc208036080267b005e3c80b408002e7d3e754802a080004303d108801c0812ea7003b4080660800b1b023fdc80266f5bd800160b186400b4,
  0x8005b3080062f002f4500340613ec000808000d308003a901cc65000408007570055a480800a444400a81782d4003c77450c00040814ced000e7c801e0923935000018800e0be5440052048828002c080150500835080400802737000f308054080079f0906d8810a0804a5700181c811e09247e1000018810e35252401e0486324004208008290045d880a20ce6ac034e0811093000198805c07e860004e144d7c000608c558004e08248e3000784809c084617500003480160800481005208800e1c0d740012019e98004e2b889c003a0802051027408800e08011d110a98481ea0340c80056080152900419c807c1516a400263d0478001208001a501fa84800a2e28d0003c08002e7010f0880205ac5f8003412aad0003c1452780276893304004e080022da0f050802c08004090060e880460800779007674807406340c002a0803551003a908010,
  0x8026ef0087b4819e080061f11e7408420080429d0025808012080004f080009705c9650014080181d0009dc800c0825a650002bc801e0eb460004e396de4003c0805cf9000524802a18dc88003c02f300001e080029502b55c810219a6c0000482f4e8004208006fd455ea4805408b44cd00002480080819729000adc80540807fcd0011b4805a08001f32425a08010080001d08000e909d8010030048f6000320805e850056bc803c0808ce900070c8040d49934003e045c98001c11f970001e080443f027234806608004fd007cc880561702b4000c08ff36500005c80480806b9f00046c803a08005b300c24080381c229000063003bc00b4080403f000584801c05961c000c08001c905991c8018080f8ab0001ec801e08001f70399608072098a9a900000c800808006b90a97cc804e0a4328f0000108060080083308ea9088a009d730001008024af004ad080061534140006cc8e680020080529701d3188012,
  0x800be1158c54800a0370c800660876f1300005480aa080c76700062880161f16f40018599bd4005408004fd005bd480c83769fc002e08007cf006708803603e12400120808dcb0062e880a8067de80408451a28001406eaa0007004ed80003201af3c002a07f4a80006023f3c00b2a8f76800aa081eba70001e4802a0802209004e70800c0800a49717bf8806c9ce8c0018032fec000040fcb8800360801d89030504801e0d7d90009e08006df003ebc80c6086af210000588024080f0710008008076081742900018c8032081dff30003d0801208425bf00006480164f99200024495648002c08006ad10b340802a020264001c034704013208017a5275610801e08083dd006564801a0800da3002ce080822a906c001205992800140801319055cf08016351b7c0026c439b8002a080245f0009048088080008b08d1bc821c,
  0x1b363000e408000431dcce881c2165ef40140080268f0027ec8022080033549ce00803208007e1010f94805a0812ec5000e08804208848c00400463a4021659a16802c0080046906983880286b70180026215ad4005808bea990000548006081fd3f0001208008080009d0c3dd0809c080863f0020188016080048b0a143c8068080062330283c80181e3f7c0124082630300030c802c07558c01da6a0138009633d5ac000a0800301006f78802c0813bbf00178080f00800455019b2080340800277048708807808086cf0004f880128ac66c009608009593aad4882c60800bdd002eac818c1f4c240064080715d00069c800c150f54004e03ff78003e08113ef0009c4801208008ef1eab988006083b9bd0001fc808803e1fc000e2782000010080011508001a5026521000c5c2608002408005c901398080a20800095080022d13d3650002081d143000088802a0d7cd400220800151301b608002,
  0x39cf0003c01db680036080153d0b9ebc80aa061a6801ce2e5e14012c08020c500f0dc80de02e318001008004cf52156880240386a0001a080b1d30039bc802a080d559000338803408000b336d290804a0800713008a2c80100802fa500225c8050080006b03383c8046927510008a080183b001b3c807a0804c79001d9880d60800e210010bc802aa07c88001210536c003e080be07000208800a0420540030c1e05400780802395000cb4805a10e7b001880803161001540803c08002dd08c438817e080417b00f174812c020acc000c0801ca303a0a48042080001d08c2f8802603049c0024080402501f30c8064024c9c00780c516c0036080051549dfa08174200aa8000208001850e90ec803408fd1f30000248068080035501f79c8088080024100f11480088eeae4006001f64c000c0802add019d84804e6037a8006aa1208c00a40801c4502554c805e,
  0x44d01800320800de50c6bec8022a73d60001e080955700195c805a081d2fd000d508014028268001e26e19c00100800f0b00119480141085240084080184900264481aa0769e8039c08063000e40b0d88002208000e50924fc80240800049080006523aa150012083e3bf000288802a01b3b400360b5d5800080842dff00023880240800a39001f608034040308000e022c640012697a38001610dc9400240e6c9400300808ba300051c80a204ede0010ea417bc002022bd64000608051a30014988088c1d6e8008a08003ad00cb1c8212075c7000a217cef4008204ef78002c5b3190002a9e44cc003a0802135011838802a0b91540090cbda44001a080008b0407e0803408050a10003a881fe02084403320803e77003908803c080059f26f2a0802a08003738ae7ac8048239ef40028037c2c001e,
  0x801709007fb880cc08041f3000ef08016080079f88a514800e08057a1001378802e0801871061914800e080051b0043708034080016705d4f8803e08a590d00002c802806dd34003008001a306318c805c031eec008a0800e7100131080581ad4e002f00825bfd000a00811a02502401aa0205e800160803a6d052d6480180dbfcc01b22bc508002e0801bc509c03c80081a786c001c08001e701064480360803145000678808608008db00c0c480065800f0004008d06d5000030802a01e21c00cc026ff400e00806109003a7c80660f24b8005e350514001e04a5200060080011b0100e0802a08159cb001314809808323d70002cc80820800623016998806c081cc8100018080242ea898000cd0e4e00048077910003e08004636b071c80041e21e4000e083d687000070804c0838a0b000378800c081c50b0003c08078d89e10008c1825b8026e0f1a1c008a,
  0x80786d01241c8036089bf77000068870808002770070288144083815f0007a0800608049ab0004348072049db000040800a8b007e78802a080783d00045c802408028d500459c80480801e250c7c44801e080048101d58080660988bd500000c80242ccd9c0044080009744522c8010080a331004fbc8042ae09c0001488f5b8007208077e90186d4804201f4f0001c0826eaf0000a8800601d064004208012b51204f880025d5bac00e8493ca400920803dc100bdb080223e3f940500964414002e080005323b1d0803e2c06a400120802291001450804807e520000a08094e70008dc801a0804973036298802e08913090000248054c1a7540036080107b037e78808001f1080016511dac0024080566b00177c800c24b88c00020800e1d0029a880340800ce504b63080363bd0fc0014055fcc00465830b0004801dc4000121a472c003c080157f098a3c806e,
  0x5195780058080398b0462d8802047d03800780807879002fa880700835cf300004880121a01e4000c0802c81001164801e08010b10b0d00803c24e628001a06e27c006a080ae67000d80803608002816b7f548032098a2f7000010801608023f3035bec8044295da400220801b73019188806c080034706a0e0804e02ffac0050081b10f0001b4830c13736c03ea085cbe5000028800a590ed40044080364f04063480040293f40002080f4450001f080a00802da9000990803608007db006a74802a080122b001b308030080142f0a2cf08066084cc5500003c805c044fb4007608244d50003c0803603f99c0024158c7c000c08050c903beec800208000ad028e508010080146b0013b0802c080254b038a08801e080024101757c801008000fb08001b70df76500181d9d6c00420809c97004a888002080127d0037e4802808003a900d26c80bc08030a9022f248016080704f000750808c02435800d2080914f005e1c80a8,
  0x80091d00a47c801422519c008402d95c002803bdcc005008072f5001834807e0800161156e9080acc5581800bc07dd20000a080003b0800551061b0d001808022e501865481320800b29029478843a08348250006ac833619fc88001209c43400642e5294001a080138b001a7880045d1e9000301671f0001e0a1e14000c11820c005608006650b2030800c080002908004070ae1290016080055d008c7c8038241d74001e080aeb90001a0805208000ef11b05c802c3cbbdc000a08041e7016fb080540802be7000b88801a08007ed004f84801801a77c001031296c01ac5606a400425d2338004608045f5005634819e081afc50006c080b05adba0005e08004a3080069d00732d00120800e87525a8080180db1b0005608003df06f19481bc61900c036c08c68e70000148012113e70001008081b3000270803c0d2cd8001a08a64c008e08282d9000a688008,
  0x1a07c000960801949003e9483f60800a670080b8810acdb2fc004e080064900b218800a0802195000c3c8086080bdbb000c38801c0643200174080059500bf5880080801bf7022b28802a058fcc0006080351706609880547f18a0002a06a79c000635a5c0000a0c67140036081ae2700204080065a1b6c00500801d3f01e064803c0804c930300ac8004092fac00121319d0008a080115f009d44800808005ad00eaac80be08000a3043ef0801a4112bc003a6a4e6800080801a93007af8803008cc3800e80806f0d0048a8802a0803445025be4806608c6df1000018840e4bc4d402a60800c0b0d6560804a082441500032c8028021eac002c0800e753be414802e033d68001a08041bd02678c80d2044a70002808011a7017ca0808c081448000c04949000240800cb50071688024080101f0d5fe0803a0800af100a7c480aa09beedf0000088030080041b63fd588016,
  0x807b9b002a0080a854e31000480515a0001a867eb4001c08010910c413480360e5b1800300e8b48004e0802b2707b0e4801e080038b00a6b0800e05bb7c006c08015370066bc8138053c9c00583b9fac000c0802db30b42dc800803686c001c080082302ef74803c054444000e08001fd080065b0071190028c80058004e0effc400a815eea403da0806085000278807c0e1360017c72e88800160800af300873c801802361c006003dd4c0018080836f003c8480120802d3b0227e8805078b18800c6321c5c0004080199900165c80560802afb013948804835e02800960802ba500085480481240ac00460801f85055800800e085229100023c80720b3300003c08097490003388076798f9c005487804c004a0800329065120806001a1a0003008c6c001060a0fe4900000c8008081451b000b0c80520801279017b808060,
  0x85db8000e080a22f0005ec802ea17390007a02cd8c000a080018521106880020a6c6c000a080b999002070805a14691c001e1fbcc0002c08006ad21eba880400804fbb0129488066688bcc02d6060810005c0b52c800580803c17003138806207e55c008e068e9804da0800493019b3c80140805a0d000f5c8010080149f15257480184bc02400440800b8975d0b48022512550000808051a101d7a0804208039cd00199c800408075250066b4804808006a300ba3c803237a120000608002e30a0dd4802a0800be10bb64080c00808baf007b40803a080007102577c809e03859000302ab7700016080684b001914807219bd2000b00dc640048c080049379578883ba07e7e400100800fd30e1eac804a1a480000403cc48000141000301017708802e090bb8700005480020803605000a28801c0802f290a3a40801a13750c002208006170157c88024,
  0x8148130002f0800c174578012c08002b3006c40804606bcdc01fa08004c10035c081720c63cc00300809d9700093c80240acf52100000c80068dd3f8004808d0de100004880240230d0003e55265c001808011e700fd6c8054041584002e03cae000b0081785100014082c808000b307515080080800233078320806421de7800204ce30800060546f4003c0808ba90014ec8034080993100030c803c0807d77000384802a08027ef039d20805c080017f04037880281cb648003878020800120800d01069d54806404d34c004208008e9016458802c096ce00052080020b1348a480360803e29027450814408001516959e881bc087933700003080ce080227300188c80780809a61000de480064a6c98009a05e17c003e0ee9a800b439aee00126080058135f8c4833008053ab0002bc80aca27dc4000c199944000804cd8c0058080034700a5b4801e,
  0x9f627c003e036e980126b577a4001c080139f31ee4c800649aa780002080096b016fe480b880fed4001a080070907bd40801603e70c002408b950d00005480922748f800064ec6a400666138b000120809cfd001504801c081f8cd00009c802008024d701c3cc80a2057a90004202703400ea0a6148001609f83400ea0805b0f0015a880d40381d0005e08067450093cc81fa18d94000ca303e94002a56a528006c080003d080030105e0810138085764f0001b0801a0d195c00340800a31018624804208022a3038490803208000b3060514809a080db17000138800609dc59d00000c80aa05ac68000ccde920001c054978002c0838a8f0000d080947f9158000808017f302be6880a0589db8006608000ef01101c813a75548800180819afb0000b8802808002bd007db8812e223594011acc5f48006a080394d014a6c80c2,
  0x8444d700009083260bc32c000a29c070002c0b55f800a804976800b2080016f8f370c80480804513034a3480200805cc00300802c69000c04801604dd48003c788370003208067310019ac807c9e685c005608003710612b880cc17a8b00048771dc00048080016108005e700c3b10136080116304c8fc80080803cb500ac6c800c816b0c0094085cb1300012c807a14e780010008003476e1a80805a1b6894000e08016072bc8b080589b0a00001e08006a100927c801e080038f931548825a080189b000ecc8042069070000a49812c0032080a5c1008cf880160803ec90012fc82e8035ea4006e080028312dd008004080370300415880b0040288003c0804b6502ce6080060e6b5400040be2540038080044f031c04803c0802221000dac8052034c80006608000f101497c8018080276b01e9b48066080095f97d088821c0800515007080802008004096c464080a6,
  0xee6d800582a8868002008004930dcb6880ac081b6790002a08012080040fca326c805408009e305affc80300803fad000414805c24c8ec001008007550057e480120800359159fd8801e3c1fec007e08006d90e7f0080bc0800509003bf880460815bbd0001d480b00800ceb004bd4859a20e3a8008a08026690007e480120800b9327c730803408000e305a16880120f71f4002a0800df3001590808c02e3d80028080329f0061f8804868e9c8004e939c84000208000c7cecee88034080135d00a350803c077b08008a080016108002950988ed0002080134f001ac0803c02e2280004362dc00020dbb500000aae3f6c004e05d9f0002a080f4550003fc80180800f290bde1c801e080013300d950804e63fe940032092d67300001080c6080c8d500196481a20800d3d2fb14080360805ae5002484803c0801a21129894802a0804a0303be08807e08000650337d4805a082b6f9000078803602f2a4001e,
  0x19778c002a080352d01e398804e08031f70291dc807c08008ad4db65c833608012c100fdc8836c08004e14cb8a081e0211ce00110279380002406b038003c083479b0001c0802ac7a0ec0004080607900222c80080801db7006ae4807808179050000a480060500180064080010d04f7d0802008005957251508076b4e3dc00544711140026080013908001851dfc91001808102f50029c0802e080003d077664801802fa84000e0804c33022eb8802a02a4f400287ca13c009e09ccb7f000008800608008e901bc94809408008dbb12ba480240800c4117afe4812e5c31e0012608019db00f0c485d008712fd0001e480060801bd10051088010080079f0f3d388006080b053006144800e081320009029d980009a088fe0f00005480600800859061374800c01feb4000e3027e80024110d50000c02bd78000a08001670ff1d4804e08007f7016f08803004d9e80006080d535002b74801a,
  0x80092f21d27080ee0801f6700e994801a08016bd2796408018020a50005a1040cc0372083b6210006b8803a1afcc4002a080006d08000e30395d1002c0f7dd8004051cc48000c08002e31b77408014080c5c30010b880c613472c004c0800b3f01e6e480540882a770000248020080017f036a2480340802501011e5c806608008bd0034c8802c08d5ded000080805296b2d4002c022b1c002808003df15d404801a08003130800419015e0100340b4a380012022f74003c1d478c0048080586d02748c80c808002c506718c8070080008b1135ec8096080015b03e010846a082a0bf0000a48166073b3000e6112ba4001e08064930004e8804c036db0007a083b9fb00067c805e6302a00072080016f03dcbc8014080636d0006648022117f30000204393c00245f1e140058080148d015bc48024081929b000414804e03ab900030080008306b67080080865083000040802a2331740030,
  0x44e994007803afe4006a080002508002090f1951001802b6200006080014b209cac8048080078b1a4d1480260d90a8003c08019fd003ac0800c97601800340a5540001e080033d04281c801a08ae3610000508012025dcc000a0a0f68001e0802b6900a50c803e0801ef701d1a08012302f9c0042080035b4b677880280275b8059408000f105034080420803d730355748234b02c5c003e080062b012c3880cc08008a502cd40801608023d50017ac800208016d300ecb08010363630001a1781ec000a194e6800560801cc916bf5c801e29cd40002a4c53f4001e080dded00179080245518780010080c6b9000138802c833b3000040800b6f6179b88098a781d80004044730008608005b300927480340804e8b00252c808c01d9240054695404000a08003b900bf58805a0ac59c003c080079f0043d4807a08156bf002ff88012026adc002a,
  0x84ad003cc0803f7d0020c881020eeb4c0028080cf370016bc806c080055d0e7d1480b4080a355000edc8024092b3fb00000c81bc081eb230005948072afe960003c08000e5052f388008527d08000a101d3c000e08256b7000178801c10ad30001e0802507033834803e0800905085358801808901800041f5e40000608005d52ac8c480140807bb300ac848024080416b00863c801e143558010208008538c5f9480de03c358009c080015b101cb08180176050007808008710931a08046080b8b70007ec802c080085d018eb4806a04006800c8080d7b30079a8803a5c71ec005a019e90002a83f46c004e08001251a9340805008004d500e4a080421954fc001003e1e40012a34658006e0808413002fd4810e0692200264070bc80058083dfb700058880600800a7f027eb8807e08008f9c684e48030080058100e88c80565e48a0004c080004716f188837a,
  0x808843000280803c08ad89d000028800a08025ab0134ac80440820a9500013480040824a3d00006c800674a078005c13dc600034035b08003c081f3bb0000c0804e08001072bfb24801e0800b3f00e8f880c2080164f03edbc804c080034707d7e4803e0675b0004e12bbdc002201b4b0006c87e0e8002a0a275c006008000a7026304805a080016f07a2b0802a056fac00a80875fb300003c802008000c70800107108d85015002363c032208cda8f000078801e08004cf2de844800e40ba10002e0804a8100056481d0080066503269c80820fb850003808012c101d9c08036029c9c00425398f0001e03073c0022080d2fd0001b0801a08072cd013484801c080970f00bc94802a08002870744f080960ca38c002a79e93000d80800043080016193b46100062bfdc4002622cf58000c080092b942bf0802258e6e4007a080253d045d58800c0502600088080006502e8308110,
  0x32a6c007e08022870527e880062921f4002c10f3040004089e465000024804e08000c7080015b32280100c60801c4f025c14800608005d103217880f637e09c022e08001250107a0810808000c50800281065011006608008c300270c82480854ae100004c800a0807b8b00f7e0801809963000200800f0d33e89080220801b3b00cf9c8090027d5c007a0802273100e38808204137c00440f9dfc002808007c30182c4806e030560008208002f51e86f48038a6aa34005a08029d7032b78807e08818b1000044805e08002a12abc40800208294c7000514801ea93300000c540e18006408359dd0006608008080a6b5000af0805808033cb05d4208002098c90100001480a883c71c023408022ed00295c82aa08002cf25a19082302bd930002808035990418e0805607d3d40058080448302b7c4803e037348001c08011ab4d1e7080de08030fd0156e4805a0804bb5017160803c0800167058db8800808004a301fe38800c,
  0x80092fc5121882f4035210011e0d18bc00444f2f8c020808009250058748036882bd0004808003fd0862808012098e8550000248008080026500c36480360528e0000417ac48005403da70000c19e798000882973800284bc6d8003e080163304a87c805e08007cf014b80801a05e0f4001e392950004c075be80002080092b00c73c8016080002b0b18e880c208007130026548010080303700063c80b408054b301cfbc80381b6fd4051608012df016fa08258080de610009d080f6dbaf7c0006089986900006880586c292800020741c40010080264b00111c80180808d7900621c8036023c88004813990800302eaf88000c080050900438080840811a3d00076880320800175114f7480de9b16b800041540b0002a041154000c09460a500000c8008080539f00231480281e210c009e080008301ba88801e0801eef0422148004,
  0x814099001604803a08016970aaa0080200802875001640804808027350043708036080ea5f0004dc80460889ba50000488072080102b2e5c6c8026080013d011f08808208008f901359c806259cbc0002a62d02c00ae080159b0157308054163288005a76264400060801cb7001e0880c408002d70373208012080064901302c800c0871e9300003c804e1afb3800860800ed1008e84803a08020e7000e88808c06545000361e0a0c00c4036dbc01080806227020e5c84c808000df12354c805004c28c003c02093c00520807d4d0001e080202d746000240803b11000658803401d5b000140804e95003db8802a092d8c5000044802e08001070f6c788098080099b006f688016099b7c00080af0b400ca08021e500b598800c080157f0099008030086340300006080600802ce102cca0800c0887a4500007880ae04d7cc006c080008b0548dc80de0800e8f0011e8809e0800c0b00708480f00800959004c0c8042,
  0x732fc000c0c537c001a0802ee7003778803c08028d50462d080180800c77090d408004080ab190001c8801a448ffc00a80802fe70176cc80420828a47000070802a0800f43660a94801c02c46c04ce65e8780002080349702cf24800c0e9c5c00060800abd003fa0800c036808003606d61c000480fc04000ca9a22c0032021a48002a041ef4003a50cdf0007208030a901b0cc802c081005100045480a2080205f0951508018488060009a0800e5900f45c800608420fb000120849808003b9016e90806e4e7f6400120800be100173080600a50d000ba08006410d84dc801e48170000540805507011c08802404141000840b78779000008801e01ee8400121e8c78000abf4ec400180801693001a1c800e0818efb0001788016080060dd823f480200763dc00300426bc00180c17af7000004805408008270020d48010824d0c0008,
  0x8002e793db2c802a0a576dd00000880466244ec004808001f3013be4800808019fd000b448082101448001e080002b212de4808c08266e3000434807008031a9069eac80380a468c008494ea6400ac0ff594001e080008b028998825408004e110ba30820a082e8b900023c80120800e5d001f1880406d2138003008001670120d88008080025f051b0880228726dc0060d10de4000e08007bb0036688022663dbc002cb5efac00be080685d011eb080300800059080008927d8f1004e080021d336024800608002c5010908804403d3c000c401a3b80054b4d1d000da49e814018401e5f400480803121047f7c801e08003cb2e6d28809808263150000b88048140b780018028dd80064094950002a0800db7030bc4850a08000490524b880260801271047bac800c020b84005408025f7002e4c80044da5f4001e0800853049488801a97f594004608021730146588012,
  0x59e70009a0800f4f01419c80300800277026a3c80420823bb700073880180219d8001e50352c00082c4f5c0018cb7254001808000674e2d4c801e083b0000a0074940005009cb20003c08005cf0137c8803c0802197051b5080408710b000066cadac001808016a902c1e480f8097ff510000148154080016f08001fd02970d02000800c7303878c807e080034700a8e0805e9133ec000608000bf021df8801e0ae444003e084759900032080220bbd9400120821e8d00028880140cc8500070cb77b0003006b1f00050080cc43007e7082b003a4d00198255ea0000e080d2890044b48006080122921453880100802a1d03a4b880683dece8000cc2b19000121d308c003c0804db3036014808e04a9e8006e0867a9500024480a2080c401001ad8800a0f069c00620800097080042d019281007c080443b003e28801e0800425388be480a41129940174,
  0x8322f70008e880a43b2eb0000408020ab00079880020fea4c0048080020901126c8046591be80048080a247002cb8800e08078fb00064c80360cd450002a08000b302546c8018511de4001e11a1100052077b14003248cda8005226cc34002a782550001a024784007c02d444002412bc7c0090100584006c0e6acc010208001c1080025f00816104d6090fe11000034802406b144007c08179ed00249c8032b9dbf0007e082027b0001e480a05a40bc000e0ea89800040c44d0000c432888004e0803b21016074806e112de000061deea400467b39a8002006399800f00800a3d20460880521000c6d00e2148038080027700672480420a099000f0080013907613080e2082cd3b0004ec802a052668000c054840001a46bd4c0184080346d010764806003ddac027e47ca88024c,
  0x1431c400e43d23640096080016739afb880660800095026ad4803c20a1840064080050900db2480024a9ba80064dbe010008c5ffae800120801c99000dfc800a9760800018089dc6d000090802c0b9768001609b76c001e08000e508009ad010d11004808034af00420080128fa804004403e0740016086f0a700007880080809941009328808201d07c000608000c508000df1971a9001e0898cdb00002480f6080031306afe083c008008e1005460842c182a4800063bf73c008a0f622800260ea6640012084e4af000038802a0800295b5ea3c80042afc0c00800813a2d000644801c080a28b00111c801208003730054c0803c0dc9f8001a25839400360800fb3011e7880060800cc759771c803608089230113308006080047f004a8c8078080013d08002a1054a65002e0800e59005d48817408002f9146eb08074054c28029a080139f00b3d4849008181f900051c8048080c221001f748006,
  0x80089f015aa48036083eb030001f880124f8084005a08057d3005d6080748832c8002801aef8005a08018d903de84800e7fef58000605098c006a18a3c8000e08b8dc005a41204800220957fc002a400950000818974000ac080023b006d9880d808327d7000078800808001b70932688090c4f5f8038a02a55c00340802b3f0114cc807a3749a801b60806da501025c81fc6b36ac00960803d1f01d208803c080d661000150803e55c684001608043a9004cc88002080a27900121c805402401c007008002e3011184803c08000df080011516b5ad00660807277003648800208086870007b480a08ff96400140c5052100000480a0a72a94006e0801051007930805e0a401c00d8080aba70003b4800e567fb800700de0a800720699fc01a00800ec327f77c81da0801105048dd081de16c71c002a08032c90636c0807e08048b90036248014,
  0x8011470021348040019e540018080007107610480060800cbb016c2080920d0a5c0598080d49500014480080d2f8c001c031b8400140801f7b0d6f3c802e03f600001401faa80036080151f0829dc8040080377507e86480da087193b000028825c048d80004a08005d10200cc800608004e103176080100804d510003c0808a0800a1f00e79c8006a897e0004208008db005514803e528d60004c080010d165ee8803825d76800400248e8001e274cbc003e0abc20000c049388003a082250d000fb4804a091ab41000040803c0800acf1cd048801208fc95500002c80e45977ac00de0800827084560840e08025310ce464803a0801a87042150804208018c7009594806004923c00fc89af0c01f4aca3d40076080055109ee80800210b89c00602017f4001e080049d1fbb80804c2fdbe8000808095e900527880060800ab502cb0480040286d40030,
  0x8004c7007744804606e670018e0801433006d9c82a654d438030c108ef000d8080006106fb2080c408013ff004998808c1a068000220695f4001a081080500039880040801fe105010080123ff84c007a34b8a8001062f958002a0591e4000208099910001f080060269e400160800ffd024498805a61c284002a0d0b30000863bfe0003408000ad01af2880900ba7c800540338d0000c08044a5000468808c0eb4c005049b52e8003c08a9d0f00004080240e811800460803325010a4c800608000650880e0800c080116f2837e88066081b3ad000174804208001f30158888062083bc330000c481260800c7700f998812c081172f0026b080f6036f7c002a080018d03a610801c100006d0e0118801407c2700022051ec400a20800295402288801255a19c00060f5d78002a02f364001208020630150c080d80850009000390801a,
  0x11da68003e02356400ae0802afb0097a0807c080e8af001308800c0800a5724171080c80c92c0007808c7bb30000508018080157d02402080ae080728f000cc481c2080024110bdc0802a0800959001cfc805208007e1a1f778803e01a8cc004e080a693001070805a0800a1300d0e4803a0803c11000d98801214bbb400900b1c84000c08021c7000ef480060e24a000440ae1a8002e080030577811c8042088f461000078800c0800049080006ddd2fe1001e0328bc008008025070196f4800a080048b013470801e08001df014244805425410c032a0801f01006078805092ff0804b4080005308000830c17d10018080083300e0a080320801bd9003a4c802e142ce000240801727000b88801408bb10004213b71c004813411c001008005030657b4800208006410e3c388016080058f0239f48042080b6b1005e08805088a7f8004608081c700d86c8020c9b0bc0082080002508000430a093900180800a970031988026,
  0x33bda4000a08138c7001020809c697ed80006080025705445c80481cc914005a0829a29000198802a0d5204010a278ad003180800167251e40803430ce2800080805e0d001c58801037b43800d4080010708003fd01c701003614563c002808000bf03b55c80304193c40060080017f0110ac803608000e5080013d0805f9006602c55c003209e68e90000088004cc4c80010e0811461001f44818608091bb0004f8817608007db003e5c800c0804c0f001fc4802408005ad026f0c801c0534cc002408058df004404802c73198400060800dc9001718804e22f67c001c080004708000b30a5ce500660802c3902ffe8849808001510e46488096c0f78c000c0800653005ab4800e080099b037b38802e01cc14006208006f1463ca8801e0810bc00340c77040026080769f012c988072255a24001e37e278000617df4c00f6188bd000a606d7f402a208002bd08003b300bb410004,
  0x237164028e0887be70000208030080085356c5c0801e08022db00085c809ab366d00018080105158dfa0806008086f50046e0800601d8bc001209741000240801c7312db788024080002b10d6a0803c1be47800360330b400c601f29000200c65f0004e01af440084080291105e99c811413e64c020a08017a500139080f67eddec0222d31720000a0801b5505a2f480ba08020ef0065b881880800a850020988012082b8dd0000dc801e070c88005211064c000c054edc003608000f1026640804808050770002d0801e0807e2f0022ec80480893eab000084806c97ef3c00860800035054e80800a080136d12cf5480423cb568004e0801c8100351c803e08007cd159230804008010bb008eb08030080008908000a705d8110020080007f0d4090800a0ed0b40024080137b0475a4801e0800199080026500b389000c080035f0bb500807887531000840800a3d027258802c07f9f0001e,
  0x360b0014a2ebe54001c2ccc1c0002080224b029fe0800a08007eb00f30c801805969400062656b000260e36cc005e08317750004088092a25a04000a0801a1108c6d0802a083f65300030c802c08019cf000efc801c09c4a4006c080f6cb004e84802608003ad57219880160404ac004a0800cb5006ef8800a080152b0064bc8072080068302583080367f4fac00388031a4000a0800b93010560809689703c00500d2cc40052080035b3aad9085ae0800679003fdc829807184400380812fe5002bcc80244da74c00460804de1003660803c0800067117678804808001611a07188080a223f80034374a3000660207b400120a7280002658d1bc00040800e9b018954801808005932f399480324c5ad80042194d34001c08151ed00179480387289b40046081acb70013e0807408004933214488060cafcd802ac0801cb5001a608252,
  0x802c570b7fe8808a0bb3e4000a0801c2d001440819e080586f019a348062080933b00154080c6088c92f00004c8022080a53500b1f080b697b61c003c081210f001994804682c98000249e0fe8000207910c0076021e5800ae5b389c00ba0802d65001068808008119a7000e6880f0080238f0006e885462f9fe40016080df550005a080780801ead129b7080120802c3501fd04802c054bcc00840802a1300f524806c080057701a5e48052084122d00009080601b54900036080107b03860480365c07a80024374af000080800161065f00801008cceb90000608002a7f8b4007c08000df09c954804e080244d00bd488042080b9390032ac801406931400ba0a33c3b00000880fa08001bb213bf480e444ea0400080802051005a8c808a08024dd008d5880040800f5922e24080ba04113c000c0af4c400260809cbb002f18800408018d91003e0802608009eb0a984486420800d5500c4f08030,
  0x2ad3b000380800ab5032140803a2582340006080013d4e98408024054c18003c080004337e600804a0802c69011704806c080155f0017e48046ccc67800300802d4d0021488018080189b001368801e0800251080079d008c1d005a024a9800683e72d8001008001cf080060d00ece9003808004e15e9d18806408019cf06b3a080fe08199af0004fc806a04e930008008026050947308048080002f08002e30d3401025c7dc568002608021e5002584803c048fc4031e080204702a8c8817408056150011e0803a37080c001e08012373264f0802008003a903431080c008001752ddf10800a0811e99001974805408029030084cc80540aff4400f608008ad009120801a0825fd9000704801c0244ec0026166688003a080b2fd0005f480200802ce30035848084096f9402da085c6630001f8801e0805579000d8c8008b55644001c07655400fc08b53e100003c80200bdb440124030a8c00c601f8a80080,
  0x8011830904508008173420008e08008cb0047dc8050031a4400ba0802da9001c70805208453f5000114800208124ab004558800408003fd0870c080560803eb9000f748022c0a11000020800871110fe4809a4248a80168021348000805c2a8031c056d00021e08001f7091c94804601cdb800120802fc30011ac81880950c7900001480160801a7b003dc8803e8cafa4000403e2d4001808261cd0001748026c8b6a80028080003bb3dfa8810e080006b080011b07182d000e0801d630044b080180801f91000e208010511b0000080801d87000fd0808a03cc1c009a08108a70010c8802608453d9000134800a08142db0006a880144357a00016081ce9d000624806227e4700030081c79f000370828808033670038c0819e3c3cac001208013810281e080643e53c8012e080163d124c3481b408049730210b480e008016190023848114029d5c00286729b4001e08007db03342080d8,
  0x4a6c3c001e08512dd0000588070080050904da788056081546d000b2c800402b38c002c0800ae5002b5480480803b8900652c808e0800c071494f0808a02af6c017608027c10033b083e48ec088010e044084005e080d2110012908012246b4c00080806ee900035c807003b8a4003c8c0bec00420c1e000006030dbc000e32b34800340803995003cf0808452e9a8003808014b70044c88028617b6800423801b4003cd7b224005608010bb0c620080700800eb101cce08002226f7c00120809413005d0880660803b810009bc8088acb8f4000808feae9000044813002168400120811603004a88800c080010701ebd080420802bf907ca6481b80825507000f5c825c8917bc01223e5280002e0800c2f00f5ac80a20800da3002760804a081412b0002a481b43dcaac005c129074002a080022302e2b8808a0807e410186ec80a60803feb002e388024,
  0x2bb84400460807d8f0001e080e68dcf5c04bc01e6dc0006065f50009612078400b4179b94001008002bd14fdb480120800503146c28804208058bd000e1c8018080061700bdb480320871f3b000160801008276b50000c08078080064d063d50800c080156b081768800821492800460803b530004bc803c08003550352448006080d7210005588036080009708000fb018cb501100725ec01f22f43b8002e1e3024006e080158f023210805865ba4000080c247000040a17d80024041be0001e080085f2a12b4802c080013300ce5c800a04a898001e03522c00180800c9100410481227d5eb8007e080077303f17c81ea072f180068080123700500880be36b57400f2182798022608022f70160bc811c065164004c08012af08091c8078081fb650000b48048261cb4006008349cf00050480d80800829504ad480127ddd38003e08026c3001a8c806c,
  0x80044f1812d080360800359005d7c801edd7c68000408000fb010380800c080b16500241880540805eaf008dc080ea08001c102f5d48236080010747fd80804e188b1c000605dbc800340800d8700bc708012080170f004a64800e0804d95000df0802e708c0c003c08003b3007b2480020800101014438802a08059ff000484804e0a7918001c1f9a70009039423000121a65bc007a0802987002848805808008f51b0198806e04e28c001e080011b08001390a6a91012404a50803000800c310018d882c408001f703252080487c3cb0000e0800c0b08788c8012028070008e69fbdc000e0806727000778800606d744005409197ad00002c8034081001b0053ac800e0800617096fe0801e02a2fc0064191ea400260802cff052a9080fc1800007649d7880460802da1032e148056080027700bae0800489d558001204dd84000686d948012e0702ec005a065f680096,
  0x80062f014d0c802a07cda0000c08147790005b88038080bd8f000208801e08000d3080036d03aafd002208001f3008aa8805408024fb008a3080360421d4000608001fd08b9f880200400d8002808000e31897c8800e0fbce40010080314b006414803c080003b0800971046f8d005a080585b00654080800800329030a40813c1cb9a8009208000ad334dd481f63a8e8802060821cfd0006a480640802eb704caf4802a6fe5b000081ffb8000188ace90001e027544002808247a30001d4803218e72000220805a0d01860c807e08038650334e081340800ed100803880242c6450000408001b10aca28806c0656d0007204116c008c0277940046081c451001cf8804a080230b006fc4802e08006f17c90c8801a08033a1006554802ac76790004c028038006608000a701b2c4800e081b655001030868e025ee4001a08013f30468408016080091d011724801808008f92bb4bc80120800089080023b08cf410008,
  0x80121d0a1574800e01fe40000a2b74cc000888ddbc001c3aa16c00ce080954b002ea8805e08003fd00d4c480ce08002f901e430831c081d503000348801e080001d08001370c6ffd0048062244005a08067ab001548807a27a60c006c132b84004e067250004e0807621002a64805233cb10005408064c7005538801a080bfb900931c817ace704002280a1450001c0800f53336d68803c0800e6b00bac0800608220c001808077a70030548002080112708228080521a1144001202e068004e09ca440006088909b0000908008080c0f10010008046080205f0056648002080062f046210802e08000c50212dc8020080019903242c803c99f71c004c0813d2d000114804a69ab70006a080095501838480ae080bee500ab0081880822951000bb084860806e7b00113c83307de6540036080654d00f268800c08000c108001cd0a180100400803b1b0076808032022a4400221c6a580012,
  0x800aed01f388800a080167500783c807803249c000801fd3c013008003a93bca0c81c208005d50ad370808a08004cf1c104c8036081794d0010b081d601aeac01660862d710000a88002080015b0219ec801201add0003418c5280074143980000a0270240032077fd8000417b500000e18920c001e081edbd0000b880c40296a000c8c2bd50002e081ab55000e4c801e07aaa80084080020b094290815608000a3080011b19c345406884c99400360ade480058081da8f00007880de5830bc01741775940152d0ac90010c08000e502a738803ca3458000b4080007116258880509d8a28003608000e30114dc801c080cad90053dc8042080023b0a6e30807a13f2a4002a080afd5000c6880580555780050c339f8007808000ef0377a8803c080333500d4308052080300d00293483080c84369000004802a0805539000668805208002f50797048024,
  0x42e94005423dd14001a080d94300238081ba0800f0d11f63480bc67283c00045429ac003c0af6ec001e85b438001a1617d4001808028bb024cc4800aa83420005c080438d01008880761408a4001e08002ab187380801e01ca6400140baebc000c11a0ac006a08625ab0000f0800e080102b01661c8004080229f0014c48002080d4ab0002f88078200d28001c02586000360802db507113c800201b550001c08c9b27000018813808031db031f6880267c89bc05a0080b0fb0030f480e237f878003216e6a400240802e0302a91480180803a2b01b614802e0800edb09e7c08012081e1ab0018e4802409111c3000024802a08004a3007f8080323a703c0040080120d17ed1c8072080247f0ff5b8800c08005ad0041a0808c080247d000e388138080069da95c38801008025e1017238800608000650ab60c80440800e2101e43c8016081603d002c288024080017501d0108104,
  0x80178d003480803c08011d10161e8805c2e74b0000c4315b800a81df3780034080018d18648081b20bbd51b00000483b86ca3a40068080335f00a964801029e80c0048080049332ae94802002b81c005add3c780064024d50004a08003293a488480462e9770003208006a336571c802202c83800320894e830000348006059be8006a031e3c0072080017f2c0280803804f6100028098dc0003608113330009fc807491b9f4008a23c7c802ce08015b51f8b6481d010d054010201f078019801fce80078102278005808013d9002538802408004a906480080060800373004a4c80660803e57008a7880303bf80800365c151c004eb17bc000840367c80014575bf0004e0cbb6c004e0803e63007558801c88c9e000c80801edd019ed080a223aa6400f4991b9c014036150403c4,
  0x8018b3001fc880367a4dbc007e08018df000f30800e0470740016596c58001e081484f00083480440261f40048091a3c0030057c14003402f274002c109cf4006c6ed0ec001c08000d38db7248014097c329000014800a078438000c080006108002f50fbeb1001220b8cc007808009d9617d6c801e0800dfd001a40801e02358c0018080017501e06c801a08005510051e080040ee03800960801db30a0ca4804208033cb009df88210080005308002a505da0900ea08136790002dc81860607f802a60800f5307e4148108d37664009e2456f0001602154c0072080babf000fc0800e08007d300705480600802513001274803c057fdc0036080045501dc00804608353bf00039c8012080074b0766b08014080036d02c308805a08df30d000014800c573f94001e12c3a000240800dc9042bc8801e61e92c000608004c1005a10801808025b10a1620801808051b90102d08058,
  0x800869007274805e04050001f43250d80022080074b004c5c80f601ce48006206970c02fa05dc70009006073001e40800c89011ec8806c080090502175080180800107080011b056dc100920802e25001d74803a08005f340741880740804325004fc0805402cd28000c0805a13009b00802808002ef0375f080300801723002a9080360c288c000c080277f000fcc809c07685400140219bc016c057ccc0038080063d017b9c81720804d0f0021c0829606d8ec00c0080c3ef000f2c801c01f35c00240804be5027bc4800652cdb8002c652e1000c008013d500a8708012084dcd50000ac80161b8fa0000e080545501eb3c80c60817233000b98803408039910029d0800608001cf03a14c806e087c073000118803a081db070002ac800c08029110dc5b4806c080bd8b0001ec83bc0819cb1001f9c8420d0834c00160604e0001a07811c000408008530047ac802a01c1d0003c,
  0x34ed800060802b6d0028bc801408001df05239480280805a8500059480ce080733d0040d8812c081979b0007d080c6080031327278c801650e03800780fd188000c080011b0317d0802608017d50d294c809608148d5000c58803a08066730005c48132080009d108f008006118cbc004801f71c002a0800abd098cd0801808029e30007e08048080013313dfd08020080b1d300259080660810133002aec8004080006d08000bf14c73d0084204aa4002003f3dc001e042c38003c0801583018bc08034210ca8001e0712ec007430e3b4001c0f8acc01320807ced0024a881f40803d43005930824a08005fb607d048318080022d01014c80140803c7100110c801204e7a0002203d2b400a808001d3017364807804c8e400020861ebf000128803c080018508001af03c8e100061f0c0c0022370d1000060800083c53dfc803c0766ec000224bb1800340801091001560800808008e10041b0808a,
  0x80020900d428800c080011b08001510dc6e1009608038dd00099c80083355fc0004086a3d900006c80020801b230105f8802408170bf00203080400803dc9000e70805477e578000c1001d00086080005905b28c802208004637a2bc0801ac702d4002e025530006c0e87e8007e0802141000a5c809c547194003e08001190158a882640800517003aa0809c080161b1d7fb880e40fef20002e4dd18c0024080b1790006cc800c77d45c00c63d9b1800f86ca80800c0080025706d6288102080092b1963b4815a0800295080051100a291001e9db38400ae424f08000e081888d000cac802e294660003e06f5540036492ae800040802d430006f0809674e944002c0800b3f04fdec8010080025714c964808c091e040016081cded000708803062e2a800b6080025101480c8016048630008a080691700201c82c603313002280296e0001e68821c002e,
  0x18000492adcf8803e7e9a9c003c3b2f340016019f68006c0242400012115c74005a127c08003c42bfd000a408001c901b3b880ae8cfe0c0132080215b006128808259ee3c00ec08019fd0169f480044e37ec05820802b99000900803008154b5001aa0802612ac3c0082080001d080009d0a45b100360cd56c000e080336b05607880042de7c0000c0800191080019900b3e90006080072737a334803c08003d70800407011f1d001826f87400aa080e6e9004d20803a080642b000c248002080585d024db8808a080007f0cf3ec8046080cee3006468800c08026270006f08014bed468007c0800d0108079080b6080280700597480282bc71c00f8084748f00041c801e3f6cc80006087674006008023830042a480726501b800ee59f5a40104a9a264022e08a72800fc0800a931aa28083ca08033a1014fac800203b8e8002e081bacd00198c803c0800b8902079c804e,
  0x8833f300013c845a345ba000cea5ddd4001e100014b010b3880280883df50001088002036e840048065fe400420801fe1004d6080340a6ab800320a7f44001608002a51454b8802a0bbdf4001222e450000c0800e951cbcd880360814d79001b3c8048b6f4cc005408021d7000fe481a00800115016e2c820a08035ef04ce20800a080f37700035480082cfb3c000ac14e68000208012710086fc804e080268f043e68803a08009d9009b34807e194208000608001bb01cd7c8018080097701410c800e0800935002e00802401dd38002e0800151039ef4808a0392e80068082580b000418801c0c24c000c6092989500000c806e0800d8d270bd88192075ae400ee080c93d002568803e080553d01c084800a0800083199a88800e0802ce900a0f4825608038d70100808074466bc8027a0803e870025a4809808023c502a3ac809c68117c00183b5cfc001c41a69c004e,
  0x8074a700159080300801aab004530813a05b5bc001c0e310c002c190d44002e154230001208001670376ec8092dda4480190081f3690000a881980800529428dd8804802a858001a2f993c00660803109000d88800a0801951000edc8002080079d003ef0802415b0080046558bc4008aa69a8803c026503800ea080092b00453c800c081548b0016d480240800de70043bc80a21a4bd0006208047a500166c8018af4f540042057878001808002bd421e28808a22d9d400342101140090080035f07cbfc80025530e800909381980036bfbffc007e032360006c57ae28016e08013d50038d4802a08003b303239880be1172f4004a0807b1d001148804284781c00120319a000340ee3680020080b9d1003ec8801c080023905d84080260800d8b01e4cc80100800eb9224d0c80300800ceb0d6af4801a88d2c00096,
  0x82ad700028080431f01c3e0801e026a8400122290800038041c500028727d40008a0805bb101fa4c8014022c840012080134f01342080840800515004e28808e47f67c01c824b97c00800802d0700537480180ab044001c0804c570007bc802072e3ec000a14ee3000260800a39001ff4805a52ed10008a0812eb30040cc8006089ed0002e0800593019b548044080312d0096748024083faf90003dc804e0800a490044a880707e72a8002408000c1044160802008000890e88e0831e01b27400f4080010d97f4ac81dc69970400040807ded00039c8014052dfc004c08006114e2604804e24972000201118e0002a080d08100211c81743212cc0180029c2400c0085bbbf00024480340819c5b0019bc8042080037301e3d8801e080313901d4e48054080002f1ce1a4800208023dd0099508010037b9000c0397d10001e06e2d40012,
  0x605f40032080143b21a660800402e75800260231340028a794fc004e0807b5f0009608030d3e480000c0800233008b38808cb945b0001e130484016071dc540006080052f008d48805c08001a5daac50803c15c688001e06eec4002208012bf189fd880381a6d2800a24d6a2c00461d62c800420800d3f002e8c8038a7a88400640804c1b00df4480961c785000d2080251900078c8180081ab43000804803802e94c010e50fbc000a0080032b01cb0080e00800067025cc080c403df0800c214312c012cd03b0400040800dc9087d148048293034004a2220b0005256a39c0002088060f00009880b2080a0df0003fc803608b91b900001880325074240060090025500001480661c938801900800641461a7880f8086588017e080130d008d6c81aaa6cc98002a080f01d000294800e080bb6d0003288024,
  0x16949c002a08001f700ba388010483ac80012080332500060c80022c1aa00034069738003008069c100985880540800175080017b041971001408010c900a2e8802e08007cd18441c803c1202dc0066080003d0800089149bf902d8ced8a8019210000a7c5ef8480fa080055d01d4608182285d9c0028081bff70003b4807479538c0006344428009a02942400189db27c0024b57754000808002d721d2c4802808020770008f48026064dc000400804eaf02004080b40806b410038588056080f9a900521c80340375cc006617218800140810f3f0006108010080a98500483080720e5e540044b89414003a0800a4905a8708008455540007808008f9054bb080cc06d97801540800c956df3b080381199e0055e04b1fc006c0d58540022080035f0353888042283e6c0032080045501fea080700fb100010408023c90118b8801e01f3ac001c,
  0x80386f00122c804c080055d45875480a8080b377000bdc808a08000a701a47880681b6c6800940c1fe002f48759b8011401d550004e21bc94000c08016b503963c804a218c6800282b7e98002c08001d3080720803c04a6d8004e82ed6c00040f10ec0014080de410047bc8030080074b00d9f4801608001f3009e1082a8080018d0433c0816c084a8bb0003a8803eb26d6c005a08001c9012f988078080042d00363880401f72980026750074000a0692e800380a223c50000088070021318004a5e4704000a9fce700008c749e0000a1a15ac00740805107001fc480064231880042080d2110003ac805408081df00598c83160800b1558218080c62c7ce40014775e9400241e809c003608007d300dd7880b47b7b500012221f3c000a08000d3068268801edb3864005a080092f401028803201ce440354,
  0x9e8c680038080025f03cf68800608ae0eb00002c80126381680034245730001a107d7c00400d56840024045a74002008071ef0002a4800a08fa0000b608002e30654a480420885b4f0000508004085e180014080933d0008e0801008001190800287056f41003e2df8e400520802ba50496e0804e0802e2d0049bc808a21a4d0009e042314013204ecd0027678830c02d6349dd8019e082f50100013c807615d110001208010c900a26c801e1387b0008a83130c00660310b000540803c5300cf188018154b780006d508dc0050081e29f0017cc8004080c317001b24802a08415db0000f080300800907c17f7080020807c810031c4802208001eb07813880420804e8b0030fc8008084085b0002cc8040081a6a100011480080292340012082c13d0000808004021e28003807c50800960800c416da1a4830608074e1000b30805208072770008f4802c,
  0x80ab070099388052080042d00627c80300865b010001748044081a1e300008c8118bff5a400e42954ac02c608146290003b8811a083fdff000104800a080018d046500802a58ad0c004e72e0700026081d6b700093481c80831e590003dc80300800151024bfc802e54d218002a080002f2481b4c032080074b002bc0805a40f1b4002808b80b700003c80a803f774001a2d42c800100824daf000078806c08000ef030e4080060806521001c2c8006080006708002f9127939000e08003d100f3a4804e3c0d100016575ab400a8c89694003c0800be901c38c801e96b1c00014875fd80046028eb4000c01d01c002408001e7033504806c06347400380829ba9000284802208000590281a084e6080cd810016a484b60863485000048800c035bb0001408004fd0d176880367c20ac001e330380003608b10c0006080061f01da68801808286670004b880340808f83003570800c,
  0x17d788006427d74002220800f5b0020ac80d2080181d006cd882f6080e54500028c800608057af0034a0800608261f700020c8010af99d4004e08006a300ab48800c1498800090080005908000c10f31e100244b8b38000e54056c002e2c7360000e079bdc004c0815cd70000b4803e02b510004e08010bb00196480ca08002e704284081460802d3b01378c81cc102dec009c088078f00009c8032126c8000120250b4000c0804f0901080480940814dc7000bac80c808008e106562c804208a4695000068807e080123100464c805a050108007c09432000922fe09c0276389bd000e4080010f080029305d8c9003c038b90001c08009d961ff088002080121f00173c8016080041900f28880306a68d8001e080004908001cf0ff23500b60800083080009d072761006408036e3002a1882e8083a16900004880380803bc3003ab8803008001f3080028d01c559006430d650000208080e10087f48076081e7150004808014,
  0x5ca4800260801db70d622c808a080092b002848827a48804c0098078e1401ea080049339c54082120802b3d03589c800608001eb01adb080160800df3024a44804408004ff06665c8022081fc030001c8800e0802a2f0011ec80040969e6100000c800c08dc3c000808004cd08004eb0055cd008a083471b0000c880b244429400c00800fa10190148008c23aac0006080009d08003050c77990024066df000e46e457800fa03c1ec004a08000b301d4a083b8081f7c9000b108032084d1670000d482020800ab50457f8802a08011a1006a2c801292637000380a6fa000420800dbd00a424800402291400920819cc9000550806408001391b370880ea081b08900039c802c3ac3b4010e0801c2b004ee08040c9e8e0002a080015d08005cf00c3e500140806c650003f4804202c420001e080a033001e64802808c1faf00003c8026082d763000178800c08009ad0219d080040800ae5017568810808015d70188b8803e5c6d04008a,
  0x8009430249fc800e08056230007e880420800445a9d6b480240801fff023744801604dd3000020a20d4004e080580d00769080e40800a7b06e3488078086fd8001e080138102722c8004080bc99000b948008080da7b000c8c8046080316101408880240811c23000390800c18391800140800b9300f230805a0808fe1000c44809a0803bb7040ab88026080024102072c819c1fd9dc000e0803c970004588550080156b01120880900a4028001e01d034001412ce3c001e08005ab050998804608007e100fa448024080147100c2948018057b4c000208a8bef000080803008024f700086080de084654d000484800a0f5970004e1c6e5400301dfde4001e2f8a28002c0801a3f044540804222847c004e01efe000a0032e200014c1bf58000a080014b08001e701544501088ac7ec001e08004ff002e9880385e9378003c29377000ae0800bb700d184807e0805c470003588040,
  0x8001e703d2688072038fec004855c3640058080316d03da4c801e0804633034278802a08006b900e13c800e0248780036081fd690003dc802a08010035c6368802201fac4004208023d5001680800e324aac002e05a258014a211164002c022154004cd18bfc01da08001990b9fd0828e109dc4001808007eb013674803c0800623002de4801a14ec48009644e96c001e0e28d0006a022ddc004e01f50000560805c0901591c832a0804dc90004008036056e940012080116f027d308022079d34001208013870f7a888098b8ea2800100801e4d002508804e0806a91000504802c428e6400122e2f2000540806e150044a8809c08000b53e24c0822e0805227000d5482e671f2c8001e08003ad0074f480481d8efc000606594000020800773b4cddc807c0800b8d01251c809c080134f0ce9dc826a01fbd8007e091f2c003c,
  0x7a6ac009808130eb0000c48064080362302ed7c80200802441014f848018080d16b00025480600800d8101ba34807e01e14000dc0819939000f788014081dd61000be080283b8cb0002636c064007e13b628006a0800025080043f2400cd002a08034c9002160829c03a95800180b35a8000608072fd0123f4804e08042830035b08088077b8000900396600002080060d007c9c804608006d9069e1080800c29b00018080030104276080100833797000180805a14945402280800d2b00792c81e004ac04013e142a4000240800a6100298880aa0803469005d74803605b6480028093a9f90000188072076a640032157ae0001e1ff7540052080017b08dfc0805646517c018441e19400020801ab9018e4880b40272e0005a08000a77737ec817e30873000a22077bc001a080006702e108800cc440600030080217301b8008318d8307000fc,
  0x80d49500799480de589648001c08001a508001c11252810038245110003c328798004c06540000781d88f000a201ad84001a08038cf0003f88232080016f0d3be480fc080072700ee8c81d408059ed00fd5c8140080079f1456f480701c92b4000803d1e40012621400009008e8c030000208190080012573b9c08012080024b10acac806e2e2ac00058084a5e10001b0803e08000df042f7c8064080009706a20c80bc082926f0000a48006080067f114a7880280923ead0000488008037df8001c080002908003010f20d1000c0812c250001088056327f1400f603b0000234082f4dd000128815a080413f00360c80da08022ed006530800608004b101026480226f1fe0002608003a100cae480ac1af19c00de0800025062b808024080c893000708808c080017b08004cd00cee101300336c0027e0b44fc0030217334000c374dec004c01ac94005a0aa100019e31908c0030,
  0x29298010e0867f6f00003c803e6c9eb0001008022b70035d0805a067cbc00320f3c88003603950c001e086ff85000070807007bf30001a02c98400460bd33000440804b2500dfb880180a2010300000880586791e800200872913000038800c080009707231080be08018d7015f9c8134840b3c000608008c30d9de0803c08014b101958880a602f844013e043f2001142ec03800b008ff6670000388042080dc930007948076072eb8001a0804e8500055c804c08dedc014c080391d05935482d6bc2f18002a08001c101f57c8028087223300003c80840800449013f5c80aa100001d55fa18804e08101bf00094c801c08009a90027b480565c3e78005e080038f07bdbc800c0800095049df48008,
]

theorem S0 : RSFrame.seg 52999823000000 52999823997304 0x410400000110500114000114100000414410014410104104000000110004010004114410504004414004514414505505111550515551514514554514554515551545505115154555555555555555155554105555544515545545555515155554555555555455555555555515155155555555555555555545555555545555555555155555555555555555555555555555555155555555555515555555555555555555555555555555555555545555555555555555555515555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999822991808 0x0 D0 8027 = true := by decide +kernel

theorem F : RSFrame.finOK 52999823000000 52999824000000 52999823997304 0x410400000110500114000114100000414410014410104104000000110004010004114410504004414004514414505505111550515551514514554514554515551545505115154555555555555555155554105555544515545545555515155554555555555455555555555515155155555555555555555545555555545555555555155555555555555555555555555555555155555555555515555555555555555555555555555555555555545555555555555555555515555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999823 * 1000000 ≤ n → n < 52999824 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999823000000 52999822991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999823 <= b) (hhi : b < 52999824) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999823 52999824 RSData.cov b hb hlo hhi
