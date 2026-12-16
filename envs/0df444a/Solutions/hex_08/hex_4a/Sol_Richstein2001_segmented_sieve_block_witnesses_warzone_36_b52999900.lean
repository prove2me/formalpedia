-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999900
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:28.965079+00:00
-- url     : https://prove2.me/submissions/81d88bb2-7462-48e9-9826-532516f5970e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999900. Every even n in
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
  0x920635000044803a0800233080032b008ef9004e080003b08b1ac80201b3dac0022a705380012604674001e08000ef0701b8801e080138b29fdcc806c080079f14b4dc800208002690143f0801008220e5001170800c0800611006d38800c038460008c29e588000a080033500a3ec80067045380032082a5770006ec8054080019910f9348016080bc0300255084ac0800c2f00ec6880183900c8052e080355100085c80542321b400360800fd100161880040800c5b001dd0801e080098939e28c802a07fe6000440800517004bf880160800b4706284480440bbc3cf0000048042081b5290015208016080008b08001b718cb95001e08013ed0505c8804e0801af30049bc803c09006c00365e603800481310880006080763301764c800e074c00003608026b30116148016042978000208006fb00223c800a0857d00042080155f0c62c4800e0b3390001202042c000aa57b48003005c3881610,
  0x1aa5400620dfa6000540803611006f28801c080004f08000ad111c01002a081e5210000e48056080665b000700800c08030710179f8801642b8ec00b4080064708b1c4806e114aa800120802b6f001e8c801c0804a0f001d64806e08015c5003f40800a080085302d4d4806008149050005c48030028a3406e0080064d0214fc817802bdac002a080010d049cc8800e08005171d39d480123f62d8002a08004430690bc801ca82f1c0002082f4430000988024240310002a080bf710007b4806684bbd000047454e80018081635b000a6880b60339bc00240801c8105092480040803419035dfc8072080094d00a18880aa08017f310744c80240806c8f00025c805a08193e7000598800a0800fad01f65c805a04116000ba0ede040020080808f00055c802a49cef8002808007db01d778802c825b30008808003770094e081b8bb35d0054c0801b25010bf8806c0805cf90007c081aa08008e10110cc8198,
  0xf5e1c018c184fcc023a080868700590881628da8ac0060a9c6640052037c8000300802e3f00c420802003e62000040801b830161b880300800c73001a2880060ac16400200ccc7c00160813c0f00180080fc0a735800062b19ac007208024f7006b28806e03ead4000a0800b9b00b6e88072083b52d0000fc800608002233236288018042a08009807fa08000a089407300003c80144538b400460800125043e908072080001d16ee1c80267981600010befec00036080127100579c803c026d84004e2162400086080098f0026e4807c22cb0c01e23f6268012c0806fd70019a08072da3f7402d408004cd49b96c8006058c380096025764002408037a9024fcc80900803d6f0073d48176080024b0e32b88066080026504d24c8022067a88006208003f5003f2c801601c968001a08001b1008d04805a0800b2302c1a080be,
  0x80078b02c79085a8108820001609243c00080416b4007c464cc40012080005308001eb0344b9002c08088610003b0802e08020a100a6a4800c19674c0042080052701183880380810259003218803608320db00004c801e9031a00018030f50004e080c0bb00035c803a0800683004020805405443800260e3b34006608eb6c100002080a00801ca3000ae081ac081ffc30005c8809677c5cc02169d64b001de0499d402d8164d7400220802a4f062dc0800e08001e719b184800c08e06c001c028e0c00320800ec3040270801808075b5001dc0801c04102800442cfc8000040830ebf0001c8801a0801e170bac74805e80ee480084081ed73000180804408020ed063848801c0802afb004ec0810e0800be9072eac805a08070ed000870804e02a3540024080048100816c8356080049d0039e0816ecfd24c004c0800b295517fc801401b814001e0800d3f022858802a,
  0x501d740002808f8800100807bb30155288096a87bb4002a080958f002aa8804464a440006a3dc80c007408001251dca7c80220899ca10000c0803208051c10005ec802e080008b1588808026080059500929c80240861991000034809c080309500eca4805a0802eb7005000800c0800f47004c78804e08f11d7000014810203822807f0080008308001e713a359001408004cf0080c08040080151f0444c0802c07b4780018087998000a0907fd7000024804494e83c001c03dc8c0002532fa00040080011bb196608038085430b000230802808010a50023a0800c2f69e8001208000b3085d04803608044c900e9b8802c288fa00064479e68002c0800bcb00b800800a0800ce55e6d4c8002d140f80060080175d0067e88022080366b00321c8008080150b01314480841da28c004207b45800340805f350004e0800601cc44002a2ee780005a086bf2300003c804e0ba1b002a0,
  0x8001bb061044805408007574d0acc8090083acf30001d4823c08009e30078dc819203c1e8007605b374006c0a4585500000c800608002cf37bdc88080081a737001198813c08592210002a080b40803d030024a8808c0821727000260809008005814f6180816008004a90624c081400d6fc0006a08003d125d5148072082588f0007988014080a1110002e08006080158f0050b4800a0800b2d009240802008001f308001f704f401000a08273c700048c801206d7b80062049de4001e080a9930014388048080015d1d61b88072ade90c001c0f45b4004408016db2b604c816010effc03b605bf88002a08007c3366c4c805e0800cb50edc7880ea08005995c34e48044082011d000104803a0804021005fe881080800da3020ce8824c0dce6000620710e400400538bc003e08004810063e080060800959003214804805addc003c08003a1015514800a080078d0116b8804808091bd002568802c0805a17002dd0802801b3c0002a,
  0x805bf101d4a880361341840012080425502b36880bc0b6aa0000c2446b8000a080430f009aec802a7523a0007811a1b00026081804100193c808208009d9005be080e60803db500887c828c08000c51933ec803e080032901cf00809a08003f5493b5480660800035080011b0e79010012080038b0800565008a25002a1036c8000e0207dc00040800a5700bebc803248000027d69dac01e080075560925c800402f8d4007e088aabd0000c0802a0812ec500111c803608017b9016200806e0801df5001b048504494c2c00064f463000102d96f0000c08000ad04aa7880804d95180052082a23f0002dc801208223a5000a5080080800d21012d008090035620000c032818001208029a1004bd4807092a174004208036b9006cc0803c08132cb000708805408001a501c920807808001fd7ccb90803c08044590253988024080013731e570803008551f5000270803659e4c4001e0721980032085d57b00002c801c,
  0x8046b1021e7480341a4384003208008e906b5d0835a2df9140022080122b000d0880244ff9b0001808004690800685006f61003e684d94001c0801f7b010ddc802a084acff0001088018496158003808020b9000fe88046080150b00c4ec80bc208e2c005a0802fa508870080643e88180048080010d03f0a881649d1de001f633108c00980800a9705725c80820807c0700024081ca3f33d4006a0489a8000e0800e27017c74809c2155e400220800071ba2c40803008020c50009608020080006b080008b0458210070080e417000540800609b7e400322c0c90017a08007570037ac81b4201a74001a0800c110350c080280800f0d01b21080024afa1c01600afe0c00421c2bb800140962800034080010f05c928809e1f6184000a0814563001d88806e08086ef005b04800415bba4013208013df003480815e08042b5000fdc8234223b8c007208031c30139888028,
  0x8032e900138880221c3efc005009a834003a08003d701deb080243f7d28000e021c4c0118092cf40042606498002408006c5020bb0824c082480f000498809e033bbc0084aa2bdc001e08000a7067888802a05adcc002e08000b376888880200abdcf9000008804e08122f9000604816809874c00a2081058f0001a8801c25b48000f008001d30493e0805401d5f8005a081646b00192c80bc0801fff0067b4803a535db8012c67a70001b208005c90c4a14804e0865489000100800a0800ed118c83480d40800d69001264825c13e054006608001df044ac0803006ee2000504007c0001608015410019148008080562300119c8066028bb80298c16098001408044a5010960800a082255300009c8012718698001a080025f14d68c800451be44000608ff4930000608018080004728f3b080240800ceb004788802c08002090ddb10809608001f79c9acc8024,
  0x8e52ac017c08005cb0045348046084a1710000d8804a0803f41000cf4803c08f49f900002c81e62a13f0002e080139100297c80843923040128190c84044e08002a51faf4080de6088ec006004fcec002c080d65d000d9c801006a014002008fba9b000014803408036bb00cb1c8050d4a89c002457b48c0016022290002c08070ab0010d8806c080eb390001a082400423e0001008003f512d8c08038080065b0164908028080002f08000ef29bf81400e08d3f4b000034801c080417b001494802408008c300c3848024080004f080015b15f12d0042066378012cd1f4c001d0080241909a220806008c5a000a8226450038a085edc00d6080058f0663908276080011b0800371014995003208000a708000bf154c0100042e15680014d6d750000a05bb2400b401b21c00025680700010080010708001191742110008080201d006aa0804c7df1d8000808d268001c083990b0003c0808c,
  0x8205ab0001c0800a7b978c003808020330085948004080023300b814802a08001c934a760803003600000cc1ef6d8001405e940026808005ab1c90b080a208000651e3ad4800cc8b50c0066b96da8001808000c1022ab88006080621d005d6c8026080269f004b4081f60a2cb400c803facc00360843c99000188803c0dbbe00034080006b215688811a3c0594000208bb63f00004080187bf370002e6bd45c000605f898002c0800ab50bae908040080d26500291080382e2da0004e080038b00b29c80c40a266c001e08019ed00318080500806187000b20801e03d6f40088493d7c00aa26a2c00396044414027415309c0122080143b0883d880b203d71c004a08008c32dd0f0801e08e034500005c802e1920180024024d50000608092c500c06c802a086c1000141114d800285c81e8005a08006b90535bc800c,
  0x92270003c09ef48006c08006fb8c594080060c1b8c00229ec7f0000608429df00009c805008018b3150a9c806414b35c000e080a3a90016a080180802dc500c910804e0803bf50181b481129a9fb000bc08073850008c8801609d074003c6a7814001a07e22000363d6bdc008824a89c0096080083f409098804a08002ef0068a48196294ac800d412c2b0058e080d099000b3c802831adb400308a419400b00ecfe4002a080004f343730803a049a94003c02ab1c00060800dfd0844988044080001f190570801c08063430009d8801e08002230d292480500802ea50abbe48022083632f0004c8805ad7343c00380907fcb000014805e3c98b8010201b5dc004e080007f0800425042b5900c2021b5c03fc20d494001201e71800340800b2900b1f0802c0f1d18000ab88fb4008406401400140800e8f26c21c826a,
  0x22b168000c2e9590001a080df550013ac804808001fd02be94801c0800115080013305e98d016a05faa000cc0201f805c80a9098001a08004490e261c81da080285b056f5080361933b4001e0c144800247f25e00022080074f12abb4801e19e4e000240289c8004408552f7000250800a6f7b6c004e08003d702b7a0800c12a9980012081f99f00021c80a80486b4000e08109e7001c28800c01cee0004c08027b3000ca880c208002e7040dd4802208000ad0153008002080061f012e448004084294001e5db988004406f9b00034085e8f10002288014156e60000a178764001860a47c02642650d400143dc034002a554a680010068238000e084d7c00460800869001e308030080ca930002d0800808000610800161031ee1002a080059f4e046c84124536d8015c0800a851a5590802c222f2800120f89840012,
  0x800a57007b60803830bc30001e823f3c0072b48e100148080004f68268080120803565003c0c80b60812b35000af08300080059900589080d80802333000740804c3171a8002c0b2810001c2f8ba80008615b98002a071b5401180802afb002f4c80ec209ce400cc0802c690020cc80100de1ec003e0955880016080460900116480ba0809aff00bfe8804205ab4c002c269194007e12e000000a08001151ac49c8006080031d00c120801e202434002a2003700060080061703a1d080b408002a533ba1881f8080018513af28847008000e3080024b02a3f90006080d7cb0002a4802e080023bbbe090804a63cc640010081215d0015cc8030cdaf04001e080ffc70002a0800e88fa9c00700801565002ba48054080008b03c3b480ae08083510004e080ba0a67040068046024000c08004cd00bb24801c01db74002610acc000a2069904003a,
  0xd8023400660805147001878804228b5c4005a20ba40002a0801d63011b5c80480803ebd00230481d6bb27f002640b52880090080015d0cbff8800c083f90001c01bfd800e0080408700441881a23cc33c0020080016102d934805a8ed6000088080008308002e3026671000ecd8e74006c1507ac00163ef37000087efa400004bd2cb800920868147000064803a0800283122b208060080118d0082e0800609575400180a1f0a100000c801e20fbf8003008012c10142c8802a082505500033c85769c65b8006c0804dd7000690801405b38800360cc1e9300000480400edb04000e0800ed1006dc0807e0800335064684809c6314d40072ade4f8003408012b304f740814008006f70026c0803a062724000c074874001208166db00015080aa043b1c008e080060d014be080020807bd300298c8066080c047002bd0804e081d08f001384800a,
  0x288fdc000c0853e8700008c80360560d8000602795c0040194874003203be7800060945d4001c0801f510155c4800c181cbc002608001190800301014061002a080d8bf0001cc800a0803e1d01afb88012080025f0800355007a7d000c08042850006cc800c0817e9700233480b4067224001e08002774ab980800808008ef0032f0801c08063b3002688803c309fc000720803b03000bc480080800fb50328fc8022050238001a0800b230079f480820801d3f0d6dd0804808008cb04df408024029e080020a58d68000a190d34006602356800800801877099d18805a080062303de8c812c58d48c001e16067002820803d7302494c804e080283f0005f0815401e52800540478e00038085f309000050801e083b11300035c803073762c027608167cb0002188168134f6800280267d8000c1277d000180801529003e40802c29c0c80022080011973d2448030,
  0xb12e0800260808df500670c800408036d100414c8044713bcc000c0b56c4005a2832800004080c7fd002dd8802018a628003a1cb3cc002c4665d4002808014a10449f4805608011c50021b0801008002c50083d0804a0800bc32b013c8006764110001208688d9000194802a52f208001e08017a5121ea4800608018fd006950805808000d301e840802c028768006c0803455000730806408005290109c8800e09bef402ec08010a51bdb0c85a20827aa90004f08012066824001608165b90000c0809619d7fc002601a578002a08008db00529c802e080004f08000ef69a0c90084081048d003510803206f1040070516d740018281124001808080ad00057c80440800647011d14800a080041b01aa90800c0801025001758800c08a5a0002c01ecb80064074d00003e0554240078065af4006ca1f5dc016e078ee00054080830b0013b8879e,
  0x800dcd004404803c0811ccb0004bc803e0800419004b50800c080222b0137d880060806ebd000d9480360800ec302140080280800b9300147080b00800a93002b308022080006b10464c8084138534003008023510029c480060813c7b003108800e0902995000044805808012310034bc808a080ee7b001b78805c08034ff000a00804e01eb74009601a5a8001823019800d00800883001f6880120802239000f6c801408007f797783480240800c25039f6480280318cc00244f985400445068e4000a0800805541260825203cd44020a4290180102080008303141c81f208009eb0a320080e407bfd80002080a59700067c8018bfdc1c00123351a0003a08007370676ec801408050d501345c80300800cb9046b1480a2080006b1090a0804808005950aba10801e08001c10097b4801c08000c501433480680800aed00958c800a039ee800ec08001f71c62e0805403953801b61a6ad400b215ee3802a0,
  0x3739580028082b1cf000078800208263330006bc803008005d52fa364802808086a5002e2c808601ca1800100802d61014208822a5467cc012ad31fa0004e4e69fc02421fac00007c01bc48000c0800337050df0801408015050019e880b4cad0600054349d78000a078ccc000610e828000808030910a5068804e0800ef90121c480280801efd025ecc808a080f277000d68800208043c7000eec80b80d173c03d4486ba4008a080026900cea8c1f006937800ae30e394000c080008339348c80308e79dc00140802c0f01ef0480a21e92080024430d50000c0d6e2800fcd4afa0018cda3158000c0800d8b0047508010cb64f00032087d2390000348016080001f0a0500800c08004c70138d8802a04acdc0074060d9c007608021850110408066080afd50074f480501cb1b40658143e5c00720803c530525c0801e,
  0x172058003a0854da900003c8008d2367c002208047c300ec70800c01d2f8007e080138b001644800808e926300002c8034080274d002f9480a42194640004080001f08d714801a1e0b60001c0806e810004c8843a01b5a4001005c274002608016550073b88010020a48005608006fd01246c800a2b4f5800960811fa5001c5c80142be13403f01f4ef400f608024170051e88082291f3c0018080329f0018e4801808041110005ac803001dc04000c0801a6b04569c80060623a0001e082db1b000234800c01aa54001e98e59000a251b9340032344698001620eb3c00180800049046cd48054080a693004044808008074b9001874803c08006c502c114805808002bd0144e48104045e240004587c4c000620e560001e34bb94003e08008230a0ca881ec0802ac502159081a27d841c006c0800833003e04800c080064920f2ec8032,
  0x80ab1900474880647acaf0003641b7940018026f1c005606437800100800af316cd2880300805e2b0181f880060803a0302ac0c81da08035d503d278825e080040702d6b48048080055d03339c800c02abc4006c096384006c05f8a4000208005e71ccc308048080877100b1a0800c0800d130096388054125e6001ea01ee94035c0804109016504800a08020c3018f0080480813f030000f080260e183c000c1220b40048080a1ad00038c80060813c9300071080602162b0002e0995ac006605b99800020800d1f080aa480220219c000240abca8001a04153c0016080098f05e9c8802613e73c01f808261110004b48054070e1c027c080f7bd0002b480d8080ded10036c481ce080143b11fdb08274a5d36800140802aeb0033e0800a045a74002a2cfb08001e080043f00a65c801e08000d307cc8080600800e3b01a9408048852a50005c,
  0x80ab0b0007fc808a25c358004009f894f00001880060800095080009d20c0c5002008109400100801525005f04805608000fb021ad080060800b99039f4485fe0495a8011408000df08004e1043f81002c4a37c8007e125354001c080017f0407948014422a64003c0802ce1001f9c802e08000490c0e888042080078d7a072480027d0c90001013a0d0001a05e6f4002408d824003a080540d02bda080d40800c83230578803608009a38912fc8022095a7ef000018801a0306ac00120800607347b90810234a7740028082575d000e4c804a080138b005eb880580800805023f58800c08000c508c100804403e548003c0800167052000800a75a3a4000c9e331c00e008004c101423c81a451b69c011a0800cb300129880f0080045d01ea78803a0807195000c54805601c258005e0802b9700fd2c80560a6430046e08381470005e48024080619d006ca48046a74a80001208083d50020c48002,
  0x8029a700344480020800af3020740800a23070c001a0800251087878808e0801591001284800e0801f0105eb4080100800b6502fee0801808001251ce150800edaf8fc00340804799000b048002080ec290031588012022394000a08038cf002490806828a1a0009408037a305bb4880020801d23001d6c800608000490a0988805a0800be90752ec810808008e1001b1480f40800925cdb0b4801a03be58001e0800c891a6a4c8036396260001808525c500025080300465500034086a9450001388030080002546ad48801808293b7000b2880a80b8f080062080004f080009531207d01980d928c01c8080044319dbe48216253328010e080fe4100212c808e0800a9700e6a0801e758244005a080002508004cd069c31000c110118004e6b439c0084080064900393c80f808137fb0017fc8022677d00008a08024fb00291c801e08020510684f0803008006c5003750800e05d5e4000a08003df0379e0801e0800cbb005c048044,
  0x829ce100074c803c0801021000ea48018c1efc4006a0831ac5000378800c08012c1008ca080020803c8900064c8016080051506357080060802429027a7480b6081e9c700027880d847690801500423c80082712b3c001868a33c0036591888002408000f14e4d408024082f86300028880240800c77003570800c0800be98de088808c080011508002ab096d01020827c3f0024606998403020296600010066e40001808005fb00cab08006740e8c000e08018850422d8807e039364000a036588000e08062ad0174a4802e947be0001e0801bbf0266c48032080017f0373c0800a080683900558c803e080003d08000c54982510012080127d06d2a48022080828500f4f88054080e545001020805c08002dd0196b880b40800527bc0c008028080010f17a1b0c0441441e80034080030508cdc0800e263eac0006150f6800120efa44013c0800d5500270c810853cebc03f60805d19010200831e,
  0xaea8c003c080135d3b50a48006195288001a03e72c00307c8e24004c0800aa94df424802408024a100260480f808177350001e48118096b71f00000c8014080080500a90480640807de9000e1c8012080007f08007f701e4b1000e7c49d400244a679400b404782400720800d6903d0a081de171b1c00f2060dc002b603e7b40078083bb0d00009c80360338280014122fb0002e0809e8f001b3c804a080042d1a4ce080c6080416500418c805e071e980008080468b003fc8804c1a445000f614e2b4000e4136f800349e4300005025bca00066b8fc9401cca23024004e0802947009f60807208000673e55b4801810065c00200801b5507e16c801c104394007a8d93200492080027702fa9481920ba1d800120801c8b00d96c803453180400060800067080011b022e01001aad1fac0046080ef45006b40802408236ad0002588062,
  0x180001724dadc80200280f4002808002b3014874801408000970e03a4801208003fb3a148080480800a85028f3080280800b7b048960802c0800107080021d0125190040173fe8002608084ef0001cc800a08004fd0043f8804a080aef5009c64809c0a9934005e080cf9b0002a080ce0800821001fcc86ac01d55c007e0c4710009c0800a670a10b8801e0802ce90049d4806208cc8930000388072be92c4000a080058f0036c08110080161903fb2080361dec1c001e1303880034b0a630001e080007f9b411480024064f0001008aa23d000030802406c5280044080085d43afe080e8323730004401cda800283fc79800600807e9b000b28800e080013d04fba48028099a7400c8080ac4f00019c82a0642cdc00b2080006d18f258801404eaf000165321ac0266047218010e080031334abdc80a6af0bf000300ad8500006080968f00035480424850a00012,
  0x11808000020fc16c005405abbc00040bb85400141da8cc01923ecc800082080a6c1000fe481b608049ab0016508066080c4a500026480140b13940024080023304798c801808000e54b295c8010089413f00003c801e080358d005b6880680801cf30291b8802e01c32c00c803dd74004608038ff000f0083f00800e8f03a9e0818217dcdc003a080966500b328801408003a9071680800c081040900029880ae20ebec00040802add00063c80f2080325d001d208018497b30000c08009550034a8805808005b3053b08807e081066d0001d480440803551003b2c80b2080094906d740835a08000fb02a78c802c08590c002a894560004638c13c00ea080016f016c8080320fed5c004208029ed011888809492043001f20927fc00aa0231b8008a0f4e1c00480800e351723ac80ac08004eb0bc6948038085e23700005c800602d44000640802ea30264d8804e,
  0x800b6f8834d480d60403e000144f04a8001008000df384e88800c08010e7001b00803008027950d52a081f46c770802980424680042083aff3000384817404ee34021008001c196db2480d2880ab800080f78e8000602d3ec003608002810250f0800608003550e09a4801808000e5080018d04dcbd00540336ac00160800c89002f40803008003d708004ff00de610038080100332a250806080027000dc08004250043988038080035b007b98800c08123d9000130804c1b81480084080360701581080f80800cb3001a20811803e9d000cc0800e6b00328880925e81e4000c08003df67300480a82cf5e4005e080d60f00111080260800b65017da482c4080008915aa3c8270081593b00013c8060218a14002e7e498000120b2d1c0030db12e4003e088d0d700008080520a3e0c009c02ba34006e08029c30274e8807c08003970093f080380800407008f2080280800d8b01b0308048,
  0x800a6f0260fc801239fa70000403601800c60802e8503c0b4806e08001b10307a08214691038009c08002e30c0fc080141cc26800245c99b0002e0864de700003c806e03e0080004080064d006c308036039eac001a0801b230426b080100801e0b0186f080c60800e090779c4820408092cb000324815c080062f080081500303d001a0806dc30016908006081763b0022848060198d7c00340810673001854801e05dae0001408001391e4ef8803c09acc001740c61b800240800acf00d750805a080307d036b14805a2a8ac800be0807fc3002e2c81920800029067a58c0ba08028df00366c800c08deb4100003c80443122e400042566a4002a0800bb90b3508806c0825ef1000fc0806e08202670000ac80a22086a0003c0805d670036b8801e17057c00368daf00002a08aee40066bd77e00010080004308000b5930cc1002002468000ae034664000608031910288e88186,
  0x80158300e3b480100800c07004e84805c5c0824008417a8e4007e080623b01c778809a07d43c00620801d7b06f6e08052a51ddc01504c24bc004808205af0007748024739f2c001408013810193948036038410000608082450001e4801e080092f002438801e08000e508001f3049fc5003c080015d078934802208004c70050708020089c90007602595c008a080181d000e1084a602fe7c007208008ad188b4080240804eb5000c08813e0808a7700a69c80ba0800f7f00416880b8080003d08005ad0c45a900780800955001b188158dae618004808005e7011458802208010af00363c8074036f3400589a32e4002a20df480042080499700279c801e0800e87252b28805c080958f0004408046165894001a0800fa7073e8080ae080901700621480460800f0d0ec2c8804209c8f400900813679001ecc81280262fc0280082bbdf0000fc814604b538009a080664d005a9c803e080110b244348805a,
  0x800bcb02f37080a4080065b1ed678819c082c70b00009080780470a00128283930001259b99400880801f510025ec800e1d924000044c5eb8006608055fd00036c8090a9d82c046e080009d2f859080443a84280012080a6f1005d04806008003ad0067cc801c3b4a14001a49c7380028080230b0339d88002032384003c7e66d4000c7a9ddc00428efa500066082a80b00008c801203884000220228cc013e3d4a0002ba080408700de0480ae38ed50001c080341b06484880720800b510225b4805a08016c30bb3e0801408001a308001c90b288900640fbd900170122810000c048c680006b73be400160212400056080259f002af480a21fbdf000a008002655f6a90808c8088380018081889f0001d8802207449c006802190400c4054ef404bc291d140048080009d30300c80120803b030708008086,
  0x107394001a0800b57037cb8807008006a1027948803e06e91401ea08c50b9000018809220383c035e6c2e38001408002f5070fd080941bbad8003665af9c0008a352b4001e098b7000a0044d90000e025de40018080013d0285ac8016081d20300016880180ea01800066cc0b4013a0801d750019b8804c0800cfb0287d0827808008bd01d32080162b977c001a08000490800095269801001608023f9019a04801a08003ad03fda0804003c2a0003e080009d195a9c80043871a4001e045c6000ec08016a902874880580398e8015c02b3e0006c2000003b1616881f82f48b801fe08063400380801ec10293e4801e0a961000360cd4d400280b346c001e08f91a900004880782acc48003e0801b73000afc801e0806b0f000bb08006399af4004e0801b3b008a58802803e898006808035bd0020188012081d9e900008c812a,
  0x64a40000740800a61001c2880040803b5f0131d0801e2540340024067dc4009602ffa001e0080062f0530a0834e01c10401b608036b903e7a88044028eb0000c766828000c080a02100f5e0803008007b500bc80807e0805d1300027480160800b2d0a8c78802c08007d344350080240800a1f00183880340802629000b1080061e6da400326399a0004620b1ac00202a1cb400400b271c004208302f900069080440802f29000598840008004c1028128831408057ef009ce080180800fef003a308042360e0c000a08007cd0897d88008027f6800283dc758003c0800419006840805c0800d2b001c4880180ce3980042baa144000c0800ed100388c803a5403a8000e0836833000314814e08002a106915080720457bc000263d9780010176358003c08008f5002670802c0276680030084560d000218804e0817deb0019dc8216081fd99000070803a,
  0x8007ed00b52c80e40803f65009aa4801e01f140013a08089db013234830009fefc000a080011501f9c8802a07ac1c006008098b100036c80020801085004e20801c08000a70a60f880066a122c00182714dc00600b607c001267d898001e1384140006047700001813b030003097cc500086080011505ccd480960838305000218801202f8cc001608004d50238f8805a0ea26400b418804c00600801597001dc480f21b31e800a8080952d0022d8804e080016f01276c800a08013bb30ddb8802a4266fc00a22d09f0004e01abbc02242c25d401da08008bf001da8814808101ed0002588054080150b00cfc0801a024b6c001c080d0210034a4802087385400cc08002ef00f5fc81d4080179503736480be0800251080051b00c2e9002a08001af05bb0c803608029d502233880320800f070024d4800a080326f0271e08002a9f2f4008a0ff6f80004,
  0x80046305f9f0801e0837c6d0000bc802a080010f32d9808018080092501265080224826c40038080ad65000904804e08002510d490080840800c73031ac8801008020ff0c9a688044096cb001080801f0f03164082a001a600010c5a5388004e08005153bc004800e08f74e7000010806008017d5056950803a08022db0024e481d056b08403d608001677fcef080260801bef008c44801004db44004a1119b00006060fac002208427f1000420801205cbd40008082fdc100021480820801d4b0081188140080380500a0488028664e48000c0792c0002008010b1001f0080340800c9d0015d8800e0bbc01b000004803608729050001d080e408003d70075088288080493d0009b881800803aa5048f3880b2d6ae5c003c080013709f5c4800ed46ec0009008042290240a0806408001914fa208802009a3a8008208109e700012c80022bfc30002a4c8b5c001e0800d81003b80810c2afb280012,
  0x800377088fec8008148cb400ac0800133c219fc8002a5ec48005875f078001a0d8c64002808026050006fc8024080251308e5548018096b94002a7bf7c8007808001a508003ad010f69002c0805c470015a0801c020bf8000c9d2b7000781855e0003602d7ec0060080008309030c80140800a930b3fe480a801e37c008203dfc800120800823056a54802a42abc0001e082051f000bdc80020800ffd0dd780805e08020a1000d74803c0804f190011dc809c7d5ca40030080163d002a24803e080002b080038b0e3799001c027c000014d29148005871f59800c6101a54000c080003504ac0482ac080017f7490c4801416d31400400deedc00ba08018eb018390841a08002bd440a5480cc0b4984002ab6ffd00014080540d0339288054080a0ab001e2080181021d000400809257000330803008001d3291d508008080795d002e00802a080107300fadc804e,
  0x800f5b0072f8805228de74006810169c0036673b6800762158a40026080055d076280800a08006c502613c803880224c000601d330001e0801c3d000ab484900813e6d00282c81380807bc7000654805408000b5022bcc803c08a81f300002480680801b59083134813c08001d3161e1480ba0806c83007b48800802ea08001e117ebc009608a98fb0000b08036080a8a9003694820a082b4830002f080220800d3f0b01fc803808000f1b5a5b48004080013901de148036080085fc6c678803202480c000a0805a8500057080020800e7103357480100800ceb0382d480f20a7ca39000008841a0c0babd000004804c021b7c01c4084f8e50001048082080024b00b6d0801808cccc5000060809008008ef086a0080141077e800241165f0001008224a5000a50802adc0b9c000608006230080d08018080089b0b1060803e35ab0c0058718f1400060800337013e18806008005cb091a5880420779340048,
  0x8191dd0006a4808430679400b212e850061808005ad003fc0802c0802287068bd8805408005db0fa9408004080094d06dd88800216aa5c0006a53c280054080a1fb002b008022080753b0009fc802cd00754002a0800b8d002f50804c100002f13d5f88098091928001008017631f43b8803ec1fc3c000c182044001c47d09c03000896a5d00005480560804819003fb0800a0a0fd4002c0800b2900628c80180801ef70054a4808e0af5a8001a08102df005dac8012080118d00c86080600800329019a20803008006c500338080280f67500002043bc4009608021d7000e0080060808cc500026c8172d683f00104080de3b00089881a20847bc01920547e000022bf504001608b1569000090800826a620008a020ecc00360800035110f2080b830885000363d941c01ca080187104d7b08136080009702ad8c80360f3288004a08004ff009d9c8036,
  0x81ef250000848080080429700fcdc80280be46400060800c07097e30801837e5a000203e25a000120801efd06d06c80102e677c002008014b10067848022080067953bc98805ab48a3c001e039e880168090585900001880380985935000028802a082777b0001b48016be6668009608e6ec00189b9d3c000e0922900016d7f25c009008248e10006e4808c0800af10044cc81e608854a700004085b8080295d001c90805e0bf31c000608161f90002e8804aa740d4000a10566000080801f4b002530803c635768001e09c294d0000148082a6add80012bae394001e080e125002388801825cb4800480a4838005a08000a701f59c8008dd8fcc0058039954005a0393f0003eccf104003ad21fe00008118f9000700808f8d0004b080666a5d8c01320e214000600815091001080802465d2b8006e,
  0x11170800205734880004c46590000e06727c001e07a708000606c68c009408005ab01035c801a2523b0007e2daea4004e0804db300738880460710c400020800089080009d02747900601acea800120800c6114488c804608001cf27c048806e08023f308e9e4806608002efa09790804808000ad06904080521648bc008a085d66700010880200846c9100015880780868005000038824c08003df20e3408076080293f01098c81620872b21000090811408001a31e09d883b6413494000c0805b4b001724801001be4c002c289e9400243003ac00880a63c3f00000c805608000b50161988004080066508007c9002d610008555e90000a816f24000608000bf0800137053a310072080230b02d81c802a08038e3000888807208044bf00609c818847c6ec004eb93768004808185270001b880e4080044f02b37085520fc814015408000253202bc803c2a4a7c007a08001f312b7888016,
  0x8010510438a0801e08015650138bc80e40820555000b84802e74d6c0000808002cf07c5d0801608256c008a0803d1b0482d0803c0801871000c7880bc0800a8b0089808244080026b00a488802a0df8fc00aa080038b437810803433283802a8080062b00293880a808001750191988378d27198003a080668901596c803808066b50033c4801008001859dfe548036085fc8001a3dcc64003063f43c001e080178d0f3ed880165e0e0c00366094800018644430003208088030031fc802a0856b4300011880309e9818003408032f30022b0801208043eb0082bc80ba01f54800560802051056284807c0800af1097e84801e3d570800141d2df0005e080d2c700039c82b890df74041408005dbdad21c81740805c8902871c811a0800095171cc08012175df4000e08044a1000680804e0bf06c001e080093500eea88012034954005208002bd032e20c01a080074b0064f4800a,
  0x8000ef080023907b549005208317a50002c4803802af5c0006080080f003e38800a2da11c004e08000d3dad8b8808408002e7011a90801208029e300399c807408009430bd134814e0a378802a81f1758001c08001154ebc4080080826b75000070800663b1dc004e0845e5d00042880101a7c48000c080038f9786f08036128a6c0008080095f0153bc807004092c008c20753c01300801e2f07ff8c822a08001a300a62880820f834c002a080444501dc7080540800071080011905d799001a08001070234f4801e6f296800541b4ed0002e2e9c2c00080800e4b002084803c04041400160810c690009008102085cacd0002c4804405f884050e082d9d9000318805008696730000b880240235f00090080026b022c108058335b20006c1015f8002c01f210001c082097b000108814c0801697038ba0802e080263502c75480d42f6ef4010cc0f774003008036310060848002,
  0x75cd4002853447400441149dc002a08002931118f8801c0824f29000d20800c05b48800081890980018080152b0087b8803a08850c3000024806201a810005208265eb00057c801a9d157800cabc03f404e620f56800e605a8a4002208008270075d880560a82840042087b680064080048bb6d2d0804e0800f4f0cdfa48014ce312c002a08001f302aaa88030045a28002a0c00bc008e1abc980008a7870800040376b0007808003d7008ee0801a0802c0900c83c803001b124006a08038c500349880080801b6b0bcc68806402a1e0005a0b22e4012c02feec025a080009708000a3324761002408001911324788058080177b005ad8810e0804d810144b482721ab10800540c4f00000c08930e5000118802a39532c003410fe540080af0394009c08a3b8500001c80600aa2c4004e03f05800a8,
  0x8022030103cc803aa2c4c8007e04ea4400600810b250016748044bf371c002e29959800d47eef000094080314300199881b80816ecd0000e881240800107080035906e821042e08c2a61000014828ed1b6880004080d8cd0053a0802008000ad106c608066217b4c0046080006d080038b081c7900380801c330064b880401264c800d825d86800422779ec000603298800120510e400320801c2d001fd0802405f2e800300bd3c8003008001850800223034a0900226196d400aa080035f009e50809c04b7a8007c0801c7300a980800608016bd016a1c83a222d49000a4465008006a547d4c0096031a8801f8080122b01789882ac0801147012360802c586fe8001e01a44c0052982ed8000e2119cc000c0800e59008a5c8012080026918b3b0804c09f4080068879ba8002e3911dc0026044900000c081333d001ca88012,
  0x82996b0008fc800406629400323fc130010e08009a3014fe4801808002ab061424802489a2bc004c08007c9007bfc803e08036e3001e88805213359c0054080c839003abc8014035b3c00dc08211b70001748138080def500756c800eb83f9000060802f09018cf4801c080032b2503a4805a01e73800500a2ed80018080f319001d08803a080122900191480d404123c001c1e8cdc002a0801343031e0080120800e5709746480140800f3102be1c806612f1e800301c3568028c08008710432f0806e0f604403c602baa801e41cd4c0007849dd30001419deb800300e99080040058068002487c30000360726540078080170f00225c8006080058fad81588030080050909f288801a080491900065c80be0822145000468802c0b3e3000220800b476a7d84800c080bd6700480c801a0800bfb2934208030b9d740002808032b3001fb0801a,
  0x3ffe0800e40840b0000a0841ef7000174800e08000a320bd0080460908ff7000024800815f5a4004e08003a90177888066074fa40034080ac090001bc805a6706e0027236d12401320805bf30070e8810e084c04010e08008510584e08210080024b055840808a0883f8d00008c8028080067f0059c4801e08000a301ffe0803608713d5000024803c09db54003616179000de08007e131eda4801e080065b041028809e08098a700e884803602ea50002808002cf106fe080a808011450020d08012d0cefc00609002ac001e0800eb14dc0d080782d8a0000082362f000460a553400321bb30001360cc234013208000b503b2508018080028701d400802a3a2e640050081f1dd00009480581d3dfc00560bfe10003c15f39800467c1e2c002c01b20c003402cd9c016e086b83f0000f0840e08006ad13d2bc801a0867c250000408042,
  0xb719ac0034355fbc002403e1e4001e0256c8000e0694dc03d208006850088b8800c089270001c05b33800480831f37000498807e0800281039f9c8006055bc0003808005ad00721080b204736401c40805a0d0002e4819e08050830002d88054080007f01c000802e04386c00720294c0003e0800af303f034803004f48c003408001cd3accbc804808029030660fc80f6080d32b005100803803e8300010bd10500030080ba250006f0801e0834f9f0008c480ae08000a308002bd01cf390014d77a1001a21b7074015e08002cf008890810c2cef08001802caa8006e093334004c08058f9002c7c8014564a9c0040add654002a0812f71000588802603dcdc00280ac35c0240081339100044482be09e700001e0804db30013748098085e5c00120805f09007c108004080077307e04880061bdf8c0002029a580030,
  0x2e830001408058d3000ef8800a080175d01cfbc806e08018e5000f88805a17b6fc000a0800c8349d0d0801203d74c00ce081489f0003b080de08010390041148046080004f080006510ba09008006f098000c080037102e9f08036766ba4003ab61810000608093ef0004d480500e0cd4000a15a4d0003c0862221000228816208676f30000e4808c092e4c000c09934c0006080588d00a3e8804e0945dbf00002c806056ab24014404e6d400ae6c54b8040808000e517a08880285e2498005608bdd630000648004080010101a13c8056080632f0006b8808e3f7bb4009e0807b710137e0805224f36c004e030a20005a0802dd300e9ac800c08000df02109c8012ca71f0002c08052a5000458803c694120000408000c5aaf7488054030510006269931c002aa0b7280256180000508000fb779bed005a080032b6c22f88012080184905168480140232c4000c,
  0x4868c4007a03d1c80040080068500a30880420819cff0010bc8042020fd0000e0645ac004008b56930000248006ca63f800321b9f64000a1dd810001a0800aed0221b4807608003a90546308098080f7b1005f0080528740bc016a8e7d2800647cbfc000d82177d00108080139301cb00809c08016070aec1880440800035080074b0514c102140801e4d006978800203e6e400be080047f0098e880260833a2b00015482aa080274d0141d8809e08008ad082294809a08009e3045d68804a127394005a080cc430027408046080330700516c8014081863d0002b4802a080585b018718800cb1c6200030bbd3c0009a1fb054001ad42858005403a0d000a81e40a0009c080006508000950c47690024080164f11fba0801c08011ab02ddc880aa080316d004cb480100800ce5014b14800c242e440020a4999c006a080098f007d88811a0bce44012c08026830e289c85d6,
  0x801f0f002878803408002b305364080201d18000028082d4b700009080060808acd00074480300828d3500096c801e080a8a9003978801e0811509004b24800e1739300028080215b000ae08014080004708000491d0f19001c080004f691e0080680800d55014ab0800408008bd00217880663cfec4005c07868c00580801115027ccc831808002bd48641484bc08011450719dc80060c24c0000e0805e9f000e44804008024cb06cf2480c20802d3b0aa7e0802a02304400420800859630718803a0906fc001e46d448001acb70c4000a08000df22767080260a4dc4008a086282b000050804608022750160448080080043f00854c8018080035b08a9ec800a1ea0200044080014b1718f8805a08005cb01e58c80340801247046194807480fb84000c0800f67006cd480fc195f040534078db402ac13ebd400b80802bfd0067ec8032025f7000060c052c000a0800199019770806061dd300012,
  0x8024cd0692b8802a06dac4002a4a82c00024080a1c3001578800e08006fb78b27c800608003fd5631b080c40819c37002388804ed1d0b40006080179b07866080180802b3d015e10805a08023b100e0f4800608033f101839080a202efa4008008007bb00430c802e0819c55000330831201abbc0014094ba3300001480640802be7005d848044d01d4c047e8f7858000c0802c930009608020080032b6291e080160804ffd021a8c805ad16c4000240800db71c8a68808608049e100039480ee0c8d900014035e48000605284c00408b6b0c0002133fd8001c03d7a0007e72a104000e08014cb0014a8800c09e00a1000010801e15da840046054f7800240479a000204760e00006064b1400160801da70071e880681d5e6803d8080aba70008a880b4080078d025c00807c0ea34800d40800f59069520825808050ef02033081f80843105000040800c,
  0x75c700040080037301d9d0801e1b234c001ab75620003c09c69801f08b8498002c080f595000170800c0803ab7001dd8801e080078d74e1548072085b94900003883c405f2b002de0830cfb000764808817f8ec00d8080125307377c800608038dd0034f8800e08057af009bcc802208049e50215b8803298ee940004051dbc0008080059300c29c807001fe0c0002090bf800240276a000700801945001bc0801256f61c00f8080d8250036a4800c080170f0ac86480760807019003948803e21c62c008e100007f0812d0801408b122100008880f0022ec8022e0800be9002cec86a808010e7025c64802408000bf0dc03c80040800e8f00801c803008003590dfd1c803808021c100111480882e583400363d5e4000024249c4004e080003d09e1a080280808495000510800c05d5e80012084fd9f000054800c03357c001208027b3001f088048dc0ed80030,
  0x8007ed01d484801e080037100fd208002080011908005c900df3d00523b176800066b7f9c004e080109312f3f0800e0800445003a04804e0820cbd0001b8807010d3b80092232a9c00702f00940666080047f0aa628805403954000120800355005d0c801e0801867000960808c088c6b1000028807c0787b0001a08029830076ac8030080976f00e84c80420e1ff8001003d7e80054080098f00b610805408016930204a88128026a580040143bc80020080041b0058e88034080004308004cf061891000c08013bb13ba98804e577b6c004208005cb16d23880865c88ec001608013910022e080380686500048080e7e9000a6081780807159016bf08336080364f004d1c8306638b080014698db0003c080025f0112188006080cfcd00175c807c15fb340038084b9a30002e4808e2446f8000608735f10001bc80e05c1e8c006003761c0018a93b4400780213740006,
  0x32cdf001b80806cfd000a008070080007f059820801e08001c103bebc8002026560003a117a8c0042d94e08002a080044304877480360bbed8000e080021d04b6348088080014b08003f1024b4d009e19d74000100800bf5007860801a42472c00b808009c707122c800c080da050030fc80120786c0007a08010852f362c80221619e8003208018370138348046b72748000608006cd097374801203616800200264f800160cf804003e03e680002e0800bb903d374802a08000471692f0800c23257800081a7118000c48dd30001001e0f0004a06620c0004081c54f00116480501752f400f4080b0510040bc82820800b7b50e54883da08001510bafa4816c109af40008080f73100055c803c02d2ec00780875c3700007c803001d95c00cc0a3b5c00b4020a4c00040802e57000984801a0c06b8009a0800c0700522c800c,
  0x1d840002808000c716c23080fc0d417801340800265213eb0802e0801ec506356481bc056904007401ecdc05c401b82c00060800bdd042f4080460805a2f000dd4800e920228002805a1c8001a0852381000104800c08010b100133c8016083b84b0001b0801a2dd8a4001c086a10500006c802a0802d49008610805001d47000ee08a72e100002480aa04ab400010386a60001208007b5012aa480424be478002a24e604001e080001708005d11de909002c080127d0032308012080041900943c80420803611000ae88034080015b1e6900802c5821e80006779c8c00900643c400ba08190850004d880ea07e604010294a03002fa08019db0012048234a4fc8c001029b85400920800a3d0016308034080071f09e0b880060800c730de38480480800067066d8c8050084a6f300044c801608000e5155dc0801e080017509ef1c802608001fd9c2098805e3547140006,
  0xa3f490001c01dc8800500803c29005db886ded1149c005a01d7b80028060a68001e08eff2300003c805a3a58b80036080071f03d35c807e08000e50169e08054082d341000558812221223c002801ea44000e024718000408028310039c080200800061069b0080240f7288005a0800a61021b24801605887800b6080128f3a01a48058080017b080029500a135001a0d1d9800ca03cf3c000c034f740042936c48000c0800445023dc080020801e49009194800a08069e3000cd8832c1bd610002e0bf3c4023a080035f9ccc008410482ba0001e1974a4003c0801e2b00251c80180803d0d00902c802802c274003608993370000c0800e08004bd00a4e4802a0800ac159bcf0800608002ab01534c801c0813711000a74800e0ba8f0000c176fc8005e08f6ddb000024807208012df0412c8809608042550086ac80841af2ec002c2781c40036,
  0x299d80030917648005808001cf0aabf8807a19909c00dc08045d900ef4c827032ad1400060800241034f8080201fd2c0000a0801855004d4c803813807c017e028140009008011c502fbe081d008001d314a200c28201b724006601cf9000de0b3b54001c08001df03ccfc80240800a5700aa94800e1855a800162981c4002cae26b4004001cfa4009c08023090aab8c800e080392f01088083e40828ad10000e8804824c1d8003408107c3003240802a028cec0078080109100a8248030080467f0007a4801238ddf80012080028d37cf74801e080378d036e5883424c502400660804f7b0013f8804263e214002a08006a3025ef0801a41c87c00160804d33013fb08008080df2b00200080161069a4003620e8180032080154107e6ec80245d93dc000a0eb2a800f2025dd400ac08004cf11478c805008001f3045c64801e,
  0xff23800340800577049ef0818c081193300016880c009c22800c8040f18037c08001b7011eb0824208286d30002fc8024a73da4000a080076d002c7080b0080099b0023b08040250bf00014081018900086880240806703012aa0821c0801d2300641880180a39039000008803408004bd004fb08008402dc0002207881c000c0800a130402e48024b4b9dc002c0801529086c44805e031e1800020800c9d017ad4804e37f32800fa08018430037a4802a080006d0ca260805027ad80001c08006a102e99882ea0e3aac06000804ea1009bb48016854478000c0800161016fb08024029568000808051cb00153880aeda3014004c080c4eb004d34801a31cc90000408002e70955688014080059f01a480804670aab4000c080f791003714800c0800f4f16845c8012080000d1393e080540f1908000e06d5bc00a208009eb11f0a8802a08c1dc008e01ced80080,
  0x403c0001808009fd008210801828976000060800083480ac4802a080006702cb008048080050b1b8570807608052c7002f1c8008080055100504480be127308004a5ad8940042080299b00b6e0801e09583c003c08008c3060a9c800c39d67c0034080013308004bd02861500666bb4a0002c065cc8006a08020ff00492c80123d5330006c080005306169880eab932ec02e208007cd00b820832a01dd3c01e2088e6800220800a7f00f24c800e48a2e8000c08005111c3a30801207f3c4003406294c00c2037e8000a0080386f0096c0800c08bd9eb000078801e0abedc005c080028100aed4800c080081500a39c80c60801c130020f0805808250150005a08002160064001c35ea1c001e08007450224e8801204ad8400020800593018c408016080062f008dfc80600800e7d18bebc80022aa030006c0800503003c38800c0743600064147af80020,
  0x8009ef00839480e6080063d1115a8808a08d8a400342b8a14007e080008bce06d082163c1b3c0018859b3c00e018a34c01c80b8a8ef00000481cc08000ef0800257014b4500fc06d2cc0044080109307acfc8018080cabb00217c8028083212f000174809608000b308000d301b7e10032058184009c4484e400d201a5a0009c080e879000ae88006080290305f8ac802203913800600804b59008688808a080016102391c834e02bf6800082c6a58003a0800edb1741d48002100660001c08012b30070f880480e9a78007a0c589c00a81ffec400060813c5d001ac88034080c0d9002b20813808006ad2bd7908060cd86f0000219201c000a01b288000e0801a2d0ec0448018026834002408350fb00007c803001af14002a0379f0002408004091326088138054398010c080005902c10083d27e4ecc005c2394d4004e0803dab0005d88024,
  0x9346bc005a985008002c091430000426fdd800903ad77802ee08019ab1dc0c4819285b3d8000e08022f702d4cc804c082a6d300006c801a08015bb019fa08036444a840144080014b01885480e2957348022e0803e1d0008dc802008060230022cc800608004cd0620c080120806cc70046fc80068d58900028080c0190017408006080011900e1b4801e080eaf5000bb88036081b56500015c80140808ac10038bc81360806ac90003a881341f7c3002380801d390014a08062084016f0000ac800c08112ed0000dc801c080012508004d50392ad001e118dd0007e080643900857480b008089d100f06481b60230080222080a6e70001b48024080003b8f5174804ea43ba000160802a8303483c80dadcfa80005e0691ec000608006f70097f8802c0354e0001008012791895408024226638000608003f5007cec80360809c35000180801808077c500111080020800cb9009efc801617a3600066,
  0x85e3f70001048108080f01d0004f482a60255e0031c08027d102b0688006a64dcc00062bc9b0002c08001a373f5e880d8080413b02dcf8809ac10314003802cca4007608001253021d8800c05262000905af9000038080011b19bef080120803bad0099f4800c08029750069dc80040802a970006fc80120802f7d0a630880a2091dc4001e6997f8007e3afc8c000ea2b69001000d1f10002a15021c00b608002a508003b901a331033c799dd804020816d7b000494800c0802a4f01ad4c801e109f00002a0812ed700121c8034080370100bc6480860800b23b8f9b88024080061fca5950805e0802263014ae4800206aa9000160488c4004e0599e800300807bf100370880cc02403000120802f6f00e57480e6080015100fc80804624066c00180216e4003c0804d8d001fec80247ce3cc006e08079cd00bf18803abbc6ec00d42138ec0028,
  0xa7a3eb00000c80ce08051a10002f080700800acf1958708008048e60000c0802405028168803662eb64009c052f6c00fa2d00f000bc080813b001f7880782a7cd80006036bec0108374354009c17b9e400dc066e6404b80814d850001c4801c08000b5025b84802608021f50abc088004066540000c0802615005358801e054fb400540e9a9c00240c1d640054238ac401a09bdcec013008036bb003414802a0800059080035b0a9561004e0801a23013fa48074080052f69851c801008000ef080031d01c3a50012bfdcd8002a080e09f0006cc803e08018ad05889880600a7f2fb000008800a080073700a77c803208368810005b0804608001f7303e4c80c8042d84002803432c00480800a6fc5d3fc800e082273300008880300800fd909899881720271a4004e08008cb004c68800808b6b9900005881600811d6500052880a4256300000a0f6f24000608140990001e08032,
  0x80c065008614800ad98c0000600800af10f5dc0800e0801c3d1593f480300823d83000184806a0c78f00032b1bd7400842583d40016084748f0003a8800c080074f017940802447f658001e080006108000c1026a85002a08a1a430000a880a80805bc900bb08806825c4a80030415c78003cbd4c10002a022dcc0004080017503e6c4805a373620005c0800c07005f78806c0298f0003608069df006254802e0805c290003a880026ec2c40022080083f33ef4080a801b33000a203b3c40006082aa00032080043f21ee548004023db400920800c778ee6d0804e0801b550ee33c807e17bfe8020e080645d01d31c8606080803f004410802641c9a4000408000530b2bcc80440520f400300e13ac003a08127150044a08002080065b00bedc80120801aff0065c8804c08554cb0000608026cfe384000ccb33a4009408001b1052c2c808a08002ef15aa40802a,
  0x10076c006c10373c001e08007550419c080640833ec500073880c68ea724001225ec18001a085365300034480a021402c004208043ed04bff0802a08004cd09350480320800fb5483ab880460bd59402ae080030523ce10801808001eb0ef000800a0800d79002a84803e3ed0100028081eb0f000420819e08001e704577482de030878015408003d7070380808478f73800e408001c9384ab080260805deb0021ac800ccc5e7c002a0803bb7007fd8805a0b9734000408039dd0071dc801a0804a3901b478802408006d3328fc0800c6907780034319bc000b4080230b0007c8805a03d4ac00080866e4d00004c805a08000670a59e0800a0800de717e14c806604728000ce080150513f11480de55b988004c043bf0003e081e353000104801c0fe2bc0002080062b122c08801e0801025007f6c805e08031a90802e080740800d0f05afc8873008000f1080026b02758900a20516fc0020,
  0x80217d0157a4809808001bb1199b4804812098c000c01d1d4003a038d78001208d674d00003c80a824aa4c002a1923f00018080020b080030101bde100721093ec001a0801127359c088024081bd9d000640810cd285080060032088006804424800e20ea3cc01040d4a6403fc7d452c003a0fb460004408010910392d8803a1cdb5c00c8031acc022210d270001208392ff00005c80700802c5900069c801208a3780008080006d08001b1038d3900300803a5b0101988004081f6eb000150803c627f480030d40c8800120ba11400060802c39024858804e0804121033dd480d20800c256ca1e88050080826f00095880e40802cdb0a49c0812c056d880004d9d160006808a670000a8fd00c032601d090015acf3fb400b408000f10e97b4801239d350000e2ef3ac002801f7dc00420b0d000056,
  0x801b3100e790806808014210131808054038f7800360800d8b00df948082080dde9006648806008028bb00937880a20823c1100012c8062080099b00256081240800d4f1d9c288026080232f00482c80ae080020900d67081c0080016709f150822408036e903f508818a0800d1f03cd748002086010f0000b080240e22e800221521540062084b57500008081b40d0b4800380368c80078211408000408006790d005080362ec6a4002a0e1330001e0800017080050b290c7d00500800053239e7c80580806c9b000ef48006080e4230050e880c0080008b080028103676900a208014a101857c807a04c8a000300801223180f40801208d8ec00300833fa100012480de4b8c00033c0458780036555904003a08016970236b880301afc88004808000c51dfbc88086020114002802343c001208017bf006528800c080735b012360805a080064100687c81641455dc01ea08003a1c958b08044080010f00e4888172,
  0x800c5f0606ec800a080016700a380800e0685dc005e0801085004c08814631c13c007e034d600028094e95100003080080875817000040803c2adc78004601baec004448a364002a081452b0009a0801e01d914004e0383d8032e0833dc0240082ccd50001a4815e08002ef90d85080e41afa88003408032ad00b7c0806ccd7898001e08364550006b4806ec22af000dc0800e4b006828803c080001d080041b0ee9214038080033505c9b0801e1b9634001c0800199080061f00ed9d00080675d4000c0800eb76531c480d20801a7b04db90804c081eb2f000a3880ba0501fc006208157670025a0802a28e8fc00280805c510008648036094d49d0000308074080277f0006c882f80800c11004a5881e88a6b4800b408001c9048680803a0800407080040900387d0008080e3c007e17c600000a080738d004fa4805a0800c9527b95880605a5028008c080004908001d308692100b20802a5503d1048156,
  0x81eb510002b480a2830180002a080065b042604801c2a7a4c0020153d4c00165556d8000e0869ed50000748144080279507abb48156725cc800280813649000408801ea4c334001e0299d000180803533001d40803c080141b02971880240800cfb028080809008005d504f4a081c8cb3190015e082265d000304804c04d454021c7b35f401c4080630d001514802e081e87d000120802a0823cab000c6c80860802485120500801c0803a870627a8801a035dbc0004080e593000b64801a3907280010080f2ff000108800808001250539c880120800e173a558480721822a0009a0800c830091a481a008029e3000c6480360803307004640809a080468d000e04803c0806ac100660c833c080157f01451482845fd26c007c080008341d42c80ec0f2c540022074a000038a9c610000a08001c900e55c81080800cb902604c802a08698090001688044083bc170000d0804602b80c0038,
  0xbe04e000360801f750031fc8046082a9e90005e88020dcb248002a080241907e95c8048152c0c002213ea80001a0805a17005714810c07dcf402ee1691b80050080064d005b488052080091d0080f4801a06bda00072080e8a50005cc805a03614800400802b7b03a9c8846408178df000d00800c08136fd0000f8804608056f300183c800808b1f130000448006080bf8d003140803417de28002c080002b309380802e0fca440096048648006cd9656000d80804b07000570801802a3c00014080028101ad288018080015b00e0a8800608005b328d7ac80060b91d000300a9090002408762c500009880540ef0800028036c3000f20249440006812cc000302e8d6000ba08005a701779481660801a17007ce081220800107071dec80c408002c56c90b4802008006df08cbcc80ca0f6f0002180800b5d61aa50800605152400940822a750006b480ec,
  0x213db400283de27c02ee06daa004b86091900018080118d099f80803c084828f0000f8801e080133710ca6c8046b32740005a590364001a080c7800485ba2280024080954b000980800c06411800403079f8002405c3a000120836499000114801e08002a550cc4080481a1d50000c08001cf00edd88038080011507be68805230960c004a0954100120b889b0000c08023b1002048800408000c107c7708056080122301b2b4804e1bb1c802041d30c005dc09f598001008031db001ed880180947c6d00001880241ca13000540247c8005407da60000c278118001808001fd00b8c8803808029470009b880280800f07002ad880120800233080033d00843d000c5798340006080008b19d610802c1ff138001c9d2b400192080083303a6a4806eaf0fc0003a03e0f400080839a790000648022080e183000fd8808c,
  0xbacc7000469d32840050030634002808002590097ec80b608003290e06c8817a0803899040da4820201fb90006ca1c2c8004a01a8cc000a080026b223b308014441d4800040801bd117eaa0800205fc6c00489a693400120801d4b000b688016c17e5c002a0801e0b01ec7880320cd43190000048012a41920000a6bdf2400480800e2f1e46a4801a9272c8007008003b303c3d8802a99578400320800283008b70807e22d15c0082080037300663081760800a7f00337484900801da707974c81be0807a1b005ee880487da02801020804f2d000b5c805437c0b4003008006a30021d48048080085118777480100800d0f023d3c800e0800191040180801ea1eb1c002e19e138001801b2b8002a080279d002d2480320800ed1016000805e0800943001974807e08000c51eda58800e080440903c85480340d005c001e0776280096de17dc0188,
  0x1d3c00004208001b102b564804606da7000141051b8000608039bf0025048030080c1bd000254805a08001a56c0308801c0800a97379650800c080050900e5088002080968f00bfb4802e080443b0155b8803008019ed152f88800e0803ec30003dc80ca0804bd900178880ae0623ac006625d64003900810519002fa080320be8cd3000004801008008c3002c7c80c8080ab0d000a24802827012c054027480c001a09f54ab00000880060802b27022a0c80180438f400060804f3f000a408046c2b8b40030081642f000354802a143d0000080802e97012ef0803c665cc800300bc9080028025f08000c11bf50005c0adaf800908e2f98001023389800140801349059ad08040aa8bf000020801693001e14802808182e1001464803e0826f03000f40807e0b97a450000048022237f000008081ac4700203080b408000fb0b6c38800a081cb4300128480b6c774e8036c,
  0x80178d00fc40801c0801ff310dfe88062081cc9d000514806c11f84c0250080011501fdc480200801a2f0061248016080004708002091531e1005008000950fca40800a0800a75002304805a0801d99004f0880360802b6d015d2c807814e9ec000e098f0000e808006fd003ff08006080556700693c824e080153d02942882580886ee50000c880b20a9c8c00ec42ba34005a0800a93002f688028080035b694d88802c08fe80700004080180800a6700bc90801c01b46800360a24a3b00000c80800803cd100112c800608001250174a080a008a64db00006080240802cff02905880960b0094001e0800a99005790808a08280d3000b4c8038807674020208001390f2f288030903fa80062080b435002dac805208260cb0001e08036032784003c080babf0063b480c60845af900051082f0080009708000c7030f11031c08004ff26428880020b594c003a08001af373f2080300e1fc00032066be400180a65340052081ee4d0002288044,
  0x4eebc0184022f8c00ba0823a89000c78801208b3a7f000084806eac08e800480e42680022080db67000fcc8032226b700010080541101f9b0808c0804d2700567883a816730801800800b9900149880ae24af1c001007dae4000e176710000c02ef1800a8085e86100008880721a1c140064080314b058224806cd9a79c008c0287e400d608011ef00b760803c08017e90110e8804eac791c001e0803a5b002f708042083c35300018c81760842ded000160808e0816cc006c08017f30088ec803e0815e0b0031d0801024ba300078080260f0023a0803e080ae4900056c807e272318026208001b16c033c81b80839eb1000074816e61709800601ab558002216b42c006c053ed4005a0a12380032293e6c00820800dcd009ea080020408c40060080097104c4b48016080483d0421b080601d0cd0003608000250741848002,
  0x717484003a0805639005928804eab5acc0084080001f0800737078e1d01c80800f0d00504c802a10000436b4450811001df300028087d7830000c08030242ca00002083358f0002b48034080024b0d1334802c0624640196a358700120a8687000020859ced00011c80721e8ba800183ca3a8002a052cf4000408036110186248020030e6c006cb318cc003608038d5000b78804608007ed00ab3c8132080092b043db880320803c6500949c800c08003d7594afc80180805245018b4480940800c6d04593c81104923a4004c087468300003c805c05ab2401200822b67000e7480b2080006108000b503a62101ee080033d1fa2b480120c0260008e08018b3000b64839e05ee58002a0378ac00360801afb009a28802e34272c007208235f70005b880c6b21d9c0066080154301b8d0801e0fd77c001e76e978001a08025ab0006a480ae01a8a80010080819d0011588032,
  0xcceb0c005a080115f08de6080120804fa9002be48082097278001208001a538f61c801408001eb03d34c8028080043f02a594801401bd3c00b2080064d005790805c0800e35002738812008070c700f56880e808005110589f880f202226400960401a8004c0800115080011b1b1ce10018043050000c708408001ec845340026080f2a7002470801e0e58dc0564080cec900064c802a0805f11008c98801c04b0c000a27b21fc0006080aa39001b3080780800bf5003480800e02c4a4003c08014752c23cc805e08001bb014c10802a08008ef41148c80360800b5d0014d0802c9bf8a800100800bfb01b6d880389dc49800d6032cdc00140801c4f000bd4821c080082100352480280fd9a4002c0807d3900e17c800a0b3640002408040a30006d8800608000e3258dd480260d68200010095a00005401b9a80042080095503c72c811c0800527a18a5c814e080005307ec00816a,
  0x80e045000b0c80049c317400840800f5907038c806239533800a208004630c7574800a0e40c000122363040054d3bdbc00ce384cc8015408001c900d8f081b28984e4024a080046901ae08831a08037ab004744800c0806fe300061c8088080010f02b14c802ad23438005c0800a13006350802e0f756c00784a4da40008d702640016081dae9001068800c0fabf0000c038208003008039250004f88008192878003408002dd08b140805c0800ae500375880040801e2f037080801a0aabc40036080a11b000b6080b80800827955ad08032040e2c00580806a8700af8c8026149d5000103a7010003c184488012808015d7015518820208413830002f4805008098e300433c866c080ebb10013e48004bf71a4005047fb7c001004e81c0056080010f45a23880580800199a97c28801e0800059080022d05ae65001e08021f1000e708006080648d009b948038,
  0x8007b5020e94804e080062b4fe200801608002b3007eb480140a3384004e16f03000ae42a22c00040800e8f07ab2c801a08012cd008c4880240804c4b0009b080300b24b000160800e57179c4c802014162c007eccbb5800160804f3f001dc4807a1fc2b800ba080010703a18480246494540030036f1c003008006bb1e44d4853208000ad075dc880481d20c8001a17e984002a117bf0001804946000be0800623024c548012080017b00a0808042080b31d00063c801a0a85f8004003b2c80014191aa0001e082f2070004b481ce043be801d40800f4d047f608022080049d01b09c803c0808609000534801e3272e80042088f7e5000054800c080554f011f948012081db070000d8801e081ada3000c9c8060080364f001adc80263f5c20004808069c500cd30803a03999c00020e08480010080297509ffd8803c01b300001205b5240038,
  0x80041b009d18801c02f490000208007130108ac80241ef4fc0006081e859000368806cdbc340003c0800233047498805209d263d00000c82d6080e2030029b8800e0806cfd003acc80960802113009ef080540800fb531d9c8815008009e30a1d68848c5e13f00034071958004e2800003cf76ec8018aeb9ac000201ce980012be6844006c04333c0004080dda1001c748006381cd800a8080059f011568801e56504400500804d9b01316c804208237801962a150c00081138240036080107b0b5b508058080007f5a870080500801db3056c20812685c9dc0060080ec2900017c801c0d21d4001806ee440050080393d01d5cc80160814f45001aa082940801b91005e08816208020e703039c800c23ba7c002a08000f11400b8803080ba88000e080303703ae64802e03219003363ad84401566238f800620214cc001c0800f6b022b3c8020,
  0x800cb5001de0803008000df080032b0115c1001e9bc4d4009408001378c8c8c8044080023901f4bc803c02a31c000c080166f00178480360803d370257c88028082b4750001388074039260001810dbd0001008002c525c0b0800c0812fe500028880480803afd0070c8800e18d04c00720800119017f088010080035911a9a8800c0cf210000e061b14009a08006fd411f60802a10000350c4fa480020800a31002218801208045f501fff480ee1aa198005008036610015088190bfc0b80348020ad8004abc0224003429dffc004e08fe22b00006080961d292c017a080015b08001df0468c10002080294703ba6480160800bb701b090803821c6e0005ac616dc00a212d2b800061dc0e400360813d5700085080b210971c005c0805387000f2c8052081b601000090808c0283b800820801ae3011ebc801212fdb000800803847016210802a080051b00916c803c3e360c001e,
  0x80065b02d4988002088943700011c807e08008c30022888102080517100b03c80840241e400a83c712400280801871027b9481fa079618004208001eb0998cc800c084409f00020c800615c3b0004008003cb00fdb08012080046305c97c800e29b1b0001208005e7005e3c803a0803c850017e880840804e79001bf080020c4c94006c08037c9000664804604c878005c08091db0069d081024da68c00dc080bd5f00018c80620800107293e7080342ad9f803980a8718017e25617c019e08037d500d1a0802008013811e78a08052058d9400020846297000038802808adc800060800125032604800e0805db9000440803003dca0001c080130703f1388008080004f08003b903f809004c080010701b6008026080142f00f31480160805093000498806c080376100d95080da5cabd4000c080038f039034800c080692900040c803608afd6500002080105964c00072098f97900000c80240836ee10004d4873a,
  0x8242b70001648016080063d0983a08002286904001c060144007a0800d0f0033b0803402c058022211b9bc006e080227f0009888034038c40001a08005cf28267c81260800833007b408030081605700082080b2080058f10332c802a0804d050279488110080039708f008806c08002bd008ed0840e08a092700003480060802983013408801204f46c000a367110000208002a100c0ac80720803bb90046a88004038b200084080007108000c577b30901140805cbf01c89080540b4e580030d3e6780084a3a3a00036080089f1261bc801836231c00060800bf50781f8803608000d3080020914769d0012824178015c01b87001140801df9022fc8800e0921ac005a476e5800041ba770000202ca64007c0800f5b02d6848168080084108fd6c80de0840325000078822e144864003601a6a0001e080410b0042fc80b61bbde8002e08029e302630481225803b80070,
  0x589e0003e0814515000ba4803a0801b7f00111080ba080096b005c7c806804b7c4009a0805cd7000318809e08007c341102c81180802cef00fe4c81c40800a8b0d8d3c838e06dbd800509990380048052e5800360802353083df4802a080298f0039f880ca5c5adc000c03494400085ea1c40016030ff0000608001331ac37c801e0a85e8006e080028102fc74806609472ff0000208052043a7c002c2fb784002a080010d0800185025a31004e08018b321bbc4805e12bb0802461094f405d008029ed052dac8042136db80002149f9c00049cbb8c0042080023b9aada88008683b88000608008f51281ec807802a7840012080abd7000f88800c080089f02d3d08006083c3290000dc805a0801fb501ad10801e0804a45000bcc805402725c0012211988006608002090084f4807e5e60a0003617fddc0006083ab80016080296f016eb48038,
  0x800eed00780c800208045d900fe60802a0846d2300013c804214b648005e135dec00621c2208004610000132ea52c82a804921400940a3fec001a08091f900c91080ba2a2ac400040800cfb1f115480620803f3b00503080dc0800b4701e108802a080017b019a7c801e08005ab56f17880320d484c00460800119033d088006081244500012c800c0801733263664803e08001e727cd5880cc0807cdb000b6080700800281077c40823408004cd00346881b20489c40040490f2c00440801a2d20065c801e083f4cd0001908030036bb000be01c224002c0bfd2c0010300bf4030c17de1c006608cbd7d0000788002144cc4000601f9b80072080276b0c190c804c08117130038948038819b1400223cece8005608464b10000ac80040cb9340024080079d00578480e636a2d000180800097116140800608019c702f98c80884d06ac004a0800943007b1080b8,
  0x8001f70a01dc80542aa44c003e080772d000448801e0c0b2c00b208005939c45d880080661e800b4026930003408006bb063138803212a60400129e174000ae238fdc000a08ac59d000030800e07f87c000cb00a2c000a0e2158006839b1e800461b6bdc005a080c8a10018788024025170003c0803c710141188744080777100069080f81870c000460433740006080386f0367f880420804e1900684c8014123be400180800cb30061ac80180800b0306be248004080028307365c806e08252f70008788006080108500348480240803b5f0058f4800608047cb0077d8800c10f340004608080e70005f481c80802c350039848122081b17900176080ac08001371042f8801208006f700b8bc80d2cd38c0005a08000490800445094d9501760802eb10008e08060080024b48212080220b1ad400200cc28c007608005d1047cd0836e04d0bc00400c9d2c0018,
  0x80076da9630c8030089c29f000074804002bbfc004203cc000024080846101198880540afa10003e1183340030080a5fb0012f4807c2f1144005c08001fd011da48006080059f032668803c046000000409aa4250000188006b4d50c000e47537000040277f8003c074610005001f330000a04962c07a4d79a54004408000e5093e9c8006082cc00082080008b08005d101bd45001e323880002001a540002aaa573c004c1048a4000e54a348001e28afe4002a080d06f001a788058080006d08000ef0d8c19005a0800acf00531c808008008f901903c8036081bae7000328806c59a800006c0805beb002dc880160dade400200816b410028cc805408023a70007fc804cd7ed4c0006080ebdf003750803208006f1008d2c80120800e1d00438880401a70a8004e1000029d4bb24806647bb00007808001ebc7e03081b802dee0051a,
  0x2321800904538f8010c894540001e0801d2303da04806e697be8003a7af604001e021e28000c5b8420002608005bf003134800a080fed7000180804a29fd2c03c00810a71000434802811d08400601198d4002ab2eaf8002a080c5a1000984801217f9d0000e0ffb0c004032d414000208009254df8f0803408001670ec2f880380800641d6cfe88022080064d005a54843e0801cb50008b880f2080051b0e4e6c805a080023390c7c0806c19fd1800ac0478b000141365c8001c08016e1000ed08002084f9af00008c802a02f2e8003a5650a40096080021d00787880c608003770113f480200c40f4002a068a6800c41447b001740801f0104f4e880bc08005a700d0d0801888cd00000a2abed4052a080074b005c78808a0801ff3010a8c8070080028702577c800e09bf480036080065501a7bc80e801c6440074,
  0x3046c8015e3a970c00220d312800840800be1028530829a08001a515d95c801e03a3e0014c33d0a8001e0801597001b5c80168d25e0005008001f75a2140800a0563f4000e0272b00010148dd0000608005f302457c80203ddf2c0012080006d08000ad032501000c05bcb800de080384b00241c81b60809c65000c4080c09753400094080015106d90880b408002b300e610831e08003f50a1e1480020883ed50000d0801010000350b9c10c0bad9992c00ce0806ca1015040801803dab0001c1afd78002608002dd041c6c802a0800d2115cbc88006080152b000ac48006020f200064928518007213a91c00560ed98801e40813e01002100807e080e5670038dc82605ae93c000c080501b0031fc801c0802975013f44802608002a5009a888078088d6290000c8805e081034f001d34800e080055d115360800c0800b29737738802808041bd03e6e8815809fb9802e8,
  0x80022d016458806c022a100014040718000a074a5400120824c1700021081382149e0005c2133f80010890da8006e0808fb700112c81723ccfd806ba084b56b00003c803605590800243917a000080803bcb06e5d0800a0813b2b00090c806e080026b019360801e1cb62c006602a0f8002a0ce954000a0838f7d0003908026cadadc0004080268f02469c803ccd96a4000e080029300a7488018a2d3a800f608036b9050c5480100800d3d2e24a480060800ab587ff00800ebc7674008a0800fbb014930808a8615b401da0800755851fa8824408000fb01b480809202e48c02be080317f00cf2080060856f93000034800c0804729002c9c8028c95e140012080074b0ce53880241e1500000803eef00028080028100c2a0806005c16002d201cebc0016080201b000ed080381696a00034081124f0024188002081f8ad000074802e,
  0x356d40006080008b237cf88004082b6e5000060802a080062b00477c8086080102511c440804208057d101a3248054020c0c005e08039a101a268811c04d86001ae0800eb7148e8482d6609888003255d6bc002a080c27d00212080cc395858000a01ead4025e08067790083b8805c0541c0007e09466c001e0adaaef00000880fa7aed7c004208000e508001b70342f140120487440026096fa0003c020be8000c080027703ce90803c717788008e0800eb9004c5c80303d8f0c003c08000490337ec8026080bcf300197880220818679001104801e083fe51000468804409ec8810000108042083e96b00004483e40808f15000284830c0800f95001a44818c0860a4b00008c80180803bad0009ac800a0816897000570800608021490007bc8030080055d02121c807e080a37900a278803814d458002a037de400420815ec5000ee0805204cfa400da14d3380004080fd31000180803c,
  0xbbbfc011008018d9234304830008008714222dc806c0800ec3553e2c803408229c7000d5c800e080b2a90017b0802261c7dc002c080b93b001834800c06669404f00800c0b002d6c801a192518004c0649b00002080260b00692c800c8bdd44000608133330000c8801813a428008206531c0198049fa4000667a5080020080003b08002770bc54900460800f47009894800e0808d850109908010080009d0800359029e51002a08040a3002424807a0804393004598806a080159b000b04800c05b68c007844114400f612dce0012203803c004608072d9001410802c01bc680006080df6900043480060800f17003820806004cd60010e01ca0c03e8080cb63002cc480cc31544401520802263000c2881ae0800713004eb4801a0c72f8008e080013d8b3e54801808005ab0c8694809c080018500ac44809608025f7001e788014034b70002808004cd416b8080142221a80012,
  0x3bba4401504ccb34000a07420800140801591004840806a0247a401be080061108006ad0037f1047404580801064b37a400140800907420b9c801608013df1d9fb88014083439f0000808022081a1d300020480420800377012168803608002cf7ff7dc8048080002907d334801e08321830007808012824d0c009656f070002a0241bc004e080059f01a640807a0800409026674806c0801d4b000a5480b473a894015008006f70067cc81c23bf7080468369b68005a68c08c0178183bdc00540800cb900d8e4801e0800a1f8d231080080e2180001c08002ef08003a9008a1900421c443c001a0800f4f02a8f0802893bac000120944dc00ba0a2e88000e08087b300070c801603c960003208000b5080028d03a8f5008e08001af019c208084080142f008388800ed36cdc0022080161901651880060801f850044f4807a08006c518a3a88036080001d6fff4c800402ffdc000c,
  0x2c4c5400c806974c02acbc1044035802daa4000602f1480020608cc800c607736c00160601200020c3b5a000280205b00006080003d0492b48080080690b00218c802a191f90001808098410014c080640801c190039d88024080268300537080120801fa5007d7c801e3b98b000600f2730004208007db003084805c055bbc002e930df8002a04239c001408003f10191cc80340e7abc0014080132d045d2480ee5f451000de0897fc02b8080099b164604805c4cc28c002a0832a970003f880d008029c30007f8810808010c9001638827237715c003cdad11c001e2af2b0000a080015d0528b480800801a4001e080159b000ac0800c080ff1d0012e880180abc58002e08011a10275c480f00800259006fcc805008ac3d500008c800a888df80012080009d7295648014080214f0011cc802e5e78e00062,
  0x810651000288803e080085100397c80f608005cf006c208022080086900fc24809205967800340d1fd002ae083802f00004c8006080023b21e5e8801c08000d3142b30804e05a294001e0800dff041d48802679fde400220986b8004e5bae14001e08393290002d08012087704100006c80500c58ac003608023e30b6680803008110c9000aa080040d4718003cd316a000184fd1f0001401b998004c19047001d60803bc300836c805a08004450038b085760800dab00617c804e4bbe78000a0879fa50000b4800c0ae06c002403d35c00e09313ac002e082457d0009188122088a94f000034808e304878001808044a1001368801408001c900b08080820801a0504f1f4803808bcfef0000148046080035b605b808008080155f000cb080420435f4004c03762c00b40800035080016f056d9d001808688c00120c05280002ddb6cc005808001af00e9948174,
  0x8010f30019b4803608029a10049d0806a082829700029480120808d9b000f4880720805d6d002cdc8048a12a1c0054081a309000e1c80fe2f158000100482a0000e04105c001072297c002a1a0a90003e08082850019fc808a0824b4700014080460800409003ad4810e0737580020a96868036401b030001803f7e0042e02207c002408004d56ba01c800c0802da1011174801608012410099a880140800377070a90801c08164f50020e8807e080014b08ce5c807e07902001020809b590021b4800c03adc400e4ca1364003c08010bb4eb0f480124471e000020223cc0012052af800366e9054004e0984c4300001080760392c4000e0800bfb1d5868802208046a9000d8c807a900830001624b67c0056080dd1700171880700800cb9003d68805008003cb008e5881ce08023290512a4847e77fdc0001a048f7c000401d79c001e,
  0x66d23c00020801e17109a48804208001a38ac58c807008fd5ad000054801207cec00030a6ef600018080929900033081c408060bf005998821a0800ab505561481ec0804dcf00299480360819d65000450801a08015bb0f3f44824408009250020ac801a08009350242c0805a2de7f4003a0800a49012798808c0807b9b00fd0080540800e090185a8801e042b9c000c0485cc00a03bd8c400180813f03001a94806e0800d3d02de78816008000a70b85d880960800a61029e1480264cd680000608c80a700005c8012597c5000ba08235b100011c800a03352800de061ecc002c0802fdd003a7c822014550c00200800047032564802a08c9e0000c080116f0434a8815008050c9019438801c111870004808012971fa5e08032b586dc008a0800d4f125f188004231960009e08001af03517484e016e08c004c393aa400f008009350e7594800608014710f2ee0802a1f572c0008,
  0xe6c6c0342702748009c0800493060ef0800a0803dc104bbf4801404c96400040803d910158f4805a2c6e0800a80911779000018801e08002b301770c812c0a73a9700000c8038089b7bf000034823a0f6910003c080d943000128802e14de6400c81e95d4001010bc9c002c1558ac0006696b08003ad21c2c0068080043f02a8fc803a082d5e70000f08008025ae0000a0ca5fc014c08070c300cf1c80700801f490036fc802408379c01b0087ef5f0000b48338d4b234005e0802d49014f40802a08007cd4c2f8480a208011a100145881e008000c76a5af8807a08000df080045d01e70d0060193ebc0076030d380014091eb0100002080a2087e587000104802a01b848000c01c3d0009608017d500598c8036080157f1d018880060819c13001ffc804e02717000300804229010810805e083440500068480620808ec7009730801099c330005463e178001e,
  0x801b31004b3c80502333cc028e02d2f000a6083868d00021c800249f6c0008a080085d011a1c800ace290800900804025003948806208004b1551ccc8016083264d00004880540802c0f00daa080aa516b240234081d58700072483760800f07077ce88090080d12d0020b8800c0800b570072008018544cb0005c074c480036080035b00a964801e023810005a080ac8b000484804008d1749000024802408111b30000fc8060092d9c000807ab3c004608026150a8be8806e08006df003e1480180808dc500a934808e145830001e08004eb17934c80c61c22e8018208015370679cc8088c76d94006ca5bf9401e20845c0d00006880240ae470009609403400de0280b801420807d5900207c803c0abef3d00000c806e0805cd70299b080240800e8f40f9e88082080006b08000b333e76d000c210c9c000608024dd007c80802a08004810092f48032085fa1f000028805a0800d6900330481a4,
  0x80078d0038f0806008005f300d7f0804e15ddd4001e080075101f16881120811d6700086481be080016f08004930216f9001009a746d000018801a065b6c008a080510b001fd0839029b2b000220809acf00eea4809c0815dff000ce48020080e9b90015bc805208002230137108018080a039005f408084aad9a8006e080019101f57c8028080034708003d7007ddd008a080a7b9000648804808014e3034f08803c032cd0004a079f3c007c080377f002d2480320844b090000808078d7989000ac08004eb009ee8803e081219f003c94814213582802549d1b1000ee08046c70163d480aa081f7f30001608016080021d53cc948012729c30007a730514000a0802d3b000ac8802adbe40c000208209b70008908198080127300358081f6de182400d86b7204006693ff4800620803f3b00350c802a080007f0ebd008028059c70004e08029a1029e8c8032081e34f00023080540800cb92489f880720800dc902ea3c80ac,
  0x8001911845788002080d9ff0003d4800c081c76300046c821c1139bc000cae7dcc00780e15ec00283fb85c0054af73ac000204b23000282954a0004a07a3bc04aade1828000c16bb600018080025701f07080040801e4905e008803c080018d01cb90800641a27c001e1af86800140805171000400804008003a9155e8080fe0b052400100805a85003e348006064ea80012080463301245c8066301368020c2ee670005e0c2cac00200811dad0049948030080090500226c806405dce400080800371005d5c809a0800ddb00592880e4081bd010004e083962a2ed400128d3b70002008006a118c950800c080cf3b000e68802e08002b301c0a4802a3c9df8001408026810033e0808407782800340eadb000e410177801b808029bf00c7e8808e080a99300048c800e080568d00c2c0803c08351eb0000b8805208181c004a,
  0x8000830b8b60801e0800a67002eec8006035a1800666c429c00206db25c00f002d824022e0801f1b0752b08070080bbcf0042f08030080485b0388b080fc05992802600805413007a0881800800a9f0336e8800a0a3eb4003c080063d00402c80f62fac6001200801f0d03cba080ce3e0ad40090ad43a40004080006108001eb0760bd0002080438d000958801c1998600038330a70001e080883d00171480c408006fb01f65c801809c9ff100000c803e0800b89003e80801e08ed3c000a0802d4302be30809e859f7c002a08021d70c8aa0808a01e98c025e08001bb1b4030821a08031f700f33c803805e7ec002e06ef10008a1ca49c00960800295021e708138080006708000c703cde1003803f0700034a165c80008082d5890005c8802a05b39400420b85a0006679787c000a08010c91add80807a08030d1015e7480100802e0d0134f48036032100009c,
  0x4b293c0016080033d004d58801208013ff04d754804204fd40010a786644005a080010799edc88234dd6570000a082f3a70005f4802c080368f0032cc801e0800755008978800c08001375a4d3080460a85ac003e080f0bf0003c881f20801b91001f04804608000d326eb48802c08002d701990081840806fbf0005588026080363704c5a48070080086904d3c4802401cf4400c20803dc1001300806c080a0b500de0880460807beb000ec480181b396c001e080020900d9b08030080031304ca1080304222500026174b6c00240804bd9003af480dc088e31b0000848030080077901536c82d608020270059e881760801607304bbc82be3cc4d0009a3b97240092080028d0ab4d8800a538adc0044d4ba74001078bb14001a080017b8f9bd88006074f2c008e08000891e8f40801a0802629003efc81740288d4003a0800f4d0018f08018b66b8000262dc044007804a7a40052,
  0x806c5f0064b4804e5205e80060073fb801a40801d9f00095081c8a96b40026a080275307a50480900800347017d3480460e34c0001208046790003fc803c0810cd500030c8152ae758001740801c8100a5c8801c080e1fd002d60800603885c002c080021d00eb0c80b803a344006008000ad080026504c79500061eb1c000080812b5700031080103044d000240813607001398801e041b1400600b186400260801b8302ef008052080045503044480620adfdab00000880160401dc005421d56c0060080094903170480860800e3b00155881de4396a401c808003730467c4800c332d54000c080015d00d7ac8012080020b04fc68803e095e6400240c7d24001842dbec0058080031318bb2c802a0802f5106882080620805e070003d4800c0c5fa4b0000048196080008b04ca58805a080089b001d94835606681800ee1a04b4000808018ad004b4c80160414600026,
  0x8599dd000080809c080062b012bc88024080cdd900020080400801f4901ed80800c080004710876880320801223006734802804e87c00320329b0001608002930765cc807a34d9f0000401e408002a090f25300003c800cc07a040056081b875000250800c04d788001629b914001208086e900d27880d2081f657000a1480500809053006e8c80580e250c003c03471c009608027b9000b708090080058f08409084ce08006f700437480f80b43ac00040803199019a948038080065583f75c80d00800b2d5aef1c82ac086212f00005480c008000951401fc8006087968100007880020800d2b008954801e01e518004e0800c6128a8ac800a0ba3d80014080009701da10802808000895e5600803c08000e5080026502c539001410a720000a087042900003c801207e648000e07711c00060806fcb01ed00800408149f3000be8805c08000491873c080f0080156b01c1e0801208016130307ac80a203c0f80042,
  0x8f45c0034080baa3005d84800c38535c00bc01d3bc00522307c00056092ac400c038ff2c0034080568f0048b480fc0947e51000024804a04f760000c08001d3013da8805a0801b4f15f8248118080103d0e20a48078080030501bd148012089250000e08527c008a022ba0000c0801a2100d1088070c4dc2800860800829001d3c81ccaa94cc02701fdea4000c02ed04000608000c108003010254410020034d8000420c21457000004800c080010108001c9071fd500900800a39001cdc81800800427080044f006b0d00061354a800460469d4001e080028121b37080b01d64b000cc08072e30110d8800a08017bf0052d4802c08005fb4cfbec8052080089b0fcaf8800c02fd30005a081d4290000e4803208ea8a5000038818c78a66004b603d514004205b9f000166f6fb400062fd73800720819bad00072c80420800097028c50805a08259210002dc81ee,
  0x80057700321480340a059c00660800935001d58809c786360002658e074001608000d327cb58801e7a4edc001e024810001201d99400e00800f0d3484dc8010080011b080026901542d000606f5a0004a086e1eb00002c802a080015b1458e8800473599000440298e80024073a60007c0556380006084cacf00026480b608201d7000370804808021dd0ebee0803a029ff400125ccfe80086067324001c0805747022344804420621c003c03e62c00a21b4f4000c0083e3dd0002c080820801ca30213e48026080b56f000190813e0808a23000f5c801808034370019948046080083f00a968807e08011150e325c806e0892ce70000e08064075678003c0478e00014dc32080040080074504f4288122082d0ef00005c85e60b96e8000616eda400600a31ea100000c802c037ae4001604c158002c288640005e080197901aa848014,
  0x8f04bc019c233ed400200a7f84000a6c9f180042080007f08003550289ed00ea08001d3017130809e060fd40028063ef400fc08001f700f5c4803808128bf001e14800a95deb8000e205e74003045c6040096080062300da00803c07be3800160cd65c000608018f50a1130800e08268c10000a4803c0602ec009405925c00bc0800be9001f7c800c03177400760800a134a62f880f2080011902363c8046080c27b00199886fcba171000300bc1f000540335580002083834d0000f4802436f4840066741c500088080681700b8808066105a2c000e08214870011c8801208004e100fdc4802401a09c0048081278500213480180af0cc000403f57c002a02af30002a0802c590135b4801a0824019000658802a0801e710082b48096080146b00f988805408009d90711208010081ec910003c080cc0881880074080132d02cec087da,
  0x6947400140f0a3c0072081c2801fe55e6ec005e0f9c6000de0277a40144093f10b00000c800e8dd940000cdc7af8000a08000530ab32480080800b3f09b96c80ae0800fa100bb48810c08004fd1545f0802a080308502cebc801ad00f58002e0be2b4001e2b3ad00038080006b175c008078db349001ba026a54011608028210d0b1083c4784938024c0800371018870808c08001b7028748800608008bd20bf64802808011d100984c801a0800259021e9880644ee520006e325aa400040854fc1000084800e0800b0329b36080c00c2360002e080010d080037301e6cd0012080552b005760801e081f0a30018e480387353bc002808004d5012eac80540802a6b0144fc800208000ef23ea388084108b900084456db801140812ca100320084720a3d4c0018095725b00000c805009d22c00121dc018002a0e698400163e1af8010a,
  0x2d85e000b00f3e8000a86124d0004601bbf40018c56b2c002a0804339048f60800601f3ec00984aaab401a408012bf2512cc802873d8d4001e0806d5d003870809e08164fb001c34801c03a98c005c080826100051480a20576a000ee044ebc00080809665000efc81780dc8cc0044cc088401f2086804d0000c8809a0e1f8400d808007790aa154801e01d26800080800aab032a388016080005308000b3849a2d001e08041bf0003c080f008003b9005460810204b71400541b3354021c08091bd00d824811a08002a5029d788006080163d0079a48014081a6ef000f64803a01d220003e08052610018c480040f578400320800abd018028806c080161912fbe0805a0a4eb400d224d3d8000682a1ec000c0977b3f00001480485414fc001e0810643000f38800c080091d0025008046080028d008ab483f608450cb00004881640804ac300f1c0802e,
  0x6853400700373d4003013e4a400660792c000ae0f4c44007201c380003e0810279000ba4829832ce140068080183b0b872480be1244e802a80803533002c788024444230005808004550a164080140300b8004608bc7400f2080008908000e90542d90012080b3ed000b3c804c3efcac0020aab324000a089fadf000078805a08056d500111c80021eeda00078435c70001289329400a24c74980096030e14004208a8ab7000068800c08029750008c080901186a0035808000f12beb70800c7efd98002a0801bd70123e48008345a54007e02f9a8000409dd70004e0dbf9c00a8149cac0002080007f08006f101ce8100480db7d001383cd780022c080009d0800425032a7900120802221019464802c082f55100025c804208027af00fce880600800f0d04e538805e0801543002ed480960800ef94fe780804a081df990004648106,
  0x85002900009c8032080397d017240800a08003010f333c803008092a10014c480840f3bf40006080e14f007c3880c00800cfb002178808401ec9000080800c7388d4e0804624cccc001e0803b4501fcf8803c5beae00014184fb80010081f18d000498800c08000a304c680800e080015108003f500da4500040802b33001c7480665938500026022f640130080028d00fa74808003efe401ec034de405563cdda0005402b038001408a4f0001008041210007508018080055d0078c080600800313054480802c0801079095338800a23bf4400020228b000220811705002b8c80180800b6f17a4ec80d403c32c003a06d680004451bff8001e11317c001c0347f400363ff6a8003c08870a3000060800c0803ee7020928802c0801247001250805a080218500327480a00800a3d00672c800601e5d00012080189d00ca74801a83acf801602d5c580026,
  0x382c8000c0803be3062310801a0a2ab4f00001480400800647d056fc800e08024fb0d6480800c28b518002a083fe4100028c8024082296300007480a6080007f0f468080140800f3101b928804608082df00033c800e0802beb024a30807c0801613143928801208023350014dc826408000c7080040701b4bd001a08fa5800d6082452f00006c83c6080576d012960821803995000061143ec000401bc3c0062748fa800160801a17014cc4800e0814ab3000670807e2ed71400400804f7b00f444802448d47c007408001a306665c801e0804255013d0880160802717000f8480080849c850000dc80281253f40078080410b002b5c801275ea7800cc0ee0b0017c04173800b4158a500468080008b33cd4080a8aaa29003a21d6b0c0004080092f00a07480145408ec001218bc08000a080b43d00047480120265e000180800335080045d006c91001208074b900b07c803c1d7c840018,
  0x800b1572bc38807208001d32be764801e042cc8004c08117df00036080240800a6f00ff1880260814b8700112c80340800c25515364803c02accc001421f6ac003c875bfc003a03bbf800240d1a30001808001bb12d560813406cea8005e086d679000084845e53eac000e808075d900039080fe080732b0009448036080015d1544c8802a0827b2100037c8040051624005603dc180042080543500328c801c082ba81000114804a3001280010080025900f798802a08063ef005eec8018082461d0000cc80740801f970149ec8070081b20f0001d480a80801c19157fd4801214ad3800602fdb280042080011b06f414806e08006470098a8800408002510203108038080565f003ac0801201d4440070080274d07830c835c080cc1d00481c82ac0800a130061648402042608003a0800d1381a944802a08001d301e1e0803c0370c8000e01e69400540801d091bb594802208001a508005ad01c561003c,
  0x80033b005af0803c0803623028b188008115c4800520ad73c003608000a308001cd2b22b900aa0209b40012080fd6700422080880802cb300183080180d4820004813ce300014afd78802f8082187b000228813a0802e7f00af6c81420a104001ce08004bd00356480f208004cf039040806a080152b00d3a4806ebd87b000840810be5005108813c039330000c0804d1b0007f8804808054110009188060032268005c0800071348eb080162ed70c000c06a7640026c2c1e000280802b9701b8108008080039707be80801e081a0a70002bc8066080c25d000538807e02e6640276080028308002dd00b711034808002e701210080d8080094f006170801e08105f5000f74801e02c258005e02d324006608003ad281130801208001b7204c548036491040009c080083f1a3b388006020244002408000a70176c480ae09f52fb000018801e0c999c004408141c500073c81000cbde4015e,
  0xc142c00ae0800e9b00779885b00bdf7800c202262400066deda8003c59edf00006080334106346c806408000291274ac804a103d48002402a74000a00800e57071b80806c0612a800421312140072080258100c54080d20811881003aec803e08032cb001de080100800b1505eb00800e08099e500f7dc801808051a300061c807002ec5c0002080279500af9080700334b0000e091213f00003480961242e80028080080f035028800c1000011685ec0c020080254b005b0080a80800e5d029b308028080038b0c79208048080c3130001508242d49e640052080042705b008806e08e48f500001c802a080292306eba8815a0807e9b0008ac80686693a4045411b74c007e360990002c08004c1046148800601f9e4002271bf98000c080044f084750800889e78000d84110d0002808003f54beb80800e080030108004630149fd005a04d0b000ba01f8640106,
  0x804723007b6080602b3f20005a05d42c002408410810000b480020a51a0003c08004cf0bb5e880b41bbcc0008a0803e05004114805a08016f90b8088801c08000e908001990759c1000608012410249248036a71438005606af2400641059e40006080021d0a5078802a080135d02c4e4800c989f34001e0800fb30013e08090034b0000240e0838000625211402f0080224f0063bc800a11e78800209052e800543e55100376080035f01752c819a0397300072036b6c000a480138003e15e2e400360800af3003f50800483deb8002a3082d4015803530c001c08006d3015984802a94c4280036140de40056080cb170093e080102a0300008c08001a5067b88803c0808ee70063b08130080b1410015f08036080134900381c805008021fb04a23480640802b4b006f8480a20ac00800120832575000774803e25eab80012,
  0xc36fb400620801871161888802a0c3cdc000414565c00067e4470001408003c70094d8801c08000d308002dd04e27100620802807001a2c8064080003508000e51383b5006208026c9001880802a08006df02b19c80122e99b8008824cdc800180213a8001e02007c003c65c394001e0800c910087a8803e0a0dd4006c080013300c8e480700800a7f001734810401fd2404ea3d39f8019e080047f02ace480de0829a830008d0806e064e3400100800b6532a474801e125958002014d508002408004c1002ef0805209449400cc030e04002c04daac0016080817d005910800c08202370009788080a05e38000c0800067080010f2e0661007e02827c001e02171800040800511009a20801e2aa9bc003808a14fd0000a4803601b8680006080058f00f77c80480805f4700026c81803a0694025e464c90015c08026270010288276b514640136,
  0x81452b0001688062042a34000609d180300000880040800b510085e080361e71040014080af27000b9c80060c7940004008000b3080025f1032c1001e125184001a7a87b00060080061f0056b0801008000e5013fb080ae02d414004a080060700d900800a0801795010bcc848e080015b08001671c0af100a00809bbd00021081be0800f0700107c8028b6286c00da08021490013f080f403f288009e3351bc00403cf2ac000e040d50000c08003a922cdd880120803c7104637c803c2507cc000c083945b0000648028080095f4a928c80962c3328003205170c006cc8d58c007002180400080801c2b1c429480040800f0d01f70480300805c2f0006cc800e0bfe4800182e4a98001e0805e3100ae6480222dbc58003c19ed5001dc03fd580052090df0500003c854808008411118ec8274080f48b0017ac80360805a67000450805608000bf059f2480b40803bad000cbc8040,
  0x20fb800360800fbb03bb2c801a25de78004608006df007a34807e080366d043b60802c08057010143f880ca46c5e400a402896c0216080029516564082520810bf5000544849e5045200054026e2800101ad0a800140431f0001e080020b02f3d4802e0801f4915e6b8801ead12f4003008000b5080032b01adcd002a0802159067818803c08192af0013b080620801d23000b44800611e3a00012030fec001008000bf01f1dc806608002810217508012c3450c00541af7b4005a08002330800581008d310012080300106642c803c08001c9c0d794800c14befc00060800ab50637b08006080089b03138c801a08000431ef9b080280800409005640809033852003440802273006068846c080485500a5c08062981f5c007808003b305df34801c8abdb40056528b980060079298000a080014b00e754800c080497300221480484e6da4003c08002ef08006b900528d0072080059f0070b0800c,
  0xa53d74000c336864001e0800cf10022b080320800139015d24801602d060004408004bd01713880a00805bfd00b0b8800220429c0016c677e8005a08118fd001434802c022174009c06f1b4000a080013d08005c9016951003808001e7568e20802a082a683000124800c080668b00310481ae6c84d8018608040b100053483aa08011830019d8800a110d0c001a080187f001550803602f7bc001e08004070187a880240fa1c000160802e9d07abd4804a020180000608051a700231480c60804339000bf880104422780042080003d08001eb1a19cd004808003a90089f480120813b3d0002d0814c088184b00005881f202a1ac01180919cad00003c800c080042712cb1c8048080e0530001ec81ca08008514caf3880fc2faef0037e0800d0112329c800439aac4002a0764880024120cf000025b7ec400280803b89021bac800802038c005a02e7480004080210d0218108054,
  0x8005f3040b2481bc03836401e608015d700108081dc080010f01827880180cc548004206c5bc0004080205103bfac80320811d250002d8802a082313d0003d48004baedcc000e080e8190001d0805e08003c7323a3c80140800b155ed89480841198f4001202e2e0009c08007f700cbd8804608017a507cc44802a32b518001e080218513a934800e377050000408012c1004ed8803e081063100481c80640800c2f00191480300800a67003bdc82dc2420340002080110538903880580d19e801fe0805e39000474812c7de5240032080061101bda08022080136d02223c808c032b4c023809cb7c000204d230001e5cee040010081be87001644802608005bf005f98806410fce0001a1644f40006080048b006220803404fa5800d20995940074080854f00066480060619600076080a86d005e14800601c8d800e0a3d6d80138118888027a,
  0x80a7fb0002ac8012214f800012080110505ee54807208002f929cfb88012050c1c000808010e70847f480163333a8002c080062f148f40804e228c2c003c080061100419c804808052ff0003f4805a09d9ff30000088004115560003c080042d00a8188032080df85000bec81e608013070b66d880dc080051b123c0080f808051970028d080660812cdf0001248046087210d00004880060801d9902385c8032067a9800340802fdd0020a080b0064180000a0804b07017b5c80240801645168c0c803001b7bc007a0803a3100f590812a08055e7001cec830208018c1001a98808201f5fc003e08c0eff000088801e33046c002826784c000e080d3c9003dd0803c1ad058005e080123701c89c806e0820d470016c0802e1a6874006008012fd002a9c800e0800a75915808809608013df001fac806a42ac3800ba0802b55000f3c801474c78c00b2047ef802040806929001200813408251c3000098806a,
  0x804423002b4481a0023d04002208b29c9000018800837115800040236d0003208003770256548024a7416c00043da1cc00260e8c90002e08030c7008b14802a137040001e1d847c006656608800b00c13e8003c0804963009ca0801808018b308ecd08010117e100006080042d0086ac807e0ea2b80014080068509f92080400812a0007808003fd080063d004ef100741741e801740800e3500db208624024ae800220803eef00a14c807a08039dd0141e0800a248ed4001208019930031f88096080577d0020dc8056788db0009c0edff80018028f4800e453e2e0001c0814ffb0019c8803c6d0fb00084080723b001698800c01c050007205e2b4000e0806c9701ccd08024082bda700006880401ccf98007e0800119029334800c0800de70052bc8008ae146c002a0801100004080008b0ebae8805608135a900049c873c,
  0x8000b3050b68802608e42400b408189b3000394839c0800bb7001bc48256080139f2d07808026109dcc00cc08263401c80803497002324801008000ef0acadc8014029a4c001c902cf4003e2767f000540814f4d0005a8804c080049d676e90803c08000ad655398800e11297c004c8d6534001808000bf08000c70bb345005408015c51e240c80242f6bd40066080007f080010156c959001808004ff08008ef0032b90014091dd190000208040080305b052c2082b402f5a800b80800449434a7882d8080085d00e9388016050ea40012080fde50002b88020055f88019608005cf020ae4808c08003a1b65d8c801c180001127f7bc803c02c0dc005a4636e0000cd2fca800020398e4002ed7be18006e399e74004227ca8800580803173087a088056081123f000274813808002ab0106e48408087e82f000044829208038470615a8804e0801a2300135c803e08388130000508028080008b2f99a0802a,
  0x800bcb0074588020080023b010498800a030b7c01a00800cf100869c816008033cb016be4834e80a678000c78e5b0002c108b4800249998500036080103f0021bc805a09fb900042080023308005e700cae50066083426d0002c08048bdfbb000360800dfd0016b4801808002e7029f3c802a08000a708001bb023fc14064080141b000eb88018080094300b808800c029c70001208029f30c79a480180ab8b7d00000c804e08001752be6c0803e88245400941eea9c05c00800ddb05ed2c800c082db03000aac80183ea19c001e080548f00053880c40801c55012090801a01d7f4023a08001e74c6cd8805e08004a3007af4801206fca800380489e80064080036d0447308066080132709a0ec8054095b3cf00000c80900829221000084800680c250003c024288002c080048113c2a0800a75408c001a163d38001008000e525d2f8801e08005d5b8a664805c1456fc004e0859f810000288028,
  0x607b0005416d9580020080d70b001378809c5d3ef0002a081c6db00109c800a041358001e0801d630053048030080fdc900038480360800139532860801a08003d16ec224801e035a7000700803437000db080080800293014780801e0800e874c64cc803c4c22b4000a080015d0372a880140800aa901dc908094081d0f90000a8803e080b131000eec80842a837401fc08309f100012c84640800af1008d94812a08004a3240c9080080800ae71282c0800a080033b0fd5fc806618f1e00014313b3800346b50b0004ea1931c0038278d2c002a08692a1000230801c0856c8002c0809085010fa080340803091001f388144080179f000bd0800e0327f4002a08001a559ef00805408016690017d8800408003f507ce9080082204c0002a080020b01819c80300808da70012d4801c081198d000b648014646c1c003c080403101d12c80660800313835478807c08005f36084f0817c14dde800d0,
  0x6d8c40210080064d017d2c800a218bf80018025c0800260e5bec001608ad08f0000c0806833dfd0002e08000830cc0e4803c056cc4004a08bd127000038800c0801807014ff080661a9e5400163b0f28001281bbd40012031bf000180800067035d00800654b9c4003c08025cd01b774801e0800137010a40802c0800409010f788010080156b2ea748801208016d321b88c818c08016ed01932c81f2033fd8001a0809949000a6c80960801e130039b880a208022870d681c80520870e9100012080c60800b6f00378c80e616ccb8014e035c94010408002f9a950648064d4b91400082c363c000a421368010403c4900006083d03700004480040802867008394804808003f5219bf4801a08018f5070b988004080015b48c9f080a810ee4000260800137080033507a42d01440a1bcc03f0b56d9c00c409479b900000c80a20801145074f40802008051f70003808088,
  0x81517f001ab4804008154d300039c8138027c6c00260800097037e08810208019810029cc80a20800a5702801080520308dc00441f954c01e6085f4b30001d880040800e950079508002080acf90073fc8004080064d02b95c8036082f2130005e8800c218ca0013a08003350056fc8070037014008608016cf00950082ca106fcc00040801bbf0034ec841c1502cc0022021618001408011c30022c0800c08080ad00192880526c1d3400060805045000768802a01da9c00441786b4008e08003d10b040080080804cf10022d0808208001f3064c5c801e08729370001b0800cd7b7e800202d1d9800060eb2ac00a00c4c8c000662d300006c0800dbd15f948800605376c004808035170232bc81680800653002bd4800838c5cc0016080027701ab80803202cf7400b408008f905314c808aa8fe6002a0080739300172080720be7eb9000004805e13d4c00392,
  0x312d8002002bf180010080083307a418802a082bc0900011480bc0806109001cac801e08001f3080024b0138d100f41a5a5800960542ac0044080025700e5cc821a589da003920ce21c000a0821b9f00013880141f4f80020408f0a7b000028801608053150002c48008129b5c0016081967500009080140806c5f010cb881000922371000018802004b758007c08014a10d8750802c0800c41004fe8804c0807c00024080095f0df9f8800c393ea0004e243eac00de2a7de80006094e9a500000c800e0800b230de52080600f2360001808016d30013d0801008006170061b0805408ea280044080035f00b0e080e808000970241b080620305fc008a08005d10237e883a6080686300107480f2080da3f00021882d43cd4a0003c0cb2f80024080c6350001208008080021d0172108016080125f03360c801208006f728e000800808009491c129080a00819d9b0002d080800fae70001e,
  0x433d64000601f7e800120801a890026c480380ba8c55000004804e02a8f8003a0800aa90029f480c2081990d001dc0800a080207d00497480c608003f1080048100b82102ba08b20d500001482e652e5a0009608002e312bbbc806c08048b90150cc8086082b3d5000110800abbe9fc00420823329000e888062896dd4008808010b1000e64803609bfa6d000018804808000bf080030501abf9018008006797f9d288056080059300283c80362398f00018080125f01bf2080885cceb0002402f508001e080e52500030c804a0802e93006308803a08005c90a50fc800203cd00000608021dd037dd480360809d270012c880060806a750003ac8022080353b01a6e88050080017f015da8801e02195c007608629470000908032081387300040c81b401dcdc02a8081a459002164813c08185d1000114816e08001d304ce00806608211ed000714803202c4d0006ab6526c0002080041bc85b688030080012500da68803c434aa00004,
  0xc3cd380024080017f080031d020b21002a209c1c0116080421f007b20801c08004eb02149880480800185501a6881b80bc18802ac1b853000ea080071f014ef482ca084ebf50000888208080102b05ec98800609d7f7d00000c800c08030850a46dc80020801b23000890801c081a551000f788012080079f9c279c80380806b2d00ca7c801201c540000a033dbc004206e808001808011ab006dc8803c080035f045780801208001cd01550480800800dc901496c8022080052704bb58804e0875ae500003c808008032f900ef6c802e08001a510bf60800e04f7fc03720e0920002856a090006e0800ae50cbad48036080164503765882340801f1b086f2080040525480060549018002c080010108005d502420100be080065321264c805a02f91000060ab83e500000c800e08002ab00b2d8817a852a3c009008005570031f4804e0434380012acf90400ac04278c00420800b1b2d3108803608019a9000b4c800c,
  0xbce5805680801fff02404880500800be9002108802255a01c003e08000b50159288016080007f080008304eb95002a233a180086081d491000b44809a1640e800420802abb001d1c8048080429d009b648014081e67d0001cc8016058c80002001e1c00028021e100090077430002c0d16a8004e0800a63038284803a08006534316e8802aa80e94000c1f4d2400380815b4006608074b700b2c0802a08097c300c43c809c03421c0004081aa5b00042c811a470c280014080026b1f05b0831e080062b036104856231bc30000e05d42400721cca300004081731b000c48801a47409400360805a67001268801e1b208c003a0806d7f01222880e40801ecb05c61080063558fc001a08004bd005c30801619b5c4000808eabc00125f4f5000660802501000b5480ac080160f1e7fec8006025aa0002a08669ad00003c800ccd96ec0066,
  0xd5beb0003098b2f00018080002f1eae00803c080002b0909a88032080049d10e904809c08006a3031a9c80c008142190009dc80880828c7f00008482fcc8686c04ec1b3e84004808025730016fc807c08005153fca7480060806e75013008806c08000470800095ad2621000c080018564d6e880260802c3500775c805a09b3380064080007f08000ad7f95c1000808192bb0009b08016216e04002008018070ffb6c80040ca59c00560800eb7001b708064bbd928006808233830004a8801001d0e80032824594004c080003b080085f054aed004a32ed68001e0803eef02ed44800a025db800060800955001af480300801f9700e334802a08018710532c88036080107900fffc80d20800c73537c4881020800151080021d0331d5009808001fd1731dc802808127130000cc801e080008308004550554590026080116f01f0fc801041ec44003c0b4aa4003c2422ec00843fb664003c41de1c00080edf8c003c0320840156,
  0x80015d080040701e559005008008f90d226880120800e95001e1c806010001cf00d574800c080077301723c800401e504006e0800e59002518803cc533e0001257c794002ec1e420003e091427b00001480782d625c00120a0251d00001080b447ab9800160801cb5000a14803c6f5004005005dc8c001e021688001e0800b11033b6c803611ce400012089dfcd00005c80100effac00600803ebd00237c801a5c78080004080018d14ce80802408045e30008e880020802135001d6c802e0801da700376880601e8418073a11b81400221bdda0004a08984c001008001b1057e1c802008410a1000244800c16207c00604945f40018080ffef0010dc803a08150e30006908012081912d000864805a2e7988000eaaafec004e0826ee70000a0800a2147c4000e0837fa30003108030080110b0051b08066a3752400125a1820001e080094f3974ec800a,
  0x80a69900b8c8805c4c8ad0018a05e5e402fa08086a7010248800221da5c005a08077c5010750803c080007f031b088010080b28b000a988048085b07b000078809e08032150572848006025880006c06651800300803d8500a168805408018550085a0801ec98abc00280800fb303d9a4805a0802429008a6080a4080a4e1005af880069a8efc005a089b8450000988042080092307ee8c800c06923c01de020d0001c2080599901136480260c16f0001e0824ffd000d3c802a783160001c0807f310005e8809c080b107002790801808003292073008038080552b004f70803c08032d1000e98801e0802c590117a4805a080405d043cb881980677a8017e338634019e88df40005c0800059386e18801cb43b7000360800e5d6ca37480200804ee9001eec8004080058f0038dc802a35770800120801c3d03147c82820800623004ce080aa0808ac7004e3480b20200b801a408001cd197fa08024,
  0x1eb380030075aa800400803dab000df88018046968000c0a3980003609b2d401fe0a7688051207034c00661569c8029401e400001008004cd21f2a08008185f30001e08096a70008b4800c0801f39001e14802a0871e8002e4c893c00180800aa90188c480f006108c00120803afd001c988030080007f822498801404e8b000100800d3d030c30801801ca40000208293ef000cbc801808002394a38848060157f8400121bbe48001608000b30753b48050080029307c9848030084b8bd0002fc80162f2dd00030047a30001ede188400c002d12c003002e044002408035510005ac80968a2ca00014348b78009c0801271192800809a08005b313c2b48060080144d18fbdc804408045550003a48034084795700021c803008064f100939c836c02c6f400060800ae5013b788002587da400a83d2994008e,
  0xa982c0000608008bd0691cc801608000250800199061e79000630552c000c01b0e4006e080169702bc788028023118005410f47000380800be1033220801c080df13000f18802c32c65000420ba16830000048040082d8fb0002ac80b40802051000b1c800201c7600004080999500dc98803c08024df02b260803808aa899000070801e080127900b4c48058032c4c0030081caff00021c801e11299800f23a08dc003003dedc008408003ad028b9481c80859dd300011c84560829a290000e08118502110003e080007f04009c80581f69ec007408021a1000d3c80585aa6bc00060472e000020800355c4ec1c801c0c07a40020023b040004085cb210000e48038080e1e500067c802203e1d8005608001dfa48c24800c080adf9001d5c80580800517002d3c800c020f4c009c2c62ec000c5f193c002620f8c000a0235200002008000831afa40800c,
  0x3717000540801a35016f38801a08009430b9c2c8012c259d0001c24ed48002005b8c8001e068f0c0016080dc390065108092030b9c006605b820003a0800b9b071bec804e023a90000e08024c5003ca480b40817e57000e0c800c6ead94002e080008b0800265022d59013a236534002e02758800080b9c1800843df270000c080a4ed00d46880a6080250100c9b481a60801fff002300875621c65c00240802a9d0011a4800638000029c8e84c03a080a41d00321c80240800a7f06e04c800e0800edb27a9a8802e0800713aadd8c80120800095080017b13e769008a080012587d5fc803e0806cc70025888058080092507ce48802a080037325a16c802a08006a3a839c08012112f5c001e076ce0005007afc0000c08063170053c8800a03d2e40006080001320bae8803608006650746c48072080172709f8b880d4102a70034625e1ec0320080416b00362c80160803ffd0018d8802c,
  0x8007130f0990801e1b34bc001a0801ff30040c080c4080582b000348801e08023290161ac801208129d3000e58807e0800eb706ba3c80060846db90000f0803606de24008c08000e31ce0ac812c08005510139f481ae08030ef000f48817a090ef4005618eaf8017e97caac03c21078d800340b8e30004a4315f400043003fc000201afb000180815529000f408036080394d0028cc800608090530082b8802e084a6bf000084803c083bb6d0002f480180804645002c34800e235a3800106e1cd8005c080003b08000890a3b11001608009f70029ac8050080132d26b414802a0d75700046086a6870001d4805408274270002dc809606f0f000e6080bef90019fc8048080010107059480460804c4b000348815207eb9c000a0800fd10e11b0801a0800d010013fc80a863587c006a080404505db28803208002bd1d76148006083cb6b0002488064080013d080023b00cea1014a0a7d0c04b0080224f001b0c801e,
  0x8002a5007028808204ecfc0006080275f03aa58803c08017d50010b0801e08000a3080038f018edd428a4c0580019c0227b800c06af2d8005a082846300045c800c5789340006035430004a0801163058604805e081d86d000ba080f00800cbb6afbc0800c08010210154c8804a19a614003c08002830060ac80642f82b4000ea276a800240cd3f0001202806c000608006cd0031c08024810d1800400800b3f258fa88014b04c70016e0800dff0d4fd483d208012530233b082be1c4bb4004008266d100017480142c3b4c00ca01dad8000c039900005c0800da3002c08800408263e1000540800e05590c001c080083f068e5c800e4a2870000408006fb2ba2688036024e3400080801e070163b4801208011d701224880e2080631d00069c806e9fea680004199080009c01a7d80006088f66b00003c80681a7c4c0046080102b0c02a08018,
  0x8023030f5dfc814c9d9f4c04d8080194501563c80380802e39011ffc800c08c71a7000014802801a43c0012572a78000208001df03131c805230d1a0009e9fba8c000a89c970006203602c00b83d808402220e7168001a091989f00001c80182081b4001003228c00380802f5704129480040800355017fdc807e08000470a06e0800e04b29c00420811fab000dc0804837907000c00800fa30015508010be7a30002a78eff400481fedec00620801525001378802a04fe7c019608001cf502c3881e20806bdb0004848274117c54017c34e73402f808000bf02916c819e08004930068e880380fe4980034080018d080019100ccc1000208003c70f7c7c801c080565d01911c80440a39e4001272ba580018080c18b000ab880122bcab40084121c1c001008006530028ec801e0800dd516e5a0801a0890e63000044803c02bb34004e,
  0x8003cbc7fe00801208168d90003b4807e08011ef04ad6080420800607080060d00488500d2046038001410a8f000180809505000c208036080050908005b300820d004825a794015c0816d59000fa482ec08000fb080025f06c1ed0032080077901bc10802808447070001e0802c05d418004605f37c002c38e6c400960800133220b68807019f938000e555dcc00763dadf000920803067006e448156080109321ac0082700801ce100dae0802e551004000c0801387032c648074469bc4000a0800c5b1a4810803c080023b1e5f58801e081387d0016ec80062910f0006888c5e00088078510001e08001c14c0e9c8018319884003e02c12801bc3347f000060803d0d01ab948190080006b02934c804a0af010002e0800761002db480e608000590686c8803a080033501149c8018025704009c08001990401948006080083f0161a080302800003858a80808c0800ac1001d6880a24c0bdc004c,
  0x81718b00042c80200808fd5001eac814a0802335027bb0813e022bec006a081234d0004e081c208044db000d4481465281d0010008085ff000690801e080169f008124800c080353b00323480600800d8561044c8032247538024430eeb00014080539f0217d8804608007ed04f89c800c0818bdd0000b48012080064930fc6080180801e4f01f2308050322810015c08024d700d3b88016029f1c000828e1dc00160817a37000f30804e080019104778480360ddd78001ac6b11400769bf35800740809185002960808208a00df0000248012080032b080045d004cc90062080094f22a27c81febf880802a00801615018f28801208079d50007e4801808008db001994800a0c48f000240826ccf000168802a049e24004203ff30002401a35801220814c590000ec818a0802bfd02019080e6037534002804cee4005616e8c800ee0801b23006dd482540805c0f00d77480040aa09400de,
  0x811d2500095480bc080a44d0005fc8030095efc001c3b598c00023db41800d602739c0008080303b02886481960816e4100144082cc0802a6d05f428803c082b2970000b0801008004a3a8def0800c1f9f68001a080811d00021481ea08000950800097192091008408000e90bf3888032080063d004e34801e0801931234f388016083a9c000805468c00180905f2300001c804c08001fd0075e480082b79e40022083edef00039080062248d400380800ac104bd9c80be08039830006a880960800b0301d3048132157ea801080293b803f612486c000e0808819000950807008150a300075080140801fe7059878802405aa0000306950600004080215f14f0e8800c08001df00a980802c080586f003f38805e08001cd01edec804802228400920807685002558801e08b9e91000064801208005b3023af881800802c170007d880be26301c00920808243000f58808804a3e80008080062f02a998800a,
  0x874c41000048802008002930cf32880040801723001290803608007cd00423c80480800139092a5480140817e37000154808e16851000140804d65001708800608001bb00a6b48064080040700528c80140800869003f2c805208005cf009b2880aa0802a010043948046a70d780110080094f00ac4880340804ffd00b640803034a160000810bdf000f4080026507306880e605c11c02561e3bd000b608052a503898483ee08000650800493069259000808012710042f88084080050b011ad0800448dc68001a0825c4300008c80221eff3000300801db307db5080068c1a44001408a2d4001002a5ac000e020140002808010fd056f10803808012d12220808010030de000080803b9f000590800a0249fc0042255ca8002c0800fd91ff2a08066080c3ef000244804e0801b230b5a7880360800cf16cf34c82a403c84c00060852ba90000d8805a2471340006080178d012f488026080003b054bec8178,
  0x8081b30001e080541778880062080058f095fa48046082db050009a880140800e8f019180801c080003d080015d4201f9002acf828c00260458a8009a08000a7080028703e31d0006080358f01a568800c0857f7d00003080200800a9700e4d0815008097d300d43081847874e801580800e7d253628816609036c003e08001f703aaf0811a13565c0202471258001e027e1c003e1b96800040089a00017a0800aab00f0248050080044308006a1003e750028049554008464f914001e046c68004a0800dd532609c80240807fc9006cdc809c08004c70c0634800a2000005aa445080080812c1f00016080820804e9b00564c800608007f70020708140080219700d030807608000a708003d101ccd5000228d4a000540b2628001e08004c1031c24849833130402100e1a9c003a080a3ff0029b8800c04faa001d61148cc005208000651e3d5080120a9483f00000c804408018370bf2848040d5b1840036,
  0x800aab0035ec80420800c2505a1a0815a0800755030f0c8282058f3800a83105d8004ea7dd74002008009e309d01c8012080631d004c28800608012730b414c8012096d88000c6bf9b0001077e890007208008511ad3b480080800047221c7480fc01b4b4001e0802f830047f8802e04313400c2031328017a10cb940132080036d097bb080646b6358007409772a1000020804ed667fc00dc083a6c03480cdecc006c04b21c003c10d40c00120583980014080241900092080780fd1f0002a6ac8a4001229d818000608041ab00a25c804c08072c701db8c8036080013706a99880922f7b3c000a080102507cdd082342a148801a4080050967b18080d80800175013dd08032085e3cd0000dc80123404f8005402e3a0006666b2cc0036bc1de8027c0801feb001b5081c6080bbcf000eac808c2366840016,
  0x6e3180222080078d006a9483de53bdd8009a1008cc005a080397d0148e0800c480a3800542c80e0003e0805d1900a3348096080091d009cb88022080009708000ad03b37d00080800b15126794803005bcac0052039360003c08bf7ef000018801410408000700463e0005408000d305ab58803c05fe8000020803d97007e2c804e3576a00160080013d1739a0816a080a6ab0005fc801c72b514002c080132d0db9748006080089f00c0d080940800305bf1ac8800c70323000320801f010021ac80587be8ec003c5d291c001a0a6eb0002e08001f30a134c8012131a300042080574700141c808c08bce4006a08004a9008ac0801208006fb10164c8036080094d0dcdd0801e0ee5cc04b6080811900466880180800f4f308c888014080485b03b4b0800c080fccd0001e88040020b6800f0080152500118880140800e5700607080480825aa5000500803c024dd80012,
  0x80570b016188800e06e32c007c5be444001408018df0092b483280803f3d00a4c482e408029e904d24c8124080b6d70004a4804808006ad322f1480440801fbb0021a4801608001bb164028806e08020b1002374800a63160800184cea08003e0a23fd3000014801808000c532c21c801e07237000101394d000f0080002b3acb9081520887cc00162ab5200018080041b2c29b080aa047dac001235c4f80024c7cd300042ca211c00f6030ac000fccf81e8006002810803cc086d4d500005081661091640002080003b3d18a080300800095080062b041fc1005402b34800600e0368004c080042d0447c08012080321d03bbd4803c3eb44c000c01c80c0012080552b0004c8800c28713000180800083080016f09dfe10036080be5d0003cc802a0801727003ea08030080526d005580808a24dd9401c20807ead001ba880a40940a0002209fffc004a,
  0x80040f0177d0804c081103b000bb880260e37940036081bfd30000e0805a08114a70006ec819c03fbdc001a22df8000782359100028081a9750003c080360804369000594801808059b10002ac80480802ba30006548080080232f0244e4802a0800d8d002bc08028080016f98b6b0801e47c21400546ce87401be2232b003d202977400ac68c0040020080edf100059c80d808005151131348054047764001c0801c2b011634800e024578001008a6237000078800c0800fd90160b08012080dc6f007134802cbd62b4004202fd50002208013c3000f9c806058562400c00806871016bcc802a081f2cb000a38805a0365ac001a08007cd06b3f0800a0801345001374801e080007f080015d024ea1002a0f849c000294e2080012080036d01786480703475a40018080029535e914801ea43268000c0801ebb000f008018783f900012081494b000e64801e05fd90000c,
  0x82207b000f64806c08000973191b4812408003fd08dfcc800808185b100012480cc0e591c01667557d8003619c61402d8081f18d000544805a0824d3f000088800c09f2000010d877a00068080254b010e70800a08803c9000024810a08001191686b8803c0803a6701ecd08004080125f0098e8805408000470b424080560a0bc401b4080dc31000384801e0849ed10000f080261abba400d6cc2e38014ca3e02000e2043d6400ea224d48000e0803ba70005cc80900478f400780d5d64001608006850047d080120802d1d00b24480020800d8502ffc88072224ac4008209fae000ce19505c0042080c8e30001408076092fc4006008004430043ec802601b488002e085d9a100024c828e0214b003f83f8920011e080291101c7f480800801d63056d14804cd1640c002a24d218001495af10001608000e506e69480300806f850131dc804a,
  0x37171000d00800a8507a5b0803228e034040649ae2000fc08004cd620f28803602976c00d85a2a240038080033b006d2480540c6fec00a00800fef00968481400cfa0c0126080a70f0010d8800608002cf012e8c805808008dd00432c804e080d1690002d08018145020003605325c0002a58ed0006601fa3c00521128c000566783c4006cb4a9fc000c04db34003c13d74c01ae280d70019ab5d2f4001c07cf5c029001f73c003a080079f00d590800c08000fb0111a88018052c98008c204410004608285290004a480240808e91005bd48072080078b26c1488146074a34005e08058f90003308126979c140078080685700414c808c0813a2d00219480520d6a58002c09d1e0000a08005a72ee78c80503e8144002a080018528ee98802808002230800259077179005c02ea30000601ed3c0084,
  0x3595c00480810f570002b480ba080154924b21081125c86740150507d8c039608008bd029760812608008830067a480621559f0002808044bf017ac0804408006f1240d4880540803c35007310809603f0bc005a080013d08001af0c6c1100e208066e3011064807e064dd00044082988b0000f880163f4e0c0026080835d0003508042080292100af04800c0801a230bc174801c08001a32067548038528d5400180ac4bc016e020660003c0da9780040035e38002008004430546c8801c081ca470003f080660800d0300218480ea18000076e0a3082de09e17c00240800a9900200c8046080047f1053008222080005322a39480e639ebd001ba3a386c003c08019ed006e7c801a0817113000130802e02ffdc0074081b3950001cc80b8080033727af2c80b4431d24000808cc9cb0000348024080014b010f0c80060801aff0035308036080125f27e2248034041d0c003208002a101ad388054,
  0x80089b022c0880060801ecb1327ec80600801fbb035a0c8030094239f00000c803e028fa0008e25d0ac004408214550000dc801c0806493006bdc80e00800acf0497fc8024081bbf90008bc8006080120d00c050802806c36000ae3fa79400180b15ac002a0eb380000622ed2c00c608009eb012858801443fb4000240aec38006c080116f007de083360800199080085100b5b504980805e13024a0480540801a1700532c800408737330001bc807208033670238b0803008017e9074a9080023602fc002a085c2930000588004081028f003ab080b0096d0ef000010801c08016b5002bc88014080036d043610800a08001e701026c8056080139301c5b08004080031303d008800608214b50002c4804208017b315028880120802d4d00a3748024081b593000114801e4192b00050083f57b0000d0800a092a8ad000024807e85d940005a08047b10009fc805608059170028a080343a8fd8001210343400180800133408e648008,
  0x429870003208000bf087c44801e0806703004d308066492764001c080020903b394806608011630103e0800608072ef000324804a080179b10ab40804c08a9b83000018801e24d17c006854a714011e0801a230365a081c40800ffb0051b8804658a9940020080e2430003c4808e088ce7f000030809c080004908003cb03adb900b41fb990000e037c4c00223a30b0005a08ddd4004a4987a8008a0815f970000dc801e08000d3080013d02cc69005a0375dc004e0800b7b001a78809a080008902dcb4806e03ff5800580800859016e18800ebc82bc01d20800c3136e77880180211c800a4080010d0a95d08196098a07f00002480c608003f503b6e880140808f0004e0b0cfc002a591ec0004c080107b0016c880682cbcd8012c0800d1f40a00082bc0800101043158823c0801de1000ad080240bed48004e08000d301563480285a04bc00562d72500040081fb6500009080b4,
  0x70a14059208007731f6da080624b7c7c000a082d11f0002e8805008025ab012d78804222f504001c0802e1f000fcc804e,
]

theorem S0 : RSFrame.seg 52999900000000 52999900997990 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014401145500010451500554000454411451555154555554450514550414555555054555554555550514515455555545155514555455451555555555555515555155555555514554455551554515555555515555555555555455555555555555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555455555551555555455554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999899991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52999900000000 52999901000000 52999900997990 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014401145500010451500554000454411451555154555554450514550414555555054555554555550514515455555545155514555455451555555555555515555155555555514554455551554515555555515555555555555455555555555555555551555555555555555555555555555555555555555555555555555551555555555555555555555555555455555551555555455554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999900 * 1000000 ≤ n → n < 52999901 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999900000000 52999899991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999900 <= b) (hhi : b < 52999901) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999900 52999901 RSData.cov b hb hlo hhi
