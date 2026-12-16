-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999625
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:04.285692+00:00
-- url     : https://prove2.me/submissions/5f8f8201-d3c3-4bc6-b5b1-1177f5798b7a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999625. Every even n in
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
  0x80045529cb0080400801fb5000a80800c080072702749880d20800e5d00279c80201336c40048083b31500023c803a0806bbf00a08080848e35d80008083c139000058803006add800480802851006e08800c075a60001c085f08003051bb98004808008e11eef28803208005e73b87fc809c0800bb9aa653480163c951000300802cad018d5082ee0802eeb00234c8462080006b023cd080660801e8f001d64807e07bcd8000208015cd1be3ec805474a334004c080003d080010f0751d5001408000e910f66c800a1496280014080c0ef00640080480806c910003d080120803ebd000ab48048044b3c00062e3f7000700800b7b001d1080260a7b4c003608101ed0013a8806a0bb35c00380a5ed4004244287000d6909f9c002608006f7a804d880420801159002294804008001df0091ec802601cfe800486db6c8000608176b90000a48004080d74d0002f480e48cb3741492,
  0xa3f2000847ecbe800301ed1880008080606b007c58802e080020bb3ea9480f8080206300176c801c8a27e401980bf4e4002a027ba002606b996002280800d81278f3080040d03c8008c0800b15004bb0800604e23c000408031b10066cc8030034d340080080443b02290c8018080018d5a4afc805e4217d001c408001a5a8ac2880661ff45401140800b4749fa9c800a0800065273780801e11667c00141ebca40010034974007e080068300ff0080b608128390001248078079c4c001c080007f02187c80189ac8fc00120801a3f033a38803e0692cc001cdae0d400605e7c0400d2080035b5da50081080800277006ed0803c080007f0e22a881320818a87000abc804225da30020408017c9042d388068080095fc96f9880e2031b3c008c08023dd000d0c80780800c311077dc808a79bb1800ae0801c270010dc810234415801bc,
  0x86ad80002608038b70141ac801e0800acf3e9ac8803c0828bb900008080424094740010555a140014746224003a063cc0002c0707a8007008003df03f3488108081b27b0008b88014099ad4100001080183d6ae000a6022fa401dc08054c5008b6481780800481004e0c814c2ba24c012008015830379c4828808010910a62c48010056ae40008080071fd09cdc802a080201d0b6fc0805e08002e7014ea4804a08146cf0012d0802a05248c00120801d210b9468801c022ec000142962880004786ff0000608002570800445006fcd00ae7c57380054081f03d000600803c0d0ff8002416c2c000381957d0003c417328001c081d311001260800c08001fd00ee988072080023908006a100897d009608002b3006a088074080022308ac50814e08005933b46fc8024080047f1445c4801408021c70123a4805401e9dc003c08005f3034d9c804e08000a3080016f03a5f90070045c780024,
  0x16a3cc01e4048dd400180800829004b5480145bbc7c001603ea600006045e34005008001a534ad8c801e08177c70007a880a8370b38003456f04000020caacc001c08005cf0035348030090dec000206b62000841f24d80030080a223003818804808004e115eaf8806c3f8950002805f280003c080004f02e9c8806e124d8c007008000290613bc800808011a508ee04803c080025f026b9c805204d5e00128082f55100007080b449a3f80078128ff80106080e5a3000654806608000fb080016f01926100440802f5100c7d8803408000e503fe70806208139970020448030b46f4c0016080113910f860803c08001150306d880a408001cf00922080100800ffb1c9080800208641e70000a4803008005d500597480b212901801b008002e735a5e8813e0dd57401e20817513000938805e087739b00008480b4040d3400a808ee0c000c0329f40006,
  0x80f583000134802a0315b0001c080004351e1488020080051b07fcd88028295e78000c3511b000260800bf5006f2c801cae4fbc004a08003730403e8803c26e0c000a002a1800032645d7c007e080f6ad001c608016dd7d2c001208005b300837080320800ffb003d9c806644d22003784bb8f001bc5a2fc800fc01b4c0007c122c28007e080051ba331dc805608000df140d20801608004099adb2c8084080444b01f44c80186043740036080052f1ca1908002080188500091c812c1350940010215994001406cfd4004605d660000808024f5000a90800a0d2b4c005403aca4001e0802d7100097880381362b80028091d88001808014592913d8801208000a301f20c804408490130001dc802208000590e5338808408003fb00baf08006080092b014a3c80020800eb700aa2080de88b46c0238080238f0160a482468abc88015e,
  0x27388800420e8f2c001a05ada00040080082901e7e0803c0934c0300001880320623e400280700ec000e08014b7007598808e15b2a4002408009f5d0a8a48036ac3c9800cc110070001a0800b5d156f64802e07f62002b2081217500038483140363ac01f66ec6e8011c0803c35069790806c9d4db8000608006c50f5e0c80100f354c00360800337010d4080140800e2f0958b88064053af0002c0841d05000188803c17650000342b2a9800380817c6300011880660396ec000adb112800060801fe10182ac800e0b93e0000a2db394004e3363f0003c1d7798002601c424013604af40018c073f6802ae0483dc01f602dc60008a080186700099c80aa08002f90214a88046080358d00a26c8018b80a1c00260a4e9170000108030080003b0800043760431001e080312102c0ec800c6b96d4009c,
  0x8000b501a1d4801e8a38c00040cf8f40002a123ce4009219cdc800585f3d4801a00812a5100062882880801d23004fa88082083681500059480300b519400d208389c50003c08030c8c9a0008604bb14003c08003df02cee48138053644002e08001e70121b08008080009752298081ec086ac0f000118801202b4ec00280813a8f000fe480360800101080065b012949007408070ed0018a0801683f4b4008008000df01594c8060080042d00af04801008029a700e75480540313d40012080023b083e08803008035ef0006188014025580001233c6bc002e04890003d401adb802b207af54005a08015cd0083c080dc0801fd301c5a8800e4a4cbc001e0812efb001d30800a0801bc5005f7c806e0830c0006a08002a5007a34800e6f4790000c0801115001748800a10103ed0004ec8020080f2bd00235c801008029d7008b8c80060800fef00418880240804e17000870800c,
  0x800d1f019cd08192080164f15d21c802a1e36c8009a0804a8f03ba84801a01a5d0037e08023950533e4807e08006470049d8801008000bf08001eb039559002a4d5af40012080049d005460800834e610000a2bf02c001403825400a208001915f005080ac5f52d800240805cd1006ab0800609516c003c080010f7aafcc80360818f6b0000c08006123bac00b408046cf0061a480120801c090093488038080b1f500a588803414b9500012080096b01f83c800c08746f900003c80842f3664020002f3d40046029a00001e23c7fc002408004b1009bdc806e0814e75000aa0816001bba000300800029082c808008080035b428f5080540801e07001378812a2038d400e008003350e4274800608012fd00525880180809ebd00b918806a0c1b24010e0801a51025c38807a08003b327cfac80700800115080026901bd45001408007f703673c80240834bd70003d4807c081de7900009c801259c8f80056,
  0x47d280168080a5d30017788028190e1800061ce2c400ae080018508001910413d100120804b25032574802608002dd024680800a1c7a3c000c03792c009c63fd2c002008001390746e481080802a6b0123ec80c607acc00132d724fc01684f5154034e0504d0000a0833b630001bc806208001c9007e588010daa978002a0291e4000e08a75e100003880067473a4007c09105c004ed4a6180008080064d01c6d8802808002d7035d18806e08081310032b4800a080f1d5002b988014024d10003406e5f80026080303b00e6b4800a01b1980014080092b09ec00803a08038a7006954803cbdb3c4002a0829cf50003c0801e086329b00003c804e08046c7020088800608002390b0eec8096080028303c450801808566d1000180805a02b224007a08054eb00b8d8801c08002a50191a0800e080acf9000f34802a0f515000601a92d0005a0350d40276,
  0x1a8ac0034080058f026afc801e2de2e000302955c000ea0835a6d000144801202c6280026080007f080018505ec6d003408009230327e4806e3a9288002a01d6ec00c696abb800120889f40070043d64002608022210ea508807008019ed05665880441e0f2000345795b80050080beb700110880820241bc0014080036d010964810208e2f8002403d8e0003a1bd9d4004409734c002805e2cc003e0800abd07b1188064b1ac5000142a74f80012080570b02941481922ca3a0031622d73c0002080023b6b69f0803a080eaad002f4c801a85b4a8003408002770427208054080337300073881700801edd007a788292080364f01200c800c0804a2300324c8056cf7bb00016080103f212f64805ad215900030080187707551080142098280028143928000281f1b4003c5f4e0c004e088bfe10000e08114,
  0x2225e4000a41f0b8000e5743f4006408ca25300002480120800241080035500e1010086080016708001a50228ad00120800c3107bcd0804e0800935001f04800c082b9690001fc807630ec1000980801445004d0080ac06aa5802ae0800dd3773c248346080050b03f3c080540800d13005d78803c080011b026a6080500800cb30034008010080018505f220800e080630d00244c8060090e86500002c8036080018d080031d01db590028521538000c0ca650009c03d3380008080085101823880400801c99000c78802605396c0018080144d0125bc80581f293c00200699f4001e08000a70329c08072064054006a080f58d003108809208010bb00c74c80300801e3d0023748088a27b54000608008e10034f88048196d580060080049d003d3881a61a6a1c01de0b4330030c0843487000048809c08082f900054080384f26d0000a1f8eac0018080137b001a1c80600801a8702835c80320800047b7d1088012,
  0x1fbe44000a0804cf1003f90801e08020ff0bd4448042080982f00b790801e080008b03471c80360800fa309cac880ae080047f0d028480c80801d39008e3482147b1c8c000608002c508008590053e9003c0802ddf03fcf08008045280009a3683340024080006b080033d02fa9d00142c19a4003c0a028c002e080035908003a900c9a90008080e35f00189880820802e9700183c80c62d9498003008103c30001988066080321500fb04804a080161b032f388030100002f0800043285369002e080023301356c805408010a30151a48012080005908001390cdaa1003e95d944001001cd4c010408013c3013f1c81e0a3115c00d6080058f63c3f0801a0800455369f1c8066083bbcf00005080580801a21005ca0804a0574fc00ba080008b08000e505e059040221362c0010080055d1e76d4803e080204d0f7a788172080048b02643c800608356f9000048807a080074b006964800a0585c00036083221b000054801e08000bf039e288036ba288c003605a6c00092,
  0x8018c703433880a808115390001688086080009706a1d4809a0801bd907aec8804a08000c708004ff013e8d00840408a4004c08015c5008034814408044bd00348c818008018fd0ced5480a2031a8800020800d3d3317b48012528190001e87c56c001e01aba800b20c9024002a08007db122a0080620801565000bfc80240ba069100000480be0801cf310d0b8800e07942c006604c4f0001e08000e937d9bc800c081941b0001648042081f55b0003288004162a50001a0f5e1c001817fa1400be0808a85000450828a0805e2b0097fc802e037f20000e0809cd7007604812ad24bf0000c0800c9511110880020802329100684800a0800a490342c0803c082c68003266f8d400220800565008ee080323f5344005a1e3f3800cc092a7630000108312081199b0007fc80720becb8007e085ba9b00022c804808003cb744c1c802815a5cc000208004811c9f88806405dcc000ce,
  0x828aab00039480221002a800020436fc00300209b4004608002cf3af6088020080b6570002f8803c0805a6701298080300c7fa0001808019c70009d08024111d78001044be78003c0800b5790d4108038080003d4c8920801c08010f30f835880f62ef0bc003c3e864400261ad15800580800017080009d2063b9000e082c3270001dc802208049e700d0c880360803ca700168c8102080015d080023b085bd9008c57bf2002380800617073590827c0805a1100178880a8a9540800e401e5a002de95cee4000a0800a570021f080080830e510005c0804e0809887000a3c800a08000979631b0804422122800400805dad01cd2880123bd06c005a0881c7d0000f0800208001fd02080c80240800a490062a480100612fc007ea068d800a41bef80002408002bd013ad8829208012af12a6a48114080063d004f14809608002dd083dc08008084c4f30000d080060800925142a84801e462a880040,
  0xe5008004408001cf306080803c0cde9800840895f7b000100802e080153d0013ec801e966b58003c08000e527d710806e0800259009664800a080003508000953a8901007a01bca4002e92b05000060803c850556d4803808334cf000244800c090209500001c80300803b4503e3b48334031524004a0800e8f4e02c08366081e4db000a34801cdb6204008408029210de3fc807e080015b9136388044080607900473080f0cccc50001e080dc0d002f24801039c6fc00361aa07800021252b4002808041f901d39480c808005bf00a21c804012665400f608417a7000078801208021a1000d4480020808b9300aeb0801e08c71c003008003e50119bc80220800bb9001f5080803c55f000585ab580006008001f30bed4080960814ac1001aac813a080232f00106083040800907007e1881d61000137012d5480a87149c4002808123d9000684803e1b5530001e08083b100049c800403f1140050,
  0x80564d006258808c08003a9009200803608820790000bc82e03f5ff4002c5d119c003008007db48f01c80160802d890005d0805c08003ad00870880ae07384c037008002f9023a54813a0800fd14cdd28801607e21c001e1052a0001e080003b08000d31761550054080002b0868d48018082d59500035480200802b4b00ddec800a6101b800140308b0001e0802cb7053c0c80100803b03002d3c809e287188002a080353301e9ec839655c9280006ac7044008214a228005408006f10858c08054080116f07cba8802007076800289b8ed80074088c2f90000a080400800683159ae0804408033c1003698801c086f83f0001e080440840cb70000f88016398eec005a082384f000078807a084a07100010c8066087bc3d00005881841235d0000608000b53390e480840806493000564803e255fa0005808016cf1f0b3080440ac3a6d000008807c0800f95001a1082d0080137b00e8b08224080159b002eb88040,
  0x80007109ee088062082452d000d64804001c20c00260809247000848801c088a49100009080184767c0005c08066010244d8802e072bdc00a830a4ac0434083ec530000f4815c207ecc0010080457d0034a4805a3aa238003607cf5c006608000bf191070800608011052a158480800800265035b9480220862df1000060804e12c21c00c6027d68000c08001e70b6ee08020080003d1e5ea0808a0821d9700051480660800869ad2300804608021dd004a04805c08074b90025f480603dab6c0022080dc27001b188042258fb40026081aec9000158800449d160009e4438c403b8065454004ea381f8033806f268001c080021d06d710803c0803e41008e68800208129070017a480cc0af07c0048288944002a0805ebb004528804c080425b00f120800e0800cf700281c805208200b10004e08038080103f00c670803c19ac08000a080063d02e4dc807208000430992408054,
  0x875a75000068800c0844c33000040810208401fb00004c82100800cf100161c8004d74fe400782d252c001a154690000a01fa7c003c080193100344480260801525002d8886ea08016e10014a480280800503036a2c800c080006b08003f109b58d00142cb15400160d4e98005008048ef001b8880100866e7d00013880201414780004049c8000060808e1f00cc9c803608023ad0104b880140201e00094080317f006648800619eb4c0036080049ddbdd40800c0800751576078801a0b03ec00162c0dd800080800ffb11988880d00802e0101e1388006d3446c001e0e27100044478d18000a029574017401fbcc002401ac3400200826f330001fc80b208003df3a16a080123d3c440060342b4c0012209e080078520f3800380e0888002e2abc4c00420800517133008808a081fdad000f24803208015f700412080160802a1d00cd14801e,
  0x7ffe4001c08001c102bc2c802a0801afb17b9208020080ef6b0059e0804e3f77e40120088aa8d00005c80282476bc014407d5a400020568e8005e98142c00840800d3f007b848072080023385710084f2080058128242c80081fcc6c0028080092b056b5c8096061fb0000205c1d4001e1aa8b0009650d124003a046cb000ae0800fef1574ac803202cd10001c0efbc800e608000e3461a0480360573800040080cb87005d00803c0801b4f014568804a1c3c04001c2156c40008080364f000bb4811ad275f800940fe6d004ee080afb700b28480040917ac001e08011d7001a708294100000d4b7188806008008690052f880020362fc000a0854719000030803c080610f001878801a080357d07f84480100445740032c271000010566b2000080800517029930805ab6d27400160804d5900645080180802e330045c08134,
  0x3a63a0001e453adc004e0837bcd000208800408005fb0a7040802602a254004e514bb8001e08138eb0001cc805222d68800240891f0027c3b0d1803ec08001a500b1a0811e247dc400500807ead00022480246cabc400540c5eac00042f6f94001a0807dbd001558802e080efe9000f3c817c08002f508006a3009de5003457b544001e03e6a0006e08004fd012c048046080151f000b2880506972580042080016708001bb015d6d001608001b12a7038801e0803055000dd48032224e58001e0800d81018c2c8036081d3b90015a080100815bb90003c080447c46180066082216300008c84720813fb70019f882120805053000ff4800a1082d0002a08008f50158c4800c080049300471c80120800a397c6140800e080050300b7a48054272a140060080951700034c80544eece4000c6151ac0022d358b8001208421910000848042080074b2c34f0805426c688009e,
  0x90878800ea08402dd000044803a0ade20004e0818d1f0003fc808a2786d0001437b3c8009a04a79c031e080035b03964884f41320b0004208002777a4c8c80060845c3d0000a0801c081a5970000d8800e90e29c004e0800bf53123b0800408cfe9300001880180ae1f800060806ef900192c80542844e4001ac2c470009608bd66b00002c8006a47c9800360801e2f000c7c80180802d4d0013fc80223d91880006080a5a700ae54800c29c19c0032080263500f37080162285dc001ed8b3e80012083ea6100012c80500811d0d000104804e08001d308001eb0402990100b9a76802841f63600070139200004e080683900825c803e52ae180018080022d00e2d8802808008dd011b388056080a5f7000604801e0810e170039808040b8f50000a83686d000080802f41002da0801604c434001a08005570473c0805e0d9f8c0026091a08b000028800c,
  0x451984000a080e83d0002408062d3c4bc005403519400120800e170071b0801c08001c9091c08802608006a19891f4804c0801b830a9b9c80bc080c437009b5480fc57619401860800df34839f8801c3b9be00152193e94028e0800d1f2369e082200824797000120802c5c79c800100532680002ba0c5c000a039d5000020a7d5c002408041cb0006148088080727f0127ec804a07cfa0000a08eaf4000608002511d7240804e0800e2f0054cc803008016d3016b0c803e5628f800a6099b0d900000c802a085a9c500007880022b00dc003a0800be173d9d08018080044555950080900809f890024608228080013d02193080c828b4000342085dcfd00007c81b6900110001058c2f00048080107b0b8ce08018049950001218ef64002608000d30215c0808416bd88000673098400480800dd506ba1c802a2b79c8000a080013d01d55c8026,
  0x8020c30008f88234080e8330003e08010180001349e6008006aede540032080050300b7708094063618005001e4a8004c0801337007fb08024214e1800ea08007d3486d8c807408038cf000eec803417958c01e2080dd89002c0081b40801d21008688801e080f7bd0012fc80320ae08800460801bef002724812c080b5ff00549c802c0812fd700013c8046cf393000560631dc00281cd70c005003767c00580801145014814803808003a90bd17c81180800e950e661c8044080335b001a0c80120238e80046080685d00030c80301c73f4004a0678f8003c080cf65005fe0806001ca6000546e62d802440800f4f03cf90808c08074b7001408802e97aab4003c06c6fc017408640c0080083624d0007fc805277c568002c0800b47020c2080b81c8750025a01b5bc00580a55f4007808000a79547bc804857a92c000c08027b3021c6c8050,
  0x8026f50022f4802e08003a100d2a8817a48b78400b608000e5033b18808a3dd464024009f79c0010080011501b3fc808001cc04000a08008e11eb9d0808a181cbc015e0876e3b0000a080843236a80156080238305c2e4801e12aab00004045138000c020670002a0665ac00565eb470000402c8380092080ad0500255480283368ac005a08003131850a08168304c5000480b61c000209ac100006c09120800760ed3cc020a08117f70008e882fa1510a40066080b08d0022f88012080d84002403e514001a044158003c08023ef00071080060800581113294808a080c7c1000490807211c15c0006084405100004080162d0ec4002c0800509002cbc807212a978000408013c3003210804219af94002c02d0a4004e0800b8968963881440251b0005408001cf080044f01b159005a11864c00f6,
  0x80ebab000640818a08159070004bc801e081958500009080120808d23000fe4802608005d1749000818003310001b4343b18004a081e6d9000854804601f6680006080151f05eb3c80200804723000524818449a6c4001e08001cd0271c880364b38c4003004d9ac007408058f9006244803c080393d00043c811e0238800072080161b047c4c815e0800335025f60801808004a3080059f0051d1000a080074b0a72d4801208000f1080010d03bad900020807b1700031c804e08007372b6358803008012290847b880480a9b28000c04a7b0042a1252440056146690009a080570b00108c80de08001330d52a0805008001bb2eff4080120851acd0000a48070080061701451480c20801e71037358802e08053e9004614801441c314003c0cecfc004608010a33626d0803201c2dc005a080043f4e46e8803608068ed0007fc800a08016152f50c8800808458410001a8803a08001c90095c480182528c400243c8ebc0134,
  0x4e8b68000c08583f70000c0805608000c7080011b04bfdd006406f0cc00180800f25006ad4809e0800371610a20802801b690008a0800a31003e94801408007cf18cfa4825804b17c0180080bcf30045dc8154080071f5821ec803c0800bc30a62cc801e080501b0077e8801208416b900009c810e0818739001d5880b66854e4001213e2f8000a0801993010aac801e08001992abfb880b001be3801620802c570012148010080eadf003cfc803c1045440024080008b1358c48056081b253001dd880120664e400640e58240048b7a944009806510400fa4119d80440083fb930002a8801e0fce540054080096b091ae48082080015d08005090203110030080130704c2f080300800c89004fb0806207c42c00100815fd300060c8018080148d0083948108080201b063b1c802a08392b100058880240464100068045c2000a60813fbd00012c805c08013af09607c81140826b2b000134808408001df4dbad48096,
  0x8006d95ee9f880280800f7f0016f88014080387d0055008084048848006408002a508002c5005d3100c0080009508000e909bd9100ba08004ff428de48192031db800383b7538001008024fb004938806208824270000ac807609fa38026a080470f00c354815674ddf8009e08002cf01db9c80360f8170006c083c9eb0001b880ae1032ac00724788880088844f080018ba48a8004a08001c1009afc801e69c718006c04ed90001e08004cf004aec805a082e96d000640803408016cf0f6d08808024d58800282678e8011a08000ef080023b07ae5d00bc0a5adc0004080022d7ae6ec80ae080089f34d38880140b99f00004080215f03c6488044080035f061e40806c0800bf523a0b8825244aefc002a081db7f0006d0816208006170aa25481ce080015d2a0ad0809a10000250c35348032080019103c8d88004267bd0000c08014e7052d2880120800337044d24803802161c003c02519c003a,
  0x85efb40174080018d0459fc8002402988003a080809500288c8030a2fd74003c9acb54006e0801bd7054590804c08020330027a8801402f5100022080018508002c500d5e5001a29a538001c08009eb05e80080141c01a800e4080006b812db0801e08030d100fd84801c093aa4003ca49964000208975910000a080ae0800d3f1e3d6c809c1198240048080d099001394854c089866500002c8016080004926d018805a080dfb7000e4c804a0800a8148bdb080607ee230003a4aa2dc0042080747b009a0880600d7c5800a2030e4c007a080183510e7c0803a08000430621cc80420800be1003dc8804a0800959031b94802e7d65f800240801f85001e308006091cf2700003c802a082b7750001b0808a02709c001811625c00180a1b32f00000c8002080266909aee88028051888003203136c003a65b3b0003c6e9418006808026ad001898808229e9d40026,
  0x80015101b450809808006ad1997e0805808005570b72d0806e095bc4009c08016e1000de480300b984c00600800161080018d011a8d01500800455016b8c801e080134302906080be0803f590036cc8006169ba800781302180116021184008208005db959748803c06e7c00020418c00003c2fea68016201aabc04de084eadf000258804e08006ad03435c80c208026c90021f8800a4dd27c003208002411247f0802808007db00642080a808001071097d08014bc7b180040080028d013fc88012081948100141c800808013910313e4801c08048070057548042080edbb001698803808001af019bb880660801d9900419c802e5678a00002080095591f154803c08000a302623c80046d5a4400120804c01000888803808004fd08005f3004e8900220a557c005c080004717088480e20809b270029b881160817e450001dc839a080024100e538808a2055fc000204a330001c15760800360c84e40114,
  0x80091d00b1ac8114084f62b0001b480c4080025f4cb42c80f808006cd6ba98c80700800d0f05b734804a36b5480108033d480052080222100cd8c803008080230114e480de08066b500f9d880c83249e800c00804dd700d1a880103e4858005a1356fc007e45f7f800620823de500095c831e0800ef93e69a881020802f57000544802805f37c01386b385c004ed5e568000ec8c444000c0800935016144804c0814d79000744800c080e57500063c801204c2c0001e08007c3020364801876d7b400d205abd00008553fa00012080124103fd04803a0801a7b00a158811c0804f25000e3080c00816f7f001750800a0803d37004a34803826906c0004027e940072080027704a5e0803e0803db5000ab4804ec53c3800a0509328002a0390e4002001a2cc01840812f4023a3f883801923b27dc001e9e13d8000c0e1d800018,
  0x20cbec000e024460008410ead8002404ce5000040ad5f800140800fd900112080cc580e680114080a22900086081ea080bf5f0098dc80143c3724001e08076df0001e880a8030e48000608a0a40034080024115be2c80300879ded000024800e080128f1c83c880d07b7a2800260800b0300b1348034080120d0027248224050c1400a609bf40004a080259d0720a48052023a7800fc080ab07000b70804e7ff1ac006203a270001e08004430d11ac803408001a512512480080802d43000a84801e3632c0000c08127c900048880180804bb5012da8803a080ba0d0009e4829c08001af02d44c80a2080017f014228806a911dfc009680d37801140800cb500882081b811a590002e080181d0115bc804a0800493003400808a189ca400fa08017ff001b1880080a64780016081681300048c801a0af76b3000008807e080741500096480641182cc002c,
  0x800db70298dc806604f280001c0e98f8002407f20000240800aed040008806c2834a00044029248002804369800140800fad003b6080944324c8006602360400681e758c000608006497c35d080542767d800063bec3c00180800e9b01459c80ae08005d50665f082200809bbd0005d0804208017b9045f3c80680803637001f6c804e080009d0800191259d61003c79c31800941fb90000200803d9703f34080a8021190004217b33400e2231b580098080035f0d25d8801e03159400647fe0fc00ba080a5a9000d808066080038b047cac80f23d2a900012080062f00544c802a081c62d0001a880be08012470044c4805c0a683401665d0fd8015008000c7023a48813808000e908001015f719900620290d4000633fbd8003c85e700006011594000844d8508001c080047f0a7d00805c8c2d98001c082b3750002d0808a,
  0xc5efc0142087d3800080603c8003008008331f9d988094080004708000830dadc10014080aa8300029880160800269011bd4803c08003290ba48c80360803577014ef88012080035f09bbbc8038080137b0b6c3c804008005c979bcfc809c05519400aa08267e50001a8835408007c327a4c080160800f0d01a27483e62ba90800b40855c370000a080040800a215fa798800e08011e70020d480360801543149bd0804808022bd064c4080240800e0941840880120804ac5003e748022028110002a04c0d40008080bf6b000134806cb4f62c000a08000bf080010d099fc100a8081260d003ff08042080008b08003b90a56b5000e6997100054095188004e08126f7002d8c80040a0a3400120801e17014e2080320807159013cac80643bcea4002a080098f048ae0802c08062dd000ae8807c080004f060390809c080551b001a88806e04807c012c0801a6b0dc144826e23f6b8019806004801507ab21801020800e7514e83c8014,
  0x1af02400d8080295d00541481a408040b1002264801c0264b400382bc0ac000640d6a8001008000ad0bbb4880aa0800a990d3b948028590ed400140f858400b208c148005a01a21400381b9b2c00100813d330004ec8044104af40174bba5e400340804bad00fd2c80204c995400120862c1b000278811e08078d3017a24806008007610c4dac8060080d6310030fc803c08005cf003354805c059ef4025e0690e0048cbf2c18001c5624d0000c080b7d30014588030111b880086080048b362bc4801e06cf50002e0800fa118faec803208000351699f0800a08000470e363480320901d3d0000288018dd4a5800460802fd1000594801808014a1001aac803c080038f00cdbc801e2c9c88001e080664d00117c804228894800061620240008081306d000bb4805e0801a89007ce080d811ca90002472a548001401c3000012,
  0x800ffd003750800c080024b006ca8801a08001a300b76480340290f4000208005ad053ee8801c08006fd19e4208084822f78000c080071f8ba7c0801a05017c002a08008e90ee648804e080191b004a2480ae45dac0003a0800a13024e9480500a00cc00520800eb134a838806008173ed001428803c0dc410000239089c00284f1ae40006080406d00ec708054080d15d008c8885e408000ad080063d02da01001c08002f922f818807412a7600058080009d48ba30805c065c18001008099cb010158803c2ce7a000125a4cbc0060080f8f9002b44801a080085f033ab8801808014e307a1f88094407b5000f00444f0000208527ed000194802413ab6400462a0fa800020804bb3000c5c80300c83d40030080016f014584801e08018c103b288807203b39c00420806fbb016c3080540a3df8001e0200a400ac039114000607d028020c0802d1d0008b08216,
  0x8004691e0690800e080050900569c805408122d5001484800608000a3375ec0802e0838e6f00030c8014026e1c003a08004bd7d00b8803e08000c505012c807808001b70fb0cc803c0801eef0aabf4801630cb8800300803b2301ed98801808012df00e7a880620bb1ec035a1c04300070036b10008c0805aa900035883402b174800b008002f901f798806c0d8c80000c080f40d005fc8803601c3b4005e08023ad0093c0802a0801ead0008ac8008080010f027184800a5c1b5801380803ec5060978801228760400560806ddb00029880400800b23049c98802c080ebed00011080160679d4002408000a3080013d0de7ed00085f7c7c0040080058143509c80fc4ec5c400ae08025ab0055988056c06e9c000408a19f30000cc8002044020001c08042c502260880329379f4003c1b79c400360808ed3012e20801008002a50d4400808c56f0c802b819347801da080d5f50003c481ba,
  0x531630006eac279400a224167001fe1ad3bc0070137c94004e08001f30291a8805c080792b0017008070083ecf9000120812202dd2403781aec34004602082000120812d910005dc80120c42d8000c080276d005a00802008054fd002fc080ac3e3958006c097f5000207f013000460803f67001adc80546b23d40024afba44002c4096b40004025d94003244947000100800fd906e4908066083a24f000474804408005b307aa7c8340080242900a1f48012080ba530020288038080e807000268801e9fd0fc001c080153d04bedc8026a0e4480012367834000c0800dc70027ec805e080013d080020b00e4f100084eb2c0000a08010254723ec8084080006b08003290a5145000e08090df004238802a331c9c00280805437022fec808498cdcc002402cd0c00240801a7b00107482a208000c5080041b022079001e08250b100019c811808083b10005048246,
  0x2c2f000820802047013c148020b204ec009a081f4930000d8803e034b5c00e408062510153a480c0080348b06d81c8372081258d000250801c080565f001ba88108051168003c08018710024f08056799fdc00400800abd01452c8044080290503daec80240800c25001dbc800a080fc4f002400817402f1480012080250100897c8054080017500d4f480fc08001fdc0bc7c806885d47c0004084da40026080366b00b4508070080021d0ca110823c0806df700d1f8800608029d501610c804601d4c0004a080013900ed04801c08be2400560800d870015288042216b0c00820800071b445c0804a227f14019cb87acc002a080139f079560808a0827b29000384837a08040b700039880a0029298002c048e80001c38875800122fc0c4002066a9c4002408e416d00001c800a08054eb00b3e8801e080b58d007d1c808c080172700bbc480fa08013ed030cc0802c0a6f53d000008804c,
  0x80abd700094c80049f141c004e0812c4900055880243b1360002a08008411edaac800808d2a1300001c802a0801a6b000e38801c08007f7098010840ace038401b4080060742a6d4808c63619c00043dc3ec0008081452b0004c4803a0800e870c2a9080500806fbf000350801e025f6400160c48d80054080008b18f7208012088f90b000024801208000430e6b6880482d2958005ca97350005808000c101a16080120800029080022d50c1fd0002152828005208006ad01e5ac80784cb87c007232ebc0003e13414c002854987c014a08379910001e080e008009ad01016080120800af1006574801c080088301278c8002138f4000300d93a003100512400030080020b7c15e080ec09c958014e5b619401b608029d7022b00802c0809c7f0081e8807e449954003a1553b800381b67d8000a081ae8d001f14804a0800a81045860800a1c896c000e,
  0x682f08008a080130d0ddc04800203c430001e65146c00062c42c8001e5f0adc00400801a89001f74816208002bd1a0778807e095d59b00000c809c08026830034bc802c08004eb0af9f4800408000ef08001a5011ed5002a08002e3058f20800e0803e2900de34804203dcc000b80802b4f02b7108008031dc00070180000d4532a0802606626c0012080002b0ce77080b201beac008408006170833c4802c0897be500001c8184080137b1b1eb480140834ea70000ec8034295b54000e1303480060210aa8006c08004c10b1b608370083a68100018080440800679004678801e063b14002208000ad08001a5074d79005410d7f0010e0807d5300039c803c08163db00033c805661e730000a08042910020ac801a080033d0f3f98809a080081515414c8026083212900005883ae0800a632d0fac80040801d2306a0ec802a0804de10064508018c6daa000123e61b4006223ff78007c080121f101100801a,
  0x802063001c14806208019db00df40801233c8cc000c0ed19400280802a97001f8c808008024af0073b480280e775c004e0800c0b0054488104509d4000c40800bc335e51880066a7a0c00b408027d1022efc80660800133080023b0ee7e9001408007c301ba1080780805e070171208172069954004401c99400168711b800080a0e88002a0cd454008a0804f2d000730805ad94dec000402616c005a081f46f0008a0800802f0900060050bd00088080039756fe80806e067ba400220800b2d009120803835f15000240802479080f48801e0800241024f2c800414043c007e08002dd01d9e880b4032a0000f808067ab00089083ee08445c01d4081826f00009c804e08001df026d90808401f6c800500dd258009cd5e2700042c0f6440004246da40002b6eb80000a084333f0000b480c20ef1f8006a080a11b001a7c8036,
  0x6413400ae3b8ef0008008016130aedd081365de3dc003c0e22fc00260801fbb0bdc80801008048a1000ea080cc0816a330014e8801401c5e0001008537cb00018080180803401000c90803808132000b80293d0000c08249c1000078801e094b9c00180810e4005408003770058ec8074056ca4002408000f1080027702993d00d012a7ac03c63ae07800c61cb8040056081cd00004088352b00004880020bc99ad0000048012080014b01da8080104bbb2000680805cf900473080482c2300001208006fd0a1a44804208006a30021f8800602aa840040a7ea3400c0763b6c00f20801633030448837008021c101fc08801a0e73bc000a08ae5a70000c080200803c65014f008018223c900006d63a6c002a08006f1015710804608baf97000024806ec05308004215f62c00520804b0700726080c60822b83000234839e112298000a,
  0x80042d037b4c8172099b9c10000188086098c21500001c80429c095800340804d330379b0803c981d68003208007c334b944802808001a305085c800208001eb01f8a0803a0803acd00972c803c08019ed052b84803225a99000720e264c001808021a1000a0c800c08079ab00094c801e0806ca1000cf8801208001a50666648028080033b06713480680804e5300041c803a075210000e2e2b14000438a4a4008c1f5a64010803791c01de080528100ac08804e080021d174b94804201c1e8003808154010002088036082a22700011c802405107c00460893eb1000078805405ff100078106a4000740814141000b1880ca0c345c01a008092cb00c55c8388080101f25908c80389fb0440034050c1c002a7e1fc8000206cff4005e080e525000738802c0cceb0002a0bd8fad00000480040802bbd05a354801806a9d40080a3910c00a80ecf240064,
  0x8000ef08004c701d53900b647635c002a080416b0005088004082da0007e02c52c006008010f300111c803c08006fd0093e4800c0206040006080329f004518801808002f508008bf004ba9007e04f64400060800d1f11b47081620f90e400660a8840003296b11c0058158c34001a7993d800420800b1b015d4c8022080005971ca9080060800137075abc800266266000660c571c005e0809631000198801e01b75c003e080026b029ea0816209453970000348328019ecc01b608054910014a0811a08092d700735c8066080170f03eca080721540d40050080004f08000b50a9ebd005415d804003c6fbc5c000c033f4c001c698ea4005c3abf440042081215d000d70803002fff00016c69b340014080970f000244806408012730025bc802c5eaf5400120802807034d68803408015b503d650804a0800d8b00401c806a097cc80348202c980356,
  0x42478c0022674cd0001402afb80016084dad100012c8012080017bcb623880740246b00028080025134f5608158080817f00b030801008006a181f9908006089128300003c80b408018431b015c8086080097101057080820801a7d065544800e0800eb9040c70808208023c9003ce4818008003f514d15c801e080026922daf08074064a6801500801d87078ef8807c0800b8900f81080aa08002dd06c0a480400a5624003c0800d8102dcb480aa080b8130006d080940803325001ab8817c4d657000700802c570c0ff080060ade14003e07ff58008408084950056c0803c0837f3d0000b881b0027bd802029e5cd400060a7e9800441b88f0001e0c1b440006028108000408001fd158e808048080c18d0008d0802c08033730007788006207e6c002e44ead001260800259053604802408008e1016bfc8234724f2c00c2028b50028208006cd03d61c806c0ad42c0016,
  0x411eb4004608175270001e081d00803ec5000980850e2e7514000e0807f31018008808e0804729000d2c801808004b1007c2c816a04a4e8005e080395b021a8c8030bc95d40032080f529000bf880100304380006314244001a2a9ba800460800ed5102f0c803c2c35bc006272658000160803dc90064148062457390001e080b46b00023c8118082c5c007208005ab99e640815208002ef0878d4802808076030014dc800e0800373054ad0800602795c0072080021d2852c0804008000955e2e4080980b441000340804c4b000b28801409f20000580826fe90000f081100340f0001608003ad05234480d2220aa0000e080ac6100c4b4801e08003df2ba0f88138080a4ed000fc881600465480014080017b01a2908034081102d00445880323f962c0046080014b4a8db8816408013ff07eb3080ac9d8048002a01d9dc00860ae16cb00000880a20809bc0180,
  0x621680058080bb3d0004c8826c080035500fb0080a208028db01f8f4817a0adf28d000008804e08000b3d550fc8058080417b0008c480aa0774c800c008004c1c35bb880d048400800060801fd3060da4805a84ca08002c5581f000780d4500005a080374900235c803608044fb0038208016055434001802dabc006608000430d5a98803e01bafc004c08091f9004a9480b0080042504118c802e08005db09f58880140819759000140800a080684d00c60c803608001cf01b3c080e0080834d00038080520807d4500693c846261ad18026a2f66c40012080033508003ad00a9210006b0f6dc001a084afb1000320801e058c6400d0701fdc00206aeeec00c004e5ec004808004cf1eb42c805806aa1c000208012b91f120080060850b430001cc8034080501b00411c80329668980066080081500650c80360801f75001670800a04c5e4001e0800065067320c00605e5e40074,
  0x8026c90005c081440ebee801bc02eb4000580366f0001e0664a4006ed9f918001e02cd940028080060704932c806e08003b900401080fa1000025080013d0994bd003648e010002c12d0a800a6131f9401020ff828005c107f900058080039721ea60801e59355c003202618000300800551006fe0805a4cfa5400583a2174016ec2cee0010a08e1239000014804623b2c0004417e718007e08000b3020f14830c0807079005c2c811e02dac8000c084d98f0003f0800c37876801da0216cc011408002b30096848032531e0800180800cf1002a68802203b61c002608006231cba88801e22ac54001211f2b8002808000610331c8801808012c100655880140800b1516faf0800a05034c0098ce10ac001c1111d4011a1d68800096178a4c002c0801433094c84809a0803703007ba88020,
  0x8964c002a04f380012008006fd009540801408006bb0143688054081032b002f90807808006cd9ffb80805203d944005403261c01a6088f713000028800c0ef05001b624f25c000408047230136ec80567110b0001e080388f00204480660807925006958800c04a3b0003a35b5e40056a4d770002e08029ed01f6148122180ef000c408003d7032d48806c0804c730007b083ba7edd0400260800b230036b08064081965500151880360800a671fbc0c8054080002f0800371065bd5000e080138b006cb880062bcedc00060d13600030080094309bec0806a08004a9014d54800c8aa41c002a88e300008408133f7000ee8815008001751b1ae8815c3f666000d4083bfdb0003e8800c08005fb01dea080340809881004bd880900858b8b0000a8806e0800dab00f0c4802e0837f25000120806008001fd021a20802c08015970017f88012041414006a08812cf000150807408018eb0036f880b4,
  0x733060004801abd0000a0800c6d0a349480082311ac0082039e2800200800359011fa88102082f95300007c8004080030111be248012081ffa5000348800e08005db00262c800a04ab68009011a8e8002c0807ba1002110810c0805245000708805a081fd4100021c81e208292a90004c0810c4dc08801400800a97011e1880400806be10042a8802c08006552a8210816c26aca80146080375d03601c80d2080006b08002332dbd59000a08007c9046c2c80600831a39000084803c08de6fd000054801898b434002c080136d09a154804c0800a7501ce9c801e0801d870013e08006082a7a90000cc8044080020b0800295007da5007e02cb70000a0800d4f0f1014803201bfc8008408029690007d08154080013d0117d883200800151225d5880044e2b20004e080016f080031301c53d00140802881000a3480280801fa501baa480202ec94c00064e05c000400801357008940812c08370930001088050317db8021a080033b19d52c8060,
  0x1510640088080946700099c80120ba5a0007a0805fe30164a4823a1f001805b60600e400249868d400680d8454001ca7a0e40072080029340e0788014077f900030309050000c08073570094588088021318007208022ed13c4ac800e1146e8005a080121d0031cc801608002cfc16038805a080229f0007bc803614173800300804555004098800602e41c000c080002b3bccac80aa2aab70000a0930b1100003c8036080d459008190802c09b5e800602ad648001205582c003c0803e7702cdec801c080082121c6cc80c2088460004039bbe0000e08f77b700005c8030060af407c608000e31b4d88804e080020b22a7e48038089868f0000ac801e080c365004bb0802208014450048cc800c08009c700191480440844e75000434800a08a4bcf000018808c886a000006a1f224003608006f7008ff88004bcce80004e080adff0001a48062,
  0xa1887c017e08000e3192e5881021769c4000808003f58c120c8030080094f3485748018827824000a0801a35001140804408006850073788012080509301aca4800a08002690075008078080109103c090800208024b501dbb4800a0801087009d088050080024b1aed48801e08006f7002b348066080100301c6f0802a08086a70121ac80227418b800540803b2100fb7080060419dc00480800a310f0bf48134409e5c00dc08005fb004c7481c208001c90cebb080980807ead0030208672080012560db8c80040800af101aa848026082ba5d0001a88012080aa6b0002e4800a08000c70485d080bc0804c0f0062188034703410000e080366b0327f4801c0802a89039f9c8014248224003008001cd0123048022060a50002c493b280022080062f06801c800c08d4d400142afb14004608015c501e498802c52d9f00006080199700db5c801011e82400020815d9d0001c0808221fc9c00020806ff501a45880d2,
  0x1aaa40012210608001002a7680012087376900015c801202175000120800e6b014094801e3f9e10009c0fe6e8000e03bc2400ae08013870167c0801608000ef0a1c0480620801297001750801e08000e9080011b1e3ed500a035ccdc00480804db303e8748036080040776f6f8801e0800035080006b0f1f8d000e080275503fe008058080028d0a0b90807a08036350046c4803c080023b57d48480948738f4002a235188010208017b300099c80960800071337cc8804408794ad00013080d6080029300d1dc80800800fe94fa0ec8508080b4b500b51480320616f000160805c87006c848020080044f02b60c801208000e5080061701c701001c0831f370000a8802022d2d800b20801e71000c248098039d3c001c0bbbcc006e080aae9002d20802e08001b1014fac806e6aa18800122b1fa400829dc080000c01c128002c0800c7702d6d0800430df380066be0a1c00c6080024b0b64f0851e,
  0x809f6d0002a08002084e77b00007c8126080040fac07f0813808008bf0795e0800a67302c0398b00324002230eef8002c125440002a08008f9001cac80544c166c00c41476fc01b808005b300940c80a008d9b1f00003c80305f1c3c00020629f800480804b07035a2880520807bd300042c804a08007ed0714a080040d8c18000602af0c002408027a700cc84803c080134901c254809c0c330c00e404571400320802ab90045b880540cdc00003008016cf0019a081f8080074b0a4050818608016d9028ae484980803c53032d34800c0803cdf009adc805a0822045000628805a0c27b1d0000048046161bc80042720a8c005409219c001208000f10800115023c590014061d5000040802aeb001e488008085ffc500003880640800f59001ad0801e027fb40006091651500001880180823c5f0006a8803c0800a93004020802a08058c7003dec801808011ef00176480062437b0001a,
  0x7a47ec026601a30800160807b3b00837c801e135ab0003618279c0032055120006c089bec7000058800a08005d1a7ea64808a0790e0005008001fdcb7280800c0af5d59000008801c137c70005404f15800080802cb30009e880a0080277f0011e880624d8d0c002808123d3001a0480c84176ac009a01b960001aa723e4002209b328000808007133359488064026b50003008044530269d0829631d5840046080e33b000a9881dc0894c9d00004082e011e38000f87ad770003c154f48000a0bba4c00240803509000444801e08001190800277022981000239333400a00800fd101b8dc8026071a10007808001eb7d2700800a08250550005f4806618000055c3160800e2680fc0042057080001e08063e900134c80220f6f00001a047464001803da2400b40800745010cc4801e5af038007c0800af101c8008090,
  0x25ffb00042080085110641c801e03b31000500837769000070800a0268bc002401bc6c0096080283f001998802c0800745002db0800c19d5e8009a26d6840042080118d011760802641f89c00044e8c94001208008ddc1dce88048160e48003c05a7e0032c08024cb0ed48884aa082de45000094803c5b99e40004080011508002dd03d9a50002024c5000820806c77008d248012080673700478880d208020b90008dc80300803707012714800c68f4e4004404e73c000a080009d08000f11bb431002a0779c400480801ddb06924c80420464880020035018002808b66800120c03b400120801aa70182d0801a475c6c001c080881900093c8080091d0c008a049270000c5b9f28010e0e7a04008210000114f6ed8801808b0c0900001885b808056ad00ab48810a1590ec00183c9f14000608032f9016c18807808d698000a,
  0x50ea1c003208042b5033c6880460800b6f01c71c803c08007f738cb44800604240800245c03d0001e02affc01681f7eec029a0924f001a6bec00c0012080022300abe0803408d5d4b00004880b6158374002208000c5080036d01f18901280800eb70b14a8814e11946c00560802329006610802e080045d13fbb48012024d50005008009a90d9e108082080521f03147c80663022800032080026504d4f48046080023320139080660801021001d1c800208058bd0002c0805a08000d30a84cc80420818b650002a8806c080015d4297f08054080063d5418f8801c080545f0235508104043508000a70be9400e608002d7012ea881d408001e700ed4081da08009fd00e924803423ca24000e080019116e3f8804c0801aab0237908018080114732d6c0806809e22ed00001081e60c85fc002a0867b9d000190819202521400240800fef000ecc804c080259d06f8f4801e08000c7260c10801a08002dd00c9048016,
  0x1420cc00180e9f740016080006bd5d86080500809b51001540806601d2b4000c080444500b764801e080062f04cba0803a080344500141c82580800a1f169bcc82f40805f9900fa5c80740804f85000e3c802805c1e40044502a240012082298b000730800a024324002a080003d99c3d88026080034703f8cc800a52bd6800620801697003874802401ca2c004c0800425021174804a08001df012e908018081ceb9000200803c0803b53001bb8800a27a5cc001408718c100010c8036080055d3c3aa0810e0a124c00b208013df10d2e081103d8940042c0511a800040819f5b000120805008007370031c0801c93bad8005004397803540adcc000547499f800700800043080017f043789000c09aaa0002a0ee104001e0813553000150802c0784b8000408009850066f08012080299b00be8c800e080f63500137080220804aed0102b4802a4bfca8000c080a0b5000540805a,
  0x8015290010a4804e080312100079880200800c410067e880044cee400060153d8001ce08a245b00006c800c080062305a4bc804408005cf144be480b408115eb00012480848277d4006c95074c026e0c16200018082aa6f00015081ee2db1340030080fe950008fc800a0801e3d099de080781860f0006848ec600030154b80002a08007c9036404807608004b1adb440801e38793c003208014b720a6e080280800c61014b5081822f65240052081b60b000168800e08a4df700004480b408002d7940364801c080079d029a84802608024850006e080280801bf704fdd0807a05dd0c00280800049293fdc811608006dfa54a6082da080038b00f4ec800203749800d810098800041579500024084ff85000048809008025e10011b8806646b534004406c97c009408003ad5e257c8086131d8000ee386e1401b0080119b00930c80c64754880014261670002a,
  0xa8cfc004a0807b8b0053e0805a080522700fd94806016cdcc005e08018d10bf73080380817311000100800c08016b52bf68880540227c00036080908b00c94c801e02e048004607266c0092080025f00f9b8805a01bcdc00180802eb10013f480f00808da7004dfc803c080ef93002e9c800c031c7c004808122ad000904806a0804253000390801a08045c70044a4800a08008cb002268801808023bf0025c8801e080ddf500020480ae2ad7a00008c002b0000c0ab2d8003a0812b87000474800805b3f400649d473c02ae080023303c6708328032400005c0890f7100006880781b0ed802f408031ff0009b0800c1621e8001c049f20001ea2f24c0008072094006644e828000a090eac003c080cfc500021c806605a270000c0803145007848800e0804bad01288c8010c9b754001e05ec200018080092f006c90804808025f907d820801e,
  0x73b7f8035410065000a40806809008d088036082a9f7000cac803c6896e4001008032cb01a154802c08cbe870000348006d0bbc000040800f4f3943f8804408004d50110308030080398b004e1080c413c038030008000ef129228802608004ff006c5c80e40825f51000344803c081ee4d00007c80a601a910004408008230eb448802801a208006e080ad6500014c8010083fd33000054802a02ce98001408064f9003ca0802a08006c500e7d48016080028d08002cf016ce1001e442e6c000e10409800c00800295007cd8801c0802149008370803e080024b08005cb008d0500fc08000fb08001c9065945008814c7e4000e08020650337d08058080597b02f1c0801485e05800e408022e10b4c5080fa083cc4d0000e4818c0b20bc02b8049a340030081f11d0002ac80324580f0001001cf5003e4081ecc7000168803608005cf005994802608eec61000010806606e2240030080efe90062748012080cd1f0080208076,
  0x80023310dad8819a01f16c027608993a3000028807c0215a0001e0801ad70055ec80d80820e190000b481260280380024019e6000480802fa500399080120836a03000294801452529c0034657eac003008162c5000384803e62bac0004261357400185174d400640806e17012dec802a0805c7500bf7080240440e8003c3bd5d000b42cd288020c0808ca70003d080120680440096080067f002ce080e40800511436ef8821620f11c02b2782078005413616000100800b99088ec0807e080139101a34c8014b90ec400540876ac002e0f9fd8001e028adc002a080c3a70023888078080e17f000378804804f188001a03afac0004d18f74001e13455000261ec2d400ac08003f1008cf48038080040f0d92c4808a080013900e968801e3459ec00700312cc004e0800b1134a2508054086bb130000d88078,
  0x8021410008ec80dc080155f027f6c804203e2b0001408001eb15ab08805a083b3e3000064805a0460a0001e148ffc005e48f04800380840787000118800408018a702dbd0802c0e4a58000c39580000a2080028303373c80120807d1b004b2880040800a810052508018080170900336080180250500098080037348c7008006080002b073b04858628b16801e87538c8000c069200003a6510fc005608021d700362080041af4a800080800bdd00d9a8801c080017f441210803c0801c330428e8800608001013f801c802c084db4f00023c807802f9bc0028083775f0002c4800c080023901863c800c055ddc00604497b400b6353888005205f5d4005a0999c0005c08006c5007b6880cc0930b0005a085391b00005c8130345534000606a5f00014080080f00b1388018046a48006c0806c31000820806408014b700caf8803001f0f800c0,
  0x8020ef00fb7480886dbbf4000e04a84800240805ebb00028080a80811a1f0035f0802801ff20005458c278000c57fd20005a080207d009c0c81820805b790021e88034080024b6fde0085b408004fd00a59880d8303a2800060839d4001e080058107f5e080280805e9f000270800647241c000208006830a4a40802e0808981000204809008040870005948026080066500548880340829983000210806008073bd000390800c080144d0091c8808060dbe8004c0e4420005608012cd0101bc803a0801a0303fa80800c14f988003c08105f5000a50802001a4d000460800fe92d6e34802497671c00360800853024e70801e20fcf4005a14178003a832421000de08003d7bd5d6c81a6039db800063dba4c0064080b39b00b45480600ed114006c08000df0333b4805c0e31c4000a08001b1025a1080082da3a00070153900001a0722540090,
  0x34030004e08011c502b8448016026598005009c748000408017410a72e0804a2dec8c00a0027c2400d4082a98300010481080802b3d00173c82b028fa340012dc0b90003c597f18009818cf2801c20ba8fc001608005515010a8800e09c13ed00001c800c080016f024464803c12343c00167fb36000120800265017afc805409ef4c003808001cf24b2c4c03408004b10385ec800608330230006308072080580d00ff6c803e080f65b00079080d80800d8d014aa0806c020c4800700813735000168804408000a716f6608130081c24f000c00813e0803bd100899480440534f405bebe2980006608c5b1f00001480160800827273d08802402a3c0000e08008dd00336480160800067061e78800601a0f4006612df20003252b004000a080020b07b6a88042053cac0048093465300003c8014080025701fb4480b4081091b00286480fa0800653011a30800e,
  0x8294ef000850802208001d353274c80c80241ac005810fd4c003e0d86b00042080477d000784809a0a29a8001a08000d30800115027c7500527f63e0044c0801c5509b8e880dc084f6e50000f081b004b63000ba080686b00a7348072080061700e3e8803c08008bf57e4608014acc2c8003a080aa3b0025448122080001317ed0080300800409010de0801803a67000480800065029560800a02efbc00a40c31dc003448f77400141f1a4400400715bc00b0084d6e700008c832e080103d142bd8805601b04400b2046428000e0803571002204800608193fd000580803c01b8d8002a08011a10337fc801e08000c1087758807c08005f356c580820c082421d000098818a05b68c0134080157d0090c4801c080010d01a2a4801ad5dd80005e1023e4000c08542e700003c800e094da810000108010080003b165b7080780ba18000cc0800c0b0105d880ba16b7140032,
  0x3fb64004a080035b04fcd880060790ac001c080082100435c801208004bdb162a080080387b00070080064d0287d080260220cc0096046aa8000602d9f4005802ec2c006c0e2af400021be9e00024080d711004058801008011a1008148802c1c73e0002412ee880030086398000a04bc0c00a8084c92500003c806808001c9080022d00cf750060184214003435a2ac00781310ac001a86124802bc307740059008002090800301008961012a08212a10000b4808c080193301005480160801f97003eb88002b3854c00182263f400105b80b4001e080b8d50001f8804a08002bd48503c800c9caf54001e01de70000a0800e9b002c4c800e249c20002208000490800313114dbd00a2080012508001f7094ae900140801100012080118d032bdc80220803833006438801e0838d730000848042537eb80060080499700568880120590dc001a,
  0x16405c004c0800ed53b451c801a01acb0005408012af0018c880100df0f800084b4a48003a4fc914000c0825bfd00039c803e085cb490000d0804e0389bc009608146e90003f8858e0802afb025c0c821003958c006c08002ef2e56bc80ea5d13a0006a053fac0012d9c24800069af41c001e080540d00036080080800f9500247080760295a4000804c3ac00880d66440012080082303c42080140802a6d042f28801cb9dc0000120dafc400020873f45000028801e084553900017c802208002f9005cb8804e08004ff11d2f4803008000a302126480140814f4700332c805a0815c1f002a8080040801d75003fa8801253fcac000c0c5c64009602fbb000560cb9bc009a08035bf01e450839e080011501a054800a849ae000c802b75000fa08027c1007b0c82c00801ecb000bfc802402b69c003c01e334002a08000954828188016,
  0x5690c00580800dd31fde5c801ea20a080066036954001e08042c5021420800808cfce90000508078080033b006220800a0811ca500111c801e080036d004fb08008080002506da80817208033d302da2c81320806a4b00181881140801357005eb080a2080002f2b3bcc81105ea71c021a080014b8a0828813e08000ef08001750a8ad500448daad4003c0aaf74000c0d7fb4001e080058f0a7648804808039bf002f38800624307c002e0800b5d0c7410803608019972122d480021c8a4000220804f4901c62c801408a13c004e080010d01941880660805d3d00310480760f3180010a08022f712681483340838a400c008001612f80148008080296507016c802e08005d500a428802c096a40001808012cd001430801c387318007293228c0018080187d0e8944808c080018d080043f01508d00060802ed304a9e080963230e4003c080980500818c8012080da9f000cb8802a74db2c00d208024bb0555208012,
  0x67b76c0058080077301e21c80cc0c9294001a08672970000a080220800d0f0bebfc80240f94d4000208011270391f080300bc75000280800cf7001c20802a080329900054c802408006830a60bc80240801c330133ec8038a41bcc001c2ea91c00842f02ec00f00801999000b7c801e08022910509108036080cae5000a2c80260ee17800107032480048055ed8000e0dda44000a080028100cca8802c049cc0005ac3fc4c0070bef0140662035248004c7192b00032080e35f002044803408064f901419c80bc080b48b00100480281ff5cc000c1bc60c00080773bc002808000a303ff0c806c08003550f6084801e080076100bf108042080894d0003e48006080134f013ce0801409020f5000028803c04fd8000180502f0001c94e588001e080071f002064801e033060000676d79c00a40232c4000c0806f2f0125e48030,
  0x80006d080011510cf0900020524140024080d20d0009ec8018080296f0068fc802e080001db20d4080ea043d4c000608031990010e080120804325003984800208134ff0002088054080635f0017f080182075e000645ab26800d422d7b0005a080b62f00097482a608008330033d081d80800841470040804e0800f7f004ecc803208082310001c0802201f68c005001eca4001e0204a0000a080014b044f7c802a0800029080008b0b06890096064494018c080040903da0481b80b8dbc010608000c5017cb8800c094ce0001e08004ffbde874800809b57c00240801b5501a1f4807c60b1b4001a080cc230006208028680af0000e080015d0126dc8082100001358e0908008022a600022080046303d0bc800e61c04000a6072e7c00360803059066ca8800e0a867c002aba5d08005a0801f7500bd94806a08044fb00b4f0800204350401560801a2f010f6082a60808f15000314803c,
  0x32b0c00160802ac500ced0803004b5d0001e01b804000c0674ac001e08009f70031e0801a85d48c009408354130004a480b608003290084f880407510f8024e080038b0a565c816e0804c0d0028a083b408094e10053c880060800d1f012b3c80180a651c0048080008b180a4c801608050d500a9808120080040700474080263f7844008e959ef800021da2fc000a080044310524080440800e3b004088800a02f904006c65952c001808043370004d4801e080040903f4e080b62cd644000a0800517226c2080422fa15c002a080157f0095588062c3616c004e08197e10009e8810601b954001808077410149dc8062082529b0007b88058080001f09580881b00800d2b0c8dd8801a4043b4001e116468023e0804c55021dd483cc048414000e0317f8001868e898000a188a3c00620fd430003a093b0bb00000c802c0880bf300001c8046,
  0x2d0e6c0022080055100f30080142a19b8002e08019a300a704803c086f3ad0001d4800808009890180948012960af003100992d0006e180d0c001c080534b00039c8048126bac008c16ebec00e4080079f0030a481b0080028d15af9c808864718400de1ed500007e02a7a40020080de4d0072ec80b2430b600086059b94000a0882a6f0000c080600800047080037703d08100ae080290507398c803c080060706d5cc802008001b70349dc80647f860c00080816a3300079c801208063c5001c70802a080026b08002cf012dc5008a0804e1700552880041fda00001a5c06d400d60800329402d208042080022306e6f480fe1dc7a0036009eba0029e0885e410000e4815e08017a50011988024080944f000f208010bd1c80001805af30002c0b5208002a112984001808003010ffaf48054080147101adf480640800fb50032f4800e08a9747000088800a081d3db0001ec808c,
  0x86ce8000c0808fe10104a0800e078004003c48b5b40030c8d664006a6c1a58002408006a3065cd0808c1f7d2800fa0800cb317643c806e059a9800460800e7d09d98c818c3c012c01ce080001d0fbb688138080042702632880920235b4001815ccac003617da58000c02d8200028ac4a9000680806983000680802e0b11d4011a08001155bad9080c6080021d1d2dc481160d3cd8005a0804e3701e2ec802208031c3064ec080080444d00018307400009008000a3080066501d661000c02cee800344241a000bc07811800cc079510001c0d687800c6080097700e40c808a080033d022818802a08ea94010e08002bd0b05688266806e3c010c08012b90242dc80800802777027a4c803405de7c002008025bd0148c48028061f140072080ce7d002358802ccb0ab000700800751036ff0807e1c9e540068,
  0x80c7bb00025c809008f71c01f2086094d00002880822f5ddc0018c3dfec006c082d9f500060c800c08071d1014f7c802402ab3400780991ec000e0871c950001108094080016711ab88810e1fdc4c001a78e5a8007c041220001e08003290074ac801213d94000180836847000450803c089929500004880146c87d002080800373088560817077e600004e08028610196cc804e0696880022354bdc0002b0768000043380e800f60cc24c000e080586d030910806a08003015b203c821007ce2402eea7dae0005c080254b0024c8801804a398002a08001993dc714803a08024dd009d508018080004908000e90a3441004401a7e8001c3a7100000602202c00185b1b1401d6287e4801567fca2400de080023901c5d0803a0eb014000271a6680066068774004008008330a755c803608004ff0082808024,
  0x8013193258c4801c0846ee500012c805c25c2bc0034135a2c003893a60c000a0829b310000f0802a08189b300015c80068f5b30002408001070566e8802408000476a4dc0803e08006d306c3ec80ba4cf4b0000416ce7800120800f530065f4806c1adb9400ba05afd8001e98429400c65531d0010207e66c01020807577000648804a10661c0016081224d00418880740803a4b009920800a08003b31e549c83de38be90005408015290017b880a40802ea5000ce080b40b1d480006044104000482df4c0006080110b017118800e0802b69002a74802401ca8c0064116b1400f00847453000054802c080013311cd7c8060080281f00200c801e8be698006c0800a7506bd2080a8b6bf7000cc081039f003d28814ab2c5040022080175d002460805c080002b080028307631900120f55e4005e08108a70001f8801e61c224004208038c9002d18815e,
  0xd3b1400c40aa0cd900000c8182091f58007c2afcf00072501c9c005054751c00be0800277530970803c0803f4100ac98803808560e100003881c201ace4002a080201b04d8f08028084e40005a613f8c00146889f4001e080f319000118803003ed380070080357d001c98804e08003e5026934802a0816cc10016f88018080c919000d68809208008f901cdcc80be588f1800da2096d4038a3d2320016c0813f070011b880061a6e5c00785c6d6c00182881a4005c08126490002e4804032c934000808007e102261c800604a7280006080cc1d000194802208030c701d058800205d49400580c8a9c001e405cd800ec11e2d000940804aed00e9b88026028244003408026b30179dc80560817e570004e8816e08043e100d4d48150130e3404a4080010701860480060800653005158802208004a300d434806008001f302a39c8044,
  0x1e92b400dc0bc93401864a0ec8018c0800529003b1080621b2c5c009c08180d70002d4805809199fb00002481381302b4001e083edc1000048804a092bdc001e07f408002a080b7cb00024480b2080035901dc7080560b48540036086103d000038801e082d1010000748040081a97b0003cc807a9917a8001c050b500096339c3c00aa092e9000480de0e0009a25b684003c38526c035605a9280336044a94007e0800d2d003160802808004d5015630805082e1f000280803ff1037320809008016e10057c0808a080051b0feafc80300800b2d0e2d4c8026080018500a180800a081b0dd0001d480240800a9301497c8060080022d013e0c803e020a380016597ccc000e33aca000d211e63c003608006fb083110801213054c007008084ef013eb4801a0811861002b7880223567b40012080116f22fdd08030080079f974f1082de,
  0x33a50000603975c001e01be580044080009d08000df06062100340800bf50025c880080802221002498800c08007d3002a50800a368034001a080276b083ab880b8080069d211f68805002c51800120801a03003d2480700724a4000e09fa58003c08170db0002e08078aa8ff000063ab49c0010080045d0e838c803e6b7fc80124082f41700018080900800aab00d9e0806005d42000aa8af8bc037608001b7165c6081a408484df000078812c08002810800355014dc100a8145c50001408001a3080026900d619003c080e453003af0800c08011270e99a8802808003a902d9d8804a12bad4001808016ed01ff4c801e1325a80046c69b64001407764400c00805d3100d00c8004288d5c00ea08006df00c498807808000bf080035f095aa900742ab78000b8820ad000500800a490fa9f0802416d828004e0804681000eb4804208069a3005f988022aa7cfc007441aaac00d8,
  0xf43500006083e6a10001bc80500804ea102f204800a037650005408b9c8006608009fd06e9c4800208000b3080013d0385a900600f486800900801039002ac88016080058103b73c8206080004f071960801208000c108004070187f5004e05a3a000780808ddf00095080c008014b700113080c014aa3002c80806539021ba0806808000ef044dd0809008000710533308012083bd4f0001cc801208e6b8002e085606f00015c80180800cf709f294800c1617b4001e08020270072d88048391038004e080247f0013ec805a03e328003c06ddd0005c0800f4d02a658803408030cb001a70808008007cf0c7430801c0803f0b013308815808018772235b88024193de0001e03b90c00040ed4ec001414284c00ae34a6c800160800065080016704194d02300800905c1e10c80be0801ec10011d0846a097eafb000014809408256f900075c80660804d9501a748802a08045f7002d9c8030080018d0492b4800c0803af30010ec8006,
  0x79a36401a622330000183910d0006a03ebd4000c06b40c001e081a6630019388012085abab000294801408001510763cc8036967970003608002a500658c805408010f3003c1c801001fd94006008001cf03770480ae1b0d2004268b4ebc00fe3a8328000a2b11fc0026080319100063880460808d910019748164096acb300002c8054080da5f00082c802a01afd80058081f5dd0007c88084080392900c45080560800167aee76480040802a6b0975248042021048002008000f147bc18804e29b634008e99c9c0001408005992a803880062134340036ba37a0008208027c5077f3480bc03229401a802dedc0068cc3434005e0292c801b801bdb800b208005cb00b96482ac080041b035544804e0d1d00006c080166f002058802608001a500908c80a00803ba7000804800e5fe4800042080215f000d04801e0801aff033c408028,
  0x80050b008820802440e918000618e3c4001208004430058f8800c08008cb004530801408001fd0176c8809a2a14c400900801ead0023c48060092c4c000c2ba46c001e08001a3043080803608003010ca2b4800804571c0096080065b02ace88102082b60f00015483c008000490c8654800417511c00180802011088b9c808408001cd01343480302cca9c00480800233032f64801827b21400120801ebb02f55082b208000c108001b701f3a500840800bdd0dd9f4801416f40c00180800c8303c254809c081c09f000f34801008015b501fb6c800203dab000d2080125302116c804e08002dd105e5080160813a170005ac802a08004bd0064b081f8080050900a20080a4080ff4d000128800a1000035a2558c8032081bd2b0002c0802408000ad08000e9021a59003c7047800042080003d331b8c807c080121d0172bc806e7d58b8008e0802cb30242348062568f1800840959c000480828da10002b081f2082c35900008c81c0,
  0x807d4d004c6880140800709017c508022036f6c00080da114000c0ac54c000408086c5004fbc806e0802c2f001b408022080101f00494480320440080010082a94d00049880020312a400783ecd44001203ef2000842545b8028008001a51e44e880b6080cf07000d4c80de08000895fec708064601cf8003608099f100f5c4800c080009702781c80900acc8c001eb6ad380018080002b0773b8801e05acfc009c0801567002c1c800e15d4c8005408029c3003220804c08000c705e458800e08257b3000ae4802e2bc770002a4ac1e400840800ceb002b74801a08032cb00a4008034080002508002951236a9007aaefc74010609d064d00001880ec08000a31480c08186780fdc024c08010c914b40c80480303f400a80804d650004f4801608040310082508020080230900d2b0801e053d64003a080085d9fbfa0803008001e7021540802c080dc9d000818802808003a9003dc8803c,
  0x8002a100739c802a5df4a80034080131900990080140801d3f03c388817a0809c670047cc800c29f4bc00580341ac000e043700001e3dfb6400069193a800400803d79000e58801a0800115072394801e08015cd0532788096080293f0053fc807208001cd765dd8801e080307d00376c8004366dbc005a085a3fb0000c0801a206dac001e068e90001e0800fd10059e4801008035b70629948090d30494018e557ab8000c08e2200042080065b0f4a9c801808001d30800557008955006005567c000c080b417000c14801c080107b01c23c804e5e0d400056080686b00b38483a061c794005008753650000ec803a08000531d394080de3277d402d20800d55025ba080dc112818004a0818e2100027480361000013db2a3880a608000fb567c2480420fce8800240800061c50670800e89566c00222a6150002c080518f02fba880c6080077901d2048082080033d080064d007a590348,
  0x97ac800405a62b8002608e0e2d000014805e08000ef1ab200800e074d7c0046946548003208002931eb71480ae088e7230000e8815a0beeb400fe0261f8010c0800ffb022bf080080800445849c40806609e309b000014800a08009350041a080140801c130103d8801608003f501c47c817a0800377576d6881ce08004cd0761ac829086bf8400460801271035a308036081d633000a5c809e08007c9068858804817faf8000c08112eb003100804c045768002a08001990115148026050b18000c0800d81003790807e080042573eadc804608a438000eae08ec002e0789900006080042d42116480b00854f4d00017c82aa0800a8100165080140f1ca80052080bf330008c4800607bc7800c60801b25000f2480384a06740064846e3401140800a9f09432c8306080179f09bb20801808003a900c9f080481d1d20008008002830f8fe08082080775d012204803e08005d12c56a08012,
  0x80b62f003bb88044110b700048081f6070000e0800a0a197ff00000c80380801f7501e78480041f599c00aa080159108320080340801c2d01297880680801f8500182880160800bcf00e934801406343400360e2f28004008000bf06e71880205ab33800ac165750004239e7b4000e080753b00341080a008126a70005d0806201e53c02ce324c30002008003b903c910808e08008514b771c80980752cc030085ca2400d2044380002e064c8c00960dee58000208084af00238c80040813b250000cc8054080401b001434802a080071f4c81508026033ba40022087b9a90000608012b6709c002c215a8c00040812dd3000204801e08001a301182080060fc81c00f80801cb503da9c807e080085f0094a880040800709004aa080a808000c1275010806828018002c4080089b0022e881b489c0d0000c155838006608d4ce100005480120335b80080,
  0x487ed400160e95f800d2d96d64015208e0d0005803b220039ecb0bcc012a0803f6502eb9080080808ab5000640800c7e43180012080050b00dcdc800a0276f000b6c56b64001e09cc907000008805208004cf080059f003505009e7177e8006a080501b03075c819208005fb089fd080bc02e318005e0812ac7000abc808a08626800a4080043f042460800a0800acf0acb6c801a080676f011fa8803c08000c11a8f60800a080276d00434480140385540012080155f002b40802a09e6fa300001480400800df3004ddc80d8155d24008002485c03f4080236b00dc8c80080800107a26eec8054086ed2300004c800a0805b870002b880080800641126f888012072c44001e08006b9ae12688028022458004824b50800361353b4002c08062a500a7fc8100100001d2267648056080059900f2f8801e08004ff66281c80220800869007458809e09e2840340088a39d0000e4808a,
  0x33ad1c003c08298490005ac806608018a7008ac080080802d43008b908082080b7d10002ac8002180000b98d5c8c02a0800c830071bc8046080004f04192880420801d4b000f0c80420800dbd002dc0818e08163d900014c81420808f71000f6085785795f0016e09440f70000148016171048007a0800ae700f41c801008036ad0155f480080c6e967000004800403d1f400560a24d0001e080116f001a5c800424957c001e08007f700dd70801408054d100053880120801ab9004d6c8046560bf8001228e4740066029b0800ae080671900caa4801208dbc9100004880780dffc8000c0f9480005a053d8400c2082d8710000b8801e11216c0048080253d0050b48016024ab0001208013ff2cf6dc802a0809c4d0002288048081237f002658803803aef800e4ae157000040800a3d001ed8801e08053870240b480a25e8798004e03e43c0060041acc006608000291000e0806e,
  0x8018d702cbb8801002f058000e0800cbb52fa7480220423a8006e01f514000a4cc51800320800fbb017ac48042301bd0002e08519d10001a480360800db7002ad8802c080006b047d50810601e6cc004a08000e3061970815a8149bc003c082babd0004ec8080080115902b4a480f60aeab8023408002ab05f830800c0805b97008188802209a001b00000c80140800de56640848010080acab00029480a8082adb700033c803e235280009a2381dc00060803b5f03534080c60800815002214805a08000a3080040f03b40100b40811b630017b8802403d1700006080008b32f33480960800cb502a46880e001f7f803e484ba7000640800b7b0461b880180802a7300c8e8801e08005f3006e94805691c850002808061cd000d20805a14bc5c002628c6a000400819c37000a20803c05bd5800660800a3133b7b480180409ec00500805cc900185c801808023630497fc801c080051702d30c8030,
  0x22af4000960801607000f24802c0b8a1400162ab6100020082e421000470803408020110e1318801208019c7002c94801a525e30004208125d700019c8046081e007000480804208b1f8900003c80d20800f4d174468812e0802a13016b748006080002f0cb8f080ca068c7c0002084d5570000388012080058f0029cc802a165e2000c408001b1033bb8800c2178c002ba08021c1028c348370080008308001850422f500e60801ce10077208042977b3c00040e7bdc001a0805a11000860800a35919c000827b114001608001df414030806c0801fa502c3b8803860cbf800220862e39000084801214ffa0011c0896cf70000b88082080122b231f9c80740817a0100026c801e08008594db7008052099c0c00c002c5bc0074999ddc00be05a168028a0236cc005a080acaf000eb080c008011a505e67082262e404c00b0b49404000601f868004c0c13e0002c,
  0xa74fa80030495b88002c08000bf18974082200801feb002400800208052e500134c804e08001c93c72e080041d78b800782647680002086de1700002c809a4460700032080179b050224813c408234012208002951535f0804023b0b0003208001eb08002e301b40d0036080044f00f1c080300b86a000280801d1b002df0805408984050000a88012080157d00d5b480260801cf309dd78803a055d64002a081f4710002d083e608f2cc500004c80a03188c400201bf2240040055194001808004eb01353c8042080081502bcb0808c031ac8003a08158e100015c806e0801c3d004148803c08010c1004d50819008000a3018b10801e1216ec00209c2a4400429e6510002802d1e0000e0855940004029b5c000644715000380800c4100e24080d2756fd4004008012d11ec78c80140866fc700002c82ce0931f8008c30cd40022804e9500118,
  0x80c1cd000384824e6efde8004e0808ebd006e5c805a14ea480022080186714dbac800226fd20000a0805ad3018b34801e081016b0006f0803608004cd03e4248002080046300956080160800c95001ee4800c080332f01c37480ec08007b525d884800c0807c3100055c80480801543008bf4806a1ba87800120800115066edc800c080161b000dd481d6080045d03e4e08016080017f101d84800204373000100b53b0000e05aee4004208000a714ab90819c08077a700ae7883727db80c01e0080016703846c810a08009e30017c0802208003cb040c1480f008003130b20a4802c56ad0c000a32ee30001a7eced400301425640030080631d0053d4801c0647ac005a0830e0900021080020801d3f011e7c8046080013708001f700f3c10020080a27d002500803a0c2a9c004a080a14100132880720827dff000eb480362edfa8003c6d34500172080037301d0dc81645265ec015608000e50b74a88070,
  0x50903c000c080152b0ba7ac800a080112d011df0801e0c321c001808009550302948024080064901271480081f96940046080014b11b920805c08011150025a8800c080204d09c890801e032eb4000a0807163000480804e1aa8c4000e0800b6f0041a88010080d3a5000168800c080044310797080020c02d4005a09209800060838845000154800a080011b0e75b8805c40000027be180c0605b8440002e02f70c010e184c08010264b65404ee080769f000ce880d008f11ef000018800824eed80004080016f03c090807e08005cf004bb4805c080026903cc7c80b416a104002408291d90000ac80047881fc00560229180046035d84005ccfcfc4005a080232900ffa080585179b00054080370103724880600800c2f05fb98803e080a7950037b4800a080069d0161e8805c0809085004b4080425b11dc00cc08001c964d5cc80b201be400170091d05900002082e6,
  0x800709080085900291d0020043b1400220800509175ff8803620804400200802923001bd4800a08000bf086d188056080062f455024800c0373dc009c08027c1000ee48040080489700062480c0039edc022e0800043080055d046861011021670000040961380038087f4b100003880105a27d80032176c2c00780805d470038a481ae02dbb801c2080275f001dc481200800f4d037dc48014089b8c900004c80700800047080027705508d006e0a1770000a08000d30ab93c80200baea40006080045502bdb080060813f0300054480245ebfdc0034021cfc00aa2fa220000c22f5680004471d80000e080835d0079c481027ae5e0007c08000c70b4fd880da1d08ac008403ef2c00040800c5f2bf65c8072080063d0075c080e408002cf847d58805402325000b008006df01aef0801e082bded00015480360863c3d000038801e0bf615700000487120802fab0353888254080016712e6c08012,
  0x8007cf2be170805e0f9e7c001a08000a303ca00801c3a9188002a36f63c004e035208008620e9cc00100800be905646c807a442ca800160fbf3400320800b2d51bb288052080a8c1000a44813a1281700046756aec005c0803023022c5480641c5084024e0800af395d6e881d8080014b00c498826008107470055788034277e90009e474e9c005e11fcb8002cbb72c0005a0cffdc008208002f9326328801e0886ec0038080030101b35c80100bbf44000cca42bc004e0803b800080800295169e88800408003d10097b0802602ad3c00220e35e0009e081267f00034c808e08078350063a8830208027d1000bbc80645f973c000608011f51fb7b08030500df00056080be2500a2a4804c10efb4000828c784002a50c788004608007eb02c6648050080c221001ff484e633c670001c0800a21262d28801e,
  0x84154300010080d20d3afc00160801e2b00309080440b9428001635a294006c036aa4013e08003fd2520d8815257e1040420097ec40030046274004c081022300027c807876b80400905bb69c000846c0e400407df4e400360aa940002408001cd3fb4d88032080033d0073ac801c080095f001b848038080085f62bffc800a01c2d8005a08136ab00045c8024080133700207c804208000ef0208c8823a08000d308001990ce61d00080f188c001803bb240012080032900e3808022be8d8c0008c9b71c003c080058102f26c80420800e6b3d4770800c08013ff08d33880360921c4000a0802ba9006288801a094cb401240800dd502fa248122717ab801d2080017b11c8ec84520a6c98f00001080420802287000b5480401baadc000e020110000602187400120b6b40007008000fb00e52080080800233080023b01cfd1001c08526f30002588014,
  0x1f488007809bb9800122a54fc00260b06a8001c047be0008408005510a5d988072080285b011ff480144820b4009a08004c700916880e0080064703f298801208000c704890480280814aad000b04811010c18c02400801de110ef1c8016080002b05f5c88036d54dac004e0803e87058170802605cabc00469f76f8000e43cebc0220373b3c003c0261b4006e08369d1000338823a30baf4002e062748005408010f1014610804208037c9000504803c0800971002e7480127cfe9000320800685ae041c8012211768000a69fe4c00540a5264004a50e988000608003130202dc80640893c3100009c801e0269880030080002f0800097169489000c256a10000e0f3f7400102b532400740685c4001c25cc5c001e498078011a081e7010001a4801208008dd02f8208024080346d010968816208001cd035874804a,
  0x2e26c00018080016701e8108018064da000080a7ad0000a232c74004e754b60000209a07af000014800a0800fad0632b880a20c624c0074083cbad000434804c08028bb000fcc807e8f2a28011602500c02d00801c2b00690480168b94d00048080d45f0069c0806008001cf138600801ed17c9c003c08034c9022c1481149ff0b4019805c25c00320800445974b1080100849af50003f080de083c751000564801e2f55a800141d2a90003c0800ce5048f58801808ad94d0000588004072d20005a5911ec001e4c0890003806544000cc0adbb80172080273509693c8056080d7d1000448807ea06a2c00fc08016f7055fac80fa0e4b70002a0242dc007e08000e305f820808408004fd03c46880320809e8100434c805a02edc000240208b800de8c30fc015c080f40d001b04823245b460002c3975980028,
  0x800c89004df885400800bf5013e3880ea0801aab0015d48084080221b0a7d8c804008023ef09059480440828fc70001e4802e080034710f3c8800c08056ad009330803008000e9ab78f0802408064390005588078081da8f000138809645750c00901ec05400380800eed00da24801208111d3000128804642231c000808ed275000014803a08015bb00e8388014080e0f900200080707d00a00012080089b038b74805008002f5523cdc804008e71ed0000248014080052f1f6d7480a2b8c0100180129af0008e08003f50411cc80660802eb701513881c825d388035408006a1cb2d708012602f7c0014080a7b1007bbc8006d353f800b4080e60900347080d2080a06100e8cc80220852a1d0002e8801e10be94004808064030083f4805003c35c0004080006d08000ad0a932d001a06b800002a083597d00020c8034080189b001014806e386588009c5fa91001020808dad003a94821c0800067080015b1829450144080392300163c8016,
  0x1a20ec002a083754700064880081f18e800880800a813e8188800c0cb5200036080669b000234802608011d1001ef88012080ab11002f6c803637f8580058080acf7004878805c020090018a0cc474000e08000590349c0803c0aa24170000088060080307105382880360a6d84004c080469d015d2c8006798618002c08009a304a8a080a0080263f025860802a08002594d4aa48008235d1400a00801367026a3c82367d76d003a8080bfe10014008030090fb8b000020806405e8d800480806ae1013f388008111ff8005201a3c40048080277700246c809c0814f570015e4812244c7b800360800713002ec480064ac6f001001c5030001225bf24000632e860000c080f4a3000348800208187ed0002ec808208004c70978c08062050dd40016058830000c080715900136880440800df31697f08016080018500aecc801808005813d3ecc80ea080e3e100060080bc,
  0x817fa5002280806e01ad1c026a156e9000400820d67000150804a08e06bf000034804608255f50006f08086c66ab400060f2ae80052080045d008214800c0ab03c000201a7280024080183500271080541f5e68005e1fd2bc0006080d4e1000c60809e512dd40052080043f409440801a08009251e6cac80ac0801f4b00591c800203779000a808cc20001008005d5225840800c01e61800b621bf3c003a080fa5b001158801408004a90037a0803a83280c001e14b2f00060090f3000260806367026c2c804808016af0023248010025d6400624b397001180801931061740804201cc7400502e369402520806ccb000dd8814201e47400c608018a70054a884705400b8001008164710028c880020804a8900ae7c80520d7c40000e08007e11db00c80060c0c68001c08002397330e08020d7e3a0003008055d9001ac0800a,
  0x80006d020c9c801c02255400060800cb94a5a28803608025270101c4801e0ea030002a037dac00089294ac0052080007f08006f701e5290078080017b040b788062081680d00041c800608006a30091a880240802fd1000aa0803a2c1144003c080e755000144800c3f13bc004e08011ab10e48080ae1d13e401dc0800ef9068e1c80a20800d0f00dc788004080685d00e9a0801201e14400020800d850089188022ca79c400661fc458003608014331e98ac80ea0800e75010d28802a0833b0b00074480d21c773000260800b6f38ae6c803c0dc36400d61193400060080c635001080801e4dfebc002a08059d1000690808012c850010608001a508352c80320cf08000d008001e704062080060801e0700141c80680808b2100b704802e08f666b0000188036032db4002a02d348000e0800f430ed0f480220804121032838802c08016db02cd70803c3a7cd80034080e8330001b08468,
  0xcf0940036a2dda800400801a110094688002d991bc001e08004630039f8800c08042430049d0804e08001d300a85c80520802303010b9080240ffd38004808004c1007968800e0810f7300013480301944ec00841d4d84002808036d1004ddc801208005ab1507e0803008002c574568080cc495948006c23a51002720815767000c4c83d845ce2400060800f0b004ff08016080a729000b04804a0800dff003e90805e0502ec002006bb34003a03ce4000de08004930128f4804a1e7a9000720807163000c348042256bf8000a089320f000024800806a9f40028083a29500015c809c0800d0308a24c800ea7a2c0006c080421f03d5b88004943560003c068b3800c60202bc002401dc64016410001cf01d82481d2080037706079880208bef68009608003a901f21c835404851402160854bbd0000888010080b50d009d9880181661b8003e,
  0x578640066080006b08002a1041179001208002cf05373c8002056a80000a08012bf00522c801ea88550005607faec003c479914000602690000dc1867680008be6b9804cc080028108002ab00726100260800cb3033b84802aa3f700007210b5fc00641d276401220800fd101219081e0080089f0b2eb0803a66c0e40006080195b009db0800e080376105f774804c8f04cc0096273bd000140e2d18004c080238f09843080060318e4004408001013d478c8052058728000862c2480022030d7400b420aa8c0020086be4007e84580000120815d85001f9480280802047002a0c802408008c301257c801208003c7357ea080020895b7b00007480643aee4c0030080565f0033b4805a08012371fefc080de0800a4900b18480440ceccc050a092fe2900003881480800a630c28f881920802d1f0005ac803c080023903f9fc800c08009850076bc8038,
  0x87e60500003c802c9528ac0006193318000409f72000180803e330145b08014082ec800040fcc000008784b500046080317f007a948096080151f0bc59880c8060428000a26c15400780800ffb00396c804889ffdc005cb0a904004e08000977a6740819008174a90020a08206080046905a3ac80042a2acc003c08012b50088ec80cc080fa6d003774800c0b8614000e6ae7d8003c086dab30000b0807c08004810b42e881e608eee401c80800c3101730480e0101474001e0800223144280801c0755b80012082934d00056480f80802abb0006dc80180808c6f01347480121e3f200004053c88003c080007103a92080380a807000300287500040080177701fe9080f808006f10aece08198c17750003c0c278801369cb574012c080041908004490041ad01c80801387007974801a436bb0007c6eb96800180803a79000798802a,
  0x8012d11730bc803008003cb008104802408005a70db4c4800408a27c002608018d1033d888030225a580018126508006c0dba60003001ac80007eabfba4002808006470e2584803c0cd89c001e080038b01cf80805a080004904737c81346de9f400067e65680084084170001c02e548001e21975c00480800b8900362480c8080031307635484ce080b9630082a080160fda7c00a23361b000180800083029580803e1ef85c001604e378007e0800463004494800e2363c000580804f0900a7d080180e4360001a78611c000c0870a6500019c8016080276b00e89880146ee7c0003c080c6cb0004288006042d9c007c06f264002688563800ca7a0de4008c0800b1b023a94823829400c01220832e750007b8804601cf4400142a049c008a080010d0f6c70839c1370c8000a7d019c009c,
  0x80b59900b550808a7c7f9402ba14480800900804bf1011ca8801806d5c8000408004e1004c50801a27679c0036100003d06f350804205a2240054080094300b2e4824c08002f90d5bec809608004c101130082ee083cec30002bc800c0804121017fbc80240800d55002e348022080b1b900018080120803ebd00b5a4804e080002f072e40803c08004ff002e98802a08001b705742c80305ae49c000608079a3011b68807e080002f080023b1ceef5003c08000534aad44800208005ad00bed081f0080904f000f9080200243b0000a84af44004e0800c1104c440800e080ab0d00016480420800b9302b0a08084bcb498000a080b9b700198c80900800139095784804a08011f5005890804c08005a7015ac8803c08160730008408168080025902a51080600b829002fa0801087130494807e080a9eb0006c08086586b7c0030080ba170002e4809040f1bc003c01eafc017803f1ec01ec093834007a08000bf02b580801e,
  0x8030cb005744817248756000a802c8500248085a7e700004081a2080036d005e7480feaa6f80008a12ced40012a2c8f80012ad4e0c0022080248500c72080261b0cec00820800e8f064230806c08000df04528880500801871006818801632f67c001808015f7002a3c80320802ac50191d8806c05cd80000a0ad5bc00a29ae9d8001e064704004a0a8e1800660de01c01563ed5e0028c08013ed136e188042080125f16af1c806c03bd3c0042080b9d1003c18804408002dd05f1208088536490023a0801bef0b2b848050046804001e081d813000700802a0255bc00300328e400780222c40022080009d08004cf04ca5900425c5fec002005605400d0080069d0259d4801808002f50e95148080080015d040c04806408025f9002e2c802a0807b4f0004f8801e087225d00015c802608e4e00034080043f00ea7880320800e570021048052,
  0x8032e9004424803009d634001208001bb080079f009b9900d608075bb00039c815c0800f4d04115481520800301014e408036080178d14a284803c08007cf00c334800a08010c9001d28803208007eb36de14813205800000ae075eec00ba0800f6b01435080840846477000208800a228a44006602512800304ee23800080800b150319b88070080b31d000bb8800e0800871284494800a0806b11006948804e08004cd04f494802408073ab00069c807a1416d001020215ec006a077b98024008009ad0c00a88062c004ac0082080004f0646b081d6045d0c027a081883b0001b0800c080477d004548801a080008b47372c80580801e6d004af48032080634f000e30800c291058001835dcc8002401acc00048051cd000462748e400120800b997fe90080140802c2308e5f8801e06825400040811a9500392480500802029170e348006a1ab08005ea0253400960800b2d58e00081be,
  0x5e180000408003f1006a0880543ca3b000506105b0001008001a3251d30802c080095904ffb8800a18546c003042a20c00320807f3101112080a84f4e90008e03816c000c080037704adccc0086a0b1c00a048ffe40072041958006c0800745025b9080080802da10053c08030081969900052080908ebdc0002a08016d300d094803a080035903580880600800445007c08806802358800e80801cf900892884200813a8001408009a300f5f0801e023dac00760467b8003e090ed400a81a00b400540823b730000a48058080c739007f44804a08eea0500001080f438a7f8003c0800af1001a70810e712bfc003808121eb000314804208008150141e080400b51a0000e087dffb0000bc80420800a318244408094082da4f0005e8806e0805beb001f0c8012bcd74800400808ba3000228801e39ad9401ee02830000a608042850016a48134,
  0x925a40014070f1c004008000c1080099b015a15001a082bca9000848815608011a502d2b4808208291f10009188096080074f00504c80f8085edd700006480480801c81023134800c08009050049b4816c093b95900000c801a080093515dbe88010080025f470b08805a11054400da080083f1b9c8080a0080472f02cdc0806008427f100018084640a0f180006150f5c003c080630d000694808208005fb0036308008dcca6000460dc704003c0800455003b1c80061dc7f000140800c5b007f288004080214f0198608012080152b001a04804a080881f0099c8815c080051700ba508046080cc1d002f34803c080069d002ab4803c08e989900002480c0080023302b80c80264474e8001e02161400102c4d14001808016eb034bcc808c08011ef02ea6c80d821266c0016081764b002c8880800802a6d000ff8804c08047cb000510803c24bbc8023606ed5c002a0a48e803b2021edc01b801f4a40042,
  0x8d384004a080010133124080ca2874540008084f1bf000284803c0844ba50000ac801e09ee58b000008805208002772032bc80300800cf70068f4811008149b1000d84857608026b30202b88036080075501c9ac801c080db8f00459c808a0806ebf000720800e0802eeb05156c803408023e3078b1c80260802bcd010070803a1da9fc00324770e800f4080004711e8f08044080023300a5f880ac1c9650001a080006b0df4e480720800db700ffe88004080061f013b30802c9c07a80006c58acc000a080045500d7e8802a08001990aaba480f0080029500792c806c05b56c001e08013eb2b53f0801808008bd009d208012080042d03da0480540802303000ad48036080062b011a188186080568d001c74857033237c005c5da93c005a08000fb026990804273739c0004080229d072b9480480364ec001a1b1840003a01a12400aa097fe8000c08007c304aba080340801fbb00631880600813caf000948802a,
  0x8061c900198080ec1bcef8004608005b3009504804208000658272f8835a08016cf00b4fc80f2284e0001000800301191400806e080072701d6b48028080003d080023923d175003c414a740018462c84003cc11fac0042080017b5ba4f08012b84f1c000e08003f501925080300800de500ec90801807d060002e6bd83401e208056830050c080244201d801c208042c0180118c7c000c056a94000a0801537008028800e094ab4002e0326700032081738700049480641fd7e40024080152901ff2c80120802b33000e5880ae0801d1b044db4805c080101f0062ec801e08001bb012bf881cc080024b031ad0803c08001c115a8a8803c08019b1000ae080320800b8d1b5bcc802208012b3002778809c080080f12c180806008006413d284081e219a7c4006a123d0800d85f167800300803c6501ba988056b54e540006037ae00022080042700b28c80021431380022,
  0x8008c30078d880720865695000024837a080a585002060820408005774936d880106da088003c080002b08000711f6f8100020814a470000ec80ee08459a30001e08012080024102fbec80540800d852a363c803c1dc94c00800807eb9008d04802806534c0048267d2c00245ee8c401885e54ac002ab73eb000060807a1b013dcc800450b014005a080240503d96880600801a51000af88092080083301943c802408012710baaf4806c080429d00a01c801608004d5052a58803e080012505fb1c80344504ec015208051890178f082a609032f100001480160800295437fe88030029ec8004e05a63c0018180000b1715dc806e080010d078b30804625a8ec024001ff8c001808068d10016ec805c08025cd0007cc804208006f7003368800c0842cdd0000408046082fec003208001150b7eb0803420224800b008015bb00165880040801ec70b718080120a284c011031d32c00ea08003a1021e1880f4,
  0x8ec1000464d01fc00543b3bec001a021cc800463cc42c0050084a6c001c08004eb2cc46c807e086435d0000a8804403910002ee082872300005c80520805d95012a8080b00804a8f0013608004819a68001e082452d00009c803808027ef00080c848cda26b4002e080064d0083b880120498fc0020023ce4000a080001337fc80800c082459b0002b8803c0800e3500b7f080121e0a14004e0805ad302ae70801a0825def0000d48100080016708007e100ee5d00329d9798005438c17000180f584000221101b400249116f4003e020b480070080f04f0012a880d80803f790203e881224cd8f4009608005574f1b28801816a248004e2af40400f00802285059e348064082bafb00030c803e054028003a4ed02c001e080385f0651a8803c08008e903732080180800fd306771080180801da501b540800607b324001830dc140006,
  0x3ed7b8002e01e804000608043bd0003c0802001e200002498bb98000401d43000141034f80088043c0803fc08002a1099d80802a5f3994003608000894d49c0804e080051b00b36480780800d0f535134806208029ed000b9080c0080f0e30004d080600803707021530807c021b5800140801ae3081130807808e653d000020812a0804d5901b60c8048caeabc00324b36b800060802dd301abac802a08693cb000028804809b108000c04cf10001e0439c4001e0800f530021b8808808017bf012b88802c03f490006c13982801ae080158300c56480c608012b90112b0805c0338a8001221226c007809473c007808010e7001cac80460245b8008c0405b001360c00e40170080621700094480160802e19033b58808410d370002a08aedc0008080019908003ad025b650006cab0e0000c2d926800361dd9440006,
  0x3a76f40036b7ebf800060800481007314801209a2991000018801e080123703189c801e29c64000180873111000030801408105490001288016080620900081c80560898195000050802808006fb197940804a0800137437404c08808011f532418c80840801e2f0018cc80600862ec01a608016d91c45a88264083cec500004081f00343e002c608006110074ec80c008003e5008d2c801243a7500004043278002ab07aa4002408002a1051fcc802008098830006ec803cac9f94001c170c6400120313680020066e1800b80d2d38003208052130032cc80220218a0001a08001c91baacc802ea2e4f0001e08077e9006c848020080d0ab002464804c9370a400361348500038080071f022d60802e0801c3d0020f48102082feeb0000c08296088a51700001c81c008009d9205104803c0802209007f74800887337c002a0294b800120ab87400cc49b5e400ea,
  0x80025907b5a0800e5faa04008e119bf80014080005908000e305d701001c085ef1b0000d8801408002d70767e080340804c210039a881d408009eb0037b080060ad724002c3ab37400240805f09000364800698e108006602087c002e080928d00093080a4080029502855882ec3d3fb002ba075374007e0800eef018020800608000f1028a148022a2d0b00008080f9e90002c080700801c130052e0809243439c00840824f7f00073c803408002f500cfb480501e74740006080002f08002a11333a100a88382700046080332f003d7480cc081784300009c80300809f2300254480500851d6d000154801608013ed000c00802a05775c00ae08008cbd526d082521868c4001a080252705a308806023742801fe081736b0023e4817a2de1f800780803c5b00c208802e0801115008e2c80920333c8016208019a902b97c80d208000ad08001d3068a51003c0806b050026a88036080127d000cec8016080391d03f3608006,
  0x2681e800361400f4001405b69c017aa03bb0001c080554f026d48802023cdc800840800cf1007f9082760335fc04c0080103d4531ec803e039508001c0806fcd000b70800c06fc48003c065d600018031f50005608006c50583f480280800de5403bfc80180803aa9000eac808c080a4c30049dc803c083b70d00013480040806c83006f0c802c04231c00280da454002682f25800b44cbe90003601c87400e41bc5b4000a380e680020080013d016df88004080038f00b940800c080184901b918801e0834fab0000b4801eaa1810000e83bdbc004007553401080800ae50e823c804e080074b079608c054082c52d000840804208000f102493c812e9ce4e0005a080af13000d548106080023b28f4a08108d04d300326240fd400be061848002c100006ba86190804808314a10000a0801202104c002a080b2f90008988004,
  0x3130a0007c0800b5d2635f880a80800f0b017a48803c0804955000960804e0dedbc002008f46d500001480a00800577199d1c806c080ae4f0002c48122581548017e08001e7346fd4803608013370441c0822a080403100041c80fc08001af565acc80160802da901b97880427fbe4c00fea29b3800fc0802417004f70814408010e70eaef8805e0662ac000807fd8c00580674c4002008001df055d0c800a080fd9f000348802c0bd7a0000a0ba42c002ca6d2e400a6b111580074080035b057f80800c0800301080063d0092c9006c2903b00012080016103124c80340802f41001b6c804e0801381001c08800c08000d301f77080120800d810029c480b416652403c20800283079f40801e0f2954002808002f962055c800e0496e8001c080065b01eae080848750b80032080099b00af1c806002902c001c202a1c00060812be30001b0801402f42800760613d40042,
  0xcf293c001008033d3000654801408008bdc93bb4809a08006b9a532d080e6052fcc064608638ef0000788014041870008ab301c4002208d94800480801597162348800801c0b800160805d1900c744804e0803a3100bbb0803008016550278d0803008057c500afb08090125d300048a9eba00006080241900cc9c8026081678100014880068443b400300c2df3f000004801004ec24001410b71c0090080f067000994801c0bdbdc002a08000b501f848808c0800b5709a270804208017e100173c80480800779005e9c801c08000c7080026b091fed01be080028323d4288402080dd6f00116c8012056c60003408001df080035503c439006e08000a70800407038055013816441c00c66f98200090095500004c0800b89029298800c02a930005008051cb01ad50800a0800b8d002ed480242f391c009803398c0052080071302cb8080303afb600050080001d08408080220486e4000e,
  0x8045e300d28480420af278002c08020b107e0b0803408003f1361a28801e5852dc003c080006b0885cc803e2392480046080b81300036c80440366640046020c8800120801b4f001a94804208021e90047108056080220911f29c804eafb548002a08059e9000ba48004080e27900168c804e0800a1f0104d0802a080185522371c827208006f101565881a808087dd000d6881d002b7a80052080035f11cb1480320f96a000160373bc00d2080013902697080b40378d800800803c11000988801808018f50299988004657c30001a080011901847c806c0803277027a0c8030080031d1d6a1480d2080051b002c6080180806ca90040708024085084b0002f8801c6872d000420c732c002408003d738af54803c029784002a12be68004808001c15b68488062080015b1b63c480600230bc0072329a200174100001f080003d167339001c080122b40fd4080060807d090001ec801a0807741000400805a,
  0x80128f0fab3c809e0801c450197c080ba080dd7d00479c800a08003b3025c688096080141b0010ec800e0800c73005290806c08a4c230000c8802208e6503000024807802949c00060801ad70039a8803e080010702608c8064c0591c006e069b780060193c88037ca50f0002fc023608009408008ad0022208080906aa000280800013139c5080180805c870021608050080363b01ec408024106fa8001e0800277111034801c05becc000208016e50019008022080201b00dc5c808c08023ad00ef54806411b77c00380814c2d000334803a12fa38007e753fe4006208b3743000038800a02e50c0020080275501d89c801c0b3d5400060804091000ba0803e0baf04009a0803b39011c7080da080e0b90036bc8552022348004608002bd0899c4804208023350a7058806c08a011b00003080901717b000b6080cd97000274803636717800788c082800b88bc3680006,
  0x53cf540042080159b0020a880041ab230003808e7600064080074f005d48802aaffa4c002a079e30001e20fc7c005403812403f20800d2d00528880700800713662cb8819408021b5002de0801006ae000036117e7c001e080384b0006a8803c08007db093720800808000c1318950809c08017d50083d8802808a652b0000188024039900005608001251219ac80e40803085042614801801c2f40006080080501175080220e36c4001a080143300f5f8804208003973c3adc8012031750000a487fd4007a5a945800549a4a8000240803bff001898809408b3f9b000030871cc905d8001c3b2fe000180a00b0000e01bbbc0018095f20300002c801c08234d1000e4c802a54ecb8002014a7d8001235a314001c08026c9003084801408167b300058c8058080033501770c80502152fc004608005cf002a188068080007f08fb288016,
  0x801c8d04bc60800e0810d23000484800c07cda4003a0809deb0003a880080211d8000a08011a148dbcc809002e074003633d1b800aa080af330009ac805e0229680060080002f0a96f8800602b224003208d99800900356f8009c08070c700049080c408006ad009d08801460e780018a080f7bb00039c8036386100004a0800445006674800a144c48001e17a2f4001e08000bf440be0801ec11e1400561e486800360802653004084803a0803a4b024018800c08006d36b5e00801a08020290060ac806421a0a40002080010f03c50080782041d00288084084d00010080fc0800da3004588819e07d9cc006a04fa880134096dcd70000108016080000d08001b15ad7dd00021fa62000284bb5b000c002f130003c0800259008e68809e0814b87002ccc80100800c7303387c8024080074b006b4c8012080290503ed30801e04290c0042080571f000570801a,
  0x22eb6000360267a40010db7cd402a604cae800aa080abd700480480ca080038f18eca0827e05911c004233b2a000100801543052bc0803008018f5017d60803808001330149308004023b98004a5a62bc0064080108500de0c802a14ae28022a500f7400ae080c3d1000db8800c080747b00059080429b5fdc00ac0825b470002dc80320a40ea1000010802e0801c45008844801a0800115060be080100810a4b0025808096080049306212481d40800101080043f02499d01da0a0ae8000208008293e938481080e831c00188d7c04002a0486a0001001f2c00044065858002ed66be4002c08032170117a480060b28980094080023b017130801e08001c9526d948020079954002e08088cf000348806c18d9200032a8245c009a080147100eec881be080486b01ca1480be080d9eb00273080ce0802b4b00073c8292080127d003f3080bc0806fa3004538801c,
  0x801b9d00d374803e0801085006a6080300812227002fc081540a1e38010e15ce34003e08007c301a200820e08024bb05526c80960800ae50016f8800e2d1a9c02080888e8300008481160800c250339208070080008905c880802c780248003c063e50002ac7f7cc001c12750c000c0ef13c006c84beec0002459610001608002cf344ab4802415b40c00e00a1564007008002e308003b900dd1d000e4a68000036080334701027c81e00220ac02140b5e6c0074081b91f000244803428a31c02d80259cc02620800a7500a758800ecbf554001e11dfb000040822f87000a38809008007b51da528802a03ff9c000e06a898002e081aba900039c800e1df480000a6e8a4c001e0861a27000270801408005bf0043188054080454902ac2080160edc3c00540800295cdd964805420460c001a0800dd30046d0802e080070904dbec801a,
  0x80072709eca08072052df4003608001b1166b30803205d17c01fe045670004808000651bc560803a07020c002a7d584800540801f5100b790818c37cff800f20b8d74001c080004f080074b0521ad00620815eef000a8880060800da316cafc801027e0ac00480817879000dec80600a0984500000c800cc5cb8c00260800aed14c7e88162080246b00a45c801041277c0072242a3000125af12c001208021fb070188802a15f3240072aa283000740800a991b9a1881680800fd10552f88054080058f3947f08306d23fdc0234048a0400340800a67001d64808a68b2c000c010044000140806a37001468802208348e9000204805402dccc0020c6c214006081e804003c081573d000794801c0800283006834801808002a1005e2c803e0801b6b05039080040801df9006a98803c0818fc1000150800220d8fc006638350000a04d004000d2,
  0x15536000820800065080042705c635001e080625100e6a080fe3a851402b8080097701fc0c81bc0812a8700070c8162080a309000ea8809c0804a810043c0805807a8b00032081c13500052480640802065020c64807e0845ecb000048801e09da6d900000c800608015290f47a0803808002410140f080700805dd3002f70804808002dd0105c080120800df353fc34800c0802923001a94802c08017b308063c8004081b395000d8c804e01cea8007a430a7400060800d2b0048b880720c01dc000aa85fd0008008014710019f080b815f66001dc025be800ca08070330009fc8002080015172ed5080b41181d8010c148d1000c60a493401ca1ae150010008003d716b51080ec18fa8800220800ab533e7248026080d2e9001bc8802e0939fc00860872cf70001a0801e0a1b7c001008260950009cc802c0801e2504c5dc802a03a8380022087b70d00002480842902d400720801b23004bd88024,
  0x314c1400462222e8005408e1b03000030806e01b394005e02890800de080007f08001bb06f66d0002080044500e348804808063e90002c8818408006d9073b008038080d65d000490800c0981655000028805a0808b91000dfc801e0802e25000a2880340865e0001a0802bf30140bc802a086573700002881e40851d00060080007141181080960a9b3c003c38a414002c03fe840006359698001c9c729000680a1b000024080017b4226a8800c0808215001360803c08029a7001b58807c148950018008007c303dfb0812c08001bb1fef4881b8080f1ed002318807c080018d00f030809e080a765000d3481bc0800a3d00269c8054080006b02f17c80b80a82da900000c81ce898e7800182edf28003e081f86700080c807008010a5001ecc802608001b11797b0802a080a1ab007b7c804801f0b40010080023b04ce3c802c08136bd003e8c802e3ed2580012a1dbf40014084e56300010c8066,
  0x22f20006e08085e10004dc804c0cba54006e024df0008808000df01e3c0806808016130217908088080006704902080020800dab001cf480a236e498004c080008904fb00819208152ef000144837a187d48002e0293ac0002080044302bb888012080052701396480460800065080017519450900f00810b5b0002e8801a393e8c00cc0818dc90003a480ba080135701db58802808087f7000918812c080121f035df0802608005d504433c8010d476240032081eaf70002c0801e0809bb70095cc804c080170f02c06480440812d73000cc4802ad016b000640800355016428802c5381b0000a080205102e674800c080095508b8e4801401cda4005808009770dbcb480d8081497d0000e4809008036d1000c0c8018080122312d014805608bfecf000040816ecbcc1406640804fdb000dd4804449ba0c004208225050002f0800608090530013c4803a08000a308001e704ee11001808000c1369c60808a08005f3b7a41c801250cf280002,
  0x217b00038cd03c000520802b1300665480420800b890c4b78803c06ff600050138700002a949f1c005403357400c6343cd8008a0958cb1000014804ed1e058003c01e9d0002268052c00a2080443f005a4880082f30180010080d2a7003e88802a03e4cc000e08d2b6900006880367a8cf4004808113cf0008d480220872e800e60f7b9400180800581003cec800c0e9e6c003a1e71a0003e08007cd5385f48018024eec001822d74400de029c98005a080065b1f2c14826a08017a5000ac08450327ce0002a080075107b38c801203ac58007608003fd02385c800c077fac00740733f4001e08000f103b500809a8241540012081d78500115880200803c43019f5880c40832d0b000060805008018df01d84080160818c170004ec802a0800107054540807e08001a508006bb00aced000c08078fb00e5ec80680b94f73000004805e,
  0x8002e30800463009961011c080ac570004e88114080010f076b8080d6082e5010000cc809808d15ed00001c814406b8fc00be09a86000d808001510104d0820608009d968f404801c080042d0e5d9480080800dd50067e4801608005d1005af080360838aeb0001ec80aa0800bb702d2f0801c080269f000df8807e08545810000cc802a080094f0022388078d98168000e13936c0024080268f038c84805403c6bc014a33962802c208b4a7f00003c804e0800665004398807a9d8bcc000408006a300c924800e171da0000c080006d08003d1026d69000408000431a544080b4053388002623c6440012925a68001c131e50001a040aa4003c08079670012a4802e0801f670038b88008080cdf7000188801e0cdd0950000048070080ef950007448036080df6700777080388c27600022080a7e300050480420803cd1000618800226cb0c00ca1dc640009e08001eb2d366480c40801e2f08a924848c08009ef004794811a,
  0x7a7330006e2206dc002805222400bc05ccb4002208f4681000018805a0505a4002a084a3bf000060809209a9ac001c1cd9ac0050080110b365534803402ad1401ac082853d0000a4808208010e7318420854206103c002e0800f53017e8080140b3a38001c68a8a00038080028d29cb90801e45f44c00126b0bd0006408138110000d8806e16ff4c0060053eb400041eda1c0008080094d0ac6fc8028080013903a05c802a080183b115d1080561000dc0064081544f0019bc80540653ac001a0800af30534a08018770b30002a88505c0024080375d01fb9480a201add000ca080425b001d6480ce43972000dc080118302de8881d00808e69001318815c0d03f00082096cb40006080b1bf00018080ae08000c505160c800208122ad0000e08028742cb000b002cdd0000a0800d812b9134804e039cc000f0,
  0x8135f5000120807408089ef005e5886ac081be530013e0802490a3380014badb70008408004bd01af18801808002bd2471a8800408002f508005fb00705100360805f270223a4805005458c005a08112210006d0806a0a1ec9500000c80a40803457001b2c804e080004708000df046e39000c4aa0200048080013905167080060809d9f001b44801609cf78003808004490055188028080013713a7a88024080008b0387908018777960001e08105400540801fe10195cc803008016f905427c8048216f6c0008080004308002cf062b250046080002f08001c91729b1008c0802b6d0085e8804019eb58009ebe67b402040816c6300039480a6080009509334880ea2402c4002c100454001c04f074001e080001d973b7880fc080d01f0003f080660800fd326dd8c8050054134024010c0fc00fc84185c008a46ed58000a08019990016bc8012063180001808000c5016b30809e05d8cc00360344c8004c,
  0x80030100625080307b5290002e0607ec00aa224320015001e740010c08000e9080017b01f2a90104104ce000c608000ad0584bc812608013d52bfbf880f6080092b0d0264813020e95c003c023ae400501585cc002408006c5014104804605271001e20805ebb00eef4800a28cc68003c08034f100864080380853f5d0002b08016080092f00227480500805c1d000adc80481837fc002e080013d436938803c08070ab006a2080ba1472640242080c70d00122881680800e75008f08833008015d700248880963bf03c00ca0803f7d005c58806c488e200020080016f3ffb60801cbc836800020836dab00053c801608011d7004ea880124825ec000c08001cd08005c90080f5000c0846ec10000848014082326d000854809c136b7c001ca9560c00922352880022067dc40078080083f02d084800c0915ed700003c802cace75400a8274bdc002ebf7678003c,
  0x80337901ee2880a4682dc0003457dfc80062275714006a7794c0002c030dd800340800db7013380801e080727f01e0b48030080f38f000534804a08001df08ef108030080c917000eb080120534c400180800511009424802417e2f40042232c7001d20cba0c0168075864005c027b5c01b430e91c00b0521bfc0040dbdc8c00381d9cfc018a081649300040880c801ece8004c08005bf002cd080320e542c0024086c01f00017c8028082a11300012c805c081b2a50004548094080033704ecb4800808961750000948054185b54003002bf34007c080a72d007614801e559278000804985800e807846800140684800072080122300139481786f5bec025e0812599000a50802c7b9a8800f415b310008446ec18008a0802027002514802a080004923fdc0800c0805897001a8880560807c810001dc8006,
  0x8007f70095208040033d20005a020d84004a080035b0ea36880424737940054080024b04eeb480880652bc00b608002770318d0814208054e90038ac82e4080d4f5000a24800a08221b10001508006080ed0700651c80360817a1f0006788026086c2b700008c80b21fa0580024080021d061aa0807208d15c002ad39ed800780802fcf0037c881e280b03c005208007b5001e9080060800b8d0913d48012080035f561a208014080130d005d88804c082f2000860800283224b04804c0801fb504fd4c803602d1b000180a4160004408a49c9000028800c02998000420800eb9004a14803c08002b3080042d019bdd008e08012471fb4688026d420cc002837497c0374080359b00f7f481b408007730165b4800c0806443008ebc803c23a924000e08310e10007f0801e07e82c002414c65c0072c37a980004b27ca0018609944f100002480cc1cfa4c01040c7b340016,
  0x800419834d14814c6cf6040030134104005a36d3600012090507f0000148064024f540036666af8002c0800305004c308022080065300bb14801e08001bb08002c50353110048080016706ace08014129158002e085702300003c803c0803d0d002c4c80b408028d900210c80680e836c014a648e68009403dad000620599d4012a083e6801a008001bb01b9c8805e0a6f14000c08084e30077c48026080a2070009b880100800301007cf8801a02411c00042be0b4008c03813400b212b22003780800125358ef080080817d230022a0802a7b550c000a1642980062193b44013c0877f210000548042080031d0061088086080295d003b3c801e08023270006b0801c4f0428003201aaac00284ad20400d80707ac0098080e2af0019dc805e08002570800269043ea900c20805bf100e1ec801608005951b82f881520600340006081263b00231880b4,
  0x80386f00b0dc801e080064d0ac12880660803ba700540c803c0805fb3001df48006021318001e08410ab0000b4801e0f2df000300800b7b334b30800c01d9e800324337bc000a100016f00d200801208058ab0063848050080051703f94c8006ace55000120802ac500264480484a3b04001c086a46b000114802002644c0088678b1c002c080785300801481b60719f000302c67d0004601acac010e07375800a808005510059e8806608016250a91dc8030080551b032fc480fe0800107080018d015a71017208010910011348240080028199a95c813a02dae8001c080008b080016101da61003c081833b000708804408048a100062080600d18600006080036d006a04801e08380cf0000c88058080b587001098808c5c6bf000660808c89004574802a080179f021710803a08000490a0b548090065664000826aeb401d80c0a2c0168c82a6400c85e6c4c003c023ad401fc,
  0x8000e5127050803c0805ae50025f880120325ec003c089cac00020e49f800481000035cb3f4880606cf35800ea098b7c00e80cbae400080811fd100013480c40800125080042d02c1cd001a328ca8021c3157a000a6166c14004417a52c002ac234b800040800233080052f008af1005a01e7d4001a0d3d38005408010c101fa60802262bd7c01440823b4900006c82ae2e1e78000c08012b5000e60800411611800f81ff8b800a60c6e7c00960801cb5031a7080660c97d400541600ec001a080220300f6b880040800b6589f70080260809da50001b4808e3e72e800600e07180020084b6d70003f88286223d7c015e05359000160802669013a4c800808085a300474480060806ffd000478806008001eb00cf08801e2a448c004e080036d015dd080a636f66c044008006a304f5f480ba08016b5001330803408002770344b8802a,
  0x8024bb000c808004084cd53000108801aad3414001808045f5000a94803a0801df900af20803808002ab048d30803608009250812d48042080b54b000d4081122066ac003c080427d00725480060a7448004281267c003c080474d00777c80120882d350000a880561332ac0070cd6dc4006e0806b87006b3083720808acd00a004811808000a7080089f01f315001a08006a33f1dc8818008808cf000128801e0833025000074802e08010af0303308056081c18700100c801008001a308003ad009f25001e08020ab003b88804a1bdb4c01320872b75000050805a25fc2400160802033000db0800c767178003c4a7b40008c0a6ad8000a7ad4bc00181b900c009c16e00c00060804dcf017520802a150a440020102424001c044a24025a08012530075e081000801835000d2083140d52980064080187f0503108006080139f02bbb4807808044c901e6b48008c4450400340801d7d02f4e48006,
  0x800fef006ba0805008003cb10eb00800a08228c50000e4800e0e7470008208055c9000d44800806064400fc0357bc01aed880e80336beb6fc00181b405c00540800a9f0534548014081003f00019c810c0807faf0156e4806605ee78003008009fd7ed6c8803208294c00220801763000db0801e08002bd0240fc80440379b400120800067024298801e08000532321d48004702654000e10c1f80018527b18000c17e280014401cfd8007e081f22900031c80040806113002a2480240c153c009e02a13001240806ebd01e3d880120c46140060080011b0328bc8042b71d4000380801a050066d0803c08159110013d88084080013306aeb0806408029e30862c8865c0834d510000508004080058109d15880240800557096f008020064ac0009c08025f90032688034080150b0664e08012081735700018c8014080586f00052c8006152738000a08006534002e4801a,
  0x9bd3000ae0db1bc003c21dc7400023d7ee80018080a985001148801e080d177000e3c81447aeed4003008139c9001a548040080173304fe24802c070744003c08004c100c68c809608005655d677880045d24c00042080017b036da480060250b000720800907003f5480560807589009aa0814408012df080ca880b4062f90000c0814fe7000118857008003a9011578801c08007f7240900803008004bd00d0e0800608000df07b63c80080d7abc003a080020b007cb08018080043fc39ae08074160aa8003406b070007e0800cb90ddf6480241ba8fc0024028adc00661d9268002a02bfbc003608016db0bb908805a09463d100000c802008025070184fc802a08008e104fb1080300adcf0002802aa80002a10cb6c00e40802f5100099c804803288c00660822cc1000318800e08034ff001c7c80a017426400aa08033b9000c88809c08d8e270000208040,
  0x2269801620804c73001c4480920280c000b208030ef005904805a10d74800c60803c1f047acc80027e5348003c08003e53d20e080460d08840044080031d01cf8480300800c731f195c80160814855001680805008004451b27e081de080f4bd0024fc83900800329a7754c802c080f2ed0021ec80180343e40018024f8c0006086cb89000040802a0800119027cf4800a0801a2f0009d8807a080d0cd0050fc801c080028104ff74803c21c12c004a044260005a08015f7001834801e080023b0cddb0807808001850e954080580807207002c70811a080085900309c800e080862f003dc0803c0d64a800104d53080054080151103ca8080504eabe0001814ef9000420c4da400be081090001a7d1c8c024c080065355868c80e2035a600164036698036403a1d00012082a5b90000b4810e0807b010013b0801403fae8001244507c0006027ff80004,
  0x805419011058806e080152b0420a480a808025ab0006ec801671a570007808000251188c0804808001752321d08050080137b001b508012077ca4000cb2ee5c000c0800869089254825202c73800184646a8003408002b302880080120800ae50088d480020800edb10e26880100800737006f188018080539f0094f88056080166f052c2480a20a838803e8080d1d70009a8818801aa08006c0b7560005259f33400240f8f34001e08013bb3d312880500800241008ea880f008000c5098af880de087bfb300002c80100ac5d1b00000c800c08002bd078c6c8096080004908000959745c9003e0807267000b2480ca07beb800422dbff4001408078a100044c8016cd8c90001a0801c3302486c80a608018e5066330804208020e7000b0480020810f610003b880760800af3b0688c811c080727100241c82c2049980008a080060704632c801a02f4c8001c080003572e400c0ec100b2800180f37e800e8,
  0x7f2c0000208000bf63563c808453fc0c0076080085f01a298804a084807d00039480601391ec00d0b808fc002a07f8000002080022d05d2e48034080119b00c96c800805d61c003408009ef13917c8044080ba79003554801c090bdc000e08d8f730000408028c7bc90000e08001df01ae84801e08003e500f3c880f60807159000404805407c75c0138080c83f00107c815408013eb00da34829406cf0c011a9634b000020800dd5030c74801808f470300005c8024080016164555c800a08000a708001f70c6601000808002cf0e261080420863f050000d480160210c0007a0801f01018e74802808c1fc000c6200f400300ac901500000c810a03a5d000c40802b3100a0988024c026a000b6089789500007c80660800e6b679208831607424400385eaf9c001c02ca6c0086080546d004d38803003c89800184b45980018d2de6800100800685007c088150,
  0x8012af01db9480760803a1f006bd08098080501d001b2080d8080279d048dd080c4047fe8018c080007f0d02f0802008020ff0df270800c0802ec1045e38807608035e70274ec800208004697c0be880060800565020f4480640800bcb03779480266a1ac80042080003d09b68480300802fdb04219c80280802dc700249c80f886eebc02020f4a40031a685244003c0810efb004bac80400b7d440026549a48001608013ff0094a48014080788b000814802a028d600058099e7000080803c5b0181a0804008022630962a080140800449008ab880060815d3700058c80b20800e17195c788092080030101c84c80220843d810000608048091f5000780802467005be080205b35a00030080091d08f84080180805dc10038b0801c08001eb01f78880984815b800fa08004630b283c815c08030df05c4e485580800259007bfc803c081d80f0001a4800216ef100010a8c5d0000e0800c91005a34800c08020ef000acc805e,
  0x5024c40096080015b08003770209a10012031fec002a08000b5080025f017509003808435c7000248804c2458e0004e080045d97cc5c80500d7ccc00280809f770060e480560c1b68002e231c24009c080016f065a54804a08000ad080010710b281003c1fd54802680801337026fe880e608085fd00571c808e0800257080025901d731004244ae7c04ca080307100092880960811d3100091480720801795000f68801608012230a7d3c805001afa4000c0920d400700802c5900255c804208000a308003590a9ce100724023e40008084a0c000a08a9480012080fa970003fc80b60808023006cf8803008006f700f75880b464d4800028081ab00066080006d08001f304eead00780a6600300000c8014d9bc34003ad4f9b801522a0a5403100a74240012085bb4f0000f0803008006b901c170801a0831e4f00086c80100819c2500191480d20873f250001688078080016700f16880180807b3b001368806c0800af3002be08032,
  0x8002d76d1044800408011a7007e0c80600f114c00a20805a950019c8800e08a20c00dc0b856c003008039a100105c8132158b8002ea0800c1122286c80ba35090800f0080594500165881260800bcb0d0fc4824a080006b1017d8800208000a3030cec801608505630000a880440800ad900b9c08028080024106c690803008000ef239f10805408006070078a8802c312e3000340801733001068802c02add00042080010f08001c102dab500400ca50c00260800161c96500805208000b54ec39c804a0800b7b0230d880520809bbd004c2c800c650e5c0060132f240014080c6410071e4807e5559b803c40968a0010e0800f3117385c803e080088302b04880462709fc000808070ed001e2c802e029fd0009e18271400fa074820015208049b500094c80840801241002f7480120802ccb014f50800a08f271d00003c808601eb50003002c3f0004201e32c003c098b040004,
  0x80374501423880740800241065b30801c01d478003e0802ce108212c80660e7070005808012c106522080c00803103006660805609a414007e087f1e70000b8809a2178cc023c0800be94fbc1c8064080048100f4ec819a0801591003c5080280800373013ec0805c080ac090022e880109b113800981292d8000408031000a4251fd8002a10034c005a0801c27001d60801607d0ac001403c59c00700800c410234fc80540803d97000b1c80d40802ed3001d9c821c08056230002bc803408028bd02676c808c2b2bfc0034086e5f30000848036670590003808001010736a0805e01a3ac0146981ab801d402bf90020e06ad940002085f58b000050805421c77800065b642c003a043a28007e155ed4000608012cd00d7a08014020fa800720ba8bc0022195750000c080ffa7001338804e2fd60c00f2099458008a,
  0x5715000920814fab000f64803001ecdc00c00808f5300328c80941404fc03d81ee5d400428bd3d0002c0802755000608800c080a4750001c08022b7af2c0006080028700d590804e0800c2500287480268290d800164ed97400380b4b740006080098900e72080b4d54ec800300f0f88005ac968e4000c08031c70029ec8024583f5400c695afe8004208002bd25e32c804e086543500023880f6020bf400a608033b900bb208096080009d84d4f480a8c41ed400e636edf8007e080076d2e504480a2483758036608029870157fc81080806aa3002254803a084575d0000a880421bac44003808010af0011ec8072080a111000350803c272438000a40f05c000c080175d01917c806c0800a570036fc807e080033d00823880920819a0b00015480fa0a596001c22e73f4002c080013d06d4cc80040800e3b037a1c801e080010d028d408024,
  0x80006b08003fb0c5a01000201ac5400fa1563d8014008001e700d4d8802e080253100be8c80e60451a001980807fcd005c9080d814a680001c17689800620803d3304e9bc824c492c74003607df8000240e8e38001061e678001208069c100fb94802a0200a000081b1810000608071c301c31c8118081c6bb00015c80380808dcb003d9c802e08000b308000fb01678900cc080653f011250806801f420007037a64000321b8f3c00040801421031014801e08021350063788026b2a524006a08013c3000fa8803c04d70000ae3bbc2c02d2080020903b8008010083565d0001e0800c248598001e0a7388100000c808c153d84004209f99a3000010800601d954015a01d1f0007a05d4f400101bce64005a0802bfd00682882589d9278009c054480000e0800b230041d480060800e2101422880240aab90002208763c001e,
  0x8005db1bf264800e05cfb000940807219000528801e0800f5b60561c806c0801e0b014ae48078602ff4001e0806601001578800208005a702f224803cdd7854000c08061c90004dc821008f3487000014869c7118d400160804ee901ff50802408006d916e6a880320651bc006608017c901dba880840815175000430806a022ca4007201d0e800360821b7500006c80320802fcf0101688022080903b0129cc80300fef4c000c4faf34001408dd24b000034800a081c837000390802a080017500d5e48038a117c4001c0812ff500131480960800f59003e28804809f5880134083c73100007081f608032f9077c04802c089b2400041fbda4002a48639000540805c4d00523880360acc75f00000c8038080c7d5000f74801c07f98c0024080a34900023480560805fc5005fc08022083c1bb00033c80560827b000a056b41001580800edb003b20802a09f7f400160800fbb48ab6080f0,
  0x14a0900036762f6c00500a745c00d815214404329a9bd00010cf37500036602274001a0b9bd0002208007b50178ec801a0804c93005198800a095f48100000c803cd80924001e40fa70004a080049d02773c80a008061930002c480c608301d5000690802a02205c0044132f0400a25f341000de080025746894c806a0b6760004808004451051b0801e08009a906d17c800c08bfbe1000054801463b0740004a8afec003e087f8a9000050801e0805e2b01c7b480840807b7100379c8016080815300b6a0802408001c10254b882346a9e900158080061113f84083e2084482500006c8048cf41ac003008051cb00186c804e474ff0009e045284003c085740100004c800408264230002c480081ca8f40048307664010e38c01800661b764c00300b669c004658ddc000141e5f18006601b2e40040,
  0x8a8d580184080033502a900806608005a71b020481c208001c9119190800e08022090006dc80160800dd3003228800e08012fd00482c80060800b6f013c40c01603975c00200a84f4003c0828657000b6c804e080d1c3000c40803c2a6758002a0c00a4007c088d77b000084802010309c001202def8001602c0c4001e08ba10000e0801af3054c1c802498d2e400522f76a8001a028a2400660800dc9118e38800a0876ea100003c808c0c227c001e0802bcd0051408118110670011c05145801da14596c008208016af031f208050080001d082d0080822321c401bc080eb81003a14806e100b68009408024d904f380813ab03774003008647b100013c806a036c4800661df39400cc0801fe70404dc801e0265f8003608009eb0c96fc803ec55210001821fe20005a08087a900d18c811e049890002c08040db00f1e88004,
  0x800107080033707a601001808001c9047b90800c08009350141388010904278002c1e9dc00060049480006c0802f05000788800a0800611a20c3c8092044bd00030084f6bd0001f080d20800e870016cc80dc0806809003b64815c0781a4006e080273706b8a08030415ac0001e4d6dc4000a0800035080006108799100187e12c000140810e8900017880d0025878002a0802f5701d0f480ec080110500130c80cc0828bbf0003ec81ba08e14000fe15c544003c01aac401721dae58002a0804a7d0014dc815608071db0058f880260801f5106160c802a080422f04802880880d16b80056019ebc001c5891640012081172f002fd08044080067f0396888106045114002c0627f40054084f8d900003480e26d5d9800ba0800761006504808a36fff003060802683001bb4800808002e708003d1005e9d000c080006b175d14801e08339e90000e080060faa840150080ef27000c648096,
  0x8000ad08003010168f1003e02b57c00065b62c800160983dc005c03362c0030080134f0050b4804008001cfa6c554801858022400ae082334b00109880080724e800220801b590f53c4803c304e3c001802d2ac000e053c200060080007108001330844a10034054a3800680737d80028080010d22177880540804a390124b0810a080275303a4a4828008000b303198c806874f5ac00101567d400061800029593b2080140800d4f00def880360801e4f0eeccc80c4080009517e5e4814c098d94009c08774cb000074812c61d5c400ea08005e7002e28801001af58002a1c929c001e08195790006188140564b18025001aef8002a068f94008c4bfed40012cd78480010180258001a0801f9108894c80060bed9800462b93140174049d3402280801777002d0c80cc0802c81006e04818070941c000c3d81bc004a,
  0x800101012600807408020fb000728804008003fb22cc68802a0804423011b5c803ccf8c94000208161b30000f880420353ec004215ee4000040836c2b0005e8801e027324006e08936001e008100b5004160876208033c1003bb48016031830001207dff400543b59ec001e080e1cb004848803e0800d2100c43c800a361ea800060802159004d9480122955d8000e2c912c001e09711fd000010803a080b87500065480184b51fc001a08001b1370f28801e08004eb68700480340aa79c006e080c7190037a880e8082a2c50002e8801408080a50023808054051cf80016080092f2aa0bc803009d2cc000e0801f7b14ef30801c081ef6b000078801801d41800323787cc00962ba6a801e40807e9b00699080380801a7b043900860c0a9d2fb000008800cc867d0003a08003ad0176dc80020adac8003a080120d4a9d3c803c4a3eec0030080009d0a74cc801e,
  0xa67580032080b8eb000de4803c08002e3004fdc802808003fb1496c480960800a21002e50803c06f4f8002c0801d350011e0800a0805f650069fc80ae080b5ff00219083140a22d8014435b84000b4a5c7a800a81534a8013e1cb074000a0a6f68000e17e0f4004608002bd039510803208a496f00003480a02bb48c00360cbc40000c08000b3080050904bbb900626a394c0048080819b000fdc80ae081136b0000e8801c08130d90009c080120802e7f0164f4801808079cf0010ec80ae0804165001bf0800c0801ec70a0668809e5450d400040edffc000601a0e800020957a4005a08d05b300005081900ba63004880801093077740813e0803ee100467c800c0800a21033d4c800ab525e8005030ddd800481c4e28004c08001af14c97080060800a6f00acd48102082351f0000c080080800133016670802234d7cc001810cc74001a074e580004,
  0x802324001e072ca000a6217e0c01ee08000e5015db88100048978002008004551d42c880480869a67000068803a080296f0828848018080435700423c80900d1bbc00540cf99c016e55dd60002008023590434e0800c0e34f8008a08008cb01b7c4807208038b7004bd0804cdaae58002c0803fbf0455e0803a0805071000d748062080008b019c588004050a60007e08006fb01d22c8008081259900043c844425bbec01740f1c24000a08038ff022950807802a1e0002008011f500ed20800408032ad005418801e127bfc00508c2bc4002a08dbf8003c31349000360800b3f02828c8010082527d000744810e08029d5061b4880f0080025183e2a8800c080046900d95080080402400052173ebc009605d7b0001e080069d02efbc8048104e5c003210000171f78c0801e1c7804004c03cb7c001e08000c508001013f8311004e080e2bb001fd48006,
  0x80286709fe2c848036d3dc02ca01de6000060800047055ab4c0be058f98000804eff800ac08011d70011d080120880d40024080009708000b5034075000e2042080010083d7b700028880360805111006d44801a2cac98007804c25800be080162523e47c80140298b40018227da400162bddd80018916ae8001208007ebae1bb48012080554f034800809e90e50400460803ec5000408800c080004957bca0803c08023c9006a6880440801bf702452084380800653009e5080c01d58d0008e3509dc0008081262b0001048022080cee70018c080723afd640024039714009e08a6f39000058803a089116f00003c80780802abb0c3f3c80141af91401b608028810027a08174049d68001c909cc0000c0806cf5000258800e0af1b4000a0a38d80120a7422800240802239025fb0808408770802ba080eed500022c808e083ddcb000078803e,
  0x80570b0144a0801c08001f708003fb0164590074080a6910002c08024c60f58002208017cb00fd74805c3258ac006608000ad08003050ae7f10070080156702bef0801e08002cf05cd2480800dbc8c00120847b45000050803408206830000d8801208199390000b480120752400002122adc001c080175d00302480ce79b77800e408001750597208198080160f02a490812001ae90048408003cb0fa63880247a61600030080033d080058f00ed01006e08016e505eeec8006080329f0102b8801e08a8c950000ac80242a9b44001608001b10390d880300805e5700e718803628218c00b40806caf015e7c8024080019101c7dc80e405d93c0014a97224003621fe90001e0815b2300023c8016080046900ee3880c608011050df9ec8062080118301da388028129918003008006fb039bb8800e0800f43003ddc801c0803ec900aa6480ae08025310024a88054ad1810002c08002570422f8808208af009000084807808014e30049748128,
  0x8029a70021c0805c035d98004c05d5d000240875db7000108800808000df0800595014499004e0c2aec005226b5180012081d7650001a4800e081dbbd0008f88022b1692400545eedd40012080058195aee8801208030fb08475c809808005d10a0dd48012080044f022d5080400801f490058508128080392500164082e00800de55292008104080050b021f2883be080f1b700018c80200463f400120801d71006d288012119464000c02594c00121c78e80016054a2c00a808018fd0098948054026bd400683605bc0046025c98005023f008000a04011c009808006cd0150f48082080037102b1108018080026b05796080300800b8d114e40806608047c30094bc8030356c64000c08fc1fd00002480c8089f14000408166190011ac803e0b4848000a08002f505759480540800cfb33b574806c08059f5015aec80de0800167b150288428097948005ecbfa9c0296,
  0x1c87b003a8049b60006c08016bd01f7588006080010706b2a4801a0811b13002378800c0233b0001c0829783000258800c0804021010e6080206a79e000060800c6d2134648018081933f0000ac804e08013d9001a78800ab1c8640026080335b030188803c0807e9100389080a20802327000ac4803aaf4cb8043ab7554c0024382fc4000a08aac8003c094e9000023bbe4c003029df5c0066aa2d0001b6cd9ae4015aba0a2000d2190ee4007e,
]

theorem S0 : RSFrame.seg 52999625000000 52999625997820 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400010510500114400514100514414414114514115515515555155555555515555555555555555555555555505545555555555155555554555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555155555555555555554555155555555555555555555555555555555555555155555555555555155555555455555555555555555555555555555555555555555545555555555155555555555555555555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999624991808 0x0 D0 8064 = true := by decide +kernel

theorem F : RSFrame.finOK 52999625000000 52999626000000 52999625997820 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114410400010510500114400514100514414414114514115515515555155555555515555555555555555555555555505545555555555155555554555555555555555555555555555555515555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555155555555555555554555155555555555555555555555555555555555555155555555555555155555555455555555555555555555555555555555555555555545555555555155555555555555555555555555155555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999625 * 1000000 ≤ n → n < 52999626 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999625000000 52999624991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999625 <= b) (hhi : b < 52999626) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999625 52999626 RSData.cov b hb hlo hhi
