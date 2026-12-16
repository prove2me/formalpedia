-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999642
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:56.673462+00:00
-- url     : https://prove2.me/submissions/2f670d97-d60a-4155-83d8-0dedd62f1551

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999642. Every even n in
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
  0x79c68000e09d0ac00f00cdb31f000004811a821a28060c0803533017c80805808120d70000f0800810eac0000a180edc000c08035b7000d5c802a08000c508001251641c1002601c78c000a080007f1004a080a40a0880b000008801803aa08002a46b1e4001c8e0b6c001e0803f59002e20800606f3cc007e28c008019e138f5400e6095e30062a080107904010c810608367000780800577074dc0800608000ad736be4800808016970023848082080016f0503a0800c02f148000e7728bc0028b88e94001e08be3f1000060802c02ebe800060809ec0006080be8b00019080284a5ce00032080015d080028d0abcad0030025f7c003c53f5640082080095f065ca0805039d6c0000608221e300076480243e1c64001c08050e3011c7c803e019f78001c053880002a0e298c0012080c7e1007f38809cb5a67015ec,
  0x1ae540010080d84d0002f48366466ae800ec08014bd04bb0080c638657c0028045e94006e080263f050dc88030151508002a080031d004f348048694d8400600800a75002864802ac8e43000fa6fe784003811235400960803379073ea0805207fe54002a0801e13008268801203c30c000c02f37c008408107cb00090c803808029110007e48078080011908001751697fd011851eeec002008000b50332cc8046459d08003208006a103c04c804608015d7000a38801208006cd04ea5c8026c989180130243cd8057e08136bd001304800401d18400620811f63000140805e08137fb00051c81460801b0503d838801c0219c00042277a640014477d0c001008006c500693c803201b350001808007cd0497e08006080127d0051a48016130cc80030d183c8005c181390006c132248002808cd27f000078812c4b069000e4,
  0x8008ad051314851c0971aa300001480ca080009510000b5021c4900e40800da3001a40801e08002c509c48c802a080d7ad000390809c0800737030a0880242b0a1000320800b475f01348012080086903a378809602b07c006c027cf4000a0b80b0009e03c7ac00a20803bb90037f08118080092502dd208048080015b547c50805c0800745029e58806c08123dd000440802a083daad0000748108080169f06967485ca094c780048080148d013f28802e956f04000c05b89c002c081b4af000bbc800608038e300082080400396600060c1b420000c080079d0127f880c008ab58002c02e93000400800fd100ebb0800601ee6400900800e712fc6f4808a0800059ad92b080a8080011563bd608090045000002a0805491019ee48044ad1c4c005208002690ab48080360801fe70054cc80020801e2b01c070805e07d81400060800c072192888020081ae8001c5e0830006e057c740318,
  0xa06dc016e01cb5803e20800b6f0369b4803c2d22a40008080615b0002e48018080dea7001a9c80a608002ef0a3110803208ca8c00280dc88401580800cc7002084810c080c8810003e480eca51eac00420274780004082c50006008010b10154b080860abdb4005408019a900103c8094240414000808205af0000ec80100803635008394801a04fd30002209c861d00000c80062684a000720506c400128b58b800de08000b3ddf664806808020fb010ffc80520800139016968840a56b1cc00641ed29c01260829de300030081080800a6122d9d080200803c710170f0801809838000180800095de1e7080240252080226080b50d003dbc80742508f40010085261300012c806e3c1e2800908b3c580018513b080028021858009c0800095030900807e0ce9dc00360800be1005cb880080801147001268804e0800dff001784800c,
  0x562240024080023300859c800c1a8ccc00960801dd711a0d0810c0804ccd0059b8802c04be2000100800607080061f0027010018cbc3d00008080017f080026900e74100fc0800eed47fa28807e0854a2100007c80e8032ab400b63f3c1001ba0803d33001cec82fc08000b3c42bfc8004289fd4001233be6800126a0254001401c9dc001809fbd402380805437031bb4819408077a70109348004080260f00165c800208000df08002ab0572d900162cf07c0002169ef8010808b9891000068807016285800b4080019901509080fc080010100e2c8820607ae7c00d608004cf2150a081323b9a8400780827e5100012c800e03e690006c047cd8006a817674000608043250004f8806219da1c002423b4e40048080025f36f6dc80580808f2300192c806e0800565006c1080660818aff000cbc81d40803bf50006d4800a046a8800380800a8b0518c8800a01a37c0008,
  0x800d2100747c800c24996c00123af110002008170770004f0802408e52a300003880b8119058029690305c045a99fd980048080015d034008800e08b1ec001e6a4210006c01a278000a49b83400620800d8d007b2080160220bc005007969c00dc0809a5700114c801e080264b025b6080de08017e114bd9480904d07fc0002449f8000460801a4d08e9a480361420380026080886700c52c804e0262a0000a080006d02225480367f64a00170086a0d5000040801208000fb01f93c81562b703000824c968c00260800c8300d8e0801e08000e308001330226b5009a0d55d000142a4348004e095a8c00b20818f95000e88804ad5ddbc003a1000017080001d10d581026a04f7f4028ea390b0002c05c5b8007e057914005e186a80010e08038410013d4803c03600c003c0805a85000684802a08012af0010e08002,
  0x1a1f60000208116950022e4801c0800cb94150ec810a1972d0000a5160b400ce0245200012080218504d02c80c00806ae7001214803c08000e3016ba483d80806b23002bdc80a008001e700b55c802408322f1000054818c08091c900cef481920800d7906e010822808002a1bbc5c08008080016122fcf0800a0316ec003e080c641000b2080100800029061080801e7b35f40012092b20002c374048006608eaa4001003f354007a1a6c6800300800683085d18801609657c003e02a86000ae08008db66abdc806608013bb00b1f8807208057230073348222080130d1c4cb0821c06f9c8005808021350477a880605bad7800a80800859067518805a15a5840132080065b165d8080ec0800293005ff880420252c400700800f25043be4801a0816c8b000fd08072080b6b1002324803a08037d500a0c880549860d0002603fca40160080091d03987c80120202e0008a,
  0x84f0fd0000e4802c0ddb3400160b92f8004a0802ec100afe480362e200800180807e01000998802a08401a70000d480584c80e4002608005931daf3880121ef38c000c50a2e4000a080e16d0047b880ea08005d18faa1480bc0804c93006a3c804c2af89400500801073059224800608060bf0010e8800630dbbc00041e7df400120801169026400801408002dd05b648803c08441ef0003a0800c0917455000038806412b580003801b710033c150448009c0800e0917ffe0800608f0d40082080017590f150800208002a50090d4806c0800209010fcc829e01bfa8009e1af0b400be1f488000780ac65000d208004070060e4807a080020b0bd03881540474f0001808020690056a080140f5678000a3ee074000e080704f001238800a08036f701f86c804a080019138dc20800a085221300009c80c81afdbc00fa0800067080092b022e790042474c540072,
  0x151170008a0805c2900050480920808b57007c2880942b995000c80807e610032c0801c080001308000535dc259002a080074b01dacc801408182470016ac802e0852907000030803c082190b0000a8800c0cb160001208239870000848042030eb8007202a39c00d20801697001b90806808018b30016a081020801f9900076c819e080092b0027e080a0080dde9000120801a085e10900006480ac1da48c001e0800d3f10546880321a5ad402a004c97c00040202d40090069b4c0006cbc1000020dada4000120807aa100278c8016080022d00dc5080200830b000880802831004aa082700800407010d4080244f5e2800140800ef90036d0806608497330001f4800412a884008c099b7ab00001c80362492c800647c28d0002c081c28f00180880dc115e6001c8750c9001ce1157c4020a080048b137760800208034570022348004a3e3cc007a080094f4cb3a08022,
  0x844e84000608f7f8b0000308042080003508000473ee7650018080973700a6bc809c08014bd000da4808c02dd1c004608017270011a080060802da9001464800c0801763000f84804208029d7005c28800c080004908000b5613aa1003e0230d400100801567254724802c04b2a4000c08012370148b480f6abe84800900800a63056bb883fc08016070d9e7083f624cf2c001608179ed000348800c02c160003008000df08005d102cc4100ea08050fb023e8c80900834093000114801e0801b7f013d108066080068304374c80320800515003b60800a08003ad0208148002080e40b0002488052552aec001e04858800086fbf98001208009771484bc80042526cc002c1220ec0034021084000203c21800644b95a000a83590d0003c0711d8001287f09c00f0dba83c004204ec90001e080035906159c806c080074f007824800608003e501af70800c0802cef088c98801408004b100c85080a0,
  0x800a6f005da8802408000c10367e080181f1f70000e149c8c0090d321dc001c090c44500003c800c08001df025ee4801a080044906d1b080240a14f8004032ab58001e08cf7c00500845b0b0001648082083d52900019880660221dc00e08d22ac00540c05a403d6048af8005a16065c0030080093570a94c807a0808d3700ece0802a2b876c00a60802719000d8082a80801e71004850800c0801d410747e8803a028bb4000e179368006005937800f4020ca0001e2323a40008080390100cd3c803a080028302442080500803347005f8080640818239000eb8802008000c1080022d069899001e05675c0016923370002a2bd99400320809780060073ac800dc02ec2001700800ce346f10080dc0800337028278821e525bfc03780808cc5006c7480180e8664002a080568902f338805808000a70577688042080233302ec2c8054,
  0x57107400840800c7700d434801295bf800056681d64002412ec2c0012a05c98000a080033500758480121b0b7000802792900090080961f0074b08076084229b0000b480080802f4d05af4480040801025114ccc804e0801a6900bc70802a080131900753c80840518ac01226f245001680800083043700804e080016101ea24801c080018d080026900981d00146670c4006408006d9101db48458080c9cb00065c81a4080013d00b774802a0808c47003650800a0804fb702f70c80ea0801337007848800c2660100062300d84001e08492070000d08040019e30002008005e70c947080282519a000302f6580002408004fd0a0c6880142a1c300112080017f03c9b48066080027708002a50074a1006001cb60008c01e48805d60805035000d7c801e08007ed003be0802208008e944a2f48126080069d0038108032156a7c001c0800aab0033cc802a7369e000f008000e3012600800c,
  0xdde188002008097d300ce6881185c50f800c8080843b000758806c080008b08d9408054208d180094080028d036330802c08005ab09fc288004143790005c09cba800fc02bfa000160800ed5003a2c80c20801b23002330800a176ae40006080f8ff000630800808005170800527004b81004e0801337107534805855c76401ee0800655002e2882c21ae04400ce0801003001408807c4a2d4002a01000005875a00802608057e5000d5480900805a4d00eec480520800101080033d010e31000816e620000c0800f07004a788036114a1c003c06736c00cabc2d7000548cdac800540802f0500c0008036081199b000fcc8032306170005a0800c070061648016080004f08004810b1e71001e0803aa50017dc80d85674bc006e67149800640800025080009d0fdd41000e5dab8c00a6080293f01eac880aa35db6c043c08002830acc2c80c2824368006a1812b400aa01a620021a,
  0x800ed5001b08803a0813ceb001ddc80200fe68c000a080564b00ec408030080001f0800049454da1002a0805701024dec803c080130d00738c8066080258100ea488014080b8930057e080d0080364d004b0081204539c0000202696c0048084ea910003dc801008035c3000edc81aab7aa2800500548d8000a08010a5000f2480261000013822a1880060444ac0040080098f004adc803c0800a3101dfdc832a01faa002be023dcc00420592e0000e073d3c002208005d5069c00806e13cc640018d5f65c000c8484a4003a08017a500259880aa080069d0562048028081f46300045c800611b3f8001e25020c007a0ce108004e0802467006fdc801810ff94002401d5540042a51d3000dc470238047a080869901415480847bb9c4006c080388f0017ac806c387684000e87e3f000429b229400be02bbf0003e08681c00ee,
  0x80055701b5d08068080d141000f20803a03c57c000c04a3f4002c08006cd003844802208004090b57b88008101af800220801ee30024b48074187cfc00b8023544034808022a3000d2c80380a544c03dc146fc400364db0c80020051a28001c1a92b0000208000610a3a3c8012045c280024080744100070080040800515004068807a080dc9d001244804c08053db000bf4806e080a061001310807c08039010604f8804e05190c001e650c4000440b8f8800fc03ea40014a01ae7c02460800b1b0090e0800608010f328ec2c80dc05535c00480817317001df4804e6fccf00066089ff4023602d63801380803263059b28805408182ed0003e08046080122901f7c480300d092c00240e46b4001e080f0ad002d30802a08217130000b4804ec205800092972fec003c0800fb50098748222080eab300712082e8080067f605cf08024,
  0x80a31f002b0c801608063c1009138805a418efc006c13df94000e0800b4700ef50800a081edbd001074800627ebb0001e057d8c008414ca24002008003fd00f0bc8012522578001c08058df0004b0801e08144770003fc803e0871adf00006880060801d530093f480a208023c901dc6880300aa128002a113f3c001e08000b508009430141b900360800ae708ca4c805e080017f015e70800203a0fc002a8f4668004e0de314003c0800f2500411480040adc7c0024035fac000e0800bc300185880243443b0001808016930dab0080f008001f70cc4a080881f6710000e0516c4026a08005b30c0b6086b40f13a8005a0800bcb04a0fc8064069f5400020eef48002a0824613001064801c080071301278c803c08033cb06e76c80020800d81021cd0807008003a9cf8c10805a08514bb00006c809608000e5080011b116a91003008a36d90000908006081d24300009c800609f8b80024,
  0x3e6f400f208eaafd00002880ac08003b911250080128bfd1c005c08d420900002c80160801eef003cd880180800167018348805007571800a0080023b00706880180800653003a6880a804bac8003c036150000c0800419063f78800808011ef001ce8803cbea0f0001e0800fb30015f48004080d9f1000dbc801a058a4800287eb6e801ec3411f0064a080044300f8548190a4436c0002ab5408007e0800527bc0bc48012080a1ad00191880240803b45005a70804c1c38d8001808001911d17c8802c040a9000524d09f4005408064a300bb5c802c59a7e4000c080247f0082b4801e0492c800340800fad080850801208067bd0006cc8018084a65900009c801a080f86500269880581247b8004808267d1000168804a1504fc0060080a691005564804e01b3580234080063d08006a3004c3105ec01c84800b40801c730009f080240807267000d68808aba597c0008,
  0x8001fd057ad880287f5018000c01e2d0002c0bc1080012080657d0002a48012381670005a0800dd5009f4c804e080242903e60084e61a62ac01ae0800fbb00175883260803d1b01058c800a10cb18000c0800287020b2080082829d000042059980002082a7f7000074804c256c14002a03dd5800020a1a1c000608468cd0000c8800c080179b0052f0808237d76c00023d8e68001e9939a4001e08004250caab08040080108704287080180800c9d04530080660804b31005c348060190794001e0803c0d00e8f88014085e541000050837c70c398004208034c007808084610001bc83b68ac358023a0800283067f7c802208055f300a680803808135af0004908052080122b001eb4805a080033500b928806608017090ca6448026080061102c7e0803c08002ab0067e8800414d5a0002cc529d8000408004bd5d1bc08020041d80001808014d5000ef0800a,
  0x80220f02aed4801c0f981c045609afb0038c080079d07fdf8800c080c6cb000e608012080dc4000c0e2c84000c0804409010064803c08012470426348028080de6100063c800208248000880800905066d50803008016b5007b9080aa8f35c4006a08001bb1210988026120e8c00240801e170010b4803408000c50f17ac802c294934003c042dfc00426eee9800280902b80020b9cb18007001b1380036080e1430018fc803854a214007c060bc400600965f4021c0801d8700165c81aa0c136805ca0800883357b64813e9db3180008044828000a4879440002029590003608004a900590c8018080364d02509c800608004eb0205288030ad49e80024080017500aa8080042175d800560bc52090000048018ab9404002808000fb0ee0ec803c080038f03669c80442bfdcc0018021cec0118080042d0a5144804a,
  0x134850001e023c340050080289f004ffc8010bf8fec0264080922f009954802605b220000c0cb068004c0834c37000390802408008f50020888038085b867000028800a080003d080007f063f9d000208034690034a080122196340004d5d05c002c0d11d4001e4cfba000063f5fcc001201aed0001c01c458004e08019a9007794800c067d04007a0800e87033550812c01d43803b408004630066d080d2a7191c008208042e30242e880300800097080061f034819002a08018f501665c80300801f7b105bac80420800f950128d0800e3b2bec002408006f700ac3480400800ffd002e4481e0080033d025af4801808000c70441b4801a1e14f800600693f8005e1c2da4003e080fd6f005f50801c07d478005c0801565007c6080280c3e10005c080007f0335088016081b5c3000c54801427adcc00040819fc100197480245d572400681640140018,
  0x82059300010c80b814b0bc00026767c000d008004cd2e0f208026080a04f000dac805862379c00d208001eb217980806e0800ceb011344802e0978a210000188042a9248c0032080409100d52080340800445193f38804401c1b0000a7842540080080e58b00155c802e248d00004408011f5000c9880a649007400c208021af096598814208002a505718c81e819b574002408005a701003481260839bad00004080241375280306239474002808019a30a265480440606bc001e02b5e800280800095080026b0416b9000e6e18140012080006108000650c28e90006291a540064080059f08007570030250036686598003c0f23d0001207173c006203551800160801cc90db09c802019deac000a932a780012080009d01de5c802a03b070000c08008e1086d18806e05800401783983ac04b8bdddec014e0802905001bc0801208003010056048036,
  0x6753c80004081fd3f000540801420b67800040800a7f00f27080060807e43001ee4800c048e7c00981155dc008e0803acd003c60806008001a502fb20809808018df001bb0c01c0789d800304385b800241aa4b0003c08002ef00f378802c080009701f580806608000fb01afa481241328940026720a60008401e00800a22b296400ea1b5200052008009a3002940803c08012df0a4628805a2c9d54000c080353303be7480020756080042130f4c01541eb2d40018081f25f000084808c06c6a4000608041f900b6f880540696b0007c2b5c18000e086b8cf00004c80700802921008334808a08335800060803bd700afa48036082e795000090801a080e7610002ec803c04a8c400780800503082edc82fa0800c5f01b94083640800c1103c198800c083bd2f0001e08008080103d0797f0808e5dcdd4006208011fb0027d0800c0e42c80012,
  0x8abb5f000078802608058df005eac800c08df2c000a02f1c0004aa0d1bc005807df94008a0421f803720801279005a9c801e0dfd5800260800e9b00c10c800c08050b70045f4801606acc8004408024cd032bd0800c314f1800b8080002f11dfa8802a080063d4001dc80140800d551b4324801c08024dd0bb7ac80328aa8d000ae0a5b7401000850c93000054815e29c60801e60800377171c6480880800abd002e2c803e08029470161e08012140f3c0040080247d005d9c809637eb100186080dd5f00036c801a048e9000160812f2b00042c80263f4dc8005a0835e7500017c803c0800a21003b24801655e0c0001e08079cd00dd64800c08002a102643c807409e8f4014436274c018403b8a40152080029303115080c6366be40042080246701d440802e08045ef0006cc807a080034700c43081c808104090002e0813008005950451808026080114514698c8036,
  0x9b9e800246de69001b8668600014e0410c400320801499040f00801008e48d700006080801f2b20006c08159e3000de880ac0800f7f001e308006121af4002a08005a708e8f08062025b140018080031d02c284800a0a3d280008080098f941a38801228649c002e080002b08001e717eb79000ea4075c003608095b9000470817e0a53cc029c31af4401f69d5450024808002332390808022bf96ac003809157c002418724c001c082236f00023480208ab06c001208001af015c0880340b0580002c0801247000e1880720802c3500426480580231540030086258100009c8002082eb31000190803a0843117000054802a70168800201b8978010208333c500062c800a0800fb30fd6b0800c079398008a080fac000e0a766cb000008815a080102b001a04812091b96c01220812547000670801003da100050248090004c,
  0x1dceec0002080097708ddc0800a032d3c004e084da97000030801e0800ceb0213b480980800c41003e0c841a0d7d10023a0800ed500119c802e08000250faaa0801408042cb044ea8800a08015b500c60c806603cb88003c08001bb08001c1009ae1002a6f44dc000e08000a708000e3041451000a055e6c000608050710104d0807e08000d30472d480200801025068a6480760471a800de0811c03004be481920809e530004088090082ea2d000918802008006f70042b88034080f06b000840801408002696b8df8804229b5d4003ccc403c007c080143b00cb1c808c05d31c0100080403f00968481862838000360080019903d740800217213c002e081756d0001e0809808010930646d0801e0800fbb0067dc80067591b8002408daa000180802bbd00c01080226b8b0c0042094de800240802d8907bf60803c11af7800383afd68000c9e2ba0002a043a2400e23d06080288,
  0x63b54400d408000d306449c816c080360700423c80866cdc6000840803b23034328811208116f3001074804a0804d410088608072175d5c0076080025f0110d08020845870006605812c004c093f27d00003c800e08000f1268a508094815d48001408011d70baf8080100811a23003ea0805648e53c001008c06400b60336e8006051b4380036143fbc001c5be0b4004a0807e9d002dd0818a07b5dc006e080277300964080be08008150377348158080118d11cdec80d0080038b72beec840a08001917630a0801e0801e25005b64801c114ec40060081a5a5000594806e32135000160807991001a0480840801a17121ddc80780ca62c000c0801a9318849c80140c57efd0000048010164964002a0803ee701fb18801e7c2d14003c080014b05b2b4804405c1ac001608007f700225080140663e8009c08008290079f081da01e81400a63ec2500036,
  0x15cf1400be20017800f00820d25000858823c8a56e0019621b6dc003e6c8468012a080c0b500021c814a0982b0002c98fdb800240331d0002a087d89900007c8016044c70001e41c25c0018080149f01479c800208008bd01e8c0800c08070cf00f6c8801c0801979000c3080080ccb6000225c71a400f8a911f4004008108df004cbc803608009d90e334081d6080016708007b500ac650108080021d0149d480be081005d00490880421b2f340002a66a8000582e2f9000c808012b52edcc08180437440001e71fdd4004208000b5896a80804c7a94480042080134f00be8c808a0800683005fd0801e3086dc022a080016702114080300800a6144b2e08046201e94000c0806283002124808a3e62c800081181080016080107305463c8054080050b7e897c801208002bd01b1e0806008b042900006080b03e9c80003a385e0c0330,
  0x7b7ff8000c03a4a000121f2f6c006c081aaf1001cd480120800239014400800619d5ec000ec69bc800480802da90039f8808e05ba94003808888ad0000348036080042d00f110802e0dbb94003e03716800040b607000d808002ab078b4080180583b000245e003800020803dc1000a3480be08412b50002b8805a10751400080802d8900319c80040801e8f01044c808c0821b57000c14822608003ad0212e8803808000e31f619884803e8eb8024a0800dff0019bc8098082961d00008c800a080151f06c1b08018080004708001612b6621001409b8880054176b700052080100f062fac802cb42704002808005db00627c80800258bc001ca8ae6c000cd9098c004e022038006c02664000563018f400040d43f400780801b41023d3c800210079800c608001c900b60c8052292458000e02ead400a606f90001a6,
  0x8004450334f880c232b6cc00fc1cf094004e09e3c0003408000ef010ae8801a92efb400340466bc00020564b800640802a250081f080c203110c01e0079c7c03ea620f98001608003010117cc800608016750b66a0802401a8c8001e080009508004d5017f4d0006076e30002a081e0890005c4802013404400e2080545f008778805409aef0001404f228003a219a8c00669ed9a800c8083ca1f0001a8800a23adec0012049da0003c0830d430003a88006026c3400360800139080016714d4b1003c9689e800487b0528004408010a513e320804c0800bcf0f4668801e08102f5002244801a080276b0012f88018865e6800545e6b8000c006b900002e033b940044311e0c07b6080eb9d00011081c0080011b8dfbd0804805b6e0003e082378900013c803c0c72bc001e5cd2f00006080013d592a2c8016,
  0x8001bb0812c4801a08001010e81e08040262620005a0c363c000e080081501277080700800e0905af3080180a1d000020080033d007940805408029ab046df8809a08047a500917481b2083acab0006808070110a60070e08002cf2269748068080c7070035bc801e031988001e01e254000a080c941000eb8806024a518001e03dfa4001e460d70001406042800160800c2f004fa4804e5d5700002a05b62c003807ad34009c02e18400040800e214c6d3480020479c8000408002418f7330800e2b564400160806ebd0008e880080804061005e58801609881400c2a575b8026205ed7c04ac08085d3002bfc82080800dd3001c5c8068029314001c081e41300183c80021010f0001808007db003f80805a080306700c0dc8046080011b391ec0803c07db980018082bd8000c080003d24a08080120a5abc0008080058f04d9cc803a,
  0x2b2e001780b1f300002096e54001099068400b60800107080015d09362100180eaef000580800101021780818c080016f020808800c03ac50000e1de77400405f196c00060800dbd001728801a08002950231a4800c8ae504002e0801d95001b00801a21a334001e08010bb001af08054694a180042080021d0192f480040800e95001aac80607c8504004424e7ac025e0800277074ee8827616d2fc00480918ac0022080024b006558801205be540098356b940006080608500269881a20800427a884fc802a080063d06c660803c080015b080025100eda9004a08002392ad9b480d230bc50004c082813300016880080802263006d788022043614002a02b9b0001e2da5540014480f3400580800029080010707ddb50044080007f080013903931500720837409000070803a84902400200828603000484800a4daf78001808000f10139f8802038e3e800b2,
  0x2ee654002c0801223041584800a8d20280012038fdc009608061c900f2b880b008014b10e71d8836c08000e30118908028080bd0d003d20801e076f8c001202d300002608005bf06223c807c08006170074ac80120800043288018806008012b9005e68800e080f2810057dc803a0833f890003488020029678001608003b30155ac800608003e502bc508036080059504953c806008112f90001a48018063e94005a08003b901bcc08024080032b08009e3004999005408004a91315b08056080fadf003a34800c325db40096080b4bf006da080301af1800058080cbd1001bf081fa0810ec5001ccc803602d110008e080134301055480260f37b80010060d9800565c96e4009a082068049a082db890000d4800a080990d000240802680ea6c001e0212780004081d8570001b080440800f5b0069888042087cb3500002c800408001bb080024b0180b5004208001fd0ae228800e080283100432480700802fe700588c815e,
  0xa36b80022050ff4000608099cb0020e880540a0830001e09ec0400300800d8d0bb134809608000591441c8803608007bb01b6b4809c07c7f4030e54c7b80006218e1c04609e8b5400d816208400441080dc000a08000b3022770802a0803e41002004807808027950903b4804401e59c00100ccb04007408070c70151f480b40294d4001c12699c00020806fb5005e788060300c280054828e50001e080144d27efa4801c11715c001401c3b4000a40086000082b84f0008a08002c500b78c802a04ac1804560807faf00b7d480360804c0701b9708010080295d00735080080800119281c6084141a5e880030199ee8003a081f5c10000cc8054474cb4000c037044007208009f702cdc08024080260f001fc8802609101c007008039410045fc8042080067f005b6880bc0803ae5034cf0800a0800bf59f3414800c,
  0x800d7900974c808a080001f706ac080520499d400020800c2503af78804c08003d72d1680800801d03000ea4faaf4003a08e2d8001e0801e010ab23480800800dd304ea9c80ac02e2fc008a0804a4500408081320814503000dbc82a23eaa88000c0801ce10ff140800a176b14002c08005ab0028cc802e08004691028b88014133f300022086f1c001a080024b0070a88384a8043000546acfd800240805c4b0028a0803a080264b06e9948068b861140006096143b00001080600800fb5004a5080120804fbb004f8480dc09c0fc0012205350001e100006d09edcc8048080027708b55480420801565018f00800e08022bd01f03c804808008bd001dbc8120081222f00029c817a23f1e000960800581002c9c801607e5e80110714e4800781191b8002874659800904ddc78003608966e90000fc804836c03c00262d1600003c0ca9d80060,
  0x2918d8003a081f5e300012c806e080a3b70002a880a00e1528005006b788000c0800b2d008ec0803402b1b8001a08000a3097f04804008000bf08001330c855d000e020818008239fbdc001e01a958001a16381c0010085084b00003c80f208001fd1990f0803c4b3ec800163f120c0102d58fe8036c0808b000ec35765800d00802a730006a880083f2168001e0800ac10031248112131b08019845acf80042080002f05b4ac8020326dec001840420c001c602d2400320803b1b01ab88801c0800517030b108032a04894005a0801763000c5880a2182da40006081735f00017880cc08082310004d0803c081afbf001c78806c081643f0015e080220803ca70005f4802408000e90108248036c6ac98004414a1a0004205569c006a0f3c18002608004e1bc78248082087651f0000a8816803c768022208dc3c0068,
  0x80267b002a188078080603700460880180800611110f28801a0801acf001d6c80841c0f0c006c596ccc00102fef5c0078039804018208011a5068330851c080dc270007d880283c3ee800243839400026269c8c004c298f5c00b0b23b3400420802c090501b880400824c17000108800804d27800940800445015cc0800e080091d0099c48004cfc5dc004a2100c800460800a1323df3c80fc0807bfd0106d480300f09b400380823fdb00028c8022080238f015e10802ab9a60c001e47bf20007e82d214000c02226c00085c5f94009602dd7000040800c5f6d2648803008033a30004c8803c0815b47000210809c0803a4b00055880320a83ec0048030d7c005208005510c6f60803c09e113b0000188198080035f92d858868008143e1001b38800a0877cc9000174805a080028108005a7008911001ab63e9c003608003fb4970b08012080123100109480d2,
  0x802d43045c9c81b603bc70008408001eb08001f308eed900080801253002ac880600817dfb0000b8800c080003d04b320802a07414c000a54e0b800fc08002395778c083ba09ff7d500000c80de0826d050000f08002080add1006614800c0808e010004f4800408000b507a49c800e084aa4d00007080100513300032197254002406589400a8080068301beb4802a0baee0003602008c000c1b6d5400d2080108700471880a005e4e80066081d8af00143480062c8e6000aa2c3aac00361681a00012080010d29e58c804e0d7da0006418e988012631766400660802a9d0051c080a808000f102f970821e08016ed0bafd4800a080052728d5e080080802f81000c5080ca08010af00da1c824008004c104f0ec8054ad26bc000e0db48800180984e8002408003f10d05408060080094900718081440801ab91298f880344771b000500800167019af080cc0a8aa80040,
  0x38c34000c01e00c00502a0694004c08004191576a4801e08004bd038988802401a49000a806b5e00038023990030408056890009d8812c08006651a4e1080180a49a00012113f34005c01bfac00b406af0c006002bdcc003008016cf001dfc800408006fd0071f480961198080002855e840006080610900552880162f8a9400480803d1b00240c806e079be000c408016c329af1882a0080eed5002988838a4274f4005a06db90000e080027708003fd00f7dd006c42ccdc00481f65640078093d7c002808012b5057c8480ba080247f00cac880020800241034a6c808a0800d79006c80800c091c843000028801e0772f4000a08019150027d88020080fd190002d8805a021b8400120800397083e0080ae5e19a4009a090da7f0000308042a0a10c002401bef40036080043f1f75c88032176b4c00900835e6300025c831c,
  0x8001b717e424805a03b018002a0801297003f3480121f42000048080044f17a2f08082080215b03ab9c800e1a18b0001c742ab80074210770002802136000980801c4b05ef10801656bfa4000608118cf000978801a0e3854003c0212440036080335b007f608046080007f09813c801a01a4e000c608042b50062cc83a8050eac000c08029230010cc802a22be180006088b6db000044800a080028100c97880c008015110174a8831a0800dd5001b3480ea0802f41011570805e09bafc900000c8074176b3400b8080051b01a9ac80263cd070000a081b811000a14803e08018d70ea8c0806a0a6d34001e01e150001e08018d100d104800609a3a8b000018804a0801f91004b348004060a740050a984b40016080038f08e200805408d2fdd000018809c0593a00044649898021004f80801e008009d923f708806c080580f0009a080600804ce1000fe0802e,
  0x8000350d0d4080aa9b53fc00040868a950002048012af5cc0001e0319a400024bec80003a0be13400b608008270bb66081c8080026902a85081ce0800f470586fc83c601e95800420800d3f002b04802202286000500f9080004008003f50051008164080094f00c188806a080a24300071480060802c0f008e08800c080181d001ec08030080051ba8642080180217b0002c0fe10800340278d000507465d0003021fb90014a088bfe1000034804007e8dc007e080004705d060808408003d1007e18808a0800fa70306fc80020d37c0003c080028155c238800a08003a9288ad4801408036e900cc74801608002e70283e080140419f8006a0897540126068e6803540415b0016e080402b011c4c8432084998700009080080596200042080042502dc2c8004080016f4b93cc80147272bc001208008cb01e938800a0ee23c002a080177b15d320801a,
  0x8000830484f88090080bce1000198803608043a50054b4803801a2f400040399240008080017b1f075c80d208002b308003b3013011002a7bdbec003050e04c020a022418028c146d90012c08015b5002928804e1fab2c00144943cc004e2957980016a1b8e400561f9b20000c0815e03000758801cd36f50005a0800ae714178c800c56facc0002de1f0000340809fc700574880ea1c0344003e0847f8f0000c8803c08000f12adcd0801c78edd8008411e590005c0853ccb00009880760802aeb0008ac801408010250019648036080044310eec880720804e370077bc8324122944014a08b438022808025ab001fe880b80801fa500445880b051bbd8002e080085d01eec480121d8758000e083f6950000c4803a1a7c7801344000002cdb66ac08808008a5037950801a08007790020bc806cb64eec00220800e21032a60800608006c501d4cc802a,
  0x3b0b58011e17e6bc03f20cc3e800100fbaa800547501500024aab8a8016403692000040801147004488800605d08400985afdc40024191e0400428056f001d267965c00266605e00004028788001a082112d000a0c80043395f4002a0962e8002608006cd007084801eb721800016080015d080022d0c5cf5004e021b58003c08001bb1389c0806c080003d08001670cc58900c804daf800c6083a3c30000bc80ae0800d85003ad083e40dfb2800160807e470128f480ae08001b10cbd6080600709e00278127e70008211daec00060800059046ce0803203614c005e080410b00a4408008080002b0c805080c03d5af0000a0bc5a40042033ac8000c08003f1009d8080265a151c0040080059900815480a20808b5d000270801e0800347043344803c080038b01b3e4812c045bc4008008080ab007264808e,
  0x80102503435c823a244968014a0808dad00552c8272081221100040080ee080006d3453e4801a08084ef0017908018063a400046276ad4002605ffc80054080068509cc40805804383000600803599000990800e081947d000ee4804e08187610003e8804e080006b16ee0c80f04e3884000c09991c003a020c700090080285d078bd08030081d65d0000f080901f041000c20802cad0176d482520809a8b002c08828297960c0024083c8e90000dc801e9d774000b83e74500024089b329000078802a08124b500033c8026080011908002cf017f490034d10a00004201bf2400243711b4001808001d3080024100bfad000c1cec24001e3536d0003c0800f9501cdb8800c08003590059a0800808d54ed000050803c039698005208ce13d00005480560800427926e4880340800c9d0587a0805408008dd01c3f88056d64aac00f008000c101d98480460804255005fa0802608085a3001bf4819e,
  0x8002f9aec55882461ef30c0078082acbb0001a4802631e2900018040ca000067e775c0010080132702d96c80361b47b8005c01e910016c08015650141488306726c3c00140a5e1400360258e8001202acec007208002830188b080120805455021a7c8016091680008c124cb80078080095f05dc98807803e978002e034fbc002c080b755006d6c802402743400180800dff04b9bc8012080071300369880960d468c00a808067ab0008fc808a0802a13009bf8803cc8ecd000420a61ec001825f19c004608008e9063e10805a080366100045c8018284cc400120800047080006b0542b9004a342c94000608009f721a7c8803a0800161024bac80aa081e99b0000808024081ce73000098800a08008830801e48234080a81d001d7c800e0814aa900386080420484e4000a27349800200800649056b58800a65b8b4000c085f52100005480d8,
  0x800af31b9af08172377004000e74e67000e80831b890002a0807e086befd0001a4824e080030501b0f880580f33d8018c080041b080050b00c48100420800b2d3405e480320800a8b01a2e8801808033cb0114288022148e54007a07355000480eca200100080763f0022e08060083693b000060804a3af9ac00340800ab5118e2480200806a3d00f83c80a6b3c32800a435a1300058100003dc9e460801420f0a80030076888003c0801087003ce0805e46e2c400620ca3a003700800283062700802c08039cd00b9d8806a08002bd080099b00533503cc1ea734003808481970000d4800a08011f50023b880c8081237100152880360801609000de48052080e9950067f8800801e9280028080d603000858801408b0d001ce08009550d01cc801e08006170030b88004080092f271890800c2c8a580050d00fe8003408027c5000cf0805c2000013286d488004080010d017010807208170db00108c81aa,
  0x26e170003e17ca74065e080580d000948803008004450fd72880782f8668004a100007f2642a4800406e094000c08017bf000c6c801e0823ea3000168800c08006df006c6080420801139046ecc80f2095dd5f000028802808001c9091cf880541800007bc85c081020763d400062ca1b0007e0800e2f0028bc80560807f19008f48801808f5d7900005880120801c4b0009bc801208005e70534d080b403ac7800ea08002f901bb6c804e08014710054e880ca0800269024c3c801a0801fe7032d70809a22f6a400ce080c5d700172082ac08013af00f088808a0807de9010cdc81f20800175010e508016080832100045c804e02a55800203c3448001e67a86c00dc0800a75006d448006058b480036080541900689480020b87a8000a0882ccd00002480240a3df400660801f0f163710801e217a34002658ac78001601d01c008a080d58b0005288054080014b032c4081e89e5ff00060,
  0x54ff58014201f404027c0f4614013418e4a40024080048101505c800a089ec800780e5fc80014080b875000920809608025cf003cc4802402867c001608004192f0100803c08007452433d881c80801837066c1881c235790c020a0831cf70001e08002080d9330035748006080889100067080241fc9e8007e03be0c000c03f0f4000c02fa8c001c080548f0067a480081d6fb40040082ce1500041480386ad81c0232080029300eac082b80803d3f023f7080506b5a5000040642180012088ed5100003c80860801d75002e28801c197dc000b60802bfd0104a480a608001d3185178806e085d8350001048022080132d0124c8802c02e430002a09a27c011a0801c3300dd3881020de0bc00220807e9b000cc080320687bc00048f2cd400180803f5900813c803c7b6dec00500800b4712da4480c607dc80002208001fd01f1dc8006,
  0x800b6f0bb8b4802a0800c410049808014080629b002d88800c080d3870082c0804c4ada08001e083e85d00030c844c0a14ddb0000148030080417703830c803c080096b003e0c8028069d740006082b57d000360805008028670d7c00804613f32c001808026c901644c801e17dfa8005602644c000a064458001e0dd18400120803e4101ce78800c0298500060022dd0011c0801ce10098d881fec2a584025201dac8001008013f3010c388006025e540020021fec00c6082482700014081c201f5a4002208043f101ee5880867c1dbc002808011ab03572480607cabbc00300702cc008a048be800142191c00034036e280006080a8370001d4802008007c3ca22cc80540c9cf40010cd1a54001e6bbcc800301196e8002a05bb6c001208011a50014d0803c4097b8000c0801b911caca080a808032d10024f0802c,
  0xb4b2a800040554d0005408024c5006ca88048061ab8015833de680070100002f1744688104080026503d040824c09f545b000008805e8c05bc00b0089754100002c80ca3b76a800360802d9d01968c800e08222550005b0800a044f4c002a01e16800540308a001b81162d0021c08052090003c880a0080159709a698801a080034700517c803a0801d630da97080c00645f00054080025100bfe8804a080319101cdd48042b004d0005823a8a000080800593015130803c08005f38c7508809a0800d131a6cf481440c651c003808014e700154c81de08022ed00471080242e65180002080032b028d848058094efc100000c805c08032990018ec8016894b10002008064f100257080240800fa7009d588016080669b000354803c114c240044088512700008c80c00800611d0969c81aa04176800de08b9cb100008c81e008001a30172dc80a00800dff0090248012080015d0b14f8802a,
  0x94618300000c82d0080103f125cc4822e08024f507d7a880e427cb10005408024dd001008805a03ebec001a08006fb0be52080460a20a1100000c802008054fd00094c806608153e5001078801e0804eb500092c804e020f30002a027e6c0030080015b08002950844550034082a2b10000e480e4080008908001bb179ae5006e6837b00142080120d0551348014080535d00064c805808172b70001a4800201f03000164b5484004a08000df505e50800606e59c010282bd40002e0b1eac00aa4373f000421b1f3c001008002c50080ac802c3dfe04059e0298c800aa5118bc001eb28f580030080283f00e858801e084075f000064809a3b8c6800080e83d8007653daa4002003a4fc00705a7d7c00086176e400101701e4000e0801a5120db308010086942500015080480801a7d01932080500800829003340803629f7a4000408001cd08d714801a,
  0x1dfe8002492c640001a242a8c0010d48b54004a0805a7f0170a88028080e257000408803608055ed006bf4807aaabbf8002a080283d012694802a106a00001808031ed01a350800c0801ab1013da8806408001d30800551017f71015606f0b40030080351700821480020802e33020920802a3a68d4003c0802831015d54802e023e380002080a5530001ac8096045db801de0800a1f00a5b4824c080033b00e94c83980bebc4001e7b22b800540802da9005020805a2ffdf400520bc4780054138a20000e083adc002e313e7800540f9000005ca7c918000664846c00046dc95c0032699310004c0824a87000078802c048be0003c084767500029880a808c860b000058800a28b30c006e0800bc300af48802408009fd21c520802808218570008d080541f9248007e02e26c00900800fb3219714811013afb4001c,
  0x7a2090004c080b91b001158802c080076d8a52c080048c2998000208001eb00d96c805408027e30006ec802431955c005422a84c000a11b2a80024080016700bf4080a808083dd000210802008062ad017a70800c08003fd08004eb009a5900520804d2700294c802c25354400845db3e400360444b80018426fe801000800b1100e29880080803f7d02d45880100834b83000318832021d3a8043803971801447cef50001c402798001e06d434001208022e50a5a08803c080005908000610f228100420800d3d002d8480320809221007d988024021e30003a08002099f8dfc802a059358002c0800d010084708004b6e9f80054038e80004e16380c0012080015d304a408002082701d00058c80660e41d000c008000df3cca7080b2033b04010e5beb10003224d714003a125d18005403c45002cc080ae23000668846c025e00003c,
  0x2e548003808098bf00aac8800a08009ef09ea0c802c08041110004348078855bbc00120edfc8000c080063d1cb4d080240808ad70003e880660800d2100eef4800616e490000c01cc78001e080281f07da8c801e080010f014320801e030d5400b208005c90294c0802c08004931a2b088060080c71b002608821c099a900042bb327c002e08003d7374970802c0801c4b047be880580800ed5001368801a080120d00721480de08ff8ad00002880724934a400b208035510037b0803c777348004808001f70b1f48803203d4ec001ed51a68001c049d10003801ef8000240806f110104d8805a0fdd0c01b49d6aac03f608042e300b250801808000e35fd300801801e810000802c9c0001c2660280036080d42700086480425ff95802ac080375d001ec080140266a8001e080760f00059c80060b339000fc0250a8004808002c5063ae8800c,
  0x80b0b10001a8801035a4f80138080144d11017880323e2864000611e6180034080001d080003d356a61001807449000380305c0008a4dce9c01da6e81f800ca1275e4001a080098502cdd0800a63711c00a8080006508000a74b179504c408000fb0146ec8006080191500bfa8801c565f80002608047a5002a448130093e40f00000c80240805e4500cc248014080042708007450043e500ac08047dd04137c800217f108000a08013af02a4448056081d7fd00039880406fdf0800b0080259d000ed88094084319b0000c0808c932638001608176cb0003fc80440800eb947708c8036061d480088479c88000208002bd02650c80e408d87d500004c80480805aa9020134800a09a128002602aa04000621ce90008804c4a00036737d24018007b21c01b073cecc010e0800301018c188062036c8c000a01bde000fe472894019c922a1c014a,
  0x60b0c00580801c2d02528480f6043c0800cc08000df01c92081340807a050076488214536190009e09b38d500001480400a1f83500000c806203fd1000ca0801eef0f7e3c836208836f500011880640591f0001e2e3efc0044ac780c00400800067055674802608010a3012b60800c1377f8007e080010f08001fd011fd50006114140002e080118304950c802ac894f002824e13a4004a5afad8001e03493c004008020ef0a149c80300800233006f548044114d6400280800067029fac824808030fb001eec8042080b31d000290800605ae2c001e081c5a3000268802e1a29bc00860800f0b0730c080e2080062f06f4148012081c11d000468823008023a7017e488024455a70001208006070056e48064080097117ed7c805c89ec9401a81cf37400b4080619d000f6c801408000e301c15480700801b4101fc5c800e0e2250009608050470002d4800a08ba2290000308014,
  0xac9fe0002c846d48001e080346d06ad84805e083431f0003f0804808000fb080013d166981004e099e30500000c80140881a210000348054080368b00451480340805c510298bc804e080130d2b2d5080b00227b000340ec838003c0800c5b00a410802c0800ae73420e8800408002bd706fb0800c08024d903aae8803e08001f3026fcc803008000953159d4805e08000e908001070f1bc100120803f3b002784803c08020e7000714812e080009708002e302c4890072080122b0b171c82f89bb74c003617c508003234372400944ba5b400540843e01000234803601f03800f6043af4026608048ef003f1080f039a8b0001e2179dc00483316fc00de0ab75800100803eb90209e8802a10721400500802653003a0c809a084663900018080540632580020b93e580016c101f400060802a7300246080180846f0007e080004308000fb136705002c08000610800425029955000632a890003408004690119b8804a,
  0x8028ed00219c80920802bfd000f1083d608005c90056f4801e080091d0215e8801e08000b305600480aa4c04c800a8332a68008208507f500006c800e20bca8000a0839e6b00075c800808001df05a3348030bb1e04000602c3d80006341aac00a008579fb0000b4800eb6c09000300596b00088085aa0002404b0a80018082c7730002e8802a1aca84000205513001c0b1b6100224080669b007bf885200800c110199388134067e2000040337f80008080986f0039f8803a0800095080020901ddfd000208003f51e9bf080a202440c002a040fa800400800923a30d28803c08013ed01de808018808cb0003208019810960ac800a08b3b930000488012173e8c00480813eef0004148044b773fc000acf1f98004e16f284000208378670002f880580809343000198808c0802e1903466082461cfd2c066008040bd01256c801c6409ec001e,
  0x273bc001608022310027f0804e0814b8500012c806c08007b500f86480020804c570002f8803c1fd380000c01dba80030080364d0077d8801c0800d13623d90809c0d12f8009e0801d1b0009ac80700632940044080e83d0001dc811408003e521a48c8004040fd4006603283800065d528c002a0800a210999d88006080675b0025ec800c0801b8306d34480302f601c00504faa1c074a0804c010042a081b612e254000608000ad1123288004080047f0a6f20803008004eb4f56008036082f6170000cc80080862905000194802402b79c0010082b6b1000054805408032ed01bd44800e402ef80010080329f0229c8801808025f70010f88038025bb8000c0453800064080248500e628801e8d3a7400480f4374006c0800f4f00236480aa28fb4000280202b000140863f550000c8806c0802abb00bd70808e0800db707de74808a08030bf0005408204503ce801f2,
  0xb8534c00040f68ac0002080bdcd00025080402afdb000c8080078d005680802204e894003c080020b00717c8038080245f06199c800401b30c0026080031313ba00819e06b00c001c4c95cc0050158b7c002e080013308003fd012f31000e08013ff007b7c803a040b000020080201d06974080d2089d41b0000bc82aa08009c7088e4880900803b9f0582a8805c08000bf4c9af0801206ccac005e08283000bc08000530cd078812a08091bd000504819e084ebe900010880f6022284013a3b2598007e04a584001008012291ac18480c208038ff00303880240aed40003a472884001208019db004998802c0238f0001c1ac3280008080042700bf68802a01d084000a08003375ee8a08014080349d0061e880b20f963c010e08004b12161c8800223156c029a080254f0a4b408348080052f13a75081e008018f507757080040801d89001278800608079b70045548020,
  0x68183c0006080205100b5b8800c08021e500161081fe0800fb501970c804e0801723002828800a1a7624000e080037380ee88801c080003d0e51d0c01208016690120fc80ae080031301e090801edd907c0024080236b002bd482120801c09000a288184d1e08000608832c0001e080024160114c808c0806ff70011d4806c08700a500004481e6028658023e0803e1100d6bc803e10087000941c14a8002021014800220a0740300000c80321047400016088412100003c801e08000e936f5888096c597fc00020802fcf06e10880b4cb0ec000ac102e88005a080557900165c8008080968f0009d4802a05d5900006037c94008e019f6800120800e2f12339c803608523810002888032080f5630010fc80221f80f0011a080009508003590a242d06060800a7b007d70803008000c508001cd1146310012080079d004dac800e072e90003c084a261000148800c035f80001008008f50023a08062,
  0x80017b19a7008006081dc6f001b848036130b18002439c3c00018064710005c08003ad014938807224d18404aa081e4f90003a0823408007cf024c08806608a3eb900001c83120871d050000288012080edc003408f169d00003c8012072288001a080af13005204801008049df0040748054041c7c00122bb258001e08001df0155dc8006080235100c6f08014080162511a03880040812fa3000a8080120802abb00b52c80020807b370015f8801603c1bc003c0801fd300183c80060800d5500403880120d47b4002a5de6700050080550d0005f080701769d00030085a70012e081900700194c80a8080f409005cbc820808002d7011ae481d4ae0a8c00ec0c0cdc0268b9c2ec002a080151715e0d080480316e0001a0807cd50004c48090052e7400cc080f2db00200c809a60f0c0002a0800371037b8480180806c8300084c80320810dcb0000e8800c0800b03058ac08036,
  0x1a8cc001608001c10ce0408098080972b0005308064bae718005647c3ec027a01a1180048080083f4106588036080631d0069e4800e091b5000a8081810d0026c081de080125302331c815e8e0cb8014a03114400be0801b3105c6888090035508003e080085f001ce48004080028d2b28f480200803b7b0012ac8054080127900e0448010080011508003970173f5008402be0c001408259ab0002b4805a0803c5b000c2880760800ae7024dec80c80803167000ab480b208090e9000318802cbb9690030008e5d002100801a7b0022708004c0982800480802f4d003738800608007e103078c80120813e370005e880382c9e7800ee01e89401464779b000ea08017a502419c80d802d74c01320802f4101f8f8800a08041ab0006e480127b67b000aa1feee400526b95f80024080010f0121b0801e07e39c001e0822a7500007880480800f25007f38800208047cb002f2c8022,
  0x800427008e1c80826a25e80104080006108000951414a1001e0800af1011224803a08012fd21b550801a081fd3f00101c804201f38802742ff250005403148800501daf68001c080103d001770805c023d58003c08009ef156fa0801caa368800860c9bec0012064a48001c080032900c300800805c510006a080032b073914804413cb5c00e80803481024444818e13f9a8016608007bb0039e48192080504500079880b40800593114b70809208004bd2f43f480060e9aa000120806367025d5c804c05cc34000201b9e000ae104aec01c808003130fe89480ee08010254473d8800c46b1800198094b90003c097968002408004c100891080440814f47002398801c8e2c90002008001eb5569d08222080017f01d7bc82da090635100001880540800503002f108020513950001201de9c002e50be90000e52111400b2cde3300062,
  0x48184001808405130002fc802408007554a2694802202fcd000240800049080033d1d779900200801591003788803a0800295b7daf480a20801625028ef0800c0d7b98002c100001d242b408034080036d00679880a408057af007370845010c2b000840c28a800e408005030c23208006077bc4001c080089b21e034803c33b4b4005008019ab04808c80243bd5a4002a0802f570007a88004169b60001e080630500f20480060801ead0102488054080026b59751080d80800ed100438080500802a9d00532080c0080030501be20810c08001af1b7038818e248354002808003fd008dfc83fc08001c183f4cc807e0802e19005c8880903f42180002080b7cb0004248052028620003808011d10dec708034080279d002aa88026231064004c0813301000264803651e928007201e9b400320ec8f00010135210002c0804253000968803402349000420a74cc003e1e46700012,
  0x8002390739c081ea0801f7b036b1c806c07352404620800b8900381082e80800761002a00800c08047c3031f3880541faac000380dff70002a02a004002e4f5ea00066833b8c0012082035d000450800e0800be900433c801e0800acf02ec78805a0f1b1400300801e6d0437248018452a94001c09ea5400200f7174001c08001af00a9bc80260805a11001bf8803601a5fc01200b0f3c00be10fad0008c0cfde800340932d001d608623c0030080006b83140c80d2080092f00db408078080944500de5083400801cf300c510800e083351100038c8016081ed9700007880bc24f850002a0532dc0054080adcb00099480400800577622b0c807e08005b31a56c880900800e87036eb88018080187706a4b880120803a1f000ec48026080048b0060f880480790180052094f44003001a004002a0804459003ff0801a083920900047c8160080013308001c101cc1502a8,
  0x802c3500782c805a08021d7000880801e08013d51933b4801c0809d3d0004448030341b74007808036af000ec480c6052dd00282080032b893ab480980659fc000c0804f6d00185c8022a009e0006008003770afb60800e3529dc0022080083f0b3e8080420807f610006fc802c0803d73066fdc800601f4380046094ebef0000248020080395b00cf4480228cb9380026081f7450000ac80fc080c4a50058948010747ffc0036080274d011dd8809608000d301670480da080118101ab488468080a52b00638882a609b2340024196f34003a05c100000808000b508be708034080061700d7b8802a6c4884003c01c17c002408001cd00d14c800c0770ac001e5d6a20002608000891f46cc80180803aeb02c57c8046027af8007e0ef9ac000ea3e100001208014cb1a60ec80280500c4007e08006b90983d0801e02b20c002a0800025080003bc2d301001e08008c311367c80c2,
  0x80033d0049c8800e08009c7017e048054080c96b006704802e01be2800de080002908000350714e5001808086cf002a9c815e08007bb09aa908082085da0100024c809216e428009a080f5b10014c4801458bd7c002e080153718993080da192b4400040936e400440800b7b89579c801c08000e5080047f029d5501c40801223014384801c0d0b0c001a08002d74cac0081c0d60f800258080161b00225081e201a854007c43aafc000c64bcfc0044161c74001e080007108001195d1f290006033fbc00ae0804fdb037b70816c080019107d868808ad74c54002a08000e32959b08002081495d000874800601bf800016290f1c0024082808b000114803e080654d01af90809008002c50aadd0803605876c0088080c0110005f4801407ba64002408000df01488480a2080025f0419c080b24a973c00960803775022a1080f208006550139cc81187f674c022e061bc0002c08004692c8748805a,
  0x8b12f000360800805017bdc808404595c000408021a102d39c80140df6dc001c0800133080032906882d001a0800061037e40800c080062313148880220800371153954802608029230045c8809603a66c001c081dcb700021c87ca3c61a000640bbf38001a01dd1c002808173e3000ec4801808004eb054f0c800e080033509e30880241653400042080076d003b9c8004080388f00494480720205b0001408010f30c9ad88010080317f003fa88050080042504da38801002131800e605001400ca0802755011658804e0803127038bbc80260800be92d5600800a031f44009008012fd002afc803e0802113002690803c0af388002206f99c013208001150a7eb08014c0c2f804f005e7e8022a10b3d4001008003c70819e4800c52bda4001e0c792000142e173800be08055c00f208345e300078880481579e801020808e91001d148006023a980010,
  0x80042d01f60c802a64d81800160931f11000024809c0803a3105897483b602916800540a6600023a0801e25018cd481f6bacf6001585c42b0006a08006830dbec48012080080564c8d88026095f74000408005a7cf7eb480180800d01005d548078081a4c10000fc800e48c9c800340804165058800807408214bb000118800a080062f00828c801208001e73ccba080180303300038080430700f1c08022091d0fd000024801a08001eb186128801808082810023d880c606638c00282e4c9400200f877400a06b828401b60800101251f7085be08000970956dc802608012291a519880060589f4001e02f5c0000408005dbda49d8800c04b5a0006e082ad2b00008c801e033b08000c2c4c7000340800eb9006d6880260ce64690000048024081ee170001dc8006038d980082081f415000a5c8030080413500068480440801ce10b6e54817227ce28006c0b5bc00038,
  0x8800d100005483a2080398300be80808c0803401021ec8806c0801bd106a090800a080ca7500030c8002080cf1900909880120b064400540ebfe400b459ffb400040800665968c04807eaec240001a080040f971f448016080035b036960800cd93bd8002690241c00840502fc0030506024003a0816165002b20821c080083f00fca880020ab92c000c62cf0c001c0804a8100140480480a68cc03260800cb5267988813e0808af1004c0c80240800bb7046de4802e526638001808000ef08002830183d900260801d89006a8482aa080169f1f681880140803821010a6080c6080032b15f58c801008033ad01e0cc80380800dbd003a9c803608ef6170000388004080078b0045f080300800e95018150806208004fd004a8c80168064c0001802d09000420817bd900099c80cc080010100e8748026080069d088e58807008005030053588012117bc4004e0800bf50018d8801408003fb744aa080300831a0f000080805a,
  0x800905018a50808a080002b0800175162d8d00660819acf002430804e08121cd00042c800c096e9401bc82d0dc0006080387d00fee88062080059f0061648006080022d00dd788028a2bce8007a080142f005e24803c081014b00097480820803c710045d8816a0825bfb00007c82a04567f4006a0800175374880800e70a27c00240803565043bac801608001af038d90802a68cbd400141b35e4007c08c718300009c802c09a4cc001c0806221000fb4808c36f39404b0186f1400c60a40e1d000008800a083c62f000054800c080004908000718464bd004e080127d029ca0801a0800be979f9fc801814366c000a3950b80006098694001208002331a8cf8807e0805fcf002a9c80a2080032907ba988048763b48008a02817c01ec08000fb0914f4815c08001d3080073700a5b5003008011d7080dfc803e7a0558002205a4d40008080139f00596c80fc080008908bc34804e080e6110064c080b4034b28000a,
  0x10e45000240801d2300c0d8805c08000b5524b30800c941d38000a18201c00320800f673702408006080044300c22c8052080010d00f690801408055070002a8801e08031910009ec816608006df011460806e08011452dab1c809a08114a700063087ce93fbac00020800577004d90801c0839d45000078802617867c000406dd640002091ba000361014bc0018080317f023cec803a0f681000120810be500068480020449f8000c080071f050510801c080060702fe68803e6fcac4001608003b305da508062080232900176c819cd335e400ce08001cf00ae3880540814345001cd0800a081b7db0010d48038129634008e08000fb1cec908024523308000e080025904055c8048080629b0095bc803c080021d07f5ec836008000df01c834813639dc98002c082fc93000260812c082d6730005d8803c01bb3000106145b000f611123400420800d2b15f540801225a3940006,
  0x87491d000194802e0800e4b095a008056080149f0148f48018c5ec640070023f64003c08bfa8900003c81200e781c0050d7c09c003c08023e300693480820801df5000e7082b80800f5b29be00824002238001984d2a700014080040f00d0d8800c084967b000050802a0801d690023e4802a0800fd90050a8809c0802851003bb080361755440022080b8f70079808066080013305e07480362994180044085092100004080820810c9f003384803008001fd00981c804405063c008404aca40040165cfc001a1529f8001808002234bbcf8801008000e5033e28804a8678bc004201f09000340802e7f082d288122080a805005cb485520b4b6002400e2720004008003710344a0800808926e7000070800a054dec004208077e9006be880ec13aae0005e08000b508000f109b2ed000c0800cf10021fc804a58b1e8001006a518003e0e3f7400060800ce30027708040,
  0x8022210014dc80122a7758005a0802e79000aa480ea95973000080801f75005d20801c405c48005a038d84000e08168ef0010a880480802a83004a98862a1b139c00a80238ac018008152650008ec800408010735b151480c208100a50001d8804c080046988ec008038033890005808122ad0002a08020080ce47007360801008002bd061f80801204b90c00141926ec002e0801b6b158dd8800611ca9c000e04c3700058080094f13a7008002080002f080024b0fdb8d00240809bcb007d148016080043f01747880300816897000168803c0807e67001590803c06952800540800049080017b092671005408016b5004b1880a22d9f9c023a080065b003390843a08001b70f007c8088098b26300000c821e08002e30131f08030080092f0020b0805a080c8b70006ec800cc30fdc0016084c57f00004880120800373156fe4804412643c00a2ad83d8004008000c70127f880062e730400181a9fac0008,
  0x8017c900193c819e08003ad0d5fc88004108bd0003c08534bb0001f88002080ac570001cc80161c5bb80006057e94004a0800a8b247b08800608015cd002e1c802e0849efb000060802c080d459000998806401b540003e3cc31400768235d80036080e53f0002dc80500c5fd0700000480100800d79008cc48006079aa000121f6f74003c08011e700b37c805a36b0d000080238c0001808013eb0213b0801c08082930003a881501407d8007a5cb96c008401f46c058002b494023c32b4a4001c08006a300477c80020878b11000068801c62e35000080800b9b14cd40807e0bcb840054080204d0022e4807c0a4f6400480a0c2c003c0e18f4001a023938000c693950005808003010175208014d4a7d8003c08000ad080023303020100b4b9ef88001c0307e00020080569b000fa08034080017f08004bd00bb9900440803bd7000cd0800a,
  0x802cff01f910800c7d4ad8005e53a84c003001e8f4005a2ec1b80012c1a03400145be064005a08057e500de588004100002b3339608032080236307625c80040802851003f5480060328f800061b2934006e0807f61008980804608025130111848020187d0c001c37ac1c001461c7a400280884ec300003c8048171e94002a0813c6900036080360803db500ad6480243a9734016402473400484da754002a08059f301f340834c080364f0051d8838a3c3b7c010a0712000004080004f2b231880240e03d0000e01e1e400c407fecc001408ad6b1000064808e0565c8000843a468001254a00c002408017b900a43c804e08003a1014ed080486e2be00064058068006201b6dc0046091def5000018807e0800c612e62e480e030d9ac002408025f904f75c80d8084b9130001b480a6080048102c808855a,
  0x196928000a080076117efbc8084037efc006eda6050006c080b1dd000578815606563c001c044dcc00180800d8b0134dc800e08000d308000f1659eb900280801537023f8880c2080024b01c97c80c43d80cc004808013570149c4801e0657c0005408001fd00b808806208051b90004f4820a080050b3f3bc084963fad64001a081d08f0001a0809419216800240800eb1001d7080024441fc0054080166f03932c803035c8cc00120800125016e4081a8085d8cb0000308030027a500002080041900465480060800493006680802208001f3012c9c801a0802e070032788004080004303c600801e080281b005d3c80440840c3d0001dc80a60800257012bd08054244638002008012b301502880240803373015f4080ea0a579c000414487c009208006df076b40800a19ecb400060800445007260802a0c228c008a08d5439000078801808002cf07e3a8804408836bf00008082400801db30079008618,
  0x4a1e4400420801183004cd0800a9fc5dc0014ce7a4c008408001990eeebc8076742e00002c058f2800480801d870034b880040800b6f2ca570801408173d50013488006b2ee840012080581500f7e8808408017bf08ffb080f4080ed6500262881bc080009d1d0610802a090c69300005480440801d711112d4800c19b8e4003008087dd001e0480d031a934002659b7f000880dce00004a080904100626c8010116e5c004a114c0800402cf838005a2f4dbc006e08011050023a88258080008b01cc48802e08d5dc00020800c2f0d41988036051c6400043b00dc0014082caa900037c80844ee31400ae0803b9f00f6e881ae08009f70b39dc815816aa74016e07dbd0028e08003b305d104801008039af0518f4800608009c7017c28800e0808f4b000374804c081a2450022ec803008128ff00312c80420bd3f0001e93918c004e0372480008,
  0x80005913df408006ade47c003c3deb0400d2080005308000c51bf37902fc072620010c08004e1065898809e08001df033914826e081dec10015f0823c061ee8004c080067f0140a0804a0801273000c14800608001b70175c0801e0800ab500274c80400807e01018864801204ec60000c05bc0800186c8d48002ca627c00012024f04000435ab0400060800971007f08808609c4240024080078d01237c80340801db30081cc8008080020b00f60480c008000a708004c1027185027c08009858d1f0c80160800fbb002aa8805a0800449130fec80bc7e130c003c0804453000374801008195df000174804424dd24000a05c2f800620803a5100d304800c0d5c74004c200d0c00f0080011b141f0c817413c5cc010e0800067080006b0b5c210054080085f00f798804208020ff00198c800e0800ac10128f8804e28550c0052088a39d000048847008006ad0202d8804e0d9ccc00220b24880032,
  0x801625000dd48032145280002a0800493096814801c54abb400440f63ac002a4911c8003c080007f08000a301ee61009a0800647002ba4800e5bae9000045896f800240800905576000801a0801c0918aa2c805a4af848000426379000600812121000570801a0824ecf000e24804e18e3800022080010704a10c80260834dcb000050803664631c001005ba04008a0800337118ad0803c0823c510001f880200808c53003818801e925b44002208a2623000018800e0800b9900aaa4800c066e2c005a3531d0002a02fe2402740349a4020c49de1c00d00801183069c5482f6080016f0ef3308030ce357000060800fd1322a2c801808038050005cc805a994100000c08007450436e880a2080501d0332bc80060800dbd010d1880d80356c80004106aa0000c08000b31e83b88036021b04002c0bc48c006a1697d0003c06b928003c,
  0x80e90b000984807e0801bbf116e80803c0531d80002026b9400120800be10033e0802203d5840072048678001e0a2912f00000c803e080030501b80080584570b000243859980090085b1ef0001f880680855031000158801249b48400dc0323ac0098bb6f7c03d608006653a056083440800c2502780881423f73a40012194b50008a080094f024a448032148298005a0ca05f900000480420822a89000380809a0849ced0002f4802a080009701c818800201b49c000c027fbc0004621f3c000c020a6c004409999a500001c800a2f442000020800b2d385054807c0801159019c5c803823a44c004008082c70005c4804402545c002808001f30ae2c4803815f2ec00d2080100f1facd8802204d46c001a5a04f0001605966400020804bcb000620804208086b300048480c40804ac302a9e480c8080b567004a0c82b0048f8404e0,
  0x8001cf0086dc801a08000bf0b23c08040089f40000808032ad000af080900ca610003a08275d50001748030378354002c08002cf01e70c801c08005b3026e74803e3cf6d00088081b36b0001e080fc04399800c8055b98004c08009fd007b0083205321c002ac0804adb01514880707303680032847fac00e4076204009408002f900918c800c08008bf00456c800255251800100802c87008ef8800c080090700756080ec53f618005e080d81100075c80d408033410207dc800a86481000120800c2500246c809e0633d0000a08026c300396c8036038cd000680813eef000220802a080052f0a14148078145e4c00820226c8008c0800eb1002f808028080042700cb7085ae718d0c01b4463ee400121b298800380e9008000a08000e30e19b480180c0414004a08000ef08001250842010012109a3c000c080035900cb9c80484b07b400dc,
  0x7df580018300888002001b238009001dbb800dc034aa0003c05bb7800c60800f0d02a92480320672e800a8080b93b000578806c074cf0002208183650000cc8026080046313330080a0080e3510003c08002080346900b0bc801c24cffc005011d604009a124f5000440805747007ce880300826ee70002a88066519904004e080050300e420808a08121f7001ab4806a080061708d07884aa080ca0900453c813a080146f019610806a0800b6502649c801e080b9e70004e081923d1f1c00f20bcf18001e0804b8501501480300c0ae40066083e2c700007080280494a000840800b7b0018a88032080340103fe0c8046480e2800064c020c001e07d0a000320290cc0012162fe80042081e0b30000c48060080a4b90046dc87480800aa900cc6c80144b2494002808a9be500002480360800abd004b608002c144f4001e08059f5000be08016,
  0xfc08c003a0eafd80008080082902add88024214970006c08038e3002488804808031990015f880820800737029ab48006019fc8000c080247d05da80804e864d2c000808006a1401bdc802408000c126a25c8096032f20000408004433dd898803ca52820000226f854029208000b30a2a9883ae080db8f001eb4807221b6b8002c142f60002e080d48100242480420801e070b694080bc0822dc50002788010494448001227be5c005a08769910000908042080316d0004bc805008115010001e4802e08020c5000ed0800e0804d8d001eec80fa408b4000060802e5b00413480560229e800668d48bc001603087000fe022814000608004b118c9988018088528004808008ef69bab8800407b240000808001390e4050803050857000280800095080011901fe010036080163d0014c4817608130af00087880a01b052800de081476500198c837487b92c01ae,
  0x5cf8a8007608011a50bfbbc800c0d248c0042081a62f00015080360803209073aac802a0800e8703369080380819cff000a00802808001b108003d1020df101200803d9d01ee70800e0811d31000b8c821c0804ccd00082480ac0606fc002608006f70034888274080004f080032b079b31006608004e10a319480422ec2c00020085700007252d60c000401fc14000c87ca4400140277f4003c080254f00060481fc39a3d4009c0452dc0114050f64001e1710d800080800e4b00128880100805111000498802c03f7c0000c87f2080018024bd80030082536300068880c601f5040052080313900766880c00800c9d0b0f2880e0080501b001e88802808002c50493c880385e16380024161de0000c08002d7013e688048080010f08001cd03ec090028035298005609257c012c08000bf080045d01642d0310080076100255c8006080038f173478806608164e70001bc804401ff7c0264,
  0x97d14002e55d628001828ba080024100002f23142080180862fbd00009080120805d550204cc80146671140040080a9bb00c14480360804d51000df8803c022bc0000c0818f61000348801408026270163008078080001d75b4d0800a03c12c0102080043f028ab8815e082931b0001fc820e928b60009e08009f504433c80ca080065b0184b08092080813b000e7481420881b8000803ccf80034084363300027080a80800c8301f0e0814c08a05801aa08003b91cb2848060ada22c001c9102fc00480800971043dac8044080026908003fb00b0b5003c0807f330001e4800a08598f9000228802a0801b47000d8c802410edd400121cd77800500a04b4700000880040d509000204112f0001e080086902e67c80540bb24402ca0800eef003d2880700309d800081518b8001008c0f1300001880c8080064900a08881c808004ff00c208802e0818b650003fc806c5e602c000e,
  0x1f2ed400060800989172f60805a7ba514000608037f702cc208010102840004e0809f77000714800e0234e800420801cf903589480340800095594cb4803c08003131409c4826c16374400300303ac000608dcd410000208006080085d0072ec804e0800d85006c08805408016cf1817f0803a0800e950081248356080396b02bc3081e4dcd748003c08014e71bc0f0801408231d700014880060800bc30335d48004089d9c003e080015d0b1c38802a04924c008242cba0005604958c0040083f2cb00006c802a042d20001e9f558c000e1f66d8000cdc77100040104310000e0801d53044744804604bd3802ea0710cc044a080033d03cd6080246880880034080003b09cf90808c088753b00002880a06cf6d8000c0814507000180800608037df00066c80241534ec0006080007f01e96080a808003ad0bbf5081403268f0007e08001679c7edc8030,
  0x221f78000a082c10b00021c8008080045506266c8082080092f0168c0802c0440d800060cc5695000004806ad709b802183f5ae803c4224b500044141578006a05d4d4004a0dc2e0000a08422e700006c800c080bc5d0004d480360800b29012fa880aa1931fc002a080016114bea0804610269c00780800cc7129bac804e08027c1024e8880960800e090bb53c802413002c0006080009d2ba1d8819e080033509ed84809e055ab0008a08022e50014148058272a3c000c08002d78f997c802625de48000a080130d0028d4800c0802d4d01c23c8008080166f004ffc8024080d73f00011c8042080103f000fa08040080187f053be080621631fc002e48a8c00306080007f080061702894501aa0803469007c208180080015b019f208062080084111c614802801da24001e084591d0000f080020c092dd000004804e080017506c2f08022110fdc000e08019db00bd508048080009d07fa80802a,
  0x80030500a844802a08012af2bc940801e0e7e8400605264e400b80327fc019a096da000880e14b0000e080521500ea148072389530000408017b90fb988805a080082903dd94802a1b49800012080103f0d8d448012080187100ecb8811a7cebf401c8080008b5a6aec80020812b7b000eb084ea652a94003e080f773002da08070080010f080012501f141003008002b308b560800208006b902497c8006097a86900001080361bed1c002808518cf0000848012100006b5541f08032082e59d00008c802a3f2c680082026e2c005608003f500de98803616108c00dec801a0005408073bd00267880ac08003a100b9a080547f6e4800b4080202700e910801a0802c590008848046095f10002608034bb00101c80483282dc00360d6658004008002d71485188006c2da14001a01e848002a08002ef016e74803a080874700384080980816da10006b08048080006d043900818c,
  0x80011b1b93f080500801525013d5081180801b3b05b20080c6689a3c060c0826c270000b480086d76a40018080094301cdb4806603c59000123cf73400100400d4000c08042f10031ec805a080001d092f4080260811f4b0018a4802408000fb19a7a4800a08002f900fd38800e081ed730007ac80160d449000c00878c3b000150815008016e5017df0800eb23dd400a808009ad02213c801e080158f003d18800408007cf175380801a0467bc000c080028d18e2e480be0800595007bd88026c19094002a154508002a3de8bc004020e35c01460811ff90010e883c4095db2b00003080ba080009703897c8006100006d193e30805c51d778000631acd400360801ab102ab80803a08009c7011e2c802a0800821011bf88012080680900e2a480d2d03ef0004e2b61f4000e179578001223a154000c082ce45000574800c29f71c0054091cf7100004c802e0801d530070e08026,
  0x8000e9113b2c8086319a1803a0081799f0026b882360e3fb400f40820f690007d4818808003cb033d0c8004094e9a300000c800203dec800be08002cf01e1a480620a0091700000880660800443003afc800c05e73c001e0800551007978802e08002690a3224802a080009d124788805c08000e330938080c408005d101072880ae0809c9d0035dc802a0312480042080303b00119480263d1bd8001e08011ef004a44800a0800977004fc880920ca7719000004810e081c47d000e0880460823bcd00009c87220800f29001e2880481cc828003c08e10a100001080600306500036c36dfc000a08002570238b0801208000e3023604800c0ebac400240800295063e648036083c1cf0000608014085cc9b000058803003c2a8001208012b31459b4805a08009d93aeb8080bed0377c006008631390002048042080002908000670fb041003c0800b995214a8802a0808f690018b4806c16803c008a0800cb9289338805608039eb0174a48046,
  0xd3240019008001cd1459e0803c30178800144f7500000a08061ff00b274806813d7a40018081041b00484c802e0803af3001ad0808406f2e800080805efd0095c8802274a9fc00020800161080028700b8f1001e08000a308f384801808021b3004454800a080122b0011708038080011b5cc2c0804c08027af0a1bf8810e07ae2c0072764da8005008001af9070d8801e095f3c008a04340800dc2dde0003da1225ac040608029e909f840805001f0a0000cacf0a8002a0b00fc001008007572399c4800c0806c19000744800e05b660000a080694f0202d4808c764354001e1aa05800460808c17000a5c801e027d500014074908001e0bc5e400100810dff00120c8036080045d0237c080240800a1300688880080800eed0029c88022080101f022b54806608003d76cea7880aa08020ef0047e48078080b1050002d4803602d03800280800dfd01ff98802a,
  0x146b200110080f8ff002f80804e0300a40018080061f00ca3c800602417808047b3c2000180807f5b0045708012080026b08f0748028082059f0000e48008133b5c001c0801b59077dcc801a0801777002380801c02fad80030083d64b000168802c15b870004c238728002a0973e6f000024802608000c70700a8807c0867f6f000120804e77664c005a107c100038b358e000b808000df1807b080200807597016250800a080890b00f32480384b36ec00d001ac0400480800e71099b4c802008078bf0135448034c7c884005ac584a0007803dc50003608009f516be0480360890ad9000048808c0800089029f008106080095f0029dc8062080006b16a8308118082a725000c00826c08323c30003688082129d5c00120802aeb0b9a0080360c677400080803085003c5c80240449b4000a08000530773b8801a0cdc0400c614fc4802ce08052c300fb7c8086,
  0x802225137488801610902c003007b8640008a9b2e4004e08006174f3d20801e2b1294000408005d50054cc802094f0cc00180a206400400801877003b64807e0829f93000930809c01bdf80038d0ce880034082ab0b00006080020800d3d0039a480060801fbb0055f0801208037a300764c800608002950a3fa0807208000c1019a848156159d700112510fb400bc205d6c0460087739b00009c838a064860003206779c008e08052c90023a080120bd5f40014052b2c000608136ab001258803a08024c504938c800802455400540801d4b01f3f480040514bc00420802f11000bd080300803373005c1080065bf794003c53e67400020fec1800484a84d8002839d188001e049eb400082ce264007208002930229b8806008009c76e97b8801823d9e8001e082cb1b0000f480c65c156000ca3d1d240036,
  0x40e11800240800191080023b0b8601001c30cb28000e02f98c00703ad6340006022ec0004a08062ff00171480180800335008bcc80547af7140016089bc80014973700009c080008308002770888890136080092f428de48134086084002a080041bb92b20801c080038f015738803ca747b0003608006f10161f48032080589700146086ea080a1a500cab480c60cb5c00018080357d002fb0803603cf7c00045b9b3c008a08001fd00c828803011f62800060803ebd00066c806032580c00180800b5d03b3ac804a75ea08003408069bb00195080982c18800024194b880070080538f000d9880203456b8001c080011900f1e080262a84a40082749610003208042290003c4801008046f9002dfc802408564350000b4805008039dd00b6e48034227f4c000608004ff1b6f90855e081c83500177c820a0825ebf000120821008020ef003e40800cc13b180008,
  0x1cc28002808030850007f8801e08011694e28d480120800233040b48802c19f8e0002a0804945023344801c087fc210000848012080169700b8b080120afe6c003e0800607031b5080360801241006044856a1da79002a6087e8c500007c8052080080f00c4e0801208011a700690c801810404c008c0800b655872b4800a082600f00066080840602b8001a080103d10d81c81060802f45000af880120801393047acc802a080010d0b9e20802a093ec4003608004fd8cbf20806808001398a2dd08060080a9b100419080484739c0000c6f4838003c0802eeb007b108024080132d06eeb8800408000c710bae0801a1e0d4c0028022b84003602c850004e08005510d9bfc803ebf1ed801360d71b4042c205cec00300806341005b148020080293f007c2480f4c5f52c023a02ef9801c2080475d02c3ac80620801ec10ab23080060872283000044804660dff800203b57180018,
  0x8181f70001d480ec08020c505677480d088a73c00020806241021950801e0805bb100d61c806a08000c7041a008030080071fbd9ea08006a9a21400540803637044d3c80ae089d32b00003081520547f403180803d85000f34800c309c1c001e0800269080026b007b29001008004a9019578805401fe6000965d5364003246c790000408005db016818812e0817e370019dc8070080085f00a2cc804e0801df9012cf080680821ae5000160800608023ad00148c806c36131c00824400b8001408069e30036508016080007f021ad48012080016f153f00808c080420503b13882d4080011908a540802a0800955001a4c844c08012311be1748036829ac8000408017c90059a0801a0801ce10031f48016080001d11238080c6080444500b22c800271a430000a08030c70937ec800e080065b0136c0801c085672b00004880080bc048007c4b3d800044499c18002e08084ef00090c810807631400564383a000fc,
  0x9db618001e08005db01218c80420806a7b000348801e14e9d4005c080033b0fd10c8006126e78004608057010241a4801a300c8800360800f31001a8c80ae4fad4000b20802635026a84800c078c3c00aa080049d01b5f084de080243d081c0c82b809da86300000c80a4089133f00003480160800281006270801e08034630039e4807a08004552b4020804c082a6af000378805a08075b500573c800230e5d0001e084a99b0002bc80180800a1f85df44801e3edd1800240e5a60004608000b5080025714bfa5005a080002b07a7608062b1ab9400282fde3400aa03bf68001e0800161080017500c17d004806886c0004d483ec00240800e4b37986c80900800b6f0047ac81680802c2f09995481a0080026b02be44804e86a49001b00801f39010090814a08004d504414c8174080160900244c800a0800d0101f560801a0801c8b07a36c802808346a3000414804808003b9017994800c3dd1fc007a04b340009a,
  0x3376c01f20804dd7035b6081fe0811d0d0002e4802208025b1001020803c08004b1a54db88014080136d256a0080100803cb5002760801e0218f40026080f9fd00017880acbec800003601baa400060800a93014e3880140802c1700122080480800edb311810804208010b1025acc813608019311a9220802a114a2c0048080044f1df154802a080f56b0004988050082a7910002388004456600004808005bf0586b080f008029a702da5080de67ece401f4080c7bb000df4802a080254b00cce8801208011a7226b1480d008028f7000834801e10004250066a880800800dc9011b288024614e90004c230b68003e98cb4c0058483834002a080161900de7880920f509c01b007a6d402fa080057704d2c0803a1bc7a400d42c570c000a299e50002a0804831004f8c802408043c700279c800208002b3035230800a146f6400120804d050052f8800808012af1de17880040a8c60000c,
  0x80095f071e64804c08024d90068c4803e080062b375188803c08025d900d940802e065e5c03da0808e1f009d9082f4080e0950004d8800a087c72300003c804a03e5a00028081b1000260803263005b6c803401cb6c0024107a0c00120801ff30ac3b0801e08022630138cc802408362b1000054802c080f8770015dc800a025ec0001e18f4ec000208000f10145008052080043f0094a4800cb58bac004e097308002408002690066608006080179b034d7c80b408001a30287ac803008003b301dd24804e080008361edb08030081f80d000090803c080089f03a5d880b40962c7100003080322f6f6c00060802a5f00a4c080241bed38002216ee04000e0aee68001035bf98006c0804043019ce0805008001a507de0081480800b7b09579081700546b001e40801f010013688024080003dd8c180800208012290aae4c80460b6fd0002a08000a304c34480300438b401524d670800ea,
  0x800593007fc4802e7cc4d000500800dff00247080160801ead07d334805a08026d5002fd0805a18441c00de080170903924080f603552c002a08003f50366008014080015178d5e8801208004a367a4f4800c7bf82c0016080580300ad10803208061b5006094803c0800107080025701d11d00240801efd000ebc800c08029ab00b11c8082114090003c080006d23b428807a03fb0c0052100003ddc4fa08648080031d1f62908032066b140006082ed570002e0801e04e1cc00241f85a4000a3092b8000e02747c00821c21c80020080049d010f1880220804e9500ce3480ec02c20400280c70ec00aa0ec51800120800c77008fb4801e0264c800f608002b300e5cc804c180003b07b69c8030608e2c002c0851b650000c4802818e34c000c08005bf00c57c813a0817bd9001250800c080015d0570588004080023b1311f0808a0801091011ed4805c83034400f6454d680126,
  0x798bf4004a12b788004c2128e000321aade4002a4e5bd800720417ac006ad15650000c080015d0383e8803009a3f800022761fc00463447d80020062be80012089b7c005a04f730006009c4d0013c0801349001c088260086f39b0000f8858e0d4b4c00180800fd30acab48018219c040046080292301bab08006080aa8d00456c800c44d93c0026b157e000042c47680102028974003228c030007606e5d4000e6a70a8001c20b890004e08015d731c41c80480403bc002cd95c9400100800b89102cb4802608021fb001d00801044dba00104080668900198880220802ed300ed5480320802d1f00d310803c0b152ff00000880b8080daf500064880020d763c005804614c0074987ee400a0080027785746c81bc37babc051e0a00f83000008803a0d0674005c,
  0x5ed40c005c02cb4c0064058c44004a082990001e080164f1d1484800a044400003c080d939000558800208000e90145dc804e08063770225b8805e087edc0032083a00d00005880703d2f78013435df8000de0808461001bf482fe08097b100bec880801434c8017e080007f498e64803e02179000060af2dc00d208007c9002a208016080e5a3001eb4807a1ee080006a08043b50004448066349fe0005a8d983400a4080f1070068b4805e090bb800240835b6d000060800808031f700179080c06c193000060391fc007008005f316c4c4800608024fb083ef8806e097954001011a2dc004e1b6240009808000b50347f0803a08015f70bee5480241d8c44001a08009a379412081ea0414b403d8cc2904014c06d4fc01ec20521c015047069c0022080b807006cd8801259cb4400660801fe70020288006,
  0x80006b02bc00804614e95c0036080035b00475880060801c2b025fbc80c61eec700038a25b0000cc0809f2f003758802e080074b00689480441a5dd400487d40340022080d26100021080066d386c006e080166f000ff8805a05435c010808026d501f834830c08d57ed00001c81c2a2b378000c08000590df430803a0800a8505fa8480420802d9d002d18802414d570000c07eaf800b408001010c5790809c08001c100e9888006081b0e30017c48024091974008408226270002c480ba081188100049880020308540040cc576c00560801bbf029d3880540804cfd000fd080b808000171f8fc080b602a6ac005a08014b70226a0800491675800420806011014dfc8020080742d0005bc80a207edd001780800049068a60806608043bd018d14800c08000591ea74c808c08116510023e480d002b11c019208024f502466080920800b3f2fb1ec80b80800419004d3480cc0258cc02e8,
  0x1357ac00ac0804207003ffc803605bb90012604709400140801241009be480340800c91001f2c80441b1e04000408011d70010d4800c0800fd93dd1cc800e3d7090004608150350027b480145777ec000a08028bb001d5880422fb644008c037ed4000408033790048fc805401c0440024025e6c0074080700f002dd4805497b6bc00220803c0d00b160810e3533040042081aa670000c0800c08000430fd638805065b0580022080275303bf9480a80408b4009e3d8d580040080092b003b5880240800295080044901ae51003c0800685139638804a137fd400a008004b10c729c804a8208b0014e031a64023612d67805c808002f502fce8801a09049cf00001c800a06ca5000420800751011db480140800dff1ce6d48064d6d9f4003608040eb002010804a080a5e300a64c800c0800b11036b8c802a080088302f8d0800a080297500903c804e100002b1852e08050,
  0x80184903a0b8801e08024b5002ccc80a00800101079e9c8056080023b0be730803401b978005a073a1c0002716cb0000a02dabc001e0802a4f0164a08054347118005001c4d8000c080098900a780801203d87c000c31009c00040801e070289bc804e1996e0006208088d30001f480460801aff0584d0819a08362d500008c80dc223a1c00020803ee10529a0800c8afba800469642b400bc08034e100653c801e086119b0000b881240204c0001298e47c0026080159b04f330801c0802831004f0880c0080260f00c558800208041930103fc801e05c278000a02f0c4002428e00c001aa4304800d00833433000048807408032750050c080f4080250100730880aa0800ae556848c81b005f224008218276001f41b5ba803a80800c410d6448800a02efa400140800599006694807808009c70316b480521c7178008a0804d51001a048008,
  0x865141000108809e080da770005b4803c080321d000dac80760801499005fb8807a080a13500689c80e41c399c002201a688028808011a509670880a42e05100004054ac80024080060d034f208008021e90008e080ea4300015c837a01a240015408000df0800239113fb900625728f400340800e6b051e3480800b986c00425d61d8006ab457b400ea2ed040002a080033564779c8020081c14500028c804c30911400020800b5d0029908012080a427000a24801e08012230016708018031300000a3d6794001e08001f701e1b0804208135a90005c4804a077f18006002a218002a0803091000eec805408016af0d1734813c08016e523ed94800c0803cbf0072b4808008000b308004a902fbad0066424e80001e0804ad500785c81d208000610800377062a6104b008042f104fd4080020850b930002bc802a0809ce9000188809c023b10000c8c09d8006402b6b0002608067310035248006,
  0x8036350016ec803e905f3800b837c7b801220c14cc00d621dd5803cc08006cd0dc2308014080002517ef58802a0800fa300362c806043345c00220802ab900699080e623b30400ba0800653892c1081a802394000c0080370305a0c08036080d6bd000c24805a049ce00020080065501a0e08048089efef0000b0807e9f1bbc00100e127c001e087a2190000488114080058f04b4b080080248c0000408001af3faab88026240bbc001201ba4800660810da5000c9480122635e8013cab282000380805579002ad0808208000e3044d54804a0800ab5003658831008000650456d8800c0801a171f7ca080a404dc78017a04b4fc00880508bc01d633021801f0080004f08000a3b98849002408004a30f69008008080c81d000bb080160800239013d1c8020823604001e087b47900006880a008017d50021d880020802669002b1c801c08007e171a18c809e5ea4700034,
  0x8007731b3b04803c8b27d400321e11a8007c0302d0003c080cb09000dc8800e6c052c001004e744001e3ea780001a7cd06c00a862d5140070050eec004a0b30c1700000881780800c950048a880de0b5fd401b00815c1f00101480120800fd9013d2880060ab06c00aa0838bc700021880480800b570ca468813008449800540800c110e32e0804208851b300015c805aa66ea80060081da3b001ab8801e0d46ac000e04b9d000b40c6f580042080023b3776d4803c01c174001c08666e500002481d60800679002c7881920803f650003d481680802615045de4804e080136d299b5880420502dc0028080018d02d7ec80740800a8b00260c80040807b55000c0c80cea4544800cc080ea6d000d40800ab406fc004e0800e2100f030803808303bf0000e0802e080064126e7048060347664006201dd400072284fb40028080599900153c8024,
  0x800095080015d0206c50062080011b01c07080461d09ac004a0802d3b012a30801c2d6a98003008000fb0e5f38809eb531d4002a105bf8005e14b404002603370000280803b7102e470816e754f4401880804831001edc806601ad2803820800061251ebc80d206da10002c0c1168005e080b56700132c80b6080050900b63080120800ffb003e74800408062d7008ab480240e3994000c4c0eb4003208000c70894e080640800071075a088068084c0f1000298809478e52000b0084424f0001c080ae08002230135f4802a080d1c300011080eea40424003eb614b8029aa8f23c007008064930004bc80300867dab0000b480bc0800acf00ef1481e40238bc00080800a7f00332c80b2080151f34e0f0823c08021e500264881440bafd0000408012fd0014e8800c0800371005eb080088a0e6000160801e4d001b6c8014080f88100067c800c0800373be8c2c803a03c780001e,
  0x8002a504e4dc80280800bb901ff8c80200800b9b01255c80160815d250005b88030b9f5c80084082f06500006080120801e17017e44806e080045d157a20804611bd04002c085d5ff000214801e0d3a000040080015b08001a300e581001e72a5840002080020b0143c080820803be1000a8c801801bd4400ba4772280018080068500391880ae16d964015608006b903eb2081940801bc500d978810c03072004200373e0007aa06b9400525ddc080038080003d05229880104b013800060f891c0044652dd40018080fd8500016c80641833cc00ce0813b0b0009d08010080026b009ed080440800f17001b388006146104001801f42c00520910f800328b9574001c52c7dc00982d69ac009608001df0c6fb08226093aa40284555a7c011e515280003205ec1c0040044244001a080032b051c68802e0b3f4c00fc,
  0x80107b01a25c80903b895c001816413c000201cb880054154a800004165a38001445a2700208080164f021cc082f4bab4a800560801ad7027b14806ca273cc00100800503003c0c806e0802c69001828800601f6e4002808004090052bc802c080040701798480604c032401c00b02a400360802351001308801a2171d400220800065080009755bc01006008000593dc740801a08009d9004264801208bd78003008d1e6700002880120804e190113848066086db53000028801e07c20400282f97fc00500538040028034fbc0044080b11d00bf24801002426400d8065e8c0008071eb4000c0cfae4003408013df01a76c80920803659001430802e080a075007164801a081d1110011808012506a14006a080099b001c688062080277302548c84680819e7d0001048480ddbba4002a145d60003c0909b8005808a858001a,
  0x80d873000bc08144080006108000d38014a902140800053080034714f19100ea081345d00243c810a080748d0015b8801c0954f00024398688001401eb80000a080195b08667c80ec08026c300067c8018065384003001a35c000a08022750855f080c808014e311516080b208000f108002810876cd006e080002f0800277426da101561215dc00460801da504294880b0080035b02f128801e9ed5b400160800dab5c6520803c14c6e800680802eb7001f78807c0801d3507f32086680804c0d029fb08016217c44001208042910420c0802a7a88fc0018081436f0006e4808c08045ef0004b48006080122b084a58800c0816d53000b00804c0800eb1011e9880660802b6f00af8c801e46c9e0002008019db0168208078d19770012c081b0a1001e98804208aa7a100002c801008168e3001df4800601abf8001407990000344c5ee8001e080048b0f3144805a0800035080003b0c7519001a080cf55001d2c801808000ad04d39c803c3354940328,
  0xb3d589000008802208016070071c4800608006b903f91880248088f0012c080041b22e0d8810e080103d0345b480440806a870003bc8010085876b00024c8048080166900288c800c08002a104c25480265ab0e000ac1a3778000c08001f702f3d0804a038204002e03270000e603f44c006408b37b50000548072080062b6047e880f00800ce5812e0880140b13800078a218500042080061f34426c80720ac31800642203e005a00289e000424dc1240032080016f5f2c188058080799100dde88038083d0c3000598805428f3300084428bd8001c080f6eb004b908026080050301d77c80a208075d90006a0802408009eb001df8801e080df1f001654807c0806997000444800208008e10063a080100808dd90078008062db7924009a101c5800a2080274d009b9480560800d850042b880960801ac900b5f4803c0800449008714801c01b174001a0802ba5002fd8804608069a30078e4815e,
  0x8034a5000f54819a08016d30063b88028085d71f000048802c030f800058237030013e080ebd500057c83540d0944000c08049b500222c80967aeae801f2080011b080033d033cfd001408178790000dc80040800925003894802c0a19a40016080004f08000b3158b51000e08009f500289c801e0800dab197848806408005110e7c90803608000a754d05c82b80800b2d40656c801405b124004e0800a1f2fdc5080428c9a6400660ac6c0004616d0640252080052f78b0d081a408043c70030d88042080676f000474800e100fa80024080016108001f701bda100124036cc005408877af00004c807e0a6d2990000088042080076d006ca4804626eae8001a080021d080028700e9d50028080085302916c800e416be80072080b23f000934802208002d700fe40805008015971de6a084980800fa1002a50804601ffec019a0800751003010800a0866235000024800c025314002c09f184006c08045a30037c480c67e63280120,
  0x44ec4001c0800e5d03cbac8030089216b00003c80500800bfb00440c8022661230001a65d6dc00b208345a70000d8800208008ef027d1c815636b198021a08001b1ced204802c0da12c0036087ed7f000110802e04acdc0024080015d081aec80180a3e7a700000c8024c536f4003c080071f1ed9bc805408023d50ce36480364ffae8003255186c002e03811800fe08028670045f48054080358d01847c800c05fedc0028182dcc0074080019109ff7480b8082f0a500006c8050080143b000b44803a08dd65f00003080b408001010412c8839e08001c100aad482ac07a464011a08003b90c37a080e40802a83004108801c0800503004920801208000b3064e848002031588001c080035b0081c0801a0808c7b002924801008000e90369fc8014080295d006d4c803408136c90000fc80ba0818e80078369288000c080017b3a0b60804e05f28c005c464fec00360806a7b000ce08022,
  0x8319e100005480148ea4bc009a08000a71c0fb0801a080011b080013d00d31d01fe29ac80004002430000420dad6c002608078950007908030080018d07477080ac3037080014093fc6f0000108006080a939000acc802a01a590001808020c3000c40800a0808c0b00531c80783138e400546e5e6c010a080006b027e0083d20805243000afc82d60805f470199f0800401a0880042bb547400540801615000e1c801ea73ac00048080064d0085508024081097900016880de080106925d4cc80f6080067f3b43c0802a080048b00e2a4802a0804021006eb88056080024189224c803408013f90a26fc800208026ef073300802a08009a9003de4800608008f549e260801e08001ebc1889c80cc11bab400a80807b7700061c800c1e49f4003008004e100730c801c01d13c002644d980005e057474001e69a0680024080006b0b6dc081d00814ced0000e080c002312003fa080075703a7f48020,
  0x1c66d400240800f6700d32c804e080a0610003f0801a122fe40028080c51d000624807879f584000608011ef009e70801808003fb0759008032135c1c000408090c10001d4805608016c30024e88024080c91f003020801e04865c005808a6e400a20800301d2e5b0832c08002390108e8800c98f90000100826e0000c0804e19008b088092050c7400406ae4bc003008002a5646dc4802a080fb3f0035108024d69a28000c0801319093210800808014d502480080ea08002bd01e584804cda2df40122081a57f0000d0804001cad0019a0800f4d526744800a2f45280218200768001e065b0c00180802ccf058544801c0801f9d00c15c800e0afc3a70000088012082085d000664806a08245bf000de084160f6b140132081d527000d70803a08a62a3000024800e05228000940558480066080289709b01c800809f918d00001480368281900040558a500042,
  0x804ded0083f8802408019ed03f9e081200974469000020801e08080d700028481ae0d70e800d208005150ed294807a0958af5000010806a082f7cb0004ec808c10000119ea37c80d008003b3305a2480aa08002330616d080a6080158f034be4802c082832d0007548022cae9a800201fbd5800180800bfb001408805a18c3dc002e184d8800269283f40094022e0c015e037e38003408004eb00399081e83bbf0001de087982f00015c813801cfd4008c03d0f4005408002a523cad48078080c1bd0023fc8076080fe030001388024080014b146670807202985c001208039cd0243d8802008c5480070080009d57ed188008080f2db00162880280800abdc9b3e88026080434f00c0bc809a0da32800140800827003dc0805e08065c500270c800eab3338023a0c6ff4028ca0dd9c00360876cc900009080b40ad20801d00814c3900312880e40808b0900032081860628040040,
  0x5913801e0884d68009a08002a512f03c843a8a79c0001c0438d8004808020a10518b88018531be8003812bf18003a083b195000444807e62a3d8000e0882dc0076293e2000660dff1400e408012c100468c80a808000f10197dc801a0800269090c28801008001610800265011d7900800804d59006958802a074e64001c080013704e4d4801e0829a830000608086080022d080035f016e65001208001a524cf70807c08000493bea88803808784b1000118803a3f5c04000e080070913ee1880780801f7500143880a2080bcd50021bc804e0883c0500005880e408000e301f360842608043e1041a1c80c00808dd3000acc80c4103e0c00e608033cb00488080660bad1fb000004808408099cb0007f4801e3cbe10000a08019a30087cc80723cf288000c3bc220001217d4d4001a080bbc9004c48800403f900001808706f3000030803c08003050729d880c0041c88033008259150000788008,
  0x5ce9c00102757240084087ccc100003c800e0800685002cf8807ca93500006e0800f171e2e3c80a6080040f08004eb005dd9001227d41c006e0804eb3010f8880be122ae402b80800067033aec80c20803d1b003508807602ad8c006204b868010079f1280054dbdbf0009204786c00226026580038080f60d003e78805a083dff100055480360872b75000098801e02a8e400280800133161904807a03bfd800e80800737050bc8829a08007c307e8dc802c0809f3b00cc04801c0800a63002f1c800c05130c0056080477100044080364f8d8401188df62400ec0c3057900000480de080206304e4d080180801c4b03ad60804c080232f000ca8800c08041110007b0804861dd60000e0800f6701d294814208001df03c000800cb14878002603c064003641aad000304a1bf000240801c2d001498800a08000dfaf461c801e047088007e024e7c004a,
  0x801bd7003460801c08043a50005b8801a29ed74004208007550056b0805a08235130003c480361620d0002815f6c000aa08130b700037482461019e00012322a0c0004028cec000604348800a408091bb0007a0808208003a91f538482b4087f05700009480e43b7b2c003436741c03607fd09400600978147000024804e1135080056080854f000fd4800cd2d3f4003411e1ac009c0800527302b5c803c30cf2400144cea34003608007ed028da8803a08069c50007bc801e0802f4100ef8880360801bc503e94c8006080606501ae5080800800a57cdce70807e0803b2100064480300b99b810000048084db835400a8c6c6bc000608012d10058f0802a080042d00a9c480c60811c1d001f3083ea1a320402bc08001251efce4800e08009c70045b88162311434003408079f700bbbc803e6f8ea00028313b900074080030105760880180f0818001e,
  0x8002b303ff04809a0827c2b0003a88020171fc8006408399f50006f08018080002f0510c0807a08236870008fc805a3ff3b8000c033a00001c080120d193638800c080451301f7d080a86dbd20003e07405c000a01d730006008000650cbcd0802adb8a6c0054081d873001224816e08009f7002aa8843208718c000e0815ce50017a88042ccb3540058080048b0267fc818e080040900719880ac0e2b90007a16eed4002408020ef085174802a0800c5b006380802402d87800361ad3ec00520b07d8017c079930001e04d2b4000a08033f10017a0803608015bb30d71c8032083765b00013080544837180076080041b00c6fc800c06915c015e147d58002408088610075e08052c4944c00903a248c02f4080175d0b4564832a080a529004560803008003732d8d00802008000350445c0800408026cb0055988008b594680024a2f6e00060,
  0x55e1000400800821005790803008001b1015d50800c0805e570107b880a41e167001080809e5f000bc0849e080dc610045f48018175c9c00a008122c9000fcc80060808c47006d08801808001bb00f228803608015cd002b748024082af5b00041480245db82c00ae080227300df80800c03301800145d8a40001c08000a305c4d8800e5bcb64003a0804d0f000ca880087b855800ea27212c000a0a878000122cff4c001e08000a71748a0813e025c1400f00816bcd0004d48002080010f074cc0801e326e3c04a4080191b0060ec804208e9ffb000038810c0800f4d64e2a0801e09a8b400a20406e0004e113484004e08008f503c7f880440225e0009c0800ae5177868809608068710018348078085f95f0000748042a8ccf800a80800bcf0013788052080010f038acc806e5c4428003a0800df300156c8024036b4c00380802113000c4480280802fe7000bf48008,
  0x1a81c001808071cb001bec801e0807ebb000908801001f2a80014080571300d210800608028d50087dc802208023c9007d408086080947b0002548034b410a4001e0821a8b0000f08062080050905166480e20802b6d0009a881044ac98001c00800a5700f900811a080010f09d0748036080e4550008a0800604d58c001a03c4600004080281b00154880541340100032019f4c002a05ed080036082ece50004dc807208002f974a1d8805208008050038f4806208010a50fe0008370080138110866080aa08000ad019fcc801e083044f000070801807d920002e080041b012aec805483280c00d8adaabc0020080463300e54c801c080085d00392480560801b731a02d8801008067270009d8805408000893d614080ec080efad000ed880ae072644001e08007790022d08022082512100014480320ac538027c0e99b0009c08013f9000c08803401e93000240800bcb3b23c8803e0804d83002e54801e,
  0x80183700305c807c08004810fc5dc8008a8b26c00121743280004144f0000748da0180078080032901619880840800bcb0027a08070080005308000950af5c101f808078e5000f308014081e3b90005d880700800b11005988801e08005170d5f84801e080040948bf70805c0804337001f4880c69d06fc001227cf3801bc080006508001010aaa1101b40801a4d08ebd8817c401650015a080f69b0024b480900801471000f0c800c0275c4000825b33400543bc44c003a3ff22800140801d7b0048d0800406dd280038230fc8004008000351580e8809618783c008008077ad0008e480120800b6502762880a0080743f0057a8802c0487d0008a08009a90cd624804e81614001ba0800a63001d34810a6c8dc8009a08005ad003d5c81680993b400f0025c440140094aa402f808bd7c00560800dc7001318805208001750aa514801e0290b8000808000fb01b0b88042,
  0xa6e740022c2f7000026080101f0178f4817a25984000de080085d032b54802208001b7010d4080860800647012454804c08044ab0020dc801e03f5a0003808a1b33000050801c02d0a800480801549004b788098080c349005948806408000472deeb08050097022700001084c21a703400ac44b47c0044095e7cd000014807c27c7a4007808001a30136d480181b756c000c0594840008c6a79c005408002e300e93c802a198670004c03ff48002a1f790400c606790802600f46b8000c08000bf0c81e08046088b6c008a0801835016680802c055a68001608172bb0018b4801a08004cd003868806401b300002c0d3bc8002e0828f1f000474802c036154002208822010000308362089cc55000094819e0229d0003408002777f71788002080a58b00118c80b208000830203a080a8080155f0014d080b42d5bf800420801597000abc8038,
  0x800b9b08eed884b2080b0fb0039a48064d1d1a401b208733db000098801608000830574a480500804a4101f48c807003570c000604a430000eb2d8cc001c0800049080006b19878d401409950c000a270420005008001cf0c31408030cc8ea0002e08163610003e482de09cf380028029b9801280807b4f010058806008b34dd0000288054076f4000060800d1300a56480b208001330c7b90806808003a102428080300804453000be08022cefc640062080eab9002f3880240800b110d31b082e0081badb000f9080782977e00014084908005a0495a4005808009892a3ffc806c08079b10039e48066080f595000bd080c008012bf009810804208012470047f480de08c49b100003080da0801933009c7c80162655f000fc309fd800627f8f2c02108702440040086938b000084800e081ea450007788018024278004c47a4b000b0c7397000221804a40014,
  0xf57d800500813e0d0003b8807c080006d084b1080085c00800090080085d004460807606a04400243f3ec4003e67a390001e08000e301b38c8040111324001ed51c080006645b0400e02c5184004e078c70001cc6f04800360f28a40006081534d0005a0805a080009501f3ec80e008003012f437c803a03b958000c0803e0f03aaa0801811a51000420800e955a82d48050082093f00130480c414571c003601fff800380800a9f005398801c8c913005ba2dbe9c00220800c8932e8188020080019100be7880a80803a4b001678805e0801e0b0024b4800c0801b0500b9ac80304bfa74004476dedc006408352c0020475a8c00580800c1108c9c48062080022d028090817408bd9cb00002880a808000890481a88024083a889000470803a08123cb0002f48020081181f00234480100822dc500012c80a2080dbeb000c7880c02dc1f80030,
  0x240944001e08be38002e080016f05123480145a240400e8c4ddfc03a40804ce1042c1c80f6080050b9aebb0803008014cb07fa9081862db6ec0168080298f000e2c80160803e81009b28806637fe6c0198490b9c000c080017f00b06480840458c40008051224004612e130001e450444002a080154100d2c08008022130005a0af93c004e08012fd011da080340800925159eb8802a01fc2c001e04c4e80024081638b0005a080fe06a6dc01a2657ea001c4080220902756880be06cec400aa08003371c3328803a080130721992480422600d000200823939000230801c08003dfcaabc880020855e3500006480787045f4000402d4d4013402ef4c0060021a6c039a08000f108001c12001c100c8080051b05159080040a25b800240802f4d0871e0804e0938671000024814008017bf002054831808011ab003b2480043834e40072,
  0x801cb500500080300800925098d20802a02c68c00402c067c003c08001e708002ef05c0350074081a42b000244800401c20c0062083541f00056080e8085e9000780800b1104a5e0808ade207c018208075890091a8801607cd94000ec8ee8000d808dab2d000050806c10e8d8002a0801aa70bd0c48046080004941caa880120801ecb001bb480540a9f8d500000c80a8afc1ac01763e2850040008a97ff00003080e0080549d004f908024158cf8002e085f431000054800608014d52257e0806e1668f4003408000ef0df83c80b40809c5f000264801e08000c7080011b107089001208021850048e480142c225c000a080539f008958805c081090d000ee080d840c9700004023b080062080046905ee5c81560801b25171db881d8080074515688880ae036bac00b48ba6f4000202cb00002a0807dbf002b4c801c0800de700c6fc800e0819c37001048803008004450052d880820803ee1000e1c8020,
  0x740d18001e7d0d6c006208009d9045f38801810cd98012601e29c026e0806e9f00ce4081161e5534000a081538b0003008024b6ce6800060800d210f22ec803e0806295007b50804608104530008c484d00fa8a4005e14c988000c080010f00dc508012d5468c00b012c1dc000608000e56c0b6080120801b9d01235c807e08017ff1be980802808786a1000090801808003b30bfa008084340e18000e082856d000c8c8018080bb6d00298c80480801a23003d5481ce0810e77001d8080940804ec10018d880540666f0008c0803dc1000c3880fad0b264006208133730003e08016082cfcf00050480560800d3f001658836408001eb9fb34081b801b550000408003d701afe8800801af68001c01db80003e16860401363f98280198ae6f4800200809581000ed880fc0808747002090801e91333c003a080015b0ade80802001b34000300800a570213e080f0,
  0x3f9d800120858cc006c6f3cfc000c0d6f7400120472e0010804c350007a20165c001021a494000808004450208e4807e219dd000fa4c0b84010a080817d0015b8806425a760042e08023ef0190b480be08010931e27d8802008154ed0004a8808e0805d470165cc80320800aab01ef38801c0802aeb00a77080628e7efc01023bddb800706aab08002c080b9b7002290803a0d85dc0024080088300633c801851aaac004e0805c7d02a73880e6081ff010001cc80403a48d4006e01a2a000d208369590000f4803003e20c000a0800a750176b8806c7ee55000a80800b6f00c5a0800e083b135000194802e08a2e80162081d9330002048116088a307000028834c08000c108003e505c2e100620800185080040700ce5d00780800bdd002e0c80d02caeac000e189df0001008005a7055b908096080844f0003fc800293e3e000060805d790121b4805e,
  0x80160f082858800a08007f7008604801408023950016548054032584004c08002b30fab9c80142970a40024080acd9000f8c805e080008b08000a714ee3100080801b410054e0800c08123d90001788046080023305c75481a4080006508000718acd750030b600ac003e08008e100a40880720304240010081cab3000ad4803c0800ac100204c8050b882cc004208023530023c88120021f8800600fd4d8004648ad4c005607e2c0001c5aee38000e08003ad010ffc800c999c1c0010080943f000dd4802a08000530acfe0800602f85c002008003b303ba4c802a11704000700860a0006808008a5087ef0803cca818802f8181ea800f2023e4c00720a246000f608912eb00008c80ea08001a50fc1a08058080ac9d0003f0800608638ef0000848296080307d002ff8812005e7980006624fa400100803d7b0247d48012083ebeb000108806008018f500b1d8809232cb340016,
  0x8000c7080028710ba310070080041b0b73f0800608a072d000024802c0804847006d6c80162de760003c08003a1133cf880240813ba9003de0806e080033d01106c800a03c2d00012449dfc00665ed1c000d20803ed702e02c803e080c1450002e080100801b3710b180801ad936c400d608001758e8360800c08e878003008063d900b20880840cd6e000aa0802cef001324806427144c00625bb8c000182374100010080037105661081a002e43002a4080003504d508812608216490000fc80500803833025a5c80be080007f02ac0080bc08b6fe70000588034049620000e080016f080070900f01d00a20802bf30008c08022141dd400360825b290001b080147dc18800721b5aec001001d244020a0800b65acca10800c080169f0112c880480808f4b00aea88032080293f0012bc801e08004c106528880180800647388598803c0802d4d009220800a742a94000e0fd870008808004a90b96a08344,
  0x8a04db00009480126c434000280800d79553fb0807a0800949001cc480040800265c428ac802422f1f4000ecdeb900054080020935508880240808f5300022080540bda2800120808af1000e9c808208014b709b730803c08001af057468805408cf6490000308056080050b1a2dcc81240aa8e7300000c80020809815001a98804c100009d4ced20805c6a2388021c0801da50026f0802e02bdc403440800c2500147481e6021700001e0827be300067c801202126000280881700054080048102f89880de0fd65c006008040a9004524804e1270b00068080045d00454080880827a990001b0805c08044ad051f68800a08002c50066e4803c07abd400120db1380032081b3b3000634802208008e19ecca080d203141c009c080062b00536480244ebf04002699e87000f60804a3900b23c82ee08001a301098880661e2f4400be0800773002b2080e607880c00de0804fd901acf880e4,
  0x8023f9008b388026aff90c005a08016f90015c880040502e00042020f7c006e02f18001b008010251cd86080540803c0102d1e88082080092b01a9f4829a080010f4ac040803c48ea18000c08000c501fad080441000007c55738801edcf3ac001e058ed000300a0ade5000010800408005e7003d08804208010030055d4804202e140000e080e36900040480188d3c44000c081ddd70000c4808a02d47800700bf8c8036608009434aa8f481b60800277162390806276c8d4000a0803b9b0016f880b40674d0007815798000e408001190375a8816e08023510007d48008077954003c0800c91035044801c0a440c000e0800cb91de900803cca9c780012080009508002a1034925001e038e18007610d40c0014080230901e94c80167ac2f8004408000b508000ef01e82100a82ae7100024090b18002224029404c808171b900017480b00802ec30006bc80d8,
  0x80089f0051cc80180807efb00096c80060801ecb0061f8805c358940001208263330000dc803c07cdbc00340813297004134833e05d4c0003a080201d02ff1c80b423166c00182105dc0018029f64002009e4aa5000014802a1ed630002408025bd0082b8803418000072bc8c0806e08049b50020bc802a08000c1024350802e083701b00011480560c3148001004eb88001808002dd0053b8807e6d941c00321067d80040080028703736880fe0800f5b01ddac838e0800a7509a5c08038080025700d4b0800a0efe8c001e068e8000aa081097f0052dc82ee08001370800463026db100d620c2bc00c03ea1d40002080009d080028701de61004202f44c005208005fb0052f880124c8414000e08003f51fc478800c08027a708b3a0801c0807b1d001368801e08001d347dda4800c0aa3fdf00000c805a148aa000b0028f0004e434927800320800c5b06460c80601a37340016,
  0x800515007620803c080006b08000c10254b9000e0803653073c64802208006f1007398801e08016db23e2fc801a020e78001c0919200012080157f03816c805401debc009e08000e308000f11e92f9022e081bc7300017c81da0829ed50006c8802249d2a40024056664045c01c50c0120080074f0820ec801a080067f01b8b080400803a31008cd080860805f35002c2c800ab3fdf000560801e07000fec800c08001392ad21c80120800f1705b0e8804008001df98ba5880080257d80066080110500551c801c0800c410312cc80840c354c010a0803d1f01059883300804a1d000808806c0c27a000284482f0003e080f8d1002fec801c081c1870010ec80080a927c00820805f0900133880543ecb2000a82bac70001e080be1500018c8078082fb1f000594803c6be8cc006e0e98d002da30eab40050020dc40006a06010006a4795740092080ca73002008803ca111c00046,
  0x267280054049730006a08212e70008348026080048b05e4308064080089f53404880020cee3c004801d96c001c08031670029f4803208013690e33788096080052706faf480043522cc007492dd1c006c0333f4014208009d908fe8080c6b4d3d4015808029ab00344c817e01c30801d40806b570062a0821c08016070033a8810a0df74400823794d00092080cc91000464801831e2d4006a039a380014080002b4ea000800401aad8001ab44f04001e1505980030080b31d000748806a0800c6d005afc80388711fc002406efb40072191938002e6d4034003608001df019a10803608006171c07ac805603fa2802980b9718003e08003cb0798ec82ca43a5480090080c1970006e8802a07423400280748ec012208008f9003250807608035d50004a48014082d40f00061c800403711c006c026d54001e,
  0x80003b08003a10c64c1002a303f2c00f00926c6b000014802801e74400d406c73401f6022e780036080015b0964bc803c03b79c006009a134000e080024b2dae98803408002952c7900801208029e906d92c816459d4b4027a0800449012c608048084b7001ec080329900145880ec080013301756080040e3388000c08008ad1038c0806c080a64b0024a8802a08001cf00cb04805038be74001c0801499008934804408006490204f4801608099850007c8801408043690049a0811a0801237003974804e63cd90008e3ab06c001e08016bd0eb038801808000b32cc17880181bc25800024c3ad400103b775c006e08001f346ee48806605a89c022c09f182700000c81800801c19070d7c832a080065b1661a080fc0800377009048802c0d68700042080205f00293c80a02c5404003c02e4340008081f16f00164c800c03ce14001c02b0ec0096080012500e2c88008,
  0x80a1ab000a70802808001eb05d8a0805008040b7001d0080240800e3b347948805a030ee400ae080b839004898801e097384007636dc80007808084950117f0806c080580300d368833e201b74024c080026b2c29948004080835100123c803008002c501c7648078cc7f2c003e080327b0006708010750ff00024a4950800620806c5500101c800c53046400f0082ad1f0000ec80be025c50002424bf58007a080501b00bdac8100080089b023d3c81bc0803c01004284800208065ad0057c88030035a38002a15913c017808001c900cc9c803c0836287000294802a410cb800d8080051500adb883cc6fc84000e00800b510052008006085b8c10000648034080033b0b37e480620538b800300866bc90001788006080fa3f0031dc804208000895f7e6880520800347004f2c80320803fe9000f10803070049000780805deb000280808208003df080082100558d004e0818a0000e080377500079c8042,
  0x8df870001408070ff0079a8804c0800611c5f67080120809fe500c39c802c17086c004c0804e5f02145c80560801b25002050806008002510117b080d68b7ae4015e0644f802a41ff68000f8080a5c10004d080ca4b6e64000c2b020c001408089b9001d2c80642ed6f4003e0cd748001e02ee740006692170003a3a829400680808a5b0003f48028183174006e0810b550004c080a634ebf401680800377c1ecb480a402e18c002435170c00540803c43004264803c0804b6d00092c8052087af65000030801e0800d4f00123c806e080e17f006c888054098a5af000010857408012790767b88078152478004418e330005208000e308000fb098fad000eba3a30000c0800cb904e458800a01ce6c0002080235900e140802408030d70090c8800a0f3dd4002a30a6b0004a2b4d74004678c5700014dda2c8004c080010d02463080e0,
  0x19ea18002a35e51400e208001eb8e3d70803202092c006c080a41d000ebc800a08013df026820803201cf6c000c7ff3dc00040800b11029a24801a08006c504b208803a03498c001a080009710b500801cde20b800b4080062f011fa08060081522d000120800608360430001bc801a080161b1497e08030080042d086200803c080003b481d7880707a1318009e2bfb640192250af801ae080062314ed1c80080803e23005fec80100ae3fc00608c580c004808012af0046d4806e0800ed102ad9080600801795002470808e038e8c0080194e04013c200664000ea4ea600100060a2002cc08009ef00c2d880ac616950005c05648800221719b40060548fdc0132228b7000120819f51001f8c804a1fe8f800ca0c61bc00260a12a8002e08033c100978c8042080015b08001bb09d7b9004a08008c34f51e4819008007cf004ddc80ba,
  0xe68c4004008007c00180b06ac00240c0dd4001a08004bd006358802808007cf06877880440803daf000d3080280800b65a5aa40807408000a70619a8801e0496fc003401af0400320804553000370805208217f100009c800208028030a18788024095920002208001cfa6434c800e089180003c1c371802621fd37c04e6a75188017c08027ef018b80801c0800dab1ad3a8802c080cf9b0007f0802e0800e2100558c8062212570000621ebb400060811171000938805a2fd104002a080269b0adad0801e98e21c004608001cf0314b8800234ccac000a0f91b0005035b730001c0805d650111d8807e11a4ec003802b4d40006080160f0b158080280800d0f166c508018075600000e2fc804001821206c007827b0ec001657fa9800921aa16c008e5aeb0806c0083d223000528816a186c14001e,
  0x5979003c80853ae50001008624182e78002202793c000e495928000c0801a2106bbc0800c0802737001f788028460548003c08000a701b6608020652ee0001e08016ed00115480040aa05b900000c8048080161305ab04805a0820f09000078802a0800059038ab4802401cb3c0006074430000808017a5149ea08010080017b019ec0800c028de800c6080003b0bc334801e3ca0e000900fb6400014080079f016588804608029ed009f3c80120800161080019109c1f9002c080f91d002c5080103cbe500012082b0bd00045c801e080ec7b000210800602da440056090871f00002880ea08011f500b17c847e3079c800328d641c0400cff744000208003fb04a560800a08002f5020bd4801e080032b6fff90803e2abc8400247760cc00640c779400ba086a4170001b0801430aaf8000406006000c8080279d06fdf0800c7feec80046080057703429c802c,
  0x803c0d002874800257535001f608000b3080011901e95502dc037aac023472d35c00182275d4001217f07000140bf6a8000c08011690b41d0803c03a5f8001c080013901fc20806806e4d00018033b20005204aa2400146595b4004808025bd0675f48006080247901adc8806a332814004a068090002889ff40005008005b3003460805e0803bad001cec803008004d5007b84852a061bb00238124bc0024e08164710010f480120800c11001a008034087f780026632f440010080040709620480082223f4001c23f604001408339e30008fc8004080d4330009e4800e318338000c080011b0359808034034ea80066080204d014484801a042fb8007c08003cb00a1a08006080079f008d54800c041f94000c0801df90020dc801e0800c7701de6880800804f1900d8e8807023dc18003c0800f5b03711080180672600048,
  0x1348a4008c0801733086164801802ecc4000a08008e1313f6880360800be1001ac480360802203018f30801e080775f0163748024080060d7fca34804a776dc8000a0800fad001bfc80240641dc002009606df000014806c28bbfc0034080438d0016bc80a4049474008a04bac00006080124101abb48048521d0400220807ead00072080720809e870002ac804a0833f6b000388801c196d1001160808bd9000214815a080059302031081ac0b19a81000008840ebdd77401621c479800120800c6d18247480340801a5100f3548074080002f08005ab071fd5009617dfb800044d86500006696a2c000c08013f3001bcc80320806d4f003c58804c08028d5012f90803601fe6c0008080013900cf1c802a0803e1d0023808010051c60000c416ce8005a0800b9b0317f4805008016a9015d9c81f808689d700005c813618a488001e080677901221c803601f410000e0805341002c148010,
  0x4df6c0004071874002c7c9c94004608b550700001880b4080013d017130808408002f90080e8809608010c901863c800e080035b08003710100c10024459ea8007c4c9980000608022390e78c4800232b99000060b28dc0052080003b168b408002a0a38c0046080151f0a5f90800c081106b004bd8837863a368000c0592b0001e0ecba400546c71c400f20800745065158817a0803b89001a0c8046271c9800c00a5ac8002c1f56100042080141b03efe4805a08005bf3aa9f8806c0b9f200010080f4c3005c408008b2de70000c390c28000608000ef08006f101ee25004008004250062dc801208009ad0c24a88084416160003203de2c018a40f45800360800b0300285c874454c084001a08017d50e22408072492cec0012087ea69000028803a108c3c00320800aab001a2080101b21c0000608004430137f480140b291c0064,
  0x80c5c3005a648018080026504c804802e080085d0e11e0802c1056c800540801d69002720800c144d58007208306cb0007dc805808083d500446480060800949003eb880245dada000381cfb1000788fbd80003a89697c01ee05bfd0013c0803b5300514883b6a7543c007e721bd000fa0800bb905dc8481be0483a000160801db31021d480740ad11c001801fda4000a080006b0372d880020c9434006c080165501c6ac801c0803ae1021bc480260536f8000408018c7027de080480e6bb0000e0800e6b00af94801e2dd618000a08068e1021e6481320800ab508fdc0801e226c74001808002dd0281ac80ae0926e8002a080157f2d045c807e0560b8003606477c0014081c8fd0003748024080003bcd1e648046080042d2e7340806203592c062208001d307b0a880ec045820004208007e110016c80160811d25000ed080080801af302a260801e,
  0x80015d03ab9c8078081c463001e3c80a28342a000960805e1b00320480140d2fd4002a14e778033c0802be7002540800c0800eb7011c48800408009a30047a0800e0209bc0006080227300ea68801008001331787b88042080260b0006cc8050084231700017c804e080038b1c1848807c333ea00048046a1001a008d1b0300005081f22c4db400340806f1f009f24801e089c99d00007880185977f800ba02da8c0048080018d35595c80260802fcf00a2f880e4083733700080080460227c4000201b8f0007031ea500006490cec002001d2f4002a147cd00034b82618002c0a601000340542b804580860d390000e8827408075d90006908030080015108001df105871005a23a6b4002a08018551cf368806e08007510147bc803428bd44003201e920008408033730040a880d601c8fc016411a9c400100b39ac007808bb01f00003c8014,
  0x800c6105e7dc80a80802e0100cc3c80ce0803a1f001dc8804208021730007f4827a0533a0005608000df029654804004c4c4001e036198007e0e465400360802da90017d0806008155e30001b0811408002a50576488020c4b2780006122c54005408001f70178dc803a08002c5080340801408006df05fb18801203c68c000c0b705c008a0801ba71023088246033dc401420da4d8005008039a7001ca880a02e3ae8003008020b9003f48803c06b580008608000d308008dd01234d01a80804ac3003f5481a0080092b02116c8006c8403800700801d990726a8800c2a126000420800b2d001c5c80c60798f000c808182c9001b4080b40802ce3027a28800abece3c002c080605f0026bc8052080078d00e14882482719a8004224c35c0058093d2c005a921390008010000172f35f0803608091bd0009ac818a0815fcb000bd0800208009c76a16fc80c0082823d0000ec801c,
  0x8a61c000606fd10000c080157d0650a88088080148d00bd78801421c040000408409ab00004880440803275057a3080547f955800040862879000180800e08000c50286c480d80800fad001a7480a0098a14500000c83120802ba30b27d080500dc5d000220802db30468b4801a08069b3007d38802202c4b40018031dc4005008178c30008bc80482d0c5c004e082a99b0001a8803a0806d99003ffc80c208005e70c4c0080fa027da404a60800acf50dc40807e08013d9008aac804e2330d8000c0c193000040806ca90008288036080e5210008948018291aa4001a093838005a0271cc002416e4f4002e080007f045060805008035810051408012080999b00037c802e080003d0929408018080838f0056d0803c9218e8000e0830f230000ac804c080022307449c800c6adfc400680800fbb047894800a08002332b9338804e08d42c032608001337da88080220f8b8c00fc,
  0x8065e301715c801e064900004208011f5015f2c8052080051b1a09b880800b29a8000c08000fb013e4080160805aa100ad4c804208001c10d8270808a08001370800397045cfd0002c9b9680082080cb290006cc804414f26401060aafa002780800a63009d1080ca08027c1000fe482d8080217d002d1c800605a2600016080044f0a1f04803066ec94003e08009710926a88046a62ffc006808dcddb00007481480800c9d01a13c801e038cd0004408012370085e8802808000b5080015b017959000e080172315b654823408005b389e684800a0800ffd094f8080185e761000ba1f266c007e080005308000a3041761033e080033d08ee64806a080ab4d004bf080860fbe840022060840002a080058f020ae4805c08005a700f34c80a6040248012e080028300b0548048080ee4f000364801e080215901a0c080ac10d11800440d8ca003dc08425e90000788054106c8000085f5390000a080aa150030248020,
  0x80006185dd9c806c08175db00018c805c0802d070b35c48030081c97f00103c800a1890a800140807edf002110802a0802c8100051480222bfd58003008073e7000408800807c3a8003c08001c97679b081c608018df007d7c80320800335005cc080d208000e902c8cc80120bf27800844e215004720716dc000c123e04001eb02b780012075b7c0014080025109ec5c80c40805c7d00de3c803c733cbc00f208005a7064ac8801602a65400560801a9312b39080100804bd900189080360a77cc008c1c3a84000c080a0570005b480580801183039204803208004c103b3608006085b77d000254801008023830030fc806201bd30006408002950263888018076128005622b14c012608002ef00958081f6cbe82403ce08044a5000718803c080166903f38080040800a210edb88806208000a703faac803a02dcc000360808b2100d3d480600800985003d8c807a440b600072,
  0x5dac800026a7731c05e62ecbd8000c0817b87002070800c08001b749f758815e0800119113fd4801e08000970895c0804e080323501681c807e210ba8005e035b140044080036d005fb481b60802e6f0527c880460800071356d9c8048,
]

theorem S0 : RSFrame.seg 52999642000000 52999642997572 0x410400000114500114044154145000455450014515104105104041151004010044105004505045000145511000401544010110105104044011450500104504150141100014054150415005544514105540104451144044104401001050104400504511100151144004414040101105104050454155004505055410100014504540004114550004055104105115400055044104105005011444015014101005404100500505054154155105405005440114400104505110051540104004554041010515514414551555515514114114154515455454514515514154144115515114555114154555504504514554515514515554554554154155115455555515545514555154155555555555555515515515555545555555555155555505555555554545555555555155555555555555145145554555515555555555554554555555555555555555555555555555155555555555555145555155555515555555555555555555515555554554555555545555555555515545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999641991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999642000000 52999643000000 52999642997572 0x410400000114500114044154145000455450014515104105104041151004010044105004505045000145511000401544010110105104044011450500104504150141100014054150415005544514105540104451144044104401001050104400504511100151144004414040101105104050454155004505055410100014504540004114550004055104105115400055044104105005011444015014101005404100500505054154155105405005440114400104505110051540104004554041010515514414551555515514114114154515455454514515514154144115515114555114154555504504514554515514515554554554154155115455555515545514555154155555555555555515515515555545555555555155555505555555554545555555555155555555555555145145554555515555555555554554555555555555555555555555555555155555555555555145555155555515555555555555555555515555554554555555545555555555515545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999642 * 1000000 ≤ n → n < 52999643 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999642000000 52999641991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999642 <= b) (hhi : b < 52999643) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999642 52999643 RSData.cov b hb hlo hhi
