-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065427
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:54.644478+00:00
-- url     : https://prove2.me/submissions/2faf35c3-a611-4e6e-a74a-e4944024d60a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065427. Every even n in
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
  0xb9b5c005608ba799000028801e0800bc3003b9c80040819331000b948044103a3c00820802875000fa88050da721800240800f530091608010080202d011400803827aab000360801a1704970c803a08046cf0064b08012074694000c06b31c00840582e4013403a724001c0429b40008048e0c004608054e90042f0800208046270059ec808e08001cf080042d026b5100440241580046080594b0016bc80e008068570041cc870c080083f022cd4801eb88678009c0800c0b33cd50803011dbd0004e08009a90172148002080d7b10001d080067dcb7c00160800e2f198e58803004c5780074036910004209db5e3000014803008079b7000d9c800a0800b47007ea8800e08064ab0061ac8028080099b17546480440475cc008209f24000022808ec0078b6665c001e080bf87000470809408065f300043880080800fb32854588034080035f4ee850805c0cbaf81620,
  0x8190d30012dc80280802947007e3c802c080028d766684802e019a7001a40800bcb106a2880060239940050039b2401a408015c1015ae4804e0801069009c2880a80af7f801c608021490054cc80f608042cb0458d0800813bb60002844feb00020080011b07d05080400802d4904a2b0804e21a29c00a878bff4000201c4e0007608057d3021174801433fe3c00160800097606a20808408000c10a771881040800b15004990830607352c027a2dddd0000604af340066080096b004038807202631c00920800fa34208b08078080187f066940800a080113905fab4800c0802263008ae4809208003298db75080784ec68000ca04545c003208066cd006428800406678000ce080cbd70024048030078a7c001e0491780054048ce0004608007cd086e2c80320343300010092850003244293406d2080016f031378807c0e17b00006,
  0x9786a5000024807a08009710076a0803604c63c00100800e09003dd480740809881003fac8066080110509b7a08052080afcf0005f4808c0df744001e0803c4f000d5880f40800107052ec080e0037180037208198710005ec800408000e508004a3019ac50002080025f080026b00b27100900800c31001d908018080026511c54080700800dc924bee0803c0800139c1e19881e80855f61000188801e081831100011c800c08000c7025f94800a080080500e3d0801e08033730008ac800808000f14b460c802e0811e57001c0880124ee31c02d608aac230000488090021b2800500555e801362b341c02d00428dc002408ad3e30000548002056c20004e084aed3000044806608000a3a22fd8800408001eb00c330801410000e90108c88096084815b000074801204b77800100803f5900523880060803b1b00081c802605a7400058080f043000ff080e00810c19000130815a080025108002810256d5017c0803c0100f08c81f6087ecb90000a88074080076d002cf0801e,
  0x8013571aff888002080058103703c8070494844000c0a881b700000c806c0809d9700746480961cb2e8003c9f1b3000083a00c0002208062090011f480240801237013ca480680688f400240802ea50013248012090b68009c0800cbb83e040801808020e702789080465fd4740032082d81d00052081800800bcb18a96082e63596dc0086080098f041978840c0806d4f0063f08018080011900d080803c0838afd0000d8801e08001a308005fb013d35002c094394007e0592e8003c1f0d00002a238624004808851400a60ed33000720800a130580bc800c2f47740032041bf00010080058f002df080300800a390cb790807850b800001e08007f70266dc8002a44ac000de07b8fc002892fa6c00a84ef2dc007a0c8810002e084f0d90000fc80d2080021d009ed0805008022a3000e308042080163903100c80420802b5500d22880d00800d4f2046d880ea,
  0x94197c0096050148002c0803d97040030810236667c00c0080acaf00043480708256840050d50f4400047dfff4001a03097000040c1c98000c0804f2d0068108032081e21b00017c804008005a700420c801e17c010000808039bf03cd008058080064d03453080a401cdc800640e9dc000ba0800c8300128481f2080298f07fd88806008018df004278809e046cdc00ac080aa5700204c81aa080b8a50003c08228080032b30d47080440800871046f288036080328d0526f4802208017ff029868802008021f500f02880040800617007770801e08013d90067448018051a5c0002080004330200080482ebd9000121444fc006c08003cb02d5d48018080f1d50007f4806a0293d0003c05b9380086cae82c007e0823dfd0008b080240a45461000008816c4e71d0021c08a241b00004882720801279001a3c826208015cd0316b0800e0818ded000a24802e0800b933939788018,
  0x35e90006a08003a1006aa4803e081ae67000100802a0800ad921634c802e08004cd723d508020080060d08006fb0027d1000612994c021408081bb014fdc800c091821f0000248026030548005e0803413000d8c802c081bddf00095c800c0424b4006404482c004a051430011810000172a6240804a041dec0022083e5f10001388030024978003098cb6800d80802a83000af8803802da7802f2320d9c0206080062b0d5838800a20e9bc0008081407700116c804edab748005237ce5400080869ac100004c808804647c0042049e30008c0800047038978809008024190a9f488082124344003608030cb078948803c0800b231e6ed08036082034500048c80aa1f8a90000a088c85b000114803c0800083184a04800c17f9ac000e01db10012608055270073cc8204080a12f0002fc854a0330a8002ad5ff24000e08002090d430880709665b80012,
  0x8b488002408025010007b0803208020c30006d48006036f40000608fc2b7000014802208000e312b7308126081683b00261c801e1139e800060801ee301812c80e60854121000290819808002a108003730192e100105e5b40000c08005e7010c9880360bc0f400080801e6d0463c48028329994009c2d2f04001a088610002404e548000a080063d9c75fc801208016c30194d081140846e2b00037881460813e31000c44803a025cf8010e081e36d00122480200861d770000648288080043f00397c81ba08000c108001cf0b7319008a173934000e7ebc98001e0563d4000a5733a800a808000714588c881b008004fd004d2880780801bd70013f8805c08001f30a5bb0806c084a5210000b88042081824004c0826ddf00006c8068080252700102480a60802755005100817a080201100165c800c067d4c0056080a4ef003e088064080ae1300168081040805c7d0061a880be08087cb008d5482de7870400078,
  0x568b0002006f530011808000a30cb94080ce080035902665c80d20804549000700818002960000b2023d0c0080080c7570042ec800c1eb194000c0800853013304808e0800049254430803c0800283023418803008005030036188012544d7c002c0857af10002ec805e08003f106f3c0800e9a843c0268080435701265482d636aa5800f60fb7fc000c05dfe400a89630fc002c0823b610004ac804e01e9200066080566b0003a4801e0812157000458800408004250b9c10801408016150164488004042660004404a7b8002a9b9294002a437c30000a0800409226c74803c0800af300a4f480a408006830497e4806008000ad01773480100805e690025bc80e41023fc007a08000b308000bf05ac8100dc08ac78021e080636700d1fc8346080006108000c5152701025a080bb1f000464800a262998001a82c76c006a0830c3d0001b0813a02f36c00160816e410004b0800c,
  0x800e7500256482c40803d0d00373c81a2080263507eee8809008053450006788008080269f01380880228ccfc40018080024b080041b0118ed00c208000e304e940807e0ec71402980801a1700665481a6080095f04595880103531a8000e04be3c000a01c99800440ade10001c080832d000348801eb125740018087216100017480060800b65043bc0802a08003df00795c80020816d170000e8800a03d8e400380b5784003a02ce50001a04f33c00102d2f94001e42c66000cc543e580042802b54021e08018a7001b2880b408000590c72a0815c10448800e41c39600034c751c800b408001df288750801e082409d000b04801e0ae3a80048080017b06c7388156081951700048c81fa0819c25000118802816915801020823a4000ecd5158003ab7fda4004e10000b3b6fd188054080025947dc00801a02f63c002a080612d0002f88064,
  0x8577450002788028080079d0358c8800ca3dcd003d2080388f030f9c812001be04003c080058f00308480260422d80060080142100aee8800608024df0009ec80300800151080035f015bd500180991b40006227e60000a0e108400020800ce3267a7880160807bb3000da4801203ce8800020834a6b000164807e081b4a5000cc8807008003f155273883907cb228001e080afbb001c7480320812eb3000268804805d35800120812505003cc480065fa098002808002e70800301005809003e08019cf0018ec80181142b401da0802753020938804808067370004d880120800f17001564801e08005513ad7388028080cf6d0004c8801e0808663000cb48092048218009a0804a6b000c0c81fa2d0e20004c08009f50054d88002719f2c00340801ebb061734801a0800b11035638800a0fd0d40080082ffe700004c804014486400b60800bcb12ecf88004050d60001e08009a900d1dc80b0080158f11011480a8,
  0x57060009c041c580852cf82bc0008142834000608003e519a0688088080007f08001bb39fdc9000c1896c0001ac377cc0036080004f205ae0801008071cb000d8080541bee68003c08008f51713608074080c8270078088084080075132eab0804e08046b100050c80040c48fc001208363af0003488002082f3a7000074800c08011d1053f74801c0806e7b001fd4807408153e500025c800c337cdc0016080016f062a18801e44e41c00603597cc00060800dd30013e080aa0bb490700000480a80b140c04180580d400321ce4b8001c0800259458d90807e12ef040008139abc00c003f5cc0004080392300110480503cebe4001808008710111dc807e08000a3080013d0186d1005e1cd0c40044080ab730003ac8036080017f04e0e0801e04dc3c0006080c7fd0002f8805e09db3c006c0804c8d0003cc80a8080a1ad00639c835a0800617c030c08156dbd29c003e,
  0x706bc0018535134000c08011ef005dcc807e679cb0005008019a9001c7080f4080149f01b9d880060808a4900ca4480200253cc002408581f500019c8004035dfc007462e93400d2080708d005ce080b408005570060c8806a08110c30002dc8074080031d00f6a480280a6af400142433bc005a034210005408046cf0015f8801008080bd0173b8803c060db000c00801feb025110803e05048c03be02611800422d7a7c00060800c6d004ab8808c0805d7900ea5080ba01dbdc014402635c036002195c000c08357c0036ccd0f0001008005f325d37080780800d0332a1e080320800d8b031984800c08002937602f4801e0801021005978800a05882400840801b25023904801e0813d330004508024081c3af00160880b604e44c00105361840054080074b002e44803c0818ba70014c48006080004708002f5047eb10020080fc9b00023080707e8c700048,
  0x65ba80070082c7550002e88206173644016c02facc00bc0800cbb180544805a080065b250d68803408027af000d5080540efb380074093ddc5000020800a080283f0182c481be08000df8d9f5080280802f4b03a98080504696a003220802bf300615c80120a19280008080008901f7c880100801ff30009a8806208319d50005d4802808001d31147748014d0e8740016080003b08af60802608160f10017b48082136d10008c0800a9711de48800ad425e40014b7f064005215f8b800380806df7011fa88064080a8290001e080c60800b6f00171c81a60ffb68011208000d3080010104f19500360800fd10038288086095a14001c0800d2b0237e4800c082c5f70002ac803816739c00cc3205e4001c3997d40014080030100bcfc800c328dec0016084ed0003c0807a7d000b2880a40236300054233438022c08006df00441080b4080e59300244880380e33180022,
  0x80d8290039c4807c080118301e00c802608025cd00c9e0803c080299b00bf688066080028d7873ac8016a56ab0001408046c700b528801008090fd0004388008080386f00fd8880480f96c8007c08011a1000e7080c2d6870400e22ab9b802420c877ad00000480e280358003ea08003fd025d64806608003b313dd608006a852bc002a08001fdaa7a8080620aed240016afb450000e095d34000602c0d801485c4fd800020805b1f01985c8018080114501a764806438f55c001a080224f025aa88018084ef0d0000b8800a59edac003808047cb00283c8012081b09d0003b081188e5de00176080058f00815c81b00801a3f005e5480221cc9500048080b9b7001680802c0804a2300ad088010080011908001a50348790584080049308650080101cda60000c081b4b7000348802608263cb0000a480162d8610004807e840001452bb08001612ba54003808000e5032564805a,
  0x80d9810018688010344328006e41c14c001001ce9c004203e508002a080100300bb8c800228985000300810c69002630803c0800e3b014698808408004fd00355080f40802fed03688881c8080cbdd0002e8827e0809fe500021480c60d1a1000be24336c005a080018d00e880832a08256130001a480020801aab028aa88012602da400349444b4005c0800713005ef48012080001f08000fb17fcc100120806c5f010f54801c04a5bc0002080b7d10073a08030a6cf0000780800abd0196f08004080020b030258801e02df8400606ca2fc00aa155de80036238544008208009775daab8827c080e003002c70825e03849c000808008f54bb90c801008085a90001d4803e03ba8800360801c3d00339480420800191067778837c513000014605d40c00160801df904a718803c08047e10130b080022054b4004c0810ba900168c802c0dcd24003428ec6c0068,
  0xeaa500026031eec01fc08000ad1a250c821c0801d99019b548168077a9c00e4084470100008480360853635000030800c0800047080011b3552a9001415b57000601530b0000c08150b9000b3880880800cb917f6e8804a165e74002a06d4e001e4080bd35000378816e0ddfac00540824b9b0000e4802c43513c00300802d9d00e25480129a8748000608005bf0097c48018648a7c00600d3a4402260801391006a508062080108700ff2c82c288840800320831f270007fc80040831c8500081c802416647c001a08c0ae500004080be074934009c03a2b40036030d2000ce080587b002d64801c6c5f4c002c0208cc0012080a63d0014f082564fa09400320800a630245c0804c0801c270075d881d60859c4700003481960efd3001ca08015251a459c80660801393013f1080820800509003624809809039b700003480160800599006570803008020771356308014,
  0x8f72c00660c80500028080009708001a50259e1003608056f300084c800e0d5178003c08146030000e0804c0806aa3000408801808003a10464e8800c0800139080021d010681004a0800c311d06e48018080022d03f4b4801008037c900042c80260809b1d004190801203910c0036080026945a6c080541451a8002a4c14f402f208039830197a0817a02498404b61f8a800074086cd8001808023f9000f888018c5ccf8001c080038f077100800208001bb09e464801e8459c0003c2e0aa800060c7c9400d80801fbb00073c801208025b1074b88803c0817177000a70800a3e6364007a45c118006a0aaab4006201b7f0004009c87000060b436c0032028b20003616e55c001208001af22a330809408020ab001ae8823c7a855000480800097080010f12a8a100305d19c000301cefe0000608001cd00fd4c80460800eb1021348807820edb800b4,
  0x808c380008086a52f0001788064054720004820e65003bc1cc5c8000c08022b7003f8080100834165000060801e88c83c006608087b300d9f8800201eed400120801d6904b3708036c6b51c00220800641b80680804a1d94ec00460801271000ea0801e8bd46c00200800a6300b7f4800a080268f013cb0802408013d500b298805008b7c3d00002880d60800b6f2f706c8012080f4990045488182170cfc00ae76e39800d82bdd280066032b5400580405cc002c02653c007e9b7dd80040082668900031880300802345000ac8801408002516d0c908028080268307e360803c082d56f000078850c096830007e0888dc0082080035901a2b0800241ae2400460387c0003604ce24003c034c8c001a080015d0da368803c3994f0001c0497e8000c08001df00ea60802a0889b7900002480068b398002d204b62c0030,
  0x80092f01ad6080024ffc9c00a6080357b024390802c08003a91a91c880160ddd0c006208ec280058082f60900007880206c3c68051c08431b70000a080840800f47003b088052087133f00006c80260800949266ea8800a520d1c006605e9c80060036498001408318f700032080160d4ab4003208020c50022d08058080028304182080480802e33082ef080a205928c005408032170014c4802037f3fc003c08037d500887c80707b4b9c003c080067f009ec480c6080445900124880360800b0310fa4c800e0804c0100e440801621cec40014021d04000a205a58008c100000d9a2040808210000f101584c8134084ae0f0000bc811a080354106ffe083345985a8002a8c44ec00062cacd80002136eec011808031ed001f2c806c290db4001e07a97000688f1f40001c080229d0227b880980a4a98001e122d04004e0800199304a808004,
  0x30faf8008c0803307000ee0803a0800355c19224802a05fcb8001208095b900f0b4804ea7ecf80020af3f48004e019844005214ce68030608009050071dc813208004a900e44880c808034ff002b48807208012b30ba19c8276080079d006ae8804024f648001408a811b000020800a17aec400360805bf3011160803c09d9c8019201c6bc004e6a3c9800260808fb7001fcc80160800b65508ad080020a91ec000409105c001a0567d00054094c975000038803c0466d000060aac3c00881746fc00b6a9398800fa08008a5754ca48420091fd40168080068504a36480fc08003d124b79c80e66d060000280802fcf06a95080320801813000f8c800c08004d52d880c802a081744f000a60803c080259f0005f88196080a26b002e2c800c082f2c000808005150043e4803c0809ea1001f04803c3cd2640058080486d00921c8020080094d3e4d9c800a,
  0xcb82d8006e0b2094001e080085d11dd4080780806be10009d0804e0800269026b9c805e0800985010128803c14c100008a08017410a7b7487140802f81010e24800808002d7030544801e41f048000c806d20007201cf6c000409fd0e100000c80263e154800ee082a419000a2c80ae0803059016fb08030081174f0002d0803c0824cfb000078800e4ad6dc000475f5dc006e0803f7905eb68804002989800140824319000f1080300aaff0000a0801f9d0010a4804a08023350cefd88012080024b02c824811e0e7f4800c80803dcf0003f880220ff8dc0182080269b001930804604bdec00aa3102d005525f8da4000c080103d00890c80760802221023c5880680802e7f00078880100800c41004b7880ae1d3dfc000604dc100002080b1730004b4801c0808f2300120c8002080bc1d002e70809c0800295005e28805e08009ef63dbe4806608004eb1d7570801a28e13c0052,
  0x4312c003008020ff0040cc801c080536300102c805c08005d57bcac4804e08014cb0a81d881080803161001e98806c080622700556080d0051180000809155b5000010804c765e88000608240f7000dd4808a0fa908001e0800f25027a1480cc08029110482dc8014081365b00034c8060080385f0032a48046193ad0000e08be52b00001c801c82df34001e080017b01806080268f626c001602a198006c27285000720801085006474805a01a3b801200800209080036d034f090606080290308b7dc835008010b1000dac80226d2f780024080002f08002510bb081000217993c000a4be298003c679290000c125a18000e080baaf004ff48028080079f0e57ac80060800089025560800e0684a4006008002bd01130c804e08208850007e88066080013d0e7efc801e5c29a00018080757700691080600804a8f030b90801e08a77190000ac801e0806475001148803a080064d0041ac807a081d7a10001f0801c,
  0x800071020b0c80040a5c90900000c804e08000e30191a0801eb252c400087462c400786af96400287be544002c0800a6110de9c8006057ad000540800989012538801e080260f007f9c8132080030101bc88825008070630001f883d4080020b0d74e080e40810c790016a8804638340c002616dc000046080073762bbcc802c08b8ce700004c80120800443010018800401a3700014a6f1c8000410134000b0080061f0111e080040801db711a49880781f2708000c080003d08000c76425d1001211c37c000e080560f002450801208071d10003ac8072083166300014880a0080f709000858808a2c28fc00120800e4b0013b0801e084023500030c8206080952700029880525c57c4001857b0c400920e67d000048642e8004eb91ec4008415feac002408012b5121e0c806e046780019e08008210311ec843c019fec0056901ca00028067b30006e,
  0x306d400885f8284003809c13c002eaa6ce80020080bab50008c881660311dc009e01d9300040080a8fd0009908006489bc4000206c7a00018182e70021c08031d5001898840c08006fd055320804a0803d91000f3480ba2e3f88015608113170014fc8016240480002401a478004a08763370000ac800408069e50141248096057510000c083712f0003488020144d1800520804c0d033e4c801e08001df017ce880180ecf2800200801af300147880b4080003510c8e080b801ef30006e1aaefc00103c4e0c00020812b3b003a10801c0823cfb000078800c080038f136260806208039b300e6148022080027728ac8881523196fc055608012d135cd18803c080021d96603081bc354a98003c080079f02cd60801208007c30801248036080039702e6b08008080028d714640802a674f540030084055900005c80240800281006244808407c2f4003c,
  0x7978e0003e080275f00edd4803a08023330e9250802a094127d00000c8008083fbed0000dc802808001990800577010fa50072080028702383880c204d8840072080440900575080fc0817e8032808338f30001c8804808fe75300001880500b69d8007e45095c005808137990001d4801ad1b318001808bec80024081938b0002e0807e24c0d4001c1dcea400fc089094000e080819d007688808208029bf00bbd4829a08015cd0014a0813455bf8800520801ddb000a8c8066080009d17f118802408000f140be40800e08a238b00001c80647fc854003803eca4000c14f56401844680b4004a1e4a0803840c2410000c0800a390020d8806424efd000140801b8018a043d4c001e080d4f900184880740a5471700001080880a686000021546e4000a0fe298004808000df1537c880ae058adc001a0812725001e3880465005440044,
  0x807dd50075f480040802ba900b40c81d6080dea1001f0080a0100003b14fc4080c60871a4000e0804c730061d880b2081d197000ccc801a08002818a4d80801e0800d01001b7480528f232000121cf3d40018080009708000df8092d5404808000d308002b30bf665006e3359e0011e03b1b4011a080e6ad0007b081be58f36c025c10e57c004208008f980686880020823a310001f4801e080043fc09ce8800a18cb1c00265f94280024033c500006b19b6c004e080375d0685a8802404336001da4e0fa4016e02bd50005e0e83440020085da450002bc80340df02c0012080904f00fca88030081fc27000ee8823c01ff9000520bd4bc000208498f700005880240b4500007c02f4780126080064107d8a4800e080f0770036e080821512b400740ba3bc7000004802a694060002802d0f001080ae90001c23cccb401220816c99000838804c,
  0x84633d00023480600800c1175a02c807208003d700475880241ec0f0004e09bbec002a1f59c0003603111c002c0800ae7154c84800608008ad045950807208014cb00354480b2080065b06a1588032053da4003a026c70002408149b70005e880360d505400380e9b0400d6983e80026408054eb0039a8809e082461300049480e20a41d800780801d3f08cfe8803808016ed024388808e08012af1fbffc807e0246c00132080679101ed7482ee080019103ab008006084573d0000b4800208002510090d0800c0800943016528801c080035b24af20801a154d4400040800c5b09065480604de3bc003213e74000600800a8b001d80804e08252770005d48012080009d08003d7058841005e0b658c014608018c7016f5880b222182c003678ac3800060a3352700000c8042080118d004068806808000e3080011b0238d900365f6b9c004e3bbb4000220800f17010ddc8044417f140060,
  0x80a3510023d880fc0800a6f011140800408009fd007ab8801e08befe70000248002342ad800160800d015fb5248218080112d001f0c816270d138002889038800bc28a41001441b5ea8037e080194513e64481e008028c101eb6c803c0ba9ac004016c26c001208057a101149080901a3c70004202cfc4001e08059b3014910802a03b52c0006080f265000210804208004d502052c800804b614001e091a22100002080100800ce500f60080c0080004308000e50f61810030080265304dca080067c29e4001a08016d30f8de0809a087f7b700006c803208041f30049188088032a780026080022d08002a102ebd500540699ac010c080598900648c80440854dc70000d4801608001cd031a88808c08000c1080017f2c236100360d1c5c04b60800773bf3b788282080044500b2f48016075b58004a6d0cc4002237d5800074080113927bf08803c1ec3e000060800905052a2480403f4344003c,
  0x8005fb00c4a480303dbbf400480800e5701055480540805f7b00045c80360247500032080059927c424808e064230005a100002b8b356c80540817ffb0002dc800608019ab02e60880840800d3f85ea20803008000490800061070bc1006e34dc6c0030080a0750001b48022080035f1b7d408024223d580006026e2c006801ec2c0172462f1800060800751004f448078080003b04a97c8042026a4800300824d55000cd8803c1a0460002408065a100103881d00801f75001cd881ec08091f3000460809608672950000dc80540800ec3006ebc8040030a7400020af0280012110cbc004616e048005408759e900009080060800779004b54801a0806c350118708018071380001008422b300012080c607457400620806ddb008110829ea541dc0260083b29900014c801008268cd000b94803c8dc90c00120801f9d000888800c08003470240c080121711a400261a18f0000c,
  0x800281c621308168080006703ba00856a0801bc506b0f481e8080029301b67c8012044bd800180801ae30a66d8806008002b30953f8803cda9990002aab590c00520800bdd01255880120526ec003e072118000a08010850415d480c213f16000065c2c2400220801849000ab080240802cad022f68807e08395ff0000b4804e1a48d0001a7d5e4400100808335001d4c801e0800bcf1ffc2080080b3f3000362f633c000c0c8524004e080684d006df080600835e550002b08042c0fee400760817407000180808c0801609111848808a08003fd08005cb006e3d003622de88011408037610026c0800a08106070033cc85d608002d752ec00804a082527d0001e480608d42f4011408017ff0cd74480287363ec00305c0bec004804322400440afe64004c080116f0650dc80141514ec001ed052c000182771f0008808066eb000d808054082e5bf0002b880a2,
  0x2255400cc01e1ec028e080051500bda8813408000b3080013943af31016045a6b0001a402344004c08009f5004104804208030230036608032466e8c002a0802149002c98801e081dd5b0002748010080002b080020b060c6d0020072de400360808e2500056080100808f530003c080620b86c400420801e17002338805ed1ce2c0296080004f109a50841212fbac0008a43a1c000408079c90020f4800e0800815011cf8807e082f7cb0000d48010080229101be7c804e57870000e610d1d4005e08287ff000c4880080802173000fc88004100001f10f320c0360cf18c00aa0a0ba0003c081ad3b000a8880180847aa7000038801e0205f40078c97634002a027f080024047630002808016f70032a0801e0805597000dd4800e2b81b8000606d81c001c080043f09d9ec80840800acf5afd5c802602581000820800e8700114c80a2813fa8000208945830000a4806a,
  0x1d4e403543e3e2c004a0804ccd006080800c7aaaa8000c02b4b0000c84e4080042080026500814c800c05a4ac001e083f0710005e080580802479024f90802a0802c8104b6b481ac4af25400a008002c50075e4801e0801aab00700880200827347000638808808006b9020e0880740b53900046083813100045c81be080006b03635880ee080009d08000c1a7883d0014059b04000c08000bf0134d4800a083534d000348800c0804b0b00360080380829b69000590821690616c003a023550009e036634001608013ed006c4880ea213c3c00c864244c004c052a1c005a0807e47009b2880200d9c58000c080aaef0003808058025b30007ab07274001c080010f0ef2448056080071f2ba018801602dec4000e725d50002208000e986f6f480480e2c5c000c3bb3a400f802533c007002883c016a08001af093fa08184080563f0012d88066,
  0x37c9400ca1d7228018227f6ac00ba41b1b000120808c9f0002fc8006080a31f000340802a080071f005cbc8022080594d0202688014080028d056b00800a02fc7c000615072000ae0808621014fc48044338b04002808008590117e481981b993c00200baf5c027608000df02743082a46c7518002a08000c108e134806608096d3000498810a080263b043cac8042081bfa7000ad081bc080082302c7e88004692d300006d64424002c0983ec000c08016cf00d12c8046080058f0038288026059af4001c08061cd00297c818e0a608800840808095006220808e12048c001e08da08003c0806539000330805c08006a12a07b8803c3c946000100801421000f008032082f9ff0003ac809aa8ec2800561f9c1c055001bb34000e08008212ef00080048bb55800a204608c00300804681014b74800e08003d7003d58801c0800dd50cc60080a2,
  0x8799c700006c802c080035f035e54802a0800101055460800a08002d700657c803c35118c001408144670001cc800c0802e0d07813c806c6ceb0c005a023bb800fa08005abc62064807204f3b0008008c72d70000708028080acab000a20803ecb2db4004c0802e07004c2c8002082c9ad00053880a20801229001a8c82fe0803ba7002238803c08308210000f08018080103904bde0803c08004e1004ff880b40800e870fc9c0800e0c8c840028061a4c00781a487c0020080072700e63c8064080004305de1c809e430ae002f8080326b032670802a08002a1067f5c805c080ce0b00604480420ef960005ea7193c002008001e705948c802808010a52a0dec800e1d1a88001607cd1c003c0bb134004a0804bb300038081b6080fadf00013c806403081c034e080055708c2b080ecb647b8001c054360005a080089b3704f48042081033700091880562026cc00040805b2b000c9c805c,
  0x7bb4c0032080009d055730805808003550800871004aa102000800e5d00dde084aa0800355006c0480360800eb7002ae0800a0800223027234808409621c003608004fd06b178804a0806193001ed4801808038d7056a8c800a0803209001380803c0800b15001848801e0802605000d8c801e796b300014853088003a0800c410b09648062094cf4b000010802a18f344014e080177702c640815801afb0001e01bd4c0028080119b0c69848068050864029206513001f2080457d000b3481da0802d4309bcb8800c492420007e08001c9080055101395d009035e584005017fca4001202038000b408007730476c880b2080010108001330724d500322a14300004080071303895880900808351009b88802c7a9e7000d278b59400125f1fb8000c67a99000e21445dc001a1f107801ccc6a260004e0800665131c64807a08003d108005ad0040d1020421f77802326b5ee4000c,
  0x1af43c002c08b8740030588dcc002e020028009c2a27f0001408015f70586b8805a49ee8c003008025cf0073c4802804704c016a0a0f7002980800287065a00801ab3aebc001c06e9dc00420800fa728b750800e08016b5070fcc80645441f400380553240088249b4c00380802807004de48016aec3f0001e081f97b00011480120800595003cf0801208002a100564c82ea08002dd00d298813e0881fc500001c806c4f47dc017a04d59000180800281a441c08088067a10000c080122b08e1e880480800f6b2983988062215764031e0874acb000058802809ca38001a0807f39008114803a08005cb00d5f0806601f6a400240804253007b84805c16d4bc0058080051107aae480180800107024684804ec658080002a9c9e4005e0804a41009348800c55fd70007211adec035601ad2000060803373018ea48010,
  0x7b81c000c080ed07000fb48048ab1254001432033c003c0e5594007008000e9052344801217fda8003c48a1a0011a16a7cc052223cec8028e13857c001a7fbb78004c0808041000240801426025800468207c40012080025700e0b8802008007450040588024080327705c4e0801c08e3f0b00001881883883a8000a08029a702a594800c080008904f3d4800c547adc000e0215a80018080d6bd0084e88006080033700632c802a085da1f0000c8809401c68000500807c810012e0800c08004e101b698800c0808461003f10800608427e100041c8036080a7c90001a880f0a481d8006006629800cc08108a70002008196031cd4015e08002f904fa4884c8085739700023881680245f8001c068880001e08003370411cc800c08010af0f836480061425600006080420501151480320294b000460802a6b02c10c801a092810000a,
  0x4c0570010005f37000c808084110032008012080009d080023b1948b5002a0800137010e288004100003d2440808078978d50003c1d9cb8006006c7c8006c086998f000180839008159b300186080b408022f70007f880aa0849033000154803014d11c000a080026b05175080c008003c723f91080f2080016138fe4c812c0428d4009406d344003e045370008408030df00c928810c08260f5000150803c08000c73f8e988014080c179000fd0800608185890005fc80462b0d88003279c24400ba0800527193fa0801008080ad00078080200800b6552124080280800923001bf080425d8cdc015e0800a13bf465081ea0800709322e6c805a04c63800203187880168115a08023417477000cc080bbf70006988010080041bc786a880140800bcb00f610807608002dd029b74803208092d5000b808076080455500065480860a139a9000008809c080018500a8708066084424000a08000c508ea708006,
  0x32d18006c65625000ba3e01b4000c08000ef0800175170ebd001e080689f002aa8803c080109d19acd0800c08000f1084b5880ba0e0d0c016a0b6b7003a604c1ac02de08011e72d1a0880240197c00022082487d00042c80140800d85001184800c5a0c940022276c480026af630400c690c4a0001c080159702fdd8809c08006471164f080720800a6f0c722480543aa04c008c2df34400d00c572400501b1214004608000a73663c080f208ce3400121bcda800d208001e723d0ac800a046500007866cab0014408012fd0591d883f61e777c0056080003b1c6f30c0be899c7c000e08065c50003b8800604f99c002408005fb366cbc800c06919c000c1c81cc001828792400280a360ab00000c800203b65000044e52f8005417682000a41bea2800ba08021411084cc810e0806e45000ea8809c,
  0x30168003c02e050001805106000560801ec5100204808419576c012c02f29c0030080a06100348480040801a0509f9e480da0803cd1001928816c08003d1073560800e0800c730215a4800433fef4001e0800209134640809211341c000c0834a410007e4804608003fb8c15b8809e0801b3b000de48052080035f009ee880540803ec3011130803c08059990004c8808a31f2b4003c0841ecf00006c815e096bfb5000010810608004c1006b4c80260e14e803ae091163100001c807608264d7000090805a080c0d9002034803808001a3080027700e925009a06ddb80008ad17b8000a08000c10174e480480cd4f4003808080d70003bc823a0804e7900fce0808408148fd00188880961731bc0016a3fbc0000608001b1021504800c08016b507f74c800e081234d00038081da7fb244000c1aadc400340805cd1012b64802624fe00000a08018ad00d2b4801412c51400483df0640016,
  0x8333c100012c80020e8a3800241c8e30002a080440900385480227555c8004a05573c008808121cd0005ac826c04f6e4017a0801d2105e0b8801c06aef0003208007c90192bc800a080000d187e7880ae10227c00600800abd1dfd6c805401ec24051c080285b0be7ac801208011ab161598802a080150b05b67480420ef1c00020080004f08000fb20e181002a4b0a4c0006971a200022141bac0014972fec001ecf644800340c0bd00012502df4003846f3f40018080059541ac34800c0adb1c0058080035534b5dc80d80808bd5006d14807a31f6a00090080aea7005d408018523ab00006080203300136480460801279003858808607e304003608038c5067580807e0bb0240040080055d1b3c3c80140800aed141184806a078048002c1c81f0008a12fcdc009008011ef0014ec83ac080008304d3ac8050020dc4005e,
  0x8012bf00ce7c82120f35c000120e51cc0036a30ff00010043770004808430000440800b990392688130019e18003c085b06700012080080800bb71d69b08036080f4ed0002cc803c353ce400dc02b0ec020608053870005a880420800cc70195ec810e0804423002ca880420807eb900969480d208004070090e0800a03207c003c08053ef0025748006148f9800ae0800551005ff4801408043ed00f7ac80424aa8800318149f50000a08770a500006c80300801f9900300c80446f61f4004608313d30000a8802a08011d71a241c80f008192370000b4804808027b900be448042080092b00738081b808b40e50000b080ea14cd740184080006b05c094802a08aba000aa3eb2ac0058080e7cd00137480ae080035500a6808024080a67300dcc88014080240b0275b080a808118e5002ec083d808004a9081cd080341d6c28007e1b3a140032092c98001610e7740030,
  0x800f310014c481d632ac88000c120070001608147070001ec804408011e702d2e480640586ec002019cc0c001208b5100022124254001406f584009c08000a710ff7c805e53e2f000428b7694003218000074514d881180665580098065c38000c1e85f0005808004250063c082e220e2fc031e0800935001ec080060806b950004a4801a0800607256480802207a19c007409b99c00040800151080c4c801a080067f002698804e08012c11dd9c4807e045b8000ba1dead4001c080458f000f2480020801cb700c850800c098e780010221e68000ecc127400240880a7300002c802ad067e00030082a34300088080400210000066080355100168c828a081466b001ba080960814227000814805a0d79c000c67c8a5400060801c5500132880160a47540036184530001a08000618d16ac808e11bbc0022e,
  0x292e5400120ae390007807e3c0005c080125f012c38816c0801fbb0046b08354080b80f0074b8802c025750006008016d9007f308030038ed0001008006834317308008492760007008077f300ee808038080356f013b50803c0800f7f001f188034080013d22bf90805c0801d5d000818801c0800b99002f408060080014b09fa8080d40800b8900ed5880460770c401706624140244080080f634a4c805c251ee4002a0275a8002a02680c012c080d2c70010b4802e0801ac90ae51080481041c000500cd660000c0866235000158813e080a6d5000d6c800a154278001a08000891613148018262d140034082aea700020480a80801d2302a5ac809608006fd00f090803203eaf40096080026501f8a080be0800139054d74812808000df08001a3023d7d002e0801b25004f088024080003508003e512fed1003008022250016b0804208003f502cb2c80b0080002f080017b1177550118022ca4025a0c78e8015a,
  0x8010c100387c8008080042500fa9480420831a3b000068802e0801549000b7c810803af2c0006080045d009150804e0b58b4003808061ff0004348030080163d1565fc803a08003b3048d50805008d59000280800097055500803e6cfcec0066080a1fb001358810c0802db500072080b61c0684054408018f518a3ec802408171bb0025748020080011b588b6c80d208008db01b58080340220f80008092338002a04160c00100a7b78900000c8006035928003206af94003645c868003408004bd080079f00483100a823c40001640833dbb00038880540800175074650800c0807ea7007468801c08006df010ec0802a609ce400480824f4000c0800b03008ff480ae0800665005928803c081d24300165080c208001c100b5dc801208070c70003e8802a0266e4000a0802e07005d608030100001d080004f84210100e00800ad90073c080a8082b7ad0001308178080040700b10081d0b80d20004205d04400c4,
  0x8057010074b480300816417000adc81f208594170000388004026ee0005c12552800640800f0d36fde0801e08003e515eb5c80183fa86c000208002870800481006b3100300805e21007d3080522372c4014008141f5001e648048081fb6d00126480c43d59cc011408002e703485483ec1e211c0006107858000a08004251e37bc803601ac2800e0080048b04ac3880ca080028d060c24800ebfb978002808001d32662088092082f975000184802408005db2a87bc826e035880009204eb5c001623b770000e0804b59000394800a035400004a080388f00b2048018081e0490017cc801c08005993731c4801e080150b229728805c0809feb00935080480803853003b8080d608060bf002ed4849408014bd004aec80ac080a99300305480140800a6f00174480300800df30126ec80dc080b06900074480540800611835adc80c82bec340058080017b31722c80380800f170011148028080063d4e52a4800e0808023002bd0803a,
  0x80028108003c7008f3100420eec54007205c06800580801f490007f8801408000610800067060e51000a08b47510000b48014080110506e62c805a08018b302ad00802843ef90013808017cb0009c080745979b800460801183002034824ed534900006034484006a0817e250002d081d408006bb0117488054080017b010b00807808000e5316d10821c0800c6d08c058803e0a14a4007806ed0400400f6474001413c954006015a9c4008a0800c2f21235080123c31c4006608035a1001d00802a080ca01008b0c800a080440b0232988038080963b003548802a0c42f43000004804c08061b5000324803c41637c000e080dbb90045b881380868c35000128808802b36800661184f40044079cac00b8080004f0c37ec804e08001990c07c8809e083598900049c86880800a930a48148020080bb270061ac80060803925012a708004d19298006208bd9c0034ab04d400060800049046d708002,
  0x80047fae2590817a02dafc00181c01a401ae08004c707947081924281cc0018b89a9400ec08011c3001cc4808a8f8a30005208553a500027c801471a394016808024190137448040096851500002480060800551085ba880129170c4001a08ba5000100d209000ba080253100bbbc806608a51000668ddddc000e080030503651881080256180142080588d00054c81d07ab1fc0048026a34001229e8a00022080ac27006ce480620c0788003c21bce0001e01e244011a080008903ce3080b405da78042406cf0000261096040004080009d06ac8c80361a28c00024080883d0002b880182b4478001e08051a1038334802a081412f000168802a10af940006be35d800ba084eac30002f480ba0800a67030390806c08003fb015738805608e5c4003a01f098006212136c016c066bc40116,
  0x8000df080026b074581000608009890312b480182e7484000c087d51f00003c80364de74000120800095168d44802a20c328007435d4a0003a080074b0f6d8c803802602c003a07c668003c08106310021f08060080f2ed000390800c080004708000d348feb9008a0800407009c3c802410464c0038080a4ff00a294800403864c003208007f700238080540800455023e2880e2807b64001808005812429dc814a196a7000b6612e5c001c0ce1b400840802e03013a4c80f008010a512618c828e0802c0f0433988170084431500036880b40800e3b002ea0800a080a4d50023ac80240273840078081afe300024c805466ecc4026a6b1b88000228351c0006080061f004a08801e0800463004774802a08023dd01f798807c081d4b9000600802c026c38009cb66510001808229130007c080ae08005db02b6cc8070087363f00006c80186e7174001427aec4011a02361800b4,
  0x3d0680014075d00003c02db68007c475cb0000e057c7c000c0c3e74002a041968003c08024cb0a5650804808015830052008006080069d0072c4806408000d301ec6c803c3906fc012e030428003a11f5bc030e08003d71818c88030ac73f8001808051f5000358807602f9c40024080275f06e934800238000029c9e24c0480800a81269a5080103f4d1000fc082d6b5000168811015bf48000a0807e7d00027c802609b7080018080119b01e3f8803a080016702408480c008032d100192c8050082381900010c809008836bf0000ec80780d02a400c008000a30800185029aa5000a0fe3d000020caaf89000004804c081b7bb0005f4802a080103d20f580800c08010e74e7ae880780b24e8041001cb98001201ff0403ba0802e5b06fd40802e033c0c006841048c000a02f88000122451b40104080480700af6c80060800b230020488064,
  0x8021af0009f4822064ea1400da328ef800300f88d800360802f290285ac82b2c28da8008a0800551005e4c80281e0e4c005a080001708000a7bf6d014072080074545bfac80c60805b8701683080629c3b8c000aa395a8005c613900002a6527ec001c01bedc00480805ca7002a24801a09c3b002269092dc003c0c068401260800425137b208132080006108002930dcd350054089705b00009c805085a2f400060823e09000668801c0800e27007fb0805c03a318003a080222b04d8a4803808003b3006a6c8060200000532018c801208016f903523080420807a9f00980c81120803b4501d6e884201f8d9800560806673000dac8034572e740056100006dafbc8880a202d94c000ac171900008080900d0005e0800408058730035288092080060d4f600c805eb94b88000c08000bf035a6080ec03009800de08071fb0061648024080089f029e6c80540a6114003a,
  0x4b548000a20809c97000d0c826202500800fe0511cc01fc0800a31005ebc8138080402500039c807208af900038080072700f44081ae08011a5001f5c800e0ac103d0000088046080033d00ac7480140800df3017734809c02198c00d60803f8b005a30800208009850d519c803c0259cc00123d03f0007816e760002e080006d03a4c4801408080e7004b34800a082fd7f0006d8801208044090018b480966ade08002435e110001aa5ec9c0064080041b080052700aa4d060007fb0c00260800515217688802a08f962f0000148054051cf400280817e31002064800e08008230a90408046157ddc002a080029515d92080021ee38c002e08000e90800443012f01005436d2a800420803d4302034c80b6071bd8003408001a501b600801e0800b2d052cbc8002080bb1f0056c0801808015bb161f5080160803dab01b7748080193d8400f4080024b0086ac809c0671940068080b76d0004ac809c,
  0x85585500016080120800251009434800c0b7af21000004801c0f05dc008c0804ffd00490c803c04a524026a025a680318080e3690017988072023914007e08002770139e88036057dfc0094080946900105c802608033b9020dc8800a44190c00860801fff035d88804e080908b0034648064080075105e9bc802a08010a5000d8080620bd5e09000004806404c50c00240811e9900084c80240810fb500408c8036080a5dd0027a8801e321aec007e080127103e64080f6087453f0001a480ea08125d7000c00808c09087803ca080311904aa0c806208000ef089d7080060262ac00cc0800ddb4c6e34800a0802221001938802405c5500068080430f04054080108cb6200066080016701f82480360800611009f7880c808080bd0003c8805e08015c501620c8018bbac0400620817fcb00084880049b8aa0004a080f60d005c2c808e01e2d00044080f367004978805a0456d400244ea15c0036,
  0x8018b90022d4800e081fd2100034080b4068ae8000a080167501913480301f5d74001402ef54028208210050004b8821c080166d017780803408001f30111d8800e0808f71005c3c8004355344006c333aec004a1cdf78029a07e0a4008a0800841003740800a0871bc00320818b29000778800a08018d700114c8048080059300a3d4800808013d50031e4808208004d5009db0810802ca00001e08002330070ec8002080198124fac08010080146b030de0802008137530001a080100edb4001642bc6e804de08044bf018dbc81d40dc38c00060800a21004968800e080030102f0fc803c4a2474004c4df694005408fc340014080033b08005810068cd00884e2034001e080fbb70011408012028584000802de74009608000c5017020800a07281c0008080826100075480180809a250005e4813c088c1a7000024801e0800f0d00a7888092060b2c00240694c40066,
  0x80003b080006107f7a10036206ea400c808010f14286cc80120800b4700140081ea0800e7d001374808a080043f343c98800c0803551000f0080cc08007eb03ee9881b80abf8800d002197800600800bb700ca988038987b68004057ba18004237266c00729a26c0003290c7c4000608030850517d0805408016db0134c8801601a52c00a208142bb000d38806e39d60c008408bdbb7000034802408f5f5100001480226ecf8800320806b2d00052c80720800d8501e10082040808ca7003298804c1228200018084b0df0000308026080085f03f48481ea08006d3012bd082ea080f8ff000184808408651e3000064809a1f1a00003c080abc50025c880182ebb88001a08038e1014edc804e0856aa30000888030073708006c1832f0004c0805b2b0005b880363b826c00b60800313040e2080580800cfb14ec50803e0802b5500341c8022080580301a0d08012166b0c005016942c0268,
  0x12fd400142085c23100006c824eb1eb60000c053ca80012080028102179480760800e71004d58802c404120000449ec1800840801087036510807808000357e28e080862c6c9c021608001b102d448802e8f8ddc010a08000df080025111979900284a8b4800660803ee10003cc80600e519400500824425000284800a10a6b800ae790c8c010e08013c30065d0802a0800dcd1d2704804e08000df2ddb0080140873615000098803001d2b800120800b990058048100069c84000e080982f000c8881ba080010d080015125db2d02603e162c01143e218400e208003f5009b288188080011b080035b03a8590078080006b08000711f25d9001e080103f00d13c80a82ea3ec0018475e94009c11a79c0040080bd9d001b0c80ae7f31e800a2080e84b00461480260330e8000c08008e902aee0801c0390d800960803e230433a48006080011b08001392e1cd1003c2a5c5800b005c378001c,
  0x5071000240a1f7800300516b800f60ab0dc0028080127102f4248042adcfe800320a85e4004e080191525cbf8802a33ddcc003c0809d9f0028348018084f7e700013480540800e1d00affc80460800cf10b0688810a080e84f00450480520800be1006ea0800e07ac6c000608081bb000398803044ad780064086d1210000908104080678100281880520800097080064d0244150504080092b101a3c804249e91800621a1a3c005e0801aab00397880140839c9b0000b0812008018fd1c72d080520815265001d94803013ba8c0048080035f024ad480020802287002b18804c3e76000084143568005c08004b100344080360ea33400240337e4001204b17802f80802405003e28803c081165f0045008014045ff80024080094d007e50802e34dc3400960c2c58002408022e5004740805008001af83ad608090080b71d000d008024022c18001206433c002a,
  0x8001374bbe0080900cea2000060a517c001c08002a5080052f013015002008065ad001324816297e4a804320801795002b6c80ae0cba28001608010f104ca3481141508c400180800c4101bc848054080024b240114802a02479800121a47a4002a01fc2000782b46700030080116f003a50802a056b440018094f2b100000c80060800017bd4200803c6c35b8004e08071ad000bdc800e08003a15c8bd08016571d1c0018080052900bea4813a08002d710ee0080a8080aa1500c490804608004e1033edc80201c787c00be0223380002093917700002c807612034801467e4cb4001608007130030c0802a6a626c00122207b8007208445cd00036c808008000fb00e83c80a632bc380020841a98001608002dd01563c807a0803acd000698817208001d300a2b482ca0800a67b93dc0802a0830aaf0000b4812016181400d21366c80014080033b2e20e08078,
  0x80de190033e48036100006b89002880b60800eb1661214830a08014b717140880fc081ecbf0000f0836e035bcc01b00546140078080385300cd3c800c08016c30059e48070081278b00051c804e12e4f0001208000e30362f4802001a0b4001c082a5db000b04800e08011631b3e7880aea68b9c000c0801bd90042f480160c7278001e02505c005aa21b78000c0657f00038080027716a800800406cbb8002c76db600070081ffc3000b4081620805a67005b5c80bc2b10b400820fbe800186080599f00e16c831e0800a9f0216d880fc080064d00d740804808039a70006f0802c21d1c8001608004a90273e4800e08007b54ddcb0808a08096650003dc8024271754005a0803383000b00800604fdec003c73655c0018080a87d000eb48016711f60002acbcb740012080238302bae8800e0428fc00960b3960010205a7b400a808058bd02114c8186,
  0x7a0dc04320800d3f0122e88020080189b015e9880d6272fac00ea03028800020814ced0012f480220f65a000020556cc008a080539900833880661000011891c1480a80804645008324802a08000e9089be880840a50b95000010803435479800620bafc4003a081510f0000f0803608185e900051c800e01ac68001e0800fe900110c805e080139f30189080480800853009ea0803212ab44001008008232c54ac80bc081f6f90008bc8016082fc990000788206080651100452c819608000c50d5a80813a6cda5c03180801f5101be2c80642936dc00182616cc004ea3fed80078d4ede8004408039bf012d90817e0800a490406a4801204ab50001408055f300354880163164ac006e08000e30299808010080089b311160800e080355100ac04800a2265900002080086900415c800a0800b2d30ed488014080b4c7007a90801e080022d10918c80541728bc00400800a7b0034d4800c,
  0x6dc3a0004e0800557032dd4804008000e50531548008080983b002b4c801608181010004f8805a084b1e70000e4800eba34d80040091e13b000048808c77846000460800ce504f8fc809e0800617006c98811a130a5c000c0a523c004618180000180817b7f0007508096109f5c00ce0801093003ab88108080163d2046e884c6080007f22c11c806601b7e0002408016c3005778804a0800a1f0ef0a480f6cfe2b80072d5d0dc00b404420400160800d03001b6080260802ba9045fac803009e491900001480040800175057264801803b604002a080b573006108800c040d10014c08005a70056d88022081ee950001448020d181d4001608527c30000d8809c08001f3080038f02d81100420801ca50b61cc801a0197f80064080189d01b5d080620803cc7000934807e5504900036083cadf000284801008003370304a4823a28089000060222cc005cd7f984004e080033b039cb080b2,
  0x800ec302dd38803e94bbec001c020b440408080001760f5ac80360805cc9001e4880321c1534004c1000107024e04800e036b20001e0821a2b0001dc805a086530002403e3180022498bf400660800061311e38805c31b9a000280854ea5000030803808137e30006a0801808017090135708006080790700280c808808001cd011694847a08006070f32a0800c07de68002a080cc430001bc8014057574000421aa7c00320814cfb002060805a02aeb4000c02adb4002a5e9c400006116ec400840c1afc0036081320b0001c08054d9a13801ea0843ef500005480ce08000e5025ad8803042ed8800600800683033c688066082924f0000dc812c0803e6500062c80640ceb440098560174003c05137c0208080040f036e4c806011b074002008140db0001f4819c0800049080010d2d88bd003c061104003001aa54002a08003f50eeb008050,
  0x2781700022080083302291480da2d0ea8003408006cd08d390803c0800f0b002b6881340b9b3001500285b00070080adf50004b08002080602300079c804e1b283000164239e4002a2e23300050617f30001c0293b8003c08018b3027360818c7391e801c801cc6804220b103400420802275022030803c173fc800880d16e8003619e0840156080550d005370801208078070034a4800e0380500048080b31100328080062cea84007608031090022088032db0afc001e02ef28007008008e9003a98803c08f9d0009610e12c00080801d4b0a840c803c08cb3c007808001d30152e4809c0800bdd0e6cd480122c2690000c0800277064a48804e080028d00845c800608002331038b080402ade900032109634007001eb4c0032ba2d98003c080026b005e90801c023e0801160294140052,
  0xe484c002a08000351d11e0803e08584d7000044800a0800685005df0804e0fce04002a8a7ce0001208006a3097dc4802a08039cd030d988050152668002e0800907007efc80060346e0003c6dcae801020800679002b7481ec0800bc3935c948006a10040002c080015d092ea88012115a14005208e920002601b53c006c0800755002684801601e450034a795e2c01b40512ac0050080039701df9c800c083c0df000074803c08026810031cc801237280000220c009c00321871d801a24a4b040050080264b028844804c2b92cc000687b8500008080de59002ec0806a08027b30676148054080672700101480443984c4003c08001bb08003e500c81500dcc9237c028408036610023bc81c809ab38b00001480220800a8193afb08054080011508001190204d9004a080007f02dff481543759b4003e08007e101c8708046080023b06657c80121a7d200008,
  0x292188008a965db400f20801b05000d70803c0809f7d000cf8800c725f2000a00804e5f0004e0802a94ffa4019a01b158010208004d500307c80be080184d012e8880145bdd5000280867753000060805a2d959400300802c3900909c806e0802ea3000af08102082960b00031c804009975c02e408201b300052c80a609b47800d20804ed701d88c807e0368e800962b39d40044080458f001c3c802a080089f002890807e0e9c3c000c08000fb02ed14804e08441f5000140802269096c00a803dc740078080ab7300066c8012080010d012a9880300bc538002408000fb31bc90803808007cd0e1500801208017b300142482d608000ad075f708010080100f0c2790802c0256d8004c04cc20008c08000e9117308817408007f700272082c408006cd06ecf880ae08a30b500002c80786f0b540076080047f02af6080141d35e800760803cd10029f4802a131b380042,
  0x715fc0032e08004b100b28c80261153880024080cf4d0054d080423efdbc00287afde4000e0801faf031460801e080bc450013f4803c0ba4fc0042cfe5480010082b18000e08056d50005ec80221132380014080368b004a00802808003b901dc7080b6080079f018074801208055510003e081080a15ef1000010806098b310000a0a6cbc003c080d5df0002f4802c1bf22c003a07942800aa738e44020a08011d715721080be0801ef70021b481fa4c23a00028345ab000420801da5001404803808014e30031c4808a0805b870003c88024080063d00928080044c255800780964c800240800f5b0081c0801a2e50040004080286108591480127e4020001a0802c87000c2c80f05c98fc017407169c003a2310300018080056503744080240800d2b001e1881561fa1e4020c08008dd2b3ec480880312540012080008b08002bd046b01000c,
  0x8010030012808004080d82b00670880600851bc30002b880b00800ec305e26880d20800509187c8480dc080a8b5009aec8008080099b016b14801e02bc3001fe02116400180802c810008a4802e08059ed01d41880ae067dac006208fbe4f00002880ac080c5a7000150810a749ee4016e605b40006408003df11e39880560f1e14001c080004908001012d5cdd000c08038b7006054805a08023510077888068300398000a2ace1c0036080026b02db588018022368005c28fc900042080c205000c1c803403b964003c0ac2e4003c0c726c006602f928008a0805bf10027e4816a487280004608387fb00039c80e4074f94013e03d1d000140800623585ae880701b31c800500800269220738812a08001bb0ef484813808226b10012cc803e0808851003d888040037e480014d60ae0009603ec8c002808004bd06ddf4803e542c48003a08af9c007a,
  0x80fc3700025080100800b8d018d5080b0085571d000050805e0800dd53c7fa4801a08006fd0b4be0801c08004fd010c68800c08213790000f0805c43cec8000a0ddbd4014008001f303072483be08001079f9a9880361ced2c003805f834000c0801a03016b2c80120800e4b0014f0804e08116b90005cc80545d722c0046080003bd29ae0803e0801a6b001034807c192b0402120806b27000a5880421041ec004e080093524fe388028ae919800140800e21008b70802e080016f08001df025435003808214e500032c804608024a1022bd8803c0809f89000de0805a9edbf400080800e5765943480160803139067d70801a122adc00ea8bfe5800ba10345c0096080213500318880766bd17400b40803b110008048002021a7000280800af31103a0802c2ec5580358047298001866cf7800180800067168af8801a0800bb701f3fc807cb9fdb4009c082705f00072c80ae04a74801dc,
  0x800463d7fab4801e05cb9800201333d8000a0803dc9000c9c800817b45c002201a0a0001a0b50cc002a0801e3d001378804608001fd023e8c803e080ade700a1b080ae02f3bc003c072454035279e9780086080668b006d64808a06cdb800400b16d8001a095b3c00701082ac009608b87690000188062080430f000794800408002dd20b9a480420800f310403f8804e0805a7f00e604802c5e6b34000c35c3a4007e0803c6b0064a0801c083b32f0005e880203999c8004603bb140014873a34001e082c5f70000c8803c08004cf04d80080be08007eb473de4820004a1c400b40a1074000c080161b00d21c80580800bf500ba6c808a08000710e04c0803c1c6308000e0265cc01a25ff68801c2082e8950000e4808a0800dc919d9d0810227b0f4003208031c70025e88028080b66f0058c880ce16d4d4001e0800b931103c08018,
  0x65658006c7dfc40000e0274f4000a080094f0da37080387ed520002a080283d072f74804018b7b400b0083eec300008c811808000d3080021d016405000c05f094003c461ed4000c610ca4004408012cd0e3f0c806084acdc00ea084a0270000e884bc080277f05630082d00faba0004e020d1c004c7b6edc003202c338000a0239940002080059f0055f0803a08062ad000444808c0ee24c0010ac5c3c00380be6f400040800a990710c48038025a6c0016080269b02e050803c080605f0004f88030080051501bdc8803008009550af998808c12bae000340800071102408801408001b70974f0806c58a018005e084cc91000114801e08488590000c0800c036af800d8080058f01cbd8812e08347b70001fc806a2680980018ce6b38001e0800a3d5558f480c81f1cd406520819fab00034880840808425003ba0803c34afb80012,
  0x800f310be3f0809c08003595ead08803421ad10005608005db0ef774800640d048003c080db3100142080961b6eb400640800b0302328c804442229400ca1a1db0002602b2c4003c0bd5b40034080480b00053480600863f7700003c8054081d33b000144809c184a340066080ecad0001088050080008302615883b20ae1d401b808002e7007f7c8006080c7a50037b880289ccd98004208000892faabc803c024aa4000808048190027bc80060800119605cf08004080746b000fd8801808006071bc22880021504fc003a0800cb929b32080d2080029328901480080a990c00b80410ac004208016750063d88032080189d001c0c800ca32124016e0809b27007e2082ca05324c040284416800400276480008025148002a0a6ad40010656c34004a92e930000c080978700044880be2ceddc00120800283142c088006030a8c002a,
  0x215a0001a87a0dc00700a956c0026080045501fb8080220800bdd07356c803c080035b034cd48024080076d0051cc80020883e6d0000f8802a080f0ad000a6c801c08000c70800565031b550024a24ecc00020801529000be0800c0800ef90041d8806411a9c000a20803f7d01aafc81460800029071e30800c0b19e80012080aaef007c9c80360804db1004ef880a6082268b000294803211b3b8003c080253d0369208016071cac023608088610005f880480806db7001d38818a0839feb00063c82cc0e8c9c008e08026ef03849080b402fd480002080055100f3a4806a03fcf00020034070003c08018550018f8800a01d60400240800be900999c80a21033f8001e080005908002870912e50014a85354002a080096b0042a0805803c69000080805eaf00026080660802c17003dcc8082024090007a0813ab700040c81480f56f40032595bc802ec08020510033f0825a11b91c0036,
  0x800c6104412480140800b150015a4800a084bcbf0000f080180800aed0b9b208036081a14000e08117ad00026880282960b8005a22ea8c001e080cfb50001c8805c08073e70093e0800608007bb16b14c805a085f5210000a080280d4a300030082e30003608001af05a414800c09201c00120987edd000018801e08001b108001c1009e4d007808008590c3e64803e08000fb00e4a08022080704f01323c801803dadc000602b860001a04636c00120215180096080219701300c803a08001397f4838802055c108006a5c0d0c003cae3324011a080119b16ed38805c12c29005da253adc000e0a31e0001008001b13a41c080140737a800be080497301c94480120803a13009c48803208005cf0cb5e48024080025f04010c800a01e1080030081dd6b00010880080806ac9020e1880340800a7b005ca080060802fed0048b4801a080038b0454a0802808034af04c7108036080fe5f0014948042,
  0x8023c5003fe4803e3e411000640818239001d28802608031ed000d3c805a0801655000f6880961094b4004608012bf003d50801a0800dcd0f0e0c80360a2fd9300001080d00800b0300465080500803b530052308018061c00003c06108800180807b01000bc880b40800f53033b508060080549d0006708082082e5b5000414829008002cf009664812689edc00258083a00300011080581271a0001eb1a59c001a0e35100036acfd9c0006029128000a08015d7022f8c80480800de501d0c4806808001a30716bc800a08019db026a90808c08002a100f358803610b8cc005e08006b903e190800c02a6a80006128b44000c08012370056c480420f2b5000d808008330336c0800601efb4001819635c00780800e1702cba4804a080e5cf000880813002cca00188200650001808000ad5016a087ae080609d0256748062080025f1495c0802430bed80010080251302d3788006,
  0x800821089df8802a8cbcf4001c0800e27005394802478087c00d2764c700038080036d12682080125b3264004608050830037b08066294a740026078268000a80601c0008083f22f00053c801208b4e1b0000b0802e6788f4000603496800209b0d58000a0800761001ecc80300b7e1c002c01c6ac0010080ed1f000a8c802acb6e6800249c786000480800ef905d750808605d97c0166091f98001e080e66300015c80a86000cc00b624aa8001a208532c036608025cd04d67082e21bae9c00020802507009e9880120842afd000304804c01c29c00260eb6a00006418984000c08001cd01b38c80480804f2d01e7c4807e080006b0ae9108064080134305bff88054080001f1f21808026080247d01da7480460800e3b243768801206f2c40110080452b0005b4803c08002570b011c802a080300d015a7880341707300012,
  0x29dd80186080a39f000d5c843208002330102a882ee02a78c002c0808621010ccc802a06e3c000ac19c9f8001a3108ec0022080031d4da2d0803e08006490eb544803c080191500356c8006092bd00028a6e5a0006608029e300636c801408001fd080043f01c97d000c0886cb100009480b2080010d080010f011251004208050d5000ef48032493168000a08002e705eb9c8002103c90002a08061e10006c480480821be100076480300800be11b93a48066352e20035a080690b00b534803001f50401fe0767500012080011b3c298c80ac08009d9001eb4802a0431400006080006108001cf0a707d001808040eb01c0ec801a08004630c1d30800a0801d530101dc80a408009fd01496c8016bd0d38007249047c000208009711da6a080120c298c00b808059e9011e8c803808542750000bc824a044478006cc77c100030063510003632559c00140800d8d00109c809019ba3c04aa,
  0x8001b708003f50158410060034800000c080021d006e8880aa081693f000524801008012731ee9948060081237300098480d802a60c00260800133b93858800a080014b00e2ec805a081dcd5000810807808a6000020218a40001c8e2b88006008008410f1f38805a1901c40018080fc41000dec80cc361d0402220226080590080bd3500164880067f45e400a002c334001e08012470190e0812e090d1c0028039d14005a08015c102ee00800208056ff0039c4800a04b1f80026081c6d5000b54800c04a8c4002408010690364f4800c02d67c008a08003770083b08060080775f004570802e080016f0a3d04803c0536c4003601a91000380800617008f20800c152168001cc050d000120801115022f44800c08003b9058c8c8032080037304ef70801e08001914423ac802803f5ac003c45234c00369681c0004409bda3300000880e801acb800d8,
  0x800923711634802e0757980038080037712438880300807393005f38805260c27c001a080044f0082008004085ab3500004880080287680046080050903e1b4803042e064003608025010042f080a408007ed00759883429a2724023208018eb003d208018080007108000d336c2110060080165500ae9081e60806a87009dbc822a08000610c14f0804087a0b000600808ce9000510800e07af84006608026c3019e8880040ab4e000240434b8005c08039a700d6a080a608005ab0800805003f6d001a28e160003608010b100812c809c08012293722448024023e4c000a719b20009808014210af970801036a050003e08015910082dc85b808000ad080017b040c35009023a16c003c0802ff9079e7c801e080480b033a10803408026cb04594880020806811010124805208004a3023580800608025d901557c805c022b5c00a8080030100a474807c1eaf7400240af79400080808eaf003094800c080011b01084c8022,
  0x8050030074d0815c080008b16ce48801e0804cfd00882c806c01afc4009603c3a8000c167c40001408004810b0c98801608298e50002c4803e08003553ad290802401c04800ae06533c01300801c33014dcc80e6abac6001c8030f10007c01a2f80398080a2070013e88054081ebc90001c080580a27b0000c07ef7800122ec2b4005a50ece000025a8fe4002a08525f5000038804c0801cc901b5d080140690c8005a1216b400640805d3d005ba4801408004b10045c480d00801a8900165c80a20804a3900870081080269700300080169319e810805008012fd0a277080420ff8bc000608005510352c080120806c83004634802e7a76c0001a05453c001e1c0a50003608001cf0df544836a08002410362d08008096c80000a08009e321e544806805c3d401a8080b69f00a6d48032080319101bfe880286ba678002c0800e09106840801e,
  0x801cf90017388018080625f0006c880280816d270001c88038023ae8002e160f44006e0801eef007ee0802a080023900763c82e20800fd30015b880c00800a210488f8802a08023c503e66c80a008001fd2e4754801e08004d501ac88806008003a15f7dc8803239ad8c001826c314002808016f7007efc80960803c170068288018b09cb80018080073703fca8806211c36c02ee104c080058448b78000c0800d2d103560804a037a84002803128400a4080277f009cdc802e02572800600ff7f8008a937ddc00720831f2700012080e60811b63003a3c801008000350a7acc800e66fde8000cbaba40000a06eb8c003c08007e10059048006058bd8013a08137e70001c480f004f594017a080062bcbfd2081920803dc9000b448114033e140054058d0c016208006ad039068800a082211b00017480420f90f00018080623b00de6080d4b5b7880034,
  0x1ff3a40006ca4f10000c083a9ab00052880181625b8003c3d5e70002c080c15b0019d880f4080366b06ec10800208000e309154c803c082dc110005d48036080025108003a10310a9000a035b44003c080010d04020c8060b52dec001a0a07a8002266cb7c00121ccce000260802bcd002d8c8028080002b3039b480d208000490320a080a80800167014c1080360ae8dc0290415f7c023e077c2801f4ba3f20015c090818d0000288034080002f0800137924d810236083b12b000344800408096c10004bc801408000b580f60c801013e2f4002a080d9b50002d0801e080017b2ef02c8008789ea4000a01e3f0004a090f14003a0800115034788802a23025c0020081ef770000a48036087038001603582c009e100002b40226080de1a7b9c00524dfc4000f008000a708001b70310e1008008101bf000aa0828c2f0a7800a202a0b4011408022f7003624804a,
  0x5cf90c006ab4b118035608004cd01460c816208001a506f90881ec08000e3080010d010c61000408250870007c880669f987c0018099f8dd00000c800808054550051ac804e0863d25000050804e080350907e49c802a080836900cf80817e079a640006080006b0284b8800c029d6000180800047047070801208382c900024c80300802ff50007bc8026402ce0001034ac40002408000bf02d9d8811608004eb01a7c4801608095b10023a080320821c0b0000dc87789398dc002671f200001c20f3e8000c080033b026250803c2eabf8000c5df1200002c0aa5c001e9052600018319010002817c2200006068e74000698b9f80002080094d17011480c60800d81004b28801c186d80008c02e7c8005e080086901a58c801e08022e1000e70808c08000710a1ff8842c1d470004140d0148004c0833bdd0003c0804e08009552e1d0c80320800f435224408022,
  0x827c1f0004a4802a0826f51000078815c0800737045f90802008080e70109f0804808d7945000020806c0e83280034080018d0226e08024080015d03bc58800c08000ef080ac0801e080016f08002230a0e9d00840801e890317dc801e0800bf50063c083a80800ad919887080de080030503bb8c800e20d608001e081b181000d54801e080092b0054e080060abff4000a08085fd00b400805008002871144a0801e08382c100008c803408734f5000024810a125d08035e080084102ab34807808000e906dc2c802a07f818009c080085d0045908038263300001e08002e31398bc8018080aea700079c800c077d44008418becc00ac262c2c020644e130007808053fb00c1608142034af400065b2570005a0800e1d002b5c8012080281f013698800208000c52762448072156050001206b26400240801d99003c94809acd6650007e101d54001403474400820850380014097f6000d2,
  0xcc2c68001c0a1eb0004808012fd270ea0802c0816a2d000dd8807c080052901a2b0801a08081b3000434801001cdac00560801f0100b950812007cc300082080a2790047dc80fc080006708000d311c8bd04b2080316d06ce508058080014b10248080180824c3d000630802c080058f013b3880282950080020080061100aa788028083be45000348802c0801597000ec0808208013ed000bdc803601f05002520803b5f000684800808021130017d480489ff98c0006080213501f000802408001b7056dc8808802aeb8011c08004c10e87f081660800c0b002afc803c08006a3024ffc80148330e4000a08020650090f0801401a4b800060819c5b0013dc800a0806d990166f880680803d21003b68800c024bc0002802f3700038080162500730080720205b4007e08001eb68b0a082bc080b93b001f68812e089d31300005c80060801b830043c080360fcc04002a2ca28000280845a670003f082308ab4d0018a,
  0x81f5af0003a88024080c77f000120804a08008db01c814801e080f341000a7080e89be98000120801a7b028b6c800202b288006a08003b303c924804a0821d150000d081320800959002a1c8144055d2c00100e1fb406ce0a3f3db000008800a0800a7b0113c4805a231a80004e080493701908c8026080035b1e06088040080007f080068303bb690006081dcb700081c8024081b42b00051c80620801139000d00801008012af0059a08020082250d0000a080161bd89c003e3e5e38004601b72c00180804409001b5480b0a850e400180cab64001860574401d4020d64004e45b46800100801025009f7880260810e1700031c809401d31c00500800095093b0c841e0800419013ed882d60801e2b0035ac80e4d8f7bc000e08003a1004738805a080047f0034cc802e846708007408300d1000a408024d13a080004080112d0315f080062d963c00300b253c007402705c005a,
  0x802e8509c960802408032ed005b68800203ebc4001c1c52dc00a808000650398f4800e508e50006a0800a8100525c80500803fdd003a3c800a0222d8007a081f72d0003ac80702989740032083db37000290800aa3530c002a08cc77f000018809095acd8000208011e7004f9c8036100001d895088809c08003df00fa0084380804903012bb080d64fcb540060080577700182480780ec784002009b1c9300001c8154079b54005c09feb400fa0256e0000805c050003a05625c005007fe2c006c31c3b4020408037750082548010806b8c001204b4f8005c1513a00004080097100d93880260800713092d04800a08019cf0152b8808c080d1e300412082888ed05002b20801dd700759481920809793010b38802e78888c001840df7c0012022a8800181ab21800060800955924564801e2dd0200086081a4e30007348076,
  0x8211b700021c802c08007c30a4d7480589caf5c00f656460000c003a980003e083c3c000cb8d08c0006081cc4f0000a0810c1a9b980110080035900d8b883841109e000ae0bea8b7000004804c08024d9042aa48012080455504bb5880c8080360502bad880a008010fd26b6f881d0021cf80012029464003008102fd001304808e072948002a08012b9001b9c804808001eb08002ef01d8d500060dfdb8005418f660000e12f8740040080009d5d792c803c08cb1400384b4a4400d20801d53119f38804cd04a6000120809ab700078c80140801073193cc4804e06cc28006c317120001e081dd590007248022157aa0004208001a54d87f481f40800f95046fcc8112080096b2966108104123d2800060800dab5d1c8480100800185029064808c242834004e0a79a800a0080008308000d32916d901860800cf7729c84848810bb2c000c080555b00047c800a,
  0x69f1801400800b89086288819c03e520003808b4731000050800a08002f509117c806808000ad0cf4848018087e70d00004c802808001c9080031d03e7cd00143b9ecc0006080082900a32881000800199080047f01957900661557b4005c5120e400760801ee3006408801405b6c00060a7e700000a0e229c0018080325d000b1c808c080015d22eb5c8024206f24003411450400140f277400305f29940060d941d4002e080aca90004b08120c67830036008008ad001bf0809e080150b00698c803a08017a50323a08504922b18001e07a49c00380d4434008e0863d0002013b6500024202fa80034717d20000e5041e400180800ae51951b4804c6b7e04001a2f8ac80004da58c000621d206c0070086784000e0800097042100802e0198cc003201bdc00072235844000c081e93b00026c8028,
  0x502738000420f7c00012083418f00006c80120801999010f68800e22712c001e080010f40c0a0805a0e4d4c002208003370172988176b72af40046d127d0011006f01001320800fd13effbc83f608079f7000bc0804e1f564c00341f7a9c004201cf98004e49a4b4008c08025d9035144820a0809805000af0800a08314c30000b4804808007bb10437c800c082d2e10006fc802c0802027000a4c803624457000240802cef04b448804008008db0b11f880480802ee7000f1880b408000df26aab0800608001eb00972c808c0806539000ba480460ff00000364c20e40024025ddc000851e86c002a0800277391d18807608012fd04656c80e024ff340024071bb4004002ea9400240809a750004a48060080005902fdcc80084835bc00160836e7b000090803601cadc005a08003c70ad130802411c778001e0800287006d1481a00825709000104839a,
  0x800685cfba288030083aeb50001b8800a040614004e083bf39000108807807b6a8004816f1e8015208059db0006ec80f408002e35ebad482b4080af7f0001fc803a081090300048080a80800971baeaf080a40803ec300884881b60800d8703f07c80c408056ff0219b4821e080031d0167d880180800cfb0025288022084570d00045c800e27c5c80042080907300e9548052080073700b4008018045630000650238c000e086351b000238803607bcc40004080341908b44c803c32a26400483b61fc00f808057ef00115480fa08001df04fb188224119e0003c40800b1b050ec8812808804b300002880960800d13002e04800c0808281000c14801c08005cb093e7c800208004cf0d1c08808e1eeab400260802af1000ac0808e03e5140078080260501beac803c080124104bcfc804a034ec8004c080035501eb108018080009d02e020807a08adcc000408011470bf82c803c08013c300c45c80905e62fc0002,
  0x8001070b5a50803c164a58002240ef54001e096d075000018802c0800199032180855c2d3a38011431dee00014270da802b2080a2c50007e4804e260d98002e05934c002c0803dab001d848028080043f004c8c800c0801aff033cfc8086080275f0036d0803c080016108001a300a6e9007608019b11787c48026187ea0002809de90000299847c00c62b6240004e3bece4002e0e9448003c080dd9b000ab0804e080480100039c80c009c9cc0006d2421800260801cb700248c802e84bb800038080010d08002ef017891046e190ad401de36e2380060080032b013ea8802001cb38003c080298f039d0080580805aa301ccb0802a080050b011bd4808a0800f6700a87880547bbac000f0654c60002a0800013080064d15cfb5002646ef4000240808047000388809c044bc0004e08000b308001cd1e83e5000a1bf810002a080029300da7c8026080026b00c3b0803c,
  0x4a788c013e02dfc8003608096e5000a9c80280807e670011c4800e080383300bb6080101fbf0000388c9fb000ac080276d001218801a1dabec001008014e703c4d4802c03cb8c00600800977011e6c803a29c5f80042d49d3c007e0aaa4800120800047053d3c8030080b9f90003fc80906c954c004408000ad01d3cc8088022f5c01a003773c00d008019db06455482f01642c4004c08004eb074e8c808a080040f0e9af0800208006bb00ee84805208008a55ef5a8801acf0a7c00520782d0015c08008dd003258807808148d5000a0881b20808f65000df480780801bbf0e16dc8070081fea9000594804a08014cb0013c0804808011d1005d70800ca43ca8000604963c000a01ea6800660388ec00087c54c4000c08ee21700001480340800f5b00cc54804425a15c00b89e83bc003c080064700c3fc801e6389d0000e059cec0042,
  0x4cdc4009e932fc0001608000e97b384c80200307f4000aab42c0003c0873397000198826408000c1100980800e080015d02c2ac820a0841531000370800a148d7c000e080051500d82080960805d3d0002fc801e356918003a080be150006e480120800ad99b0460808c0803d970025a88106080013d50b07480b608016d3019bb0826abd209c004e03dd600198080444b0010d0806a093ba2b00000c8018acd73c0090054234003004527c00ae02cbb0010208019810165248030025b0c008a080434f000dc8802c0199400088080006b03dfb080026a4564001c080103d021dbc804808026c3003b4c80021bbd20000c063d78007c03a7d0001a0bf3917000004803608529d5000110801608005d500891c80b608000bf080032b02219901502255780442083d2d7000084800e106208008a08002510062fc801808000d30312ac80a04dcdfc0078145a1c00f8,
  0x801b4f009c4c803a02c71800364bf7a40026080082102df80801c2fc268004a0800abd002cbc806013e6ec00280800269071afc801e08005652ed3588014057440000a421b0c00662e4e2000382cac1000060d5b8400062defd80004071cd0002608002f9008fa480f608034190007e8808e08298ff0005dc802aad1d6800602a0ee8009c02e7100054b2f218000e064f4c0076811c800050081a9f90004608018049af0003c08ac8e3000038801e0801c2704136c8012083fdc9000088802a080351d01e29c806a08000f13a5ed0824208062d500beac80e80801c2d001b6c822e08000ef080014b025b01033e069de400060ae5f8005a373ff400246f6b0c000c0f4a54006a08000670800185304d71008c0688780028080075100ec88802001f83800220481bc00149c01b40036058090004c0da718007e,
  0x8cdf6d0000908054394ea80068080026500f2d880ba02c89c00c420b11c000e080976f001f6080229fed9c004e02b5c000080809d9f000770800408002870074e8800806af1800221f1694007208a2941000090800e900c4c006a080013d1d340080180558900230080064900535086161131cc00200813ea10008ec803008002330208dc801e24cb38001c0800dc90052508006080bf4d002754809c0915d6300003c8014088a00d0000648046087de6d0000788048063a0801020802c230005dc80446902cc00180815d13002b6c802808032090126e4800659067000d40800641021598800a080074f1142ac802607a18800100800a930042488014080296501bd408012dae5ac006a0801ec10174d8804208009070252e48014081014b000494803618ec30001e1c4474009a08007792640c080b408035d5002118839096928800bc082046700044084b6147ed40054,
  0x2aa28400300807ca30002ac802608069e30111208022080c3710003cc83ec080ba7d005aac82981eb49c005c844bdc00420800623007288806408018b90b04f08002119864004ca1514c0074080059308006c5003cad0010080051100e934802c069c5c00040802e33012dbc8014392b6c0042080227501816080040804ac300ac3880b00800283043b28814e080263f001764803888a92c002e0843f510004b080122b57d4005c05125c013e080066501cce88004080050900b550804208001fd014bbc80740802d43042ed480240800b0301ebcc805a0800f5303dec881fe08003fb04f45c80e8081e58d00066c8098080316d00569c802e08019ed001590800c0801b25001b1880240802a9700189080d208f454010a080060d002ba8837e26a014004c76181400600807ea7013614801409e764003608017a5000d3080469c4d04002c1ebe540004080343700233480060803a1500abd8800c0800757171f608018,
  0x7412dc0060080159b023e74804e01bdb0000c08019b1014d48805c0820ab3000080802a080a82b0016f480f608000e308000fb08f841001e0801139116534802a02a2300010d01430001e02e6d40054081e44b000f8480f00c570c000c1cb8ac000e6a8878000c038680000c072b18004c082577d000ed080743c3238009028695800705359f8003008048a10086b8818608018d10123fc80ce08001a529c560818465ca780026d2448400360802eb10007a0804c0802669055de880261ac5dc00660800c7301a81080340801aa7011da8802a22ebf4003c553a7c003809f3ceb00001484da0800167020458c02e038154001820b44c000808000f1115b5c803cb343a4004e082cec7000ad88016081d633001824805c6e8b5c01b4a1b6bc011c0e6af4001608300bf0005e8801222371c004e0800a6f00d818801e037adc0018,
  0xe2668001a083a50b000194801e0801bbf0081c880900b3728006408027190144c080680475f0001208000ef6855ec804610eb400020080089b00440082380800d55001770803c080022d023208804a0c1f515000004831e66d6e8028c08000951017f0803808004bd02044080040225a800140800cf7001fd0805e0800e8f035694803608069c50004c8805a9c8db40006100128003c08009590069908140024fd000d8020c0000220802443000b4c800c0800199057abc810e395d78006e94361c000cb6f47400b202da500030086fd0000e06b68c0070080384b00eba4800e0804fff01ea5880dc0804e9502c400800cda2668003c080076103f930801808014e301f740805409a4580042710acc001a04f7e000b808000f168d2708162080b50f00062485420e3428000609e624000a08001190800293027fd9001e62c76c000e6c55f00082,
  0x8006a300ef94805c08517a900003483c4919cbc019e08017a5012828803e0800ec3301fb483960804357009eb0801e13dc840010080025700a41c802c0c277210000048084097754000a08003ad1fbd2080120955aad00000c804e080047f0800529007261001e03995400080801567002f5c80f008043270433f4801608034690008e880542c8e600012080201b00f90c8012050f2800302da0f800b008f453b00005880063e1a840004aed68c001e0820cdb00064881080808eb10014588036055d4c005a08005bf0408d8821e0800293d7cbe48004080098f00fbc4802c080848b00b90c804c08033b900345c802001b5440054107c24004e080016f03c860811e0464dc005008004e10065fc820808032ed001014801807e03c00f80199c400700211d4010408025010fed64805208073bd0045a880601921980048081e151001098808003ddd8008e03e1cc00240a2144001e,
  0x8051a70005c48032080114500707080220801a2d004644802008016bd0084ec800a08e2780032080006502603c80b808761bd00006c800c0808f710001a480e61d63c00012081689700013c80723656d800660801645003f948094080020b00c21c804e080018d1405c880480804705007e48800605bddc002008003df0f391c804e1d4550007e0803605000ca480820805a13001650808039bb900010055950003626d564000c21de0c00ec9db46c010c046c5c064e5112000056080dbb90027948006663c8800780ad534500000880587b6a9800c6080036db91e6480544c3734007808038c503d8848008038dac003a08000ad056400802acccc3c004408002dd00759480220801bd705a420804a08000e308c84c80041ef534000208025cf0043c080120825e190006ec801231f8f8003008007450592288090080139300159880960c697c006003b384007c,
  0x5b8dbc0030080043f6daebc80540822471000bdc80060835b37000048801e092d8f700000c803608032770357608008d88fb0004e33290c0006085f25100009880180f7f18004c08009ad0055e0800e0808d0b00050c804608014a1009d388024d4fcd0001a303fa400be080006b07a580803e08031ff0005748060080266501458480a6080005308003fb0773b9001a1e751c00943075e4001808005d598c124808008000f1017084816c080227f00237c851c0800089080025904902d01ce080004308001f703fe41002c053ed8005a49afa40016080317f00caf8803c01b03000620802e030899ec81120e4a08007408010fd1310c0801808141c5000350800601bca4000a080221b00acb0801a080637f00050c8024037474000c02dc740012080567100746880180800167024268807c08002090f1bf080f0080169f21de90800e0814b390002cc80420800fd1002f908028071940011c084249d000038804c08004ff14d69085be,
  0x80183700a1b8802011a2c8001e0800fa1002f2c8016073380004a03a894004208c773300008880720deb24001e0c84e8000c0803a03027010805208001bb080026901161d0008080013300e72c801e508ac000843c5a58018c0800337114520802a08155290001048046080007f247d40802a23592c001e08021130029d0808c43c888002a0802141089ca481320805c090128e08264019c8800a00817df1000108806e08003550430ac80c4319d4c00de1e5028004808201bf000138800801bb9800ac7d4840005008566290001a0809c080099bd196a88022080017f00c804801401cd14001c0801c450062ac803c080359901746c80121897f8002c080025901001080160810e0700063c800e0818bdd000d588034080ae670005a0801208007db00303c80360801813159f9080b06e1cd002040803c65019d08836c2d43d0033c132898010008129d3000138802c08006b912a9008052,
  0x227b400700c2784001e0f35d000060807d63000564801208001b7014040803c35995800180800fd1030858800c0800be900510080ae09af4400022543600004080013701cfc8803c08001eb080033b02b261002c0817c1500116880c44cf14000120824c05000234803e080150b0824e080300800e7d00e3c0801008038e3012060806608004fd00ddf480260472d8001691268400120816025002ec8800e0826b9300092c803408005bf03668480180800c95021b7c8032080042d0e4be0817204a27400480e02a40036080657d0192c080267585f4002828338c001a055630007c08005e77aa8e881ce04b68400440804a0f0003dc8052c3c93000300a1a3001140800aab09e05883ea07a81400500800655368684804608028c10061f8809e0c4d0c000c27595c004808402c000a0800b473cc0f080aa01cf1c0016080159b11e41080ae08016070502148156,
  0x80132700d898825e204394008808000a308002a501d3f50012097ebf1000018801202432400440cb8513000004801631c680004a04178c00049c03b400de34c038022a0800b3f001a0c84ce10ca6800060d04bc002208027c1007a288032083e7ad0001b4806401e60c0090081c919000cfc800c8fff3400125126a00024139e180038087507d00002880041dc2e0005455db980096178b3c008c065d8c005403d544004e08005c9089e90801c080027703b1d88018023d1800428044140002080ac61001180803087bba000042348e8003c080101f00bfa080e408002bd20f9b8804e08069df0035c480e0080045db8300480e20255d8000e3eda7c0102080076113cdd881260801c4b002f9c802e0269d000c8080011902daa082e2032af4000a0800773d024c88476081943b000dac801c0800f0b055b3c8018c02b5c0014,
  0x83bb1b00051c81a4077bbc01a40804ed101b6cc805608dfb8003608374f9000074803c080e6ab0048d4804690c7380008080110b04bd58801208000e5087514801208067790003a0801005598000320812889000a9c8064024ec4000e0805a7f005948803401ce300080080016108001910995f100062c227c00280807b5f0019d4807209c15000380800b89006ce080780800623215ab080903ce410000c081b1670001b8807889bfe800721e1754027408039ef00069c810208006410a75f88012080159100eacc803c058224000e080c767002380803a08003591188fc8014d4031401de0a5af800680800b1100b8a8807e0800e59001ad4808e52224000662f057401e2026ad00012080082301774480880c998400480457a40014080183501552c80520bfa6001282c0030002a0800c830753dc800c36368c009677a8c800288623f80050,
  0x8002412730008066369e9400861ccaf800640800e1d3bade0803c0804243000d6880080801bd901fe38803408000d304a2508032cce4a4001e08a350001808000a708000bf0320e100160efb8c00e008000e508000ef1647c500d608006cd03dc68800653e3a4001e0800dcd03a440802609827bf00001c800c0812ccb00037c823402d14c02d4080cb710029dc801e080232900111080060800295080089f007165008c0802285000b9c805ebfc4f000f00805b790226b0802408003cb004458824608074e100fd5c80b6022310005a080113902627c800c0f297400a00839c6100006c801e6160c800089af888001268b8d40004896b8c0026080ae71004940803408086ef0002b880320804819006b74802e73c5a8002001ad680034acce3000301786b0027608d8a99000024800208005bf01132080460b5b240014080f02b00028c801208010b102bbc880120810499001d74800c7c8af40034,
  0x80281b001f7880940800e95002ee080320800107080015d0240f500dc080963b0081248078cfa40400082d82ac00220803d37001080800203744400180805f4700046c802a08151270003e880e808022e500ee0880502d4bf8006a0c543c060804ee2c005a0800167015350806a3e81c4005c025f6c0112814140001a1588e4001c08033350162e480020804e85000b908036086c04f000034803608003df0a1998802e07581c009608030c707d7f0802408281f500061880020ebef4004808008ef0092e48004080047f00aa048050080336b069f34802808070f90084fc80b608001cd1e66d08070642bd0000c9af548002608f22400d265055800ee0f300c008c0cdc940492080112d01fdb0803409154800c00803f3b01444881ac08047ed0056308012080051b0604b480180800185068e948022080007108000b525d71900142b8c500016026c64008608072950024f8807c,
  0x81497b003228802008028df05e64880c4095730000202fcec003608053830012a080183b3b90002e08024cd02589c80420800e3b00eb5084100800191085b10803a08004a9003324803808dc2c005e08007f7498930803612e2d40150080023900fc0c83f208121eb0000e0800608a2cc50000bc802e0801a2f004c688030080062b055a5880480800f430d1ad8800e789dcc003606314000046d54c8001a081849f001a44805e08000fb0477d880260575e400763c3c3000321490bc002a08105830005c8805a08067df00625c8072080751f0020c080425553d4022013929c00b00800773431f8480fa70bb8800a20802e0d00c2ac803c7bd92c0186080094d002220802036ce6000400218a0005a100005906678c82a8100b8c009a04c48800800760e8003008005f33f8288802a0f328c0058136d1c0002390800009a080100f001f148062,
  0x100001d1403b880d208004c70944c480de08001c925d2f880e602821c01060797a0033c0561a8000831ae880006081653d001094801c3e78dc0014081f73f00144482dc2b942400ba1877c0007c02e998005066f7a80036bf0b64001608005a70708f080440802c69000a18802408002ab095440802408010fd006428802803ff48000c082897300015080601c5f30001402250800460800bf5004df480540802bcd047424801a08006830098c0802e08003d102103c800e08031430089d8803c080d855000950803c8a76e800dc11e3e004200822e130004e08224044f3803520975e40042104430005c789ad8000a08000b5bee20480020950e59000020801e08593650000748024cc5fb4001e080022d040b20802a0af94c003a7ea398000214df5c00220803d730010b080120804d1b0040a480261108a0004e029ccc0016,
  0x8025f900238480d2d679b000a00802e2504101080147e6718017a080b951000b54821c818a4401260ef0f0000a0c0e4c0008080009508002690dba55002e09c0f0009608046c702336480060e683800240800089080010701d1f100180830ffb0001208042080085f1b47ac8018084ef0500018c80ba561a0800b4084e6d70000f0803203cb2c00400cea6c003209d1a800d608068ff0008f480c206638802fe29ba6400386be9fc004c0a19640008b0e71400400801a0311ff0480383bc95c016c22073403e6080032b764d50803c08039ef002f08808ebdde9c0048089547100006c800606c0c00020080015d01570080100818e59001e60804a082818700013c802408006f108e9e480520801e4d00096080020801bef0cd9ac8010080bef30007d4801e4b270000149e0338001801c5680034080a93700684080180850921000090803808021850657e08004,
  0x803f3b000fdc80281e8214000e0e53d8001e08005b3074d1c802e08019810881d080bc56e5f800f4080017b08001af00bc1100f60800373a5392480180417fc002001e6bc0006083a3730004888004a6ef60000e04eaf400d202182000f608002231a71fc80fa080d2a3001d4080326560b4000608015c103f6b0817208043f100873c80260978a000227aaf3c0050701ccc00460ce5500002052dcc00b40806f6500022c814e08190630000a880681513d801c890221802e608003d11383b4803603bbb00006080a7fb00099c805c0dc52c00a635b5000056080125f000e2c80f6080089f09b39881b021bf980042080018d009afc800a038cd00018081f8ad0000c0800c1d773800242950e0007808003c72979308078080002b16f800800c0230e8002a02889c008608058ff001fa8800c01a3b0013097b630009e,
  0x8032b7001acc800c144304001e14ace000700817d49000a80803c182088002649282c000cc9613c00460be5d80054080023b0d8e70801a0800fa70011a480cc18ccdc0018193dfc0010080016101553480420801fb5018810800602d99c002667e9f8002e080755f0026f48080080215902811480289d419c00f0086d5050000e481ce4d2e30013a02557c017204fe1803e4080311901dc10800e05347400340803e6500099c8008a44d0c003c08004a900e0548036080db17000c98801008008f966f3a880ba0b394c005012efd4005e197b08007a0726dc005e086789d0000d8802c080d8cd0058408018080279b001030800c0821acd0000988024034210007c66e268004e02e9440062029978014e9940a400860a4062900001080c00803db5017a70814e082cd91000b948402080006b080069d029311005c080047f00ee788012,
  0x80119b00753485747166dc020607d0b000220801c13034584800c0802a0103c5f4804208002f50982b0803c04a1780036811434000856d67c001e85d8a000240e6c38004008004e1627c788026080134f009e5c800408010a50629f48092080073775e4a08022080217303135c801e081af8f0002a0809c0800f590370c880082058e8003408163f10004b08078080013708005c901be41000c7577880014100003b351500807631db5c0020082ba450009bc80fc08009f70a679c80540805b7902ceb480460800edb00bef881d0a47898017e40fd7c001408053b9001154800608000e90800167014849010c02b8c0005a4aff04001a053b78001c08003b9684360802a0a3554004e0800b8d00f9308084096d80f0000188090403e4801080800a67996c48806e0c6c5e5000004824c0800bb70682cc819c0800c0b0bfdcc801a2c5108003c01a8a00052080019100918c82061283f000de,
  0x4a27e8002610851400660800e71001f4080401e48c00024080019101e9d8803615de3c000e0800c5f33bd10800612a09c000a0800dff004a70809c080005308000b573165900140802983000eb0801802804000cc149008000408007c30532e080500800053255700801e080027708002ef040ded004c02a21c063805693c036a02b578001222683c001e18d1b8002408002e702304080140810d27000f08802403e8d0011208000e301689c807e0eecb0000e0b3504002208028d502f370800636be14003635740800020557a400063c20f800360808f4b0088c4801208001f723a0b8804c0a13a000208b16e0000c0800dd5004018801c039d5000c0085755f000030801e02afb4001a78f920006a0800617a21c2c8024019e9c00a8080010d08001250105fd000c0a107c007a1b3b3801540800b111e5400802608009fd0030348108,
  0x7ed1f400120419a00008257e700076d166ac005c080062f0086ec80cc0cb68c00120800251d4f110804e080ee7b00010480701230840152080ef27000910805a0883e07000064810cc4304400920801337000f208010025bc0007209038400f009d4d7f00000c8158802a5400904156b400de0806a910007708006043cc4003402028c0024082b17d00006c80325e51d000280ce2800038085256d0000b0802e01e4ec00180800e9b010b0c809c080050b1a0e148036094e600026342e6c00e80800595020e7480ba72f330003c53ea5800508b4f98002208012df136d048026080028d01301881d2080631700243c801a0800ce3008ab086b2097ef3300000c800e081bd0d0019708096080061100e764801208000650cd00080043650e80038080434f000488803c0809103000f508054a4c788001c055110005008044bf0078b0801c,
  0x8001cfda35808006287c3400d808098e30034bc8098080079d00d05481142a03940414080062b53f284804204d14000040802a97000588806e067f04026413a2c4002208000a308001bb257c71006e0800e57016f34800a0807cf70002a08006084fb2500023480240800ceb09cc84803e0800fa7009550801608b63ef0000548042080264b0691e080120a083c007a27bfc8008209c93c00189b64cc00141ffd2c001e966cd000940803bb70042788006080011bcb4cb4800c08001cd009d44805408002e70062dc80a431696401188b6f2c003623b5d80006035604002a01e078000c08029210a5de0803c0800097562e48812008707802b40584c000100815eef0008a08050080079f2aae808046080b70d009924801808044ab001efc8146cc58b803c408060bf004ad0800202f96c0078134474001e082bb1d0009808022398874005408498b500018c8048,
  0x22e3dc000a08928b100003080600800049031770809e82979c024c01f1bc000a08001b10093a8810206f714005002e67c001002751c00ae1ad9d8007e08001e70862d480180808fad00051c80360811abb00297080020804fff001574807c080770500f72c800608070c7001368801408a28000100805123013560803002dc0000c0080001f080002bc2bc81003e0803c01043e74801c05445c000e0485b00004085d88001ab2ec2c000404c35c002ac8e5d800de052e6c00f8080253d030bec80be2cb41001b80800151011a8080522b1a6c007a030658000abb6f74001e6dc12800140826527000950802e08009f5005064800c405c6c00980a799c011e238c50002c6efd0800641d373000360856e810000e4800608003e5003e2880060800edb00828c8012087ea57000108803212694c0144b4d2ec002e,
  0xdf8ac000403bd0c000c52667400200204c400a80806ae10013c48012087d4000400800aab031440800603fe7c00489163ec00a89ebcbc000641446800060876ca90000b48066d8b8b000c6094f5c003c08097eb00f6cc80cc08000e907e594810207b990027c08030d7000ee880e6085954011e027bd0009e4d698c01ea5c82c0019a08007510143e480703b0b44005008219b500086c803c08059ed007324800a0800053080009505a901005008c920001e16e68c00360801db70035c88010092214900004880240817905001ef08020100006d202bd0801608021590750fc80309a5a4400080802bfd00157c800a080402b00df20802608a425d0000ac800a0800cbb2b32008024080029514c2f8807208028bd00390c8056031e080094080229f00db00800c093a12f00001880242c2860005008003a1080066500460100e447f6d802ee0800e9b0019ac821c,
  0x87020700015880b40800eef0066a0800a1d46b4004a08075800100805c1d01cb1880660824cd70000b480140808ab3002a4480d0030954000c08f7f8b00003c802c080611b0027448058019a4c00243f105c003602967000a208017770ba1a4804208024790016f881c20b7f0c04da08011830109b08218080092f0755008054082e9b50008c8801e0802e97000784800c22e01c00180d3ba4005404a83400062daf600028080314b007050807ec954cc0072069c90000602ccac001e86cf58007e0801381002814805c083e3ef0000748070056a9c004e0800097157d58c01a0804bb500272c80225f850000080e73b00108d260a0002208014bd041ae4804a4233680882023dac00120808dd90021a0801682b75c005a08054b300960080260800191012b5c806408007eb547f14803c5a10ec007808024cb004fbc802011f60c0018,
  0x80a69100518483867436f000400e8c5000420503ac003c08b5f210000b4803e0ae48800286eeed80026080013908002d7016775006695aef0000a3ba33c003c16c734003c32619c001408187af00286c800c26f35c000a0800b7b820d88803c080052700a38080140812b87000308801208016ed001ebc80300986b6f000014834c06369c031a0802065019cb8801608069c10191f480b408025f700e4fc8048080020b041d9c804453c30c000c5f0ad400241d2fb4000c0800fa7018de4801c0213fc002008072190018c480180871e4006a08076f10004388054083ac000300801327002820802604b33400a22295d000602f1770028c08000c5771078803008a112f000018802c0800fef001b4084f80804e2b00c3108036109004002a0864e3b000050801e081411f00017c803408e565d000054804208012df1fd478801e0806e77008c34802008002690072c48012,
  0x2c03c005a033730003a046cbc022a0804b1f0013e882340802273005060805a0827c070007f48196201a8002700800295006060807228c7ac002a08038d7020778803224ef5c0004371de4007208010c9002118807e0c7e540042300000356d8988026043c54007808005cb0875d4803c438bd4002403817400100800745009f0c80860391100036080c547001534801608000c501e828811414bb30001e08000e3080024b062cdd019207857001400801fa5025c70808a5b5694001e080022d051680801202179401e654cf70020462667800fc080017b009cd0801c0800bdd0e4b888096085c14000eae707000787de16000220800b6501e8f480660cd050007208002c5065c04806201e8c8002abccbc4001008296330001a4807a08000950f4a008012183044005208368cf000798809c080016102a000803c080b980366,
  0xba19600208080008b080059901a7f100900801093001ad0804808603730001e0805a08000355edcc4802c079124001eb16d48010c08a7ad10000c080f05c2e600008080ba7f009fb0800a080d1030005dc800e08002a53ff760803a054f0c00c8081610300034480245806f4004ccddb14001a08002690569c880120800905118aa4806a0800283021c30801408079690007d8801c08005d501a1f080603cc450014008000c10800329023cb103d60923b6900003c800c080a3010021248026d8d6a0014a0b147c001e0802527000730804e080883700ee1c8060080116300176c803c0802345001dcc801c230a0c00c00800e4b3ca854809c01c32c0036129f600198121a7000920803b5f00ac04803608009d900c22080460800c6d004794800208002c507d650801208005fb8a1054800a04897800780806779000c788096080399b0006248080080052f01b79c8022223f3800247bbb500002080003b0f8f8c80b4,
  0x3f8ec002813206c0060080f96d0007448036033258001208050ef037674800235c260003c080bfcf001778803a2562cc001208001eb2762d08002031874001608000670fa9e080725327c4006ecc6b6000e208036cd020c04807409b104000a01cb60001e080038f6faaf4800e082289500027880040c27c000380ed010003608034910005848034080026bc5513480140808a85000244802a080440b03cb0080ac0802cdb00fd68803808001b70096c880a0556f68037ead2ca404460800751b136d08064d558c8000e08d9d4002a080a43b0005f88046080133700dc5c806c0eee5400a825236c0002084e4af000080800c0800dab2856f8801808001330936f88022080098925b834803c0823da100017480087aebbc00b408009551bf5448022860640005008013070023e080180801b65102530801e080072703c1b480c4080036d00566482d82218dc01ce,
  0x6d9b9000085dfca0007801e910000c195d88008e080124705d84c806008174c5001af48012168408000c649b0000361ec8f4006e080024b0116788076080d98b001bfc802008003714e047c8018b88b14002808008f500dd9480c2080123700393880a61b4f5c009808086d700ae4c806408045ef028b5483ba1fd6d0012629f18402d608507550001f880c608005656f4ddc80d4089ac9d00005c807c0802f090625a48032020888000408002a5934440800c08035330366488014054500004e3c712400160399a80008080a9a3003838800a08001f70e133c807ab072e000040800f1702cf28800e25b9dc004803dde4004eb4cbf0013e08012c102902c80be08055a900052880b602405c00a808003b30374ec8076283fb00020080374f0048d0800c08210800ca08009eb024fe48038080112719652c81d404507c04780802a2f001c2c805c,
  0x800d03009e4880160d0a64002a080327700082880068168ac007222bc18003608001192c2f5c80426709680024081e917000960801208058f100b04c802c081374700014c80a6080006703ebc8836c0801d63044d00828439df1801e4091e6f700003080d20801ad70887c4800808004490697e48034080014b02303480023da8f0004608028ed001bcc8026756c68001c08000c5089d00804aa3963c00d00811813000cb4804208574d90002e8800c08006b903ca508026c028840006080565d0034e8801e01c054002e7191c00014080038b004e98801816bf88000a0804847006a148024080664700b00480082714cc002a023168001808025b10378c880180af83c300000880f6082603b0001ac8006085ec0d000050800455d7d800265eca7403ae0801a230048a080280860391000090850008067e50009d0800a080020900e7fc803808003f1028a3c800a08013930018d8805a2065d4002a,
  0x445924048c30cd2401dea67340006616f08c003e43bb9800240800e57090b508022093c95700000c8060080006d44daa4801208020a1017bf88054a2eca000aa08021c10b8e2c80164e1c200014086147b00008880904fe658004c08001c100c0008164080007108001a52c7929008e0808f83004a94803203c478000a0800ed52cf16c805c0f100c0046080006b07c0208006080042722545c800e88f948009a08175a3000114802c0b63cc000c080051100d4d4800a0d3c8000121310f4006626b17004d642bbcc029a9460300010080267b00c150801e100c55f00018c809c0802a6d004d94801808007c9002b2c802411772c002a080011b033690801e080105100d08c80020800463006c1080060900c40156789bf800fc01976000b8044d30001434a8b8000483afc00020080008908003d1023381001cad8b78003e0884bc90000ec8042,
  0x80b381001bb884242eb360018c195ca80096080078d005dfc80a208015f7000eb88042427a04000202107000220801ac902cd0c802408011d73b478c807aa4a7d00060081ad170001d0800c029068001e11a7240004080042d008874802c080183b092134806409f4d8500000c801402c6740052080006508001f311a469001408004a30a0460806c2c1e78002a080eb61003c14808a5bf4e00046769aac003e0a6e2800cc0805e3901de0080e254c2ac0578080296f004eac817208004ff003c78810808ff3490000188116694f84003c08722170000ac802802ca6c000805b1bc00340800883002ff480500800a7b1ad64c80340a2f8400321fa780005a0838dc00120ab3c800820801cc9004464800608001a331e76880240817add000210800e2a395c0028080230b003054806e2326d8000c080048b01c9308046080010d0800335059b8d00a408007cd0096448144,
  0xe4cd4011e08033eb08ce20804246c83c00201a537c001e080a3db0007608052080b1f5005094804e407e2000260d1e0c000a0800bfb015cc08044081a4a70004288004049cb000b60803acd051014801e0857863000058803c0812943001c908018025a200004080002957ca088008061aa8011a050b3c0166112308033c0800137056f70841008008f5030b508024085038d000268800682643c0040080a44d00063c8038853d24005aa351d80084080158f00b390806408003fb080041b008539000605c94c000608009550e0f70801a080051710fb448018082601700031c800653ce6000120e5b7c001601c2f000025dd00c0076080136d3683a0807208001a50c95c480300802975001c448024080247902cf0480060802965003cd880920854bc00641ea794006e080052f0959c0800c01c17800160819b7300014480560804a7d0028f080a20800313111d9c8192,
  0x8018e501928480e63f9340001008007cd0154e08014071918038e10fb9c00e6023650000a080281b00234c800e08001251b7fa0804622ab5c000682c9f800060800ce500288c8090a636ec00361050f00054080162502c5088080080103900ed58800408fd00005008337a90000e0803615f0dc000c053df4001e0b702000b40b3678009408042cb000b70804802c880005c080030500519888160800fd3000ee4801c08080410007bc80327ee500004632b6bc00620800373030490805e052c1400022feb50003a899ed400380802359028e34801608044bd002760800c0800eb1001de8800808005810184e880122d5efc004013640400301c05840062080008b1ff25080a2080401b00678480520801df901f99880080801feb0cbbd880b22864ac008c01dedc0028080007108003fb042a45023a027168040808182e10002588206,
  0x8fa58000a5da9ec0042080009d08001a305b201004a083263f0001e4802a080279b074cd8806c0806ca90064c0800c10000e5028dd8800a08003970dbbf480320816f2d00071080761de0bc00780cefac004208018a7076b3082b40891e4d000028802a080033d00c91c83d0080fe630002dc802419dd84009c08251290000b48068162c44003a4b435000208b72f00082080033ba2651c801203fee800da37706c007c6b8a4c000802995c00160800c952582a0801a08008f5005bf4801c8c0934000208001c1018830801208000bf69fa3480880483240012080015d01504880201305c800460800607b00e7480546ccdec003e01efc800400802911000588800e3834dc01502cd434003c034fdc003c1bc4640022080ec69002e38800c62e9e002c618859401300803e87000b3480141dc33c000a3c14e800240cf5d00012,
  0x47ce800a20a7004001a08009f500ed708006080008b02212c803008001912453e48028080415900044480120800f6b003ed0802a08001c134e7bc80e6080156b00581080960e43dc007e08001010bd92881c8b6241801184e08e8060008020b1000bb88018080035900442880080c0c98002e03b46c000208024bb002dc8800a02bee4002a080038b0376208032080307904091c801e080958f0020c080781570f0004c0433380006023cac00063287a0006208010c10013dc8084080148d0029cc80160800acf005688803008005ad0207d8800e0d9484020e0b08b0027e0b905c00881b27fc019408247f10007f48048150c5c02ac080057700802c801c09588d300000c8024096f10f00000c804a080032b00dd208034163ab8002625889c001602070000060e8b0c0072080085d0a6dd08024080890b0027d8804e39aa34000608025ab02e5608044,
  0xd3c90000c0803a150404c8801e0dad440018c4db7c00060800269039860818a01dd0c00d802310c006e080003b0e828080060800a99013e5c80668b7dc80016111a2c000e0812b3f0000e080a60963de700000c803203fcd000d20800fa107a41c8012057bf80006080009d2508d4802a08001d300ad988018081d1c1000458806008001bb0dcf2880ca1d5a1c000808000e3080010f0100f500a007a094003c0800c6100b70c80260849d0007c12ff78005601ba9c029e02091000b40802905002a1883f644dbac003e08024fb04c9c0804e080a37b00e2348034080065500429c803007e60c0042080cd67004488804a02930c000a040770001acc7cf400060803b7b00e050809a03f5040068080578902ad0c8016073ec0003808000d30136f080849ff2d8001e080010f080019901cf6d0058080244d00245480f8080006b03f5cc80060801db701c5a0804c,
  0x29e9c400120802cff012e48800a08637c002c0838a1f00011c806c0801f8500b734808408019810289b48030080155f000b2c80400863cf100002480967df8500032bb4bcc00b208006d906451880060800b8942c414801e431f400066ae996c00f808175f30008a4804c082e20b0005f481089b5044010ac7f0280210247cd801a4082383f00062083360462ec003a080006d071280800c02fbf80008088632300009880105262d8000c083138b0001e080140800d2b00a208803c01fb8000ae08005031efa2480289aebdc003608488c9000228800202150c003a080921500507080960246cc0036080b11f001458800c077ac0009c108c18005a08008e1002bd4802a2b7d0000e6081c6930009d480ee080088307c038810408073c900037080ac04ba38029a080128f00543c81b00800469003bc4824608013d9006378800208167c00100d0aac0002,
  0x993d8017c2d90e001021ddd3c00040800f170186cc80060805989003d68800808012410224d8800c0800ce50b2520801608017c900152480500f997c001c088a0eb00003c802c532454005e05920800f0085f657000138805608001f30af31c800a059f28006c334ef0002008032170265d0813609e79c00c6021df801a03ec3680532080006d05ecec80680841b85000554801c0d0d7c00180800d81004224801829ef74000e0fbb70002a0801271000c34804c08076630014dc802625b308000c08002e72409a08090080ae6b0005c08010080009d1771e080480800989099f308030080094d0492f080bc080394101dcc880d808002230f378880eadbfa940006082580b0000988064080179f0d51e0801e095d4b300000c820402ccf404100531ec00c60803cc70032b0802808005117966e0800c056658002c0800aa9868ed080cc08028bd014378802a03b5c4003c,
  0x125cb00042080273700347c804008011d1090084802008000c502dc44801c2914140056083b2d900005880360800f4300ced480524242a8003006d36800064f7fdc0018048a5c001407adc400220ac0b0001408596e30000b8802a05fda4015a08005ab1d088084dc443968001e0803703001b2c808a5aa50800f6081ac290003c4802a01c408008a80cfa4004608391c10002b88020080003d270bc880220802ddf0020c480f603c7f8004408133e70014608016036bdc00780563c4002a080031d46d1908092080052700a45c802a059df80034080067f027d5080a808006cd042900801808d818d00003080083a27c000be0be554006e395f48001649419c004213102800a80832e4f0000488104081282d00022083de0435c4002208000ef306660812004e2a0019e080016700e9f480924ac2c0002a032e04000a,
  0x80fd550009f8803408057010015608068083c791000470803401c1880048d6ccf8001a0e6aa400640800259029e2c8020b9ad3400700361bc001208008050070f880120801ecb008e1480c80676e4014a080161300c8b083220c77f4037405d004005e5623f8009c065070000804dba0001273b46400700800e1d0068ac802605bf9000ae51cd24001e01e50800420800e173297a4803404a3c400260809737000c808070482b20006208018b3050f3c801201aa38001618a1dc000e05e7b00046300b7c001807d1e4003e0c8b18004608000bf1dfde4808403e7fc026a080032915d0b0800eb39c440594080024b00e834807608005a71177e08054ac7a1800782a60780044080021d33b38080240203d8000a08002873a6974801e080020b01af58800e147f640034082436b0000fc813a,
  0x4e270002c0801b3b0008a880ac251ca0002c0800c250021b887fe081951700008c8096087a2210000a0807615807c001a08000432f02c080a0081ac1d00060080083cb8d0001008006fd002f70803c0615d8000c29a54000360837ead0000cc800823801c003408002dd1a1a1480b4037e840006559d580054080312d033e4080060802531011904801808005d500b94c804e020538001a08030290009ac800a0801b2f00f420801e0803fcd0003e4805008018670048dc8036088238005a04fc340154080003b0c96fc800c0801e2f00aa1c800808103e1003c4c801c080377f001af4804e080004708000a30b0581003208097a500104c8052080002b08000a709ee090104085ce57000050850e2db4cc017aa054e0000627a8fc00d4022394002a0817c6b002168800a08000d3014c7c80264840180054a19b10003008002ab11209080162fa84c0008080ab4d000494800a0800883051660808c,
  0x800e7d00105c80620bfd080082d6fd6403b6080af13000b088030056e780016080159b0084848030039774002608006bb0029208022092d20100000c800c08183b9001104803608490e700004880720803bd103bd9c805008014b1002ac4804209bc847000010806416e228001e080166d0015fc805a7cf1e8004a0803aa5003fbc801c0803cc70005dc803e690290002408110f50001588054080357b00be60840208d83d900001c848a0803a67017fe8802608193bd000274804808005a7005a1480040da01c000833138400100a1eec0002a676b0003a66834c00023091e80040080089b0a6e18802c0800c9d08abe08018da713000c608012313df48c8046080467f000ac880c80802441005b18800a08000bf2a6084803008001a5080044902424d001a0800f4d06cfa0803a0239940042038f8800420ae33c002c1d4fa4000402f48400a22edb80003208002510fe05c8046,
  0x4855140012080102109565880600801223333cd880201d5ad8004608004e12a37bc803088d63400ae08d1f450000308056080e13100038c8016080022d00d54880c00857c35000318802603640c02461374800184028de80002080a0f30001fc80641d87ac00060800335188fa0805a2c0cdc000e01ccd000e20801c4b00377481a0080016f16befc800a161b0800443f7790008a01a0a400120bee98016208033c1005c5c8118102d7400800420a400ee08004552ddde881740bf7c001200801d7500150080200800b1500154080be0825c6d00021c800c0800175080051702643d00620800e3500a258804e2741d40070086ce8100003c800c082c2ab000bdc80260c26c80036085ddd500005c8096080022302b45080a80805c870068e0804c04a2380002083215500008c836a0817e4f00051080a4c67a380106b2f5fc00441191dc004215fa700082,
  0xc5820000243fe44008a08003f50072f8801e0803c350253fc800c020fd4001e080063d34f118805e03552c002008000612e285480520842c770003d88044062390004e02fadc004c3b76240018023acc00205c8e4c004e08001511ffcd0801808020ff0f6260803401a718002c3b97e0005403b4580010080040f074da8801408044db0038f080060a0acc0072ce4d400018024cd0000a7ecce4003e400280003012d820000c0dca08004e165e5c062e0e9e50022408000f10f60088066143d8c001c080073700a32c809e09b5780034080227500b8e0803c08194a700139880626af75c003408b4553000024803202abd800100802a250077b8803201d42c00040800bcb01119c80380800fad03e0fc80041d4fe40012080006d080008b721d71000808e2265000020809c0801a2d0015388042080055d3046fc8004,
  0x3b46b00022080d945002c94801a08009eb119e28806408008271c2e1080621f743401e619766000180807d1d001690804008002bd014bb080a208002a109e184800607fda0000e081125d0001e4806a08000ad08001eb01b7b1003e0728ec044813710c004244dd20032608042c500215c803a076fe00048080010100ed30803209c278d000014804e078fd0000a080042d161f64800c0802ce9016404803e082fbfd0000f8801c08003f51bf3f0807a393f5c00d00816d2f0004ec8044083bfd70001e4809c080064106252480063e693000a00800eed00e010800e33542c00e40a7e64002808031ff00078c802601a770009a03d7f400562a6110001c15d9680006080848b0019d48018021c6c003608011a53774f0800606689400240a6518f00000c83c6350d9003c0082d1870000f0818608001191595dc800e4b7b38000a0806b4100059480380807cdb002a1c8052,
  0x8062e9006d2080061e1adc0092068fb0002804b1e0000810b6d0013003cdb0009612824401520815719002da0802808047a50069f080aa076f8400400800a39c48d5c808c08000e908792c807c0800397346b6c8020080f445005c6c801c0800301031d04801a08002bd5b3580800608003a90f814c811804824c0044096c34043011ce5c006823676400d608002dd04d0a0805c028ac8003a0fb2ec003606193800120ae27c000209d460004e08017c905e18c8034081352f0003e48020080814301348c803a0800527004548804e086f91f00003c800e0806f2f005570802208005d102559c801a08c937f0000388012080169700703c8016080146b037e18802c080006b08000950957d10042c1bfdc01722b9bd8019408d50002f20d0a4c005c0ab304005e227e0800367090440140064f6c008e0800cfb0017a0800e080064900254c802a,
  0x8b3a68005829ac4800300829567000a3881ee02903c00de275f8000720800eb901a674801608002ab08004cd010d11000208002391814a48016080017b080072701104100960ee194001a080071f0074e0816001b9600426080c3490012e480d8080031d0706d4804a2a60b0000408007cf008ad8805c0fe15000840800e4b00252880160802c350a1db4801a08012471f2f98805ea19e8c000e09f3bfb000010804c0801ca3028458800e0800097019fc480280686c4004808077f900308480082b81f4004c0ed6cc001e0800419010c6881081db818005a08007d300447c8194bb0e1400244a8c0400d8114de4009c08001cd0086248022080110b2130488206b7b6bc019c0b789402e2679fb00006080b2c300060c807a56bd50001e395b340016080012508002a501e2290002158a7c009a023610001a096d640018073b5c000a1e4638003c,
  0x1cc704002608005a70160d0800404ad7800085693f8006c08787db0000a080ca0e418c02a050ebcc03962c2ce001d4631668001e08000fb1a98d480080800a932484c4800624352000300800449005f8080c408017a5000df88020080b71d001298800406a7100050024650000408008050030d88098169978000c0800ae7003640801c080008303a728808c072fb0003c08003f54653e8803674824401a20800047052f98807a475c6c011e080569b0106f880fc09fae0010e080228500bd6c800808005db030fac80b2042e10002a08082fd000b0480080800fd3001d848036069d40003c066098002e0274bc0014081a9d50016c4800c080037100f9ec80301c466c003605fae0022e0804717022844828008001eb08006a300b785005a080169f003570801e080bbb10005dc80080800287007a9c8046169e18000e08001150734d480520c23b80008,
  0x80f2bd000150802a67eabc020c19a3a400cc01d94403e819e654007e08016bd072660803046bd800002358f24002e08001996046e0802608007b515f5fc804c029304001a08003d10199d880341b0a200042080753d0095dc8020240a54006408001c90438b480324bbef0003c080dd6f004718800436a770007e02277c003e07394801540806b110016508308050600002208003e50104ac802a0384d80006028e24001e2ce3e00050282f80002808011390b19908014080085d03a868800404800000300800a8516d5208008081a219000550804e080177700f55c80ca03eb200008080024b00e2d080363077840064080ad3f002574824e08003a10c2980821a08005cb01557c8144080521900ca74801a0804fcf030e308048080006b26f000800c027e68000608014bd00baa4801c08082bd0005ac80b4080187d229ecc80560d8ad0003a,
  0x871640004080281300d44c800c09fa83f00000c805a6180c00060ca5a8000323aba4c002208026830046688012d5f95400b40801b6500966c801e0aa670003880512000a02f0fa001d0115b40001c08003ad00fca8802c2b9af000540fdc88000c040f10001c08821f50000a8806056ffe80014109d500036af0454000a08052ff0007b080b428f6c8001e080224b00fa44805608031390122808028080204d031b3080aac0b4d400d00319a4032c0877f0900005c80e22074200048080521302259080f268d02c005a47b26800060246bc00ee080001f08007130f1c51005a221904003203132800f0aa30f8007e08297b500005c81860806b93000590800a0853bfd0000548006086f61f0000f080080801147326420805a08003fd02075c80046b03ac002408000c7021504800c5c079c0026051d180064,
  0x800329d101e8804e69a0b4000c02b16c000c0800871008f2c80300561340016a2d6500006085739700030c8062080612d0002e082820801b59005104817a1d7128001e0321ec002e0db630003c080cfb30001f880aa8f67ec00ba08007b5081650832a0800a5702aecc81080cb38c003a1305180024080d4b10005d080067aba94007208041590248408018080078d003f30801ad834e4008e082c89f000b40800808082430015d0802e080009706c77480061b30780032080040974bae4800a080064700ad70806659589c00023f710000b4080177b025e28800a0800565039aa4800608000c1014f2880a20802c9300aa7c8146080443f000658802808030df014d18803c080043f5750a080729e76b4000c080095f0067ec800e0820c71000958802a1c672c01180800b57001af4855a0a3ed000c00800259076fd0803c01e95800066d7b640036080118320d9e08006,
  0x805dd3018a5c806882318c02b6080059f031e3080fc08009070f7de8815250bc4c0006026578001e0833b4d00016c80520800fbb566508801208a1ec90000848056080092b00320880100809e4700070880841e1e9000202ff0b002f80800151070d4081e8085b70004206947c005e46533000300806553005190804a3d7e24005a08083e900c548811e08016b5000bf480360566a000540802f410167e8802008006bb111c28801c08003ad3fdec0808c0801c73006878800c0446b000160a3bcc009e08007453dd678805808010690052c880c203359c000a08006cd1420e0826a67f32c000e080f1e7002c50808a4969cc047e08027730c0ea0810e08001bb02f964803802aaac004c08886c004a080074f003e388042cd1f1400040a139400860800de50a1210802e0800b65021d148042029b50004e080059915af4480c63a2f780014080089b083720800c,
  0x80125302b0bc814608002b3032bd0850a0801d5d003ea4801c4a850c0012217c80003e01c04c001c080107900efc480a2080221b0808c8801208000a36fb90480840a0bae100000c8006310d700024080606b0076088006462c240032083ae610006b88018053fa800182609d8009082847800120805c6f02392480041daa5c000608175850005a0805008000f14072c0804e080059905052480cc0c034c00ee08082c700be50806ec176cc026a100002b08001850590810330080a76b00652080b40e7328000a0810d6300075c80382b4bfc002a0805e1b00092080160806b89019a04800602a82800120af344002470ba2c0072080be8b002298811004ea4801681c734800220879fc0024080006108003730470f5000208065a5003f58802e03ff3c005a0e70d8000e03850c015c081111700049c805e35b18801160801949036e6c800a0728e80066,
  0x885c090000b88042024f7400403619d4001a080159b0010008052719bd4000e92a640001e266cec007e08004490ec608803a08009d9335664802a1000025443040805001c66000940803229007ae88024463b30002c2eed18000c08043a5001cc0803a08000590800265034c45000e01a39002a608098cf0005b481920f8e4004e008000bf075800800c0a5d88000c0800e4b0021b0804608012bf0ba06c801a0818451001f90807c08016db003ac8801e08002ef1d2314801e0807a650002a08014089bb550000f8807c081208b002e8080601d2d400036079cbc005a08028db0856e0803c01fc380018080149f02e57880208dd9180010080001f08002ab0a3bd900120788f400600dd42400060804681001608800e090cd40082023b08018003184800480802f570017e88044124eb0000408003e500e5c88006cf9564007401c58c003608146f50013e88046,
  0x806c59000844805e080010103b8e0800207bf7c003a08140fb002b68801e0801537067b3c800875a954001e0801a35003b6080640c6c780026080040fbcf64480280b06c4001a080a331001288801c0818efb001cb0803e0243a4009c080035f08008cb005bcd01200341b4007808001cf00f09481f60800b3f001e00812e08246230001248064080022301e54c8080080474d01b5bc8370080167501c9bc825808043cf01046480123b31d80098080c6eb0042b8800c0830b9f0005e0806a7ef8ac00060801381291c008032057d5400460a2450000851ad00002e0bd504003804d2fc000a4052a000300f6b4000b60800eb101c1fc803608039eb0109e880540800fbb00a7c0806a080144d06432c80b60800029080015d070d010058080b49d001d7080ce02c654003008052eb005cec814208e9b00554080acf7004c488022080024100fa74810e080a7fb0049f880961a634c001a08004a9042c288018,
  0x80055100408080a2020574001808007cf00f48c806801e59c002808040df00bdfc801211ec98002c0a7290001c08012cd015ac88006642ffc0006ba3660005a02769c000608000970a37a080360d0bfc005a0339c001d40854839000048831808009fd00a12880060802441021a5c802a080074f1c1c288002043f8400220800191080026902d0c100c80801a89002890801808539f9000100800c18dec8001e091011d00002c803601eec0000a0f7c14002008018d100cb84803608023f3014a8080be0801a6b00e3dc808c08224870013848064080048b358764803208001750c58c0800a084e5ef0001d4804a0803091005b2881d8080076dc5a46881bc080821f00099080240837c6900016884ec0801619001ef0805c080013dbb86388028080011900e3e8800208032f9002b6c80600802fc3000c44801219d26000ac14f98800300802593011628800e080d40f005d7480161bac20005a3d27ec0068,
  0x80539900e880804e045714003201a48000542b4e58003a08012d103c30c80260a063f5000008800615ea04004e08089d100301080160811aaf000eac808046877c0070080943f000e3482f408001bb00d23c820a08003ad014ef8810208008155934548354080078b025eb48012080035b21b44880180800829002568800e08002a100b884802e0802acd003bd0804466df58003c0802da9002d70800c8d977800544a2550004608005770041348086124ef8001203fb24003c0824985000e9c8036082aea50006d080404000003635fd0802009c7700018080404300d22081b6080438d00741482460bfaf8026a2be5ec004808010f100190c801c01d43c00060fc900003c0244680006264aec0018080460900d6bc803cd0707c000e0b5ce2100000880102dbb980078080105100427880140807c07002c8080a2080064daa1a5480cc034afc02702d03dc0022,
  0x8001af079e9c80320454d00060271a300024084219d00020880d219b824002208016331cf9e080c8080210d0829f08198100001f3b4260801608004d5026514804a4ef3a0000616550c001c08003fd00689481041e09d4005808b6b490000b480304f487401f4081bacf00038c800604f43003a8460280002a11168c001c084becb00012c804e4751e80054080052719c1d080980808d0100158080280800d8537bc3080f8080073704a6c08058080002908000a71a3971004808141ad000900802aacde5c00fe20df70004c0577980024082230003208002cf009fec805805ccf40056141cb000b80800a8b73ba208014080c197000598802a080094900242c803a45135001640805975000aa8861e8a21f401060806a8700126080060801c3d002c348032b57b70007c0bc568007808006b90195d8800808001cd0d8158806408042b5004bf080260f7da40052,
  0x80109100975481b008383f9000434801c058854005408000b304740c80180808d3700042c80140801849000d94801e0800fe9014a88800a03f9cc00b0080289f025a5c80720801fd3001a20805a0802345000ecc80280342e40014080bd4f00014c8036085f8e1000038803a08080a500558c8054083408b0003cc825e1d9f70015670bccc046808017e1005ba480140800a8b00233c801208012c10058a880467cefb4000e203e0000120810e71002c248058098c7c00061c4ca000860800d2b04a474801e0808af1001b688036057524006a080683b001548801a152a9400a608025970cba488012,
]

theorem S0 : RSFrame.seg 52065427000000 52065427997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410451550504515050115500055454551455455515555555550515455555555545515555414555555515555555515554554515555515555514555555555451555555514555155555555555555554555555555515555515555555555555555555555555555554455555555555555555555555515555555555555555555515555551555555555555511555555555555555555515555555555555555555555555555555515555555555555555555551555555555555555555555555554555555555555155555555555555555555555555555555555555555515555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555551555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065426991808 0x0 D0 7579 = true := by decide +kernel

theorem F : RSFrame.finOK 52065427000000 52065428000000 52065427997834 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410410451550504515050115500055454551455455515555555550515455555555545515555414555555515555555515554554515555515555514555555555451555555514555155555555555555554555555555515555515555555555555555555555555555554455555555555555555555555515555555555555555555515555551555555555555511555555555555555555515555555555555555555555555555555515555555555555555555551555555555555555555555555554555555555555155555555555555555555555555555555555555555515555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555455555551555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065427 * 1000000 ≤ n → n < 52065428 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065427000000 52065426991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065427 <= b) (hhi : b < 52065428) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065427 52065428 RSData.cov b hb hlo hhi
