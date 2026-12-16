-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999745
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:47:02.244635+00:00
-- url     : https://prove2.me/submissions/2dc80df7-4b21-411f-984c-35ab52eedf48

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999745. Every even n in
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
  0x8000fb08002391122150040059b440006be2a20007809c4b0007a08000e90ff7e4803c02cc54002835b59c003608025970083e8806eaa278400d60801d3514ed40804208051df00d6a4801e08004692ff280803c0801ff306eaa880080802e790004e8808e08001a50f000c8060170f34013a17511800960800f950013cc80d60ef61000f0080019100d230804a080071f003f2c801208551d500011880221989fc001a0607c005d403aa58005c1ea4200024080dff30070a8805e0803f6702f0c4801818a4c4000e0a9eb0001c0803c53008fe8802081cd2800700802659014a4880260800b0300f7ac803401c5540078114a5c000610cf98002c944db0007c084774100004880023742f400cc5b5cf40010080562f00af8c80a81c143c000e1bf5f000660549ec007e89d938010c09ce70006602b0d41636,
  0x80ea3500215c80280800209041f64805a080026987d188801e080310900279c802608001cd030c20802808007eb1b64b0809c14ccb80018080db1d001b48807408000ef080011b00fbc1006a80a264002a08001fd0237188014025e10001e08001af4d017c80521146f0003c206bc8008c0800133016000802408005e718aa3880040804c5700cc90800608000890a143c80720802519017c40820c080239507908881320800cbb01072480e4080314b07108c800a2536980024080b269000f60815e06d60c001806448c001c080c4c9006144806c760e0c00020551e0003ab57eec007808016cf00b76c81322d3bb800ae0a9c5c000601e150003808001df08005a700cf8100660820167000e8c80100800c5b0026048036080008b082f68c014080f0d30001008012064d0c00700800ac108ecd4810a9c077804bc0525d000280929a000120824995000894805a4b72480056154f4c0018,
  0x7682e80008080289f014ee8806408044ab00084080c810baf000a003243000b008066890006b0801c08a1c3f0000188006080041b2963f480541c53b400fc085dc850001748596a1a100004c080079d0056b8804a2faba4001e04b058009407ffb0001408077e10033e8801c08002bd00d2f0800e080ab9d00020c807606ff7800d821bdd800021da31c00d21f1990001e0809739000c94801208080db005b3080b407cef8000401e4e0002a0800cb3001aac8032a1a758002208036610004a48018080035f00ac748060ab4854001408023090908cc80fa0808957004db8801419ced0005a0ff89c00a602f01002300241f0001e17e80400720806bdb0007f0801008003b908007d3004411000808002f90ff800805801d97000540801a511ba7e8805608006d900625c80840800e3b002e64803c0436cc00780eff5405ce08005810032d08002,
  0x80af1300639080ba0802cad003174800e10fb40001208000e3080038b01074500060800175991f30802a315fc4000c08003f50053a4800c086b20900002c8024080033b00878c801208006d342b02080540b4dd8005a46411c000c01ca6c00060800469003ca0806c0800d8122a8d8802a5943a40058080035501b2ac80fc0805afd009e34801208002a1160c68805608090b900030480e20c2448024c05b56000180800fd10773108002430a54005408069c500057480360800cb36b4ae880280800a930080588008156148012603cd6c004021e69400980803eb9001fcc802a14bd68000c09e1d93000010801e46ca14010808009eb1983d48024084c41d00003480b4080ce990004e48210918874002e9bf77800fc02b02000205887a0003422cae800961fe1ec004e0801cc9023fd0803e080321504e52c803087cd2400d20f3cd0002a0cbc5400e2,
  0x24e7a40028302d3c005408e404f00005480c60801b370cd4108044080014b26bfa884bad775dc003e5bf3d800ca19398c0038081f4ed00037c808817a2f4007e1443a80044080010108005e70140e103907d44c0005262115c001a2d332800041638600012080546b000dd480082ef6dc002e1236f0001a08005bf9f199c805e181fe000a82640f000025fb45c004e4242b0000602b09c004608034a503f468801e08061f100aa4c8036a8003000080272e000a0080007f080015b18bfa100720800139060f0c8018273204003e0801efd0320f0800a08005d1036024803c080d4c500012c807a080f01700065082500a21b004a40800f4d0087d880e40802d650014a0817a080071348e6ac8002a87b6800280802683001518800ec134740018021b5400360800c0b0066a0801e0806f610002148012080ffa7000140806408000710a69c88054,
  0x8157b70009f0809c08028db007ba880380800ce31d468880221cd364001a080134f0205d080ca07d2ec005c177be4005a080f0a90045d0804208023bf001d7480302c16ac002412ecd4007e049048002a15560c00520875d0000856c12000300800251032c80800a081d93f0000b4802608021b5020ae0809c04fc78000606548c006c08435d100022480400800e8746740c8138088dee900006c8036084f0fd0002888074020fc005bc080006708000fb05b1b900420801619000f6c80181d04cc001408098e300d40c80be080085f002550803e0803eff000d6c8010081e58d0000b480da08198eb0002608036c6818c003a0803ec30003c0803e0800b155e900480760208c800140804ed700131080b2080e94b0032048092d2ee2800be08004bd07011c801a080cb53003ea880300805b2b000778800a0801733000bc4803e08016150177c8801677b044000c0b8554003208027af000d608036,
  0x80017b02710482f208471230003a881aa0b82fc0018064cd4005a0803d790006308024080011507bb2880180206880056685a3c001808a8cb500001c804c081eeef00051c810e6b5068003c08000e901d490813208007bb112c5c801a08006ad013f88813803c248010c080383301c2f0814008087bb000af080120800293011bc480100804d5100e73c8008080010f025d9c805a08020b90056c880123bd65c000408000a708005fb01d58d00620800fb516239880340804289001ad0801408030950011988054021b8001b008008ef0064a080ea0800dff0035cc802465da2400be6913380144080007108001df3d5c0100060800871262b548014080ede30001f480e81d9364018c0dcd7c0090093d7400140804d050036ac80060800d0f003770801008023c9004d708036080316700501c8048080024100da34812608000df03c948802c140510005405ab9800480801c3301a168804e0807d1d00028c8028080722f002604843e,
  0x804a410205e0809c04489801a0080011926d65880b214036402282c3544016a124e2000820804f070008dc80669f99f0003217d77c00e20800709db85f88080080264b0030f8800408008cb061b6080420826f8700018c800e080022d00ed40801209c780100001480b40800dc900b91480280800869b2256480c2758c2000044cdec800560fb7a400ae0800a9700e2d080de08003f50437748388093fbfb000024800e06804801ae0804e8b006e94806608002d781f9c0801e08060df001e3c80904d1384025408004d5039e5480e80808ce3001adc80080801c270e338c80540941fc001299d6f0004c080e77f000228801ad5791c0012269060001008000d30682808054080044f214e788032080624b00bd8c802808459ad0001bc80300849b1100021c80fe0401f801f00823321000078803008003d7a248a8800c0aa550002605a61401aa0802b1301873080420800dbd001e148030,
  0x8023dd00930c80385f8444001c08010870eb38c80660801b31001b30819201aba400200800727005c54805a02252800646d24b0000e0803af3047654801808011d102bc54800a0228f00014080a8d70004a880160806c830080c480c80874a730000c4803005067400781a9764005a2726180028080543b002c288032080024b601c6c8012080079d065d108034491ec8003c08000ad0a62f084e808001192faf40828204edcc01e409aa3400248ecca4002a08002e302dbe880247aa0f0000e0865aeb0001e4802a02b46000302d58400024a7d628000608077c50005548006113aa000340800a21036828805a953664007e12d9f80074b8cba0000a03e25c003cb0862c005a043ce0007208003f50078fc801a0803a27002bb88028080032b080061700c4390012080006507db748032277cd000640800f53004e1880200800d6900baf881e4,
  0x80b3090013e8808e0c3a8c0032080006d061918800a0802ed3079c5c80541c8c3c006008004eb00ff3c8110350d4c00a0497bd401d608078e5008ae0806a082d967000b1c8006053b80004e080013d05c3f480080800665288aac80520330f00192281154012c08041f9005db480e608002570ca978801e04620400ee1df6100012080d06f00030c8014080224b00b39c8016064ff800ba0804025003c0c80725856000026080158f00328c805a54bf0000160614c40008080025f12230c804e080b053000508807e080023908003cb01464500c60829e33000c2080942e3a8801041d8990019808009ef003c40810e080006d0345d4803c08003f1069d3c80040809bb700042c801e08021b3062aa8805c1d53f0001c0952c800140c70d000a2083ae6d0001dc8010080175d001284806c02616c000c083834d0003fc80029e88c801781636c800240800e7d00204086ae,
  0x80194500cb4080da19765c003a0a2798000c082742d000f00803008004a30060608074080074b05d338803c6e7740001c080733d0014e8801e08010f3008274802a41a828005473dc7000cc215bc8002608005ab084a1c840802633c008a08002a523cc38800a08007c97ba7dc800e0823a2b000268801c08136490002a0802008023c500902080460801085003bac80064f33c8006206c1dc00221f5780000c7a077800e0605998007e02b04c0022165a98005a0806fcd00045c81e00a7a54900000c808c1d6c840024587434001e08000c701fb88801e493204000606eff000120802665002e6c80880801a89002b8c802453e8b40020080835300027481ce47b0d800240800199009a1080162b9cbc004e08003290beed8800c086516d00003080780801fe703f360802608017f3007d1480a2053e7002460c34543000004807297ffa0021c,
  0x809faf0001d4800608026f501141880489248880020080741b015b688012080061f05b89480240807d3f01555c810e024be0005e08002390297cc8198a959fc002608006c5016168800c085c5cd00005081fc0802135003d08811c08027e30088a08136089c1ff0000248014082737300018480100812fe50002f48038635dac00540806c730004b4807c080692f001d0480a808018d9014f648032080348b000488807c0800047076fb080c20b3284017404009c004008000e908007d3010bcd01bc2c5584000c08038d700b07c800802de840018074c8c00248e0b1c02d005a0bc006631010000342fb2a8003c040620003e1473bc013208001bb0c5e4083f60845d1900004c803c11df34002208063c1002a4880320b1d94000a0461a0006608017d5051d74800e097508006a08014e701395c800c0896d1f0000248006080035908007090042c1001e0552cc003e087fa830000288124,
  0x8016d9001dc480200801faf00197c80520800a130d1d788006080af270050dc802608030c70025a0804c04a4a800140525a00058080d48d0019b0801e08007450201b480141ad2ec002406ade4004208000b302ae00800408016f70041888050033178008e1f34ac015c11d33c038008035b70020ec80285b7db400e00cd40c00c40c998401ac049744007808004a901a924822808005bf00455c800acdaf400024446f8800140803b5305e010800a8080a4001e0800089044e80803c2230f80054081e6b9000120801e081ad7700009c80a805f00400060993480002080060d006bbc801e09841b30000288012139f9c002408005c9691a248018044b7c001e0804d5102b91080644d1b58020c4c3750026e08003ad009a2c81f208181970001b0807e04e09c016a080007f07c4c081900d7460008c080055d009f88801e08007ed004f4c8004,
  0x800b570a636880b409b2b000060800097078b7c80320800a9964a780801891e9b000460875f8b000024801403a2d40012085b26d000058807e07a714001808038410006bc80120804561000488800a08001e708a354801e080102b0216d88062082514b000674802a08007db041140800a51a02c0018080782500309c803c09672ed00000c805010d1f4002e243678002c08ea377000010802408007c9002ff8809608008bfab8c2c80ac082c7f500006c803e8344b80054080010f0db04080360806dcf0039c480423915500018b03660000a7d75f400b608a1a000780800f3107469080900801d3f0030d08270080336b003970802442845805100800503021b688004abbdc000aa080064100417480042ce3bc00ce0444880016080009d0bea6480360fc390006c080062b2e3398800658f074006e080a187000fd08028096060001a0800469739e148072080944b003ab88016,
  0x10f610004008048cd00a110800e0804fa90076b4805a08016d90259c080d20800b119cf9ec801c2ef37400200f14e4002e080c25d000b88801408061c70008e0804618639c007210dd900080082be650009b0800a27f024001e080393d001fe0802a040f5c0006080013d010c8080ba081097900024c801e0808fb70115b0800e31148c002408265330001e48010080249b0011948126025500070e0debac000e088eedd0000e8802e08006110076d4808008178030007b48018077284005808003c700c3b480500860eab00008c81064d89200002080928d0110848022080154305bb788042120f9c001225e7b0001a080013d8248848048081ad1300080c800c0bb6efd0000048016080df3d003b28804a08018b9001244805a08ae20000c0800137023708800c09c76d7000010800a503544001460c724006405883c0026080008908000ef0429a102aa080035b4b7d1c85e226407800d8,
  0x2cdc0000e08017b300707c804c08011a719cac480a2b29f08003c0800a750914108036082feb7000054801e080268f0c75a88012082147f00014480962779f800503c5608003018bc08003608011c50201c4807e0239b001900898beb0000f0802c0413080036080e95f00011c8066227cc0004827ee900046082355b0003e48026080037300b1f880463b45ac002c02da84010c19680c000c2125a4001862061c001e086ceb1000138803e071a3405209234e4015608000e3264e10827c0b9118004e05936400140805dc700ac04801e080de6d002728801808001911b7288801e027e4400a008012fd003cfc805a080337f00307880200801fe7001a0880460572dc001808074b90045cc805008003d108c4bc800a0743b800021b0ea4003404560c001408004c10ef24c80fc0321ec004e177ec00528080191b002bf081b0,
  0x8002510800607009f2d00e4180000d1a3d4480a8626b8400ac0811563000a8c803026c28c00900a3cbc000c08008f5001b9c800e12b098002408033d3001010800a024954007e080004f0d2b4080120800097350574805c02e504001e08093d7000988801608023bf000c9c801eb4e9400074080089b2bbc5881ce0306c403b40800c2f015fd4801e08ec76d000038801e09d55c00040216e400600803e0f00531c803668e608002a22efcc0024206304002a080006d0800185044a1900a80849af500016881c405af20005a081dbbd00031c804219f478000a08001670800199012dd5001e080028d0301c8800c031740005a3b18ac001808000b50190a4807e080002f08c46080680828a1d0001f0803c0813607000e6880c40802abb056a90812008006490ed330802a080025900dfd481d0080063d063374828e08cea2f00004081682eacb000040801d5d002658801e080aac900051c8044080cc9b007e0480b2,
  0x802b330129d880020803b39001c0c805ec12fa800300814b7b00055880320803ec5000754824c0988b401de0cc780009c1f039803742bbb20013896c350002204494c0036080007105b8c0800e08008bf3a156c800612594800520801fe7001c5c80720808e010001b080ba080e3c9000564803e08491350001a0800c0803ba7013b38801802b8e8005e08006bb0c468c80060594f000740806db7000bd880040800455011a60808608003970d91a4803008002f51221a482dc0807991015b2480122a81b8008ad324fc0004a40ae40032080271700ef7881f0065a7800180ad478003208071f50005e480120805b97004c40801e0802485002134803c080150505808480a854b61400160a5870004e0803d9701013480540865fc300008480620800cb504d878818a821424012008001a5015b7c815e080cb63001228803408030d1011970802607e7cc00520804b850073e08332,
  0x8004278d8060808e0c2c1c0024080ecf50000fc82be080010f026ac0800822b130005a0818e450000a480400805bf100033c80ce080980900b9608052080006d08001333f83c5005c02cb9c000604775800640805689002250803c640518001808009d93fa7b880084ae8b8003632d5cc002e0802543038a908020076ab0002402804800427dfc7400ba080181d00f73081f807a9c00010196fe0014a23da5c05e406e00c001608022e1100f68805a0800067129ef4802a080179500c3308078028860005601cf7c001ea31bd8002408046df0069b08004ab88c8003c0802a5f004cb0800e086c09500014c802408011450061ac800ace52780038080062f329438c06408012af013140800808210dd0002b080340866c8500004880080813ef1001ef880e408000531cc550802203f21c007e080009d08000c559169100440800e5d1b6508800c0827fe30009b0800c080491f0389d88010,
  0x8005816d76288002ba686c00ee080201102c95880200871cdb0000f880228cfd9c003207081000400800a1f0024308024080115900ca98807e032c4c0012080092b002ad880b002e4a8005a02f25400d60dc4b8019a08041f3004864821c0800dbd03383c803c03acac002e03d3080018240c78006208039830172dc80040800cc70024b480740806b0f01958c806c0cb04402d60800b1b1442808010d35ea0008a0ff444001884d9d40006080591b0074708024080157d0015a8805a0801df501419c8086a0193801600800de539e74881220b9564032e933a6800e42588a000140846ccf0001788034080010003208002ab0491fc8004080735700033c80a46e44b400125e54480036080095f00fb8c807e08008ad0f613080040a1c880024080033d09f24080aa1c0cdc003a08000e3239e68807a0d550c0184080037100bf94812e,
  0x8034af01828c803a08007b5005028804e1443fc0020022204002208027730168d8800e3f629c00040801e4900207c806c08000e3011cc480725d7c9800f008002a10127f8800eaa7c040072080728f0063c8806024c65801060845bdd00003c80b608000bf035240805801b7b0003c08001cd080042d026959006e7fdc44003a65f6e802c608001b705fb94816e08003a921982081da080004913e11c80ea3de998001c0800b6f342f60804e176fac0042080a20700bd0080a4086412d0000f8804009fc7800801b2d080016cd05e4000c0800bb7020c34805a080affd004bc08024080c2e30034f8805a08006f10f4434800c080018d080028106ea85000824a2d4005e080631700be208068086d5730000d080cc0811baf000278805208006d302ab1c80dacb5820022e29a02c00b809712b1000024826c0fd15c0004080036d0103a48018be272c0032080079fd352e0800aa32234005a,
  0x8000fb00ef488012430cc4000c0ac144003008001c101113480540815af1000b8480407da39c011c01db7c001c807a8c04fe28edc800140912555000040803c02e528002808010b10340c880200d0d18006c080448f0009a080ca0801bd701020c803e0806c19014ab080100801537030510802c08119890026c8800c0e9bc00036a630fc0010080a1ab00b184806c029e44004808000a701c7f4810490b024007608102170001c8819a0885783000094800c0802f83083d1480468e0980001808002ab01023080e003b690005808003710eb6e080360808d5f00075c801e01e6480026080715d003e0c8078083c51d0000f4804802e63c01aa83ab08023ebcfc040024799e9c00f2080cc41000dd082c4080029500eee8801c080118d1e1a1080602172f0001e49a2bc000e08005d500c118809609d79cb00001c8054080faab003934803a49c4100002,
  0x32496803e4214e4000540802fab011428805a080048b018f44810c0b0cc400fc08559a5000054802611796800340801b6500c5a0800e0803491005e1c802850ac3c000e0800c9506cf08800608193a500038c80101cef540072100000b08000b351f8e9001e304a0400745bad3400e4082162f0002ec80be3cdda00002080092f00a7d4805e080856f0004208042080059900afd480860802e79026e1081420800c7300cabc8044082e9750001c4831607c36800fe0209bc001208096d30002a880280800481757f388044aa18e0002808ef93500003083240802f4b0180188038080fa51000b38803c4d942000062c17ac0046636858000808004bd91ffb88076051f540078039abc00540801df9017c9480c806cd64010e575cc80046045c9c0198091b757000024801208000ef042b58808a08001eb0800493008d3d02280800067038f04800208058ff00fe80807803f3b0003c,
  0x40f3680122084347b000224821c02f35c061e080006d0800259027e01001808039bf03bf3080480801c8d000c4080220800dcd0c39b4805a08165b9000108801e0800dff010a1c80600802a550d88f48024082f45300012c80d20803fad03dfe080140dd428003a12b454000608013870014888006091d34000e4cfb50005a0320a40018082097500040c800408001b700b604807e86ec38001e080064906a8b4802408008150217d48036089c017000018803c025ec00060080002f080009555c3810038a0b8b0001802a8e0001c080028d08004cf007e490032080092b222514801608001d30391c8802403e6700086080413f001634801208653db0001608028080002506dc50809c080c9790004688072137814002a0801f1b08d8a0806205b6340016080026943941080e408002a10056888014a070000142884f4c0018085b3d90000e480383bec040004080144d029cf481620210f00186080704f0006b4803e,
  0x80e6570002f4802003cd34008a0a4f300034a52328005c08023e30feb70802e01ea5c00180802b690013bc8006680ec80066080a291000294801804f2b40056b6111000ee2ab8bc01622c36d006b42087e801c813b5580024080006b09ebb0800e08012970017bc8018440d14003c01dc8c00041d6e2c001e1809d8007a080023311e354802e02f6e800200257f800120800cb300e63c80125e271000100830c11000570801808136e50016e08060080004f080018504f3e100a41d9de80054a71710001215ad24001205ca68000c12c9b000a8028f40003c279da80042a73234007e05b568002a0804e9500622c804e24c6380012080017b03aba4803c080d1d50077d480480803199000b2c803408005c900a3ec80120800709002ee0807a3c5e64003c064b44002a01a1200094,
  0x36d38800160d1de4005a08002ef080032b013219000c0804ad5015600802a08f10c001a08000710318f880b8050628006c08000fb10fb90802a2c9e1400804c117400600803db505977480160800f17005190825808001b1022ec084740f0708010408ce1001421cdf1c00240800071080009d04362d00062c8b78001448a33000d81ee920001808010a50268d08030080009d021b90c02a1b07f4009c080038b00eac48004a9f98c000e08990c7000020805a5a8f14000c0835aaf00008c801c94b414000608164fb000750802611749400160faa8800560466f400360ac040006c2d48b804ae0801edd01746c8020519fd4002849ecfc00240b691c006819c7a401f60db8e8011601daf4004e0d7c300012080cd0900496c800aade2a8005c08005510701c080820800b652f6fac80446610240028,
  0x80065b002ca8807002f2680024080107904074080c00b2a40003c08006f70676f88038087d880016088cd400780800b23040f74804e0733e0005a080500300180c800c080a1ed00b16c80e60801273029068807cbd8f1001b2983d44035277a708003c080f1b7004ad080360801369003504801208000112398808026ad27b40036080754d001328800a02085c003057a5e4002c62c8b400ee080909d00a560801e1024a4001a0801b2f1c4590802a08018c703df7c8018039fac003a0608580062080006d08000710b6e0500ae064f880010080007f0b2db882f00818707001718804e08001330d226c836001c6f401a8084ea3f000174805a08219a7000a38801804414800f00feaa800025d4334005808000b37dcfac80080800151010fcc801216fc40004808009c74608708028bfb62000260854b400840804ab1002fe4800a0800fb50061088080,
  0x2904c4000a08009d9002fb88084166890018808d3313000020859208023e3001d34825a0800c730139e8804608003df0049d4807a080a85f000278801e0bef84001c0f9a7400080800859002f8c802e0ef4a8002c33f650003615afdc002a081466b000c1080041b0438000e086160f0001dc8046080da9f0002a0803c10000134529888008080259d0971088064080013d0800175014eb1002c08000bf08001190339e90018082261b0005d8801ec892dc000a01fa880024adde100006091cce300003c806239bce0002e080017b07385481d002e21405e23d4ea00078083508d0000d0803a080c8e700789c8006080007f4abe90802a080042710b4a4802a080dc9f000108800609f3fc0060206cc4001e0803e81009480803608001c902d534803c061e3c005c08001cf01c8a4801208152e10031408006080028108005ad009425001208016d3000cb08010080041b011a9080b6475784000c03775c01c2,
  0x8069d3000df8801a08001cf01fe2c805a6a5500007e080020b082e648064080534b00186c80320acec8000a20e5e4000e08774ef00005880160f8f34008408d4ecd000084804408005570bfeb4800408008bf706614806c020574001208001330348788008080044f021008800c080006107e2c0802a080931f00128c805a7f9ad800ee134a0c0072080167500dc0880420422340044080136d00c62c806a063c4800e4080017b023a90827e0801381044da482a67b24f802b20800a81022fac8018130f3c00302cb3fc000c08037490022ac8028145434006008050ed000f9c800e058fd00034bf1a6800120804c7302f16c803c31350c008409fdc4b00000c807808004fd002e44802c42e24c0036477fb0000a0cd9a4004208004cfda95988042092dd5d00000c8008a8dc54001605533800b0080ddcf00084880303670e80036787bbc0060,
  0x8004c72cf0588066762bf4003003b61c001a06dc28001c08049b5009930802008082b1006190801c0800137025c68806e080c55100174480a231299800400a0bd8000c1179c0000208004270800647008f2d002e08001010ff2a0802c0da978003038fab8001e08595c300008c804812711400b20803e6500430880a808026dd00c5288680080123101f228804e36464c001645b5e0005a07dbec004e0800cb39406b0808c06dee8004015c37800907a55d8007801ee5800a2034bfc0014248894002a01b1d8001601f4340044085481b00002c80168b3b1800aa080532300079c8036080049d42b30880781fdca80048748808001e0a1a7c00820800305837d688230035188021c08000c16ed61083ac5409480036080064d020d548018080107b0047c480240373bc000805032400ac1fa79c0012,
  0x800f5321efb4800c320794007028728c003ec2b678006a08004431fa1e48066080055108c3b880600807ded0003188014434990001608b260900003c802a03e250005c0805dd30003c880581c087800066c594c000e02b30001180a44300078080006708000c71e1b61002648121404080b7a5f1000004831208025430008e080a2088a2c001c08006c5035db4802c13b9bc0028703c8c00120ce388001e08001a308004e100eb8d001e080026b024720803008003ad00e640800c0800593003c7880480e2758002a020ba40056081167d0007a8807608011690013bc805a0801ba7009618801a1cc4cc003cd8a82c001c08000df08001150112a50048093f175000024810a047630002a08104cb00088c800c08000c10173fc80b20220e000740809805000508802e080028d006ce4877c0cff44007c08007d3006564801455b034001c04f89c000833c23c003a,
  0x4cff80036081fa6900020480625baf680192080036d0dab548058080013d080035500e485000801c4cc000402b4ac000c5d129c0012082b54f0004208024080e005000fd8814a0804205005394806e06129800b408015f700bec08054d38ec8002e0934bc004808002390074048026487d20000408113950009788012110bd4005a08000f1080012543f80100b63fcddc0276108ae8030408bed2700006081ac0afb05d000008802418f800005208012af0230dc80360800223da6e508060080039772aa10801e0bc124009609c888003c0d6dd0002c89cbe80018080183701a278800c08155e30011308012053e3c001808015c126eff4802e08047cb0021008066084d14006851e5ac002208001d3109fe080d8a8819000b001f630036008084130004d081a40609e8024a08110e300030c80780816b77002634802608001cf011fd8806a0bbc44002c,
  0x84b86f000060804a0800d8d0018d4801008009f500216c80560809c2f00c2008010080156b0a3f20803202f33c001208006bb0ac798806a080014b28644c800608012530061f88036080392f00f39c80242b90bc00480b222400081d144c00900802ecd005864803c08031190022e480100819051000384807208471e3000378808c08005c952d1508210080178d00ef508028080065503ab00802a0800049770e1480240805d5b00038481b0080130d0030cc81521b9c2003724614c400340e06c400240c266400c60ff0c0000e08010fd03480480166330d8004e08011ab08c55c809e0800bb7308360802230be8c002c0654ac00225c07c0001a04b40c00280800db716d4e480380800c6100a96c805e0b30d00006081b2e90001bc807e080003b0c4e78802682441400b4080fbb1004b2c80c00800209ade8dc832a080097726fc0082e208001b1cb87bc80461f6470000208022e10576d4803a,
  0xb58e1400161178a00014080079d017308802408001c900d07080164cce8400140847ef700004c806403c8640024a9a60400200800427006784800a08001f300b6588066082112b000e0480660436e000180803191001890800e0ce0d01000004800a0800c770018008042167f64011408007eb1eaa4c80360802f090014b8803c080001d084a508036337164003e0801949001a4880281dee78004e08015f700222c801208000e9277d88801eacbcb40018080909b00126c809012849c002a0343c8008c08034af000c80801edcb61c002a2fd250003a33147c00900800377008f1c8006080011b01eff0800c08040db000738801e0809953006f84803c01b1bc000c045dd4002c09f6340016080069d01add8801808002c5007938801e56058c001217d348002a08052a50075b480ba0800551034ad082ee0be6a4029c0e187403723b6168001c,
  0x3779e40046090d90b00001880440800a670181008130380b200062302bac00580804d9b0008348018531d2c000ea38b6000ac080002908000a3152fe90020075338006c08002090e2450823e01c08c0170080006b08004a903211d000a0803437087300801ab5d9a400cc18b66c000a03cf6000f808181a900041080a0080033d0906f081da0803d7b0005c481b20b3f0800106d294800385e887800480ae578000a080307100168c80322070400076080098900297c804e32eea800aa080642100245c802a080026b85831080280a1f4000120803925006024817c0801871005444800a027f9000068d49d40006acb4f8005c671a400178863c70004205d57c004e0800827010410800c3033a8001401a4b0004e080486b000d5480e24ed9b0048805c00001740800b156713a8801e08002330c01fc800408050c90032948044,
  0x800fbb14639c80340801efd0010ec803c04e56400a8b0fe8c0012815328005a080c31300546c800c58866c005008008530e2c84800c080044f067e4c80120805c0f001ae0806c02f188001e08f35e900001c8066084148b000140844208015d708ceec80d20800a3d01beb882943084f0005c5463580012080612d0011e4803a0899901000060800e080337f0065b4804208006a315188080dc2aad58001406796000100319800036240abc000e080187f001138815c080003d22b14080760802ccb00192c800e69fcb8002e0803c4300066c80240801ae3015d14802c01edcc002a0801a51009538801605fa0c00c6080a6f1005af081d008914b30000b083a6081415b0000fc8156080004919ec188032915244005202439000200800b9b002ab080580818daf000120806c3a7f28019e0808f69003d748038080b49d0009ec800a066af8000e08554d7000044801c08006530040d48050,
  0x80065300c274805e08009eb2f30e88096080008b04737c803001ab2c00b60836d630000d080780a6ac0004002f640002a725c7c00d2080009708000e33bf5390002086a0e700004c80dc1c002c002a1dffe800a408283df000590812c0801b25004ac881e4020eb000b40800edb0180a8817c508d500030097f90003a0804a8701119c80ce0809751003f8080dc088b6a90000d880060802345001824802c1f21fc00046afd64002c0403dc009c02921c00286b025c0006080179f014f1080680983685000020803408000df0a2eb881160800a990d3afc85b008002ab080052700aaad0026083988f0000e0806c024838003a0802a8304af1c809c08002952c28e4803c0800139040dac80240800dd5005eec801e06d1a000020e99ec000a1804c800120805a7f0003fc801e0bdee800140ef2400048067af000100801c73178c50805a0801763005364801a0800fe90153f88006,
  0x809d15000bc8802208006fd2b93bc802a1763d0004e0801105001d04804a052cc0001202fa440040029a2400121b06780008076d68001c08004190f56d08020080008b1272d080e4198b68005207d76c005c08325b700011c808217b6f8003c06fab001a60817a4f00142c838a86849001686162a0012606d6040046be38a800120ae99c001e1e37f80024082d8fb000060803808008c3036910806a08007ebd9022480360800607680070805a08115b10000e4801e029a000060080b3930012c0803e0803833001d84802e08030fb000c4880320a477400ac0800f7f00812480bc0814687000e4480d6080501b0111a880b60568cc0394060a2c000c08044db00243c80440803f3b01b74c8012056cf00222082ff1b00031c801852fa8c00c009c721900001480e40804ee900a114802e0849a3b0000d880120802db504d0dc80062954880002,
  0x8006c50202cc801208058d500f500801208047fb0007648028081004900033c80c2960008002ea5dd64009c4224cc00f6080d32b002418802016e308003002af5800cc304930001e0be1e29000004800a1d6100004a08140770000d4806a0662b800b408015f7008370815e080652100091c8382b22030002004ed30001817300001da076f9401a27dae88002008006650064d8801208004550c6d5480185b9274004608019b10412c880060800449332bec8008080100f011c44807c021c84001e021588001221044400080818e1d0003a4800c080bf7b0003ac804008004cf3e9e2c8056039da0003c0900ab700002880be080004fafd37c808408004d50050f480a2a78b600428033070019c275808024608001e7011fdc80980800abd00448c80180ff97c000c40289c003c080029304a34480361b539000a684678c000e,
  0x3074802980791280062080018d080064100e89501361a1648004e119c1c005608005cf011650801292d134008408005bf0e3284802e0cd93800900807577011f28801203fdec002083dc4c002e4bf528001410310000a8084b50002e0804b4301fb9c802c0802eb701c87480480801a0309793c800c084fee90000a4800c09d558f00001c800a01cd280006082458900092480081c9c3c008e080008303cc30819e08003fb012c5481200802b3f00564c84020801381001470801a24e774002402b0ac001206c410005208009eb034a94802c0800dff0010848042080154101379080a816a20001c608056f3000534802419edec00ce080c211000a30804204183400340800d03001bfc80240eedc4002a505758002008073c1000358801ed3747c004802776c001c08074e10010148006083829f000108801a0860cfd0001b48022080450502ed40800e,
  0x8005271fa19c80180fe874016a09c4a8004608008c3011b8c804208019a3057cd8805a0803f5f00cf6c801e0800347080038b01c81900d40e2af0002e0805b2b0004a480200800d1f00116c8156080843b002158830c081d9b30016f080e40860f7d000028805e35a27c003c3135fc00320710f0000608569c00180804333002f84804c080fae7000bf4805a0800955002e688078080be09000ac88230081215d0040d88030519388000608052ff0003bc807c080024b018234801e0802627076f08800c23af00006862c65000d601ccec023408015cd07bd8c80440801e3d001874803ac31f2000980800049944ad0803a0805bf300429c8108597954004417159c002201f6e0001e1db314008c080280307533480283d6524000e03aee001ea01fcbc000e032930001c08016d91279388392081095d001484801c8b6f74001a082b06d000628804203496c0036,
  0x1252c8004809e6a8500001880080800029d72558803c0801d87000be0800a29769c008408e3acd00002480d208006831fd0a081280808dd90047b08340bb08f0011a0208bc01560836ee1000090809631665c005006b084003a5a64b0008008008830061d080180820ab30005c0801c080006b08006c5039e2900301d2068003e08d09cf00005c8012080024b144808803c080057708007d30046f10018080061700c86080600808065001360809a08002a502633480ba15d8a8026a08145ed0000e48056080219505fff8801c3227400098081fb01000130806c08005090052e881368d8cdc04fe080eec90000f08012032f1c0054080006d08002690f6d2d004808b505100002480083746cc003c1fe32c001001a0dc001a03b6480024080015d116e3080363e027c0054db5e94000c0803bcb00eefc801ead6038001e16a1d403960807e7d00e8008010081f6b50002a08036034f14003c,
  0x7f6cd4000c4930ec002c081f951000164802e098fe800422ca3e400ea0802359005b20801202e77c009e0e6140000a95aaec000208011e7020818803009032c10000288018081ec730012b8802e01bbac00260812dd3000bf0801608000650ad64c800c034644001e0801169000e708084549528008a08331e500066c803856641400f0080ee090025b4841a0801f010c5b10827c0801fe100288882d0027668004215fbe40070080463900510c802a95fe80001a080042d012944802a08014e7004658801008013d502d1388002080038b00dcdc8004100002b167a3c800608079570003c0802a080055701d2d4800c080387d000e94805408024c5000d1480723361f8000601f80c00020801505012098807808000613515d8803a0807ed30002dc8002394090000a08039e5004d1c802a0806421003678803802f7b80066080526d02047c807802aecc001e08001cfc7d0808064,
  0x800a672c03f480063f6c18002cb4fbf0000408068870101b8802406240000060d410c00260803f79004d68802e1c69a4004e023f100056081f18300007c8112080661d001aa080240801cf9001458800e08007791116ac811e085e4510000c0825a0800709013b1480581662cc0006080052f04dbb080240800da30282a88096dd1c9c04c801d0ac001e080107301d490801a080161904f7a4801e0271a000b80f9090000eaa122c0052026f7000200801eef0039b0800c043ce8000a062514004e0898405000048806628b7bc00240eb17c00a407f4740030080dd150007f4804e0803481008570804804c100003c0800b99001ee881e0080206507779880a8084418001c080161507bcc080a40804807001408803408bfecf00003080360800a751984a4806e9b5eb8008e03a8cc045e080a46900cc70800c02168800341710300096,
  0x80013d2124f88096691d0c0016080014b137220804ecf9a1400180a5d0f300000c8026063c6800160801fe10014ac809e08000a705e4208136188904016a3b612000420732a4004c08023e300a92c82d80803bc301055c815a067aa00036080035504e27c803c08000e900fbdc80300802a4f0067d480c608e5c25000030801408074fb0006e8800a056f9400d229aab0009217cda40090080682d001cf480060719e0005e22c16400680e4b8400061f2088006a094c59300000c801a06d9c0004008064db015b40800e080c4b70001e48040853e6c00aa08002f9119710818c080298f028f48808e08017090c3d5c802a080018d012e288032c363bc004e8e3e3802a60349c404aa080131909ce388016080293f001f5c80140801feb03effc8076053ad8003808003f5070688800a0996fc002c0801ad7000e54806401f53c001e2ee888002a,
  0x2c17001d201bd4400060800d1f1a5fe080080800313020c90803408005771027c8803e3b6044004e08067850005f0800a080089b0fba548104c8cb8401600b2a1c00aa1d5c600256080001120b41c80a408957fd0000bc8010582dd4001e04f2900030919410003e0f08fc01083f99bc0022080022307d8e0805602571400b245e01000205f2d3000420c09a4001c3373ec001481fb24006a1d002801ca080033512c18480a208001b7030400801c0800a39076cf8805a0800b2904b81c80125084d0002a0552b4004408068ff008764854004825400f6910208000c08004eb01a53080d8085370d0001a0802208131c5002cdc8042080eccf000108807808069c5009c48804208006f708c31c804e08000710b92c8801e080246b007ac48056088f99f0000e080520808b57000ce4800808026dd0006dc80e802c31c0096152bb000bc,
  0x7e40180114048bf0006a080062f3bc69481800ff594008601d35001420801aff00b70c81b215f1180118d6303800561a96cc002a242c080088025e7800ce9d9454017a078818007810ea48000603de9400400800377029c4c804e080001f6ebe00806c080f8ab00229880aa08820310000ac805408008e9491fcc800c17dea4002e0bad3800620453a400340800061098274805a08a0abf000078804e08006c5005a24801e0800c4100c000832c0806f83015608815404dd00001208000e9080065501437d0020ba42bc00c608002f5160af08006092d5c0010b19edc00263085d8001604455c0084080142f00144c80502d587c001008026ad00564c801a0801acf0013f0801c08001af080033b012259000c08042190011a080da131e1c005a08098a7001c18803408e66e100003080ba2c89a40002020048005201e7a401b2,
  0x8011c30241148002083260000a08723110000fc804a0b2a10f000008800a0800eb902037c8018080122b074cc480080806d250020e480400800ef903d32c805608005d10369e880181eb2780004080033b011640800e08000e3917074804649ae98003c1a06a0055808005c912a2f082d00823a430000f080a402aa880040dbb778003e080c24d000154803a0ddbc800720803c17002ed48024080052f409884809808000ad01a05480300830a7900048480480800281016594800c17f51c0006080376100dc8880960699d4002208119e700013880302c4a9800080800a75674c68801e02275c001e0494900018099fa000060807edf0029448064080026500da1c80fc1b6b4c004a0808f8d0003408024080b0fb0023c88064619b3000ae0e3c1c0038081172f001bbc801601a418001a4734140006080010f01c5f8803c080044f475a80800a0804f6300081c800e087790003c,
  0x803e2f00dcc8801808008f522ccf8801a03695c002239fc0000600800347796bc0801e17af84003c0477fc00f0029784000c08b7f0d000024803c2c8764004808085f900125480540e39c4000e066218004208034c90011a4802208002a500720080260800943355fac800a307e600048037a7000bc25b868002208007d3002484804e060dc8005a0a9887900000c800808096d100058c8040080375d0180b480060800883012048802c07d17000d203a9b4002ed5b3d0003c0804d270109c880660802a5f000dbc80d2080329f0007c8808c080dfab000110806c081725b00011880f401b8d0012608002d72b059c81800800257025254803008003fd004f748440088558300001c807eb1293800060f337c006c0e5654006608001b7080e58801808025f7000f98806a0800a39002b5c801808002a54b4d4c801a932650008403add800c408003e5d98d8080ae,
  0x53317804c20806d5d00141c800808267c002a919540005a081075100010c80c60800049080016707df01001e081190b0003d480340801d9f00522c801e080116f3781e0801408016db077a0880240240d0002408000e301554880f4080380b066d8080ec083a6fd0000b8803c3bd010001c0c0e5800600800bcbaeae78802a39489c002a0521100012712b5400c2184ec803940800043aa0dc08354022098015608002690800301006535003c06105c0038081afed0002bc800a9ef25000327d24cc002808002a5366ec4802c08000f101da3480180801a3f01501c805a0800f533f848080421cc8bc00540bfa1400ac0882d9f00003c8014080195100571c804e08009f79e63d88004124e3000740801aff002258801e0529b4002e25b2100036081d527000114800ec40588005a05ec9c004c08000f108001f302250d00b008003d709a96c817a080acbd002ba88660081357f0000e88010,
  0x80194503e6b080703f59100054080074f0099d8803c04ee100002433fdc001612bd60003c13fc38001e16809c0048085f03300011480060800305022fb08048c861c0007e08000715773a480660800edb024e2880680842a5d000058803a08003e540b3e480023a1710005e08005099f4c44804a03d6a0003a0834e41000294862008063c1000704802e08001df04ec908014068ca8003a08071fb004e6c803004caf400ae0800bb9317ef880060814e490000b480260800683004360806008000f102ae60803c111cf800280501a80006080224f0054248012055248004802d7f800aa08010bb02fbfc801c0801da7001ddc803e0801d7d013ab0805a080a0db00562c8040095703d00000c80300806f7d00045c801e08000ad7a9880818687a3ec00e40800581d1d1d480020b4028f00000880062d3bfc0082080032b008928805a1522ec0108080017f0778d4808c080010d018eb480ca,
  0x8063170246508028782e80000e199b5c00240821691000194804208afa7b000088805e080a02100294c800e080009d08001333663410016080bfa1000ef48030a7dc2400061ab0c8000c080560b000a50807208221450011348042130f3801921afc4c04da090d3a500003081aa08010fd019c44804a0800c73010c18802408212650000a08148033ab0000e1f7d14002a08cfaf1000020800a447e34002c080514701229c80360800923006d48802e08025f9003a2c800e080044f204c10802e086559d0001bc803808015492aba4c804c0807a7d00021c80121b5778005c115b70002a06e5c4003c080738101627c801c3b35bc00440800059425164801e0800503038ea8801e0637fc003c02ee2c006a080074b00c240808a080002f080007f085a4d016a08041b700ad68843205095c01560802a970013d88036080df67000b3c803008010c9071b0c80160874b2700009080300800cbb8a20d0804e080067f0052448002,
  0x8004191c57788096080004908003a9048a1d003a1494180074081be0006c08005ad0034d8800a02c454002aa0f9200036096847500000c81040aa024001e0cdb700060084610000609739c001c03cf9c01f80251c4050c080329f01555c803016bf4c00165875380036080097126d1748014163ffc000a08003d76a92f08072154bb400f60260a0004208218b7000a74803c02999400081b2cd4000a080013d011b8080440800d4f0a21e880820800b5d01ad9c8008057f0400040467c4002008008f5226fe4801e04472000181e373000107281f0002ca30f2800060f5734004c080055d59dd1483740596e40330080065325fef482dc0802f0500f784803a080b501001860801208053ff001b0c80060800b7b0014d080380803afd000a008016115b3c00da0800295046d20805ebbf44c00080801a3501757c8042,
  0x1d0b800080807ced0006b880400274f800069f73ec000e080002f0d100080060800b1b09b924803c080162511edec801808006bb00618480c6082c03f00034089120804639000a0c8012080c8cf0002d8800a08003f100b4e480960b6538000c9f53a0001465dab8001008008e1343fc8801208071f500723c80380800577003cd480040800f0b001ca4801a0800a8b4572b88024081ec0003c0802d8900d6d880040801aff000e408024080205f004b7880c6060a44005c3648f40018080337900347c8004a85de4003c0800065080012508de4d00e0081908b00158c800608031d5000fe881f8080db67001b3881c00803217002c8880c8080074f009538800408019a31301708018080001318ae008018b26b30004e08004634bae248252080033d0c3f3081d620fbdc007c9007ec002008006f7a6a93c80040803e3300204c80380467e401121cdeb000540991c8000c08001611eb13080020853fe70002848012,
  0x5ea484000e0895b9f00009880b8098fc79000018802c24b840000c08013911a68b8800a0931a40072080012508af30800e355b94001e1942a8000a080007f080085f01ec8500200800fb5004f6c803614600800b458391000104b8a300024080074b055b1880bc0a2e06500001081e409a33800e408039790189c080e003560000040802b1303a0c88006080667d0209dc80260802cb7001a6080062a023c0004081d25d00020480321a36f8009c08008db337af081aa34b734033413c8cc004408032ad000c7480ba0ac018000a089bad90000248006350388006008003377e92588018080010108001f31544b90056111aac0048080014bd3cd3c8268045b4c0066080080f6805b0805a08a96c0018080125f0eea1c80e44d8b2400960800935002208800808004559599a8800c080015115083080d208006850522dc8012b26e980034080028d008be080aa0814dc7002c14800a,
  0x46efec000408000a777f5a48018086bec000215dee80072080eb090007648010094a34001e080a7c9000708806c08017e1124bf080660801e0b00db9c803c080052703143480c60dc26000021a5cfc0012080cd31008bb88036080f38b000164800ab58ac80032223b4c002408293630006ac8052080023973de08811a0b2cec03e008043e10006c4801e05cb5800223b8554002008000e30bfc0c819c2b05e4038a07e648000203091c002808039eb0005dc80083b54540036030ad8001e08443210004048024096f81f00001c80060569a80004507f0000149fe198001008187c3001578801a080332b00490c802a080035b007250802a58d5dc001c137484004275282000de138abc0062059e6000ac0801d530009d884a408018d100240082de9168bc00840800e7500515c802e14a96000140859e97000028800a,
  0x8023ef009a4481fac81680008e5796cc03200794cc001e080274d0150c880164a9544003046cefc000608003a9005310802c0786f8001e0805395010f4c8012083488b000758807008041f9004ff88044948c7000840823a650008a8801608004ff00f1748024080064903ff0c8012085590003c0821e29000a98801a080ecf5000904801802c8cc002a07e0e000120807b2b003d1c80de052a80023413e30805c4080063d004970801e05d8cc003a0800511073ce0801a1e76c4000a0800e1d001ea8807412ceb0002201f0ec000608008710088e0806eaddc5c0066159878000c08008bd093320801217af7c000a0cf258001208000df0ca134806208057e500158080280800e2f035130802a0802d3b001554800c0801c270efa848006054ca80048080003d042c488032080a1c300724c808e05f0e801b008007cf71d0d8832008052e50005188042,
  0x800b11003ba081220801d1b0008b480060804285024010800a0805c750141e4800e08001913ec1e0800c191428003a0236ac0002598850000410ea68006808002a10508b88010404238003c0801c8b00efa0801a025f1c000a0858163000168801208013d900b6ac80c20805b7901f87083a2127b8c03c008002e30800445005f45000cb29844001008001850b1e7c80c8080004f03f1c4802808091c0072027d5000ae0a7b96900000c80180801951025074801208021b30092408014080044900926880520800ab5029b14803c0807baf00045c802a34f308004e0804b0d000b4c80660805cd1001ec0800812f2b0001c027588003005626800b44bd7d0001a0c396400280420fc001208007e10d0ba8801a8f568400103e0cdc00740e33b4005a08023dd006658801ec6b8e4001c03597c001e08a91f90000a88068c8a3580070522d9803a2,
  0x126378002c023630000a0817d470000e48002080402b00038880a62d9024000808003e5003f0480c4080788b00162c80080800eb7000fbc801c0802db503a76480500802e3702ae548084080015108001f306c25500fa0341100240085002900009080745fb4d8006a080135d0237e4806808cba5900004484d8082b26500018c801a029fe0001c080238302d3a8804a8e292c002809b584900000c80063a23d8001808000f139ae7880320237c4003a0800c4119ce90808c085688000495f61000680800a5700a4c0800c08b786f000028801e0800f0b420c5c80b410903c00121deae0000c0800ffb05d4a8806402aa80008008001df05a68080404d8e00004211000401320263e800140e93b007240801db3000a9880020800dc700368c806c080cbff0014ec806c0800b570017fc80780800c9d057134801ca8f0e4001484a33400162fd16800140ec5900058,
  0x1b2910008408006a3018fd8802a08a76a500009c801a080047f07826080100802635000900802c0801c4f002fd880dc08070a5001e3081460807087001c9c80220801a3f1fe3608006100434f00069c804408035510012ec8034082b7dd0004d4800e086e2f100006880160841a89000474806208017ff1252e8801e081ab370000d48028080002b631734828294a778046408004eb003c40800408001e708005bf00e959003e0801387003214800408002330129b4801208123730014d080780808e1f0013e08048080078d033f3080a4081057f000368800c080005908004cd05bbd14084adafb8000a2e26fc00b00848539000034807e329b180022123c9c001808056ff005544819a020e30006a0305dc00c804f12400c008001a3016ea482ce233a3001860800347933d2c800c08000ef08004bd016b850050081a8ff000154805a0804db1000398802a36a904001e0b49e8002a08007eb81434c801004b654004a080db17000580807808009a324f6b08004,
  0x1096a40144062f1c0032080da23000ef880180c83c8006434bb40001e080042700366c8038080e9150049e4803008000df25450c802e0800d4f0017b8805607c424004e080201b0481108058080167500ee2080aa02c7a40112080024b05dd98861208001cf02fab480e60803659004288809c05e3c00024a298d8001c080e329000540803608001af0c89f4803223ae300058082161d000b408180080016f038940801a08007bb008da4800c307b4c000c445c9400040803f6500318c806e083670f00024880400837d810000488038120058000408007270a2f00803c08033c1007578802a080f6ad0000fc801a08048b9000a0080ac08071c30054188002057ba404f2080023b0878c0807008000a3080059f01fce1022408005f32cb5c880a2080129703b3b48028071ff400260807c93000578800a60f66c0018080102501da8480ae080cca30012d880243c7770000e08016f90029d4803c08012310049248046,
  0x147938001e1c4b04002a0801e49000758807003c49800c00801d2103f348802666ba7c00241b41b402ee08026ad003658823408017c9069040807e2c8b14021c45e81c001008114bb000bdc806e08000950809b080c6661f6400b4031fb4006a13ba08001a0800265385b2c800a0b8f80005a29c6040018080033509305480383cec8c001c09c20400120804d5101743080680811221000100804c2a3e88001e0800b6f09e124805a08007cd06fe2880180800827005a18803608049e50011348108a80bdc00c6080b37d003840819e0800a856e774480540801a1700dddc824608021410694b0814c068488002a080245f02cda4800a0df9b0002c0802ec1000818807c396780009208291c0006137c5000880b00400036082196500009c8014080d631000844805a0e3a88001e05d69400367c181000040800bcb0040088012,
  0x801cb7000848804808000e501653880522209bc0012373ad0001a080010f00febc800408753a70001bc805cc33ab400543d7dec0072082ba41000070800c570c58003c0801ddb101f0080600801db30008c08052080011904c8cc806e4b9dc000300800067b34b6080663f24ac00280e82540038080015103fcec826208348ef0001b08492080121d00ec1c8036080050b01098080080807a69000b90805a08019790009c48052081e2800020222bc006c0805bfd00047c801e0c7a000046058434000c081893d00039c801a08007e100a208800c9bfbd001507a8b50003408001671451b8802a102d5c006ecb1238001e0803cd100470c8058080e77f0034bc800e080309103a9f0807e080018d00ee0c801602a58800260800f7f00a154802a0800025071378809c01f6f000342d5898008a05055c00740480ec00181219dc00240482140036,
  0x135a0c0006328e80003c2b72580054080121d00dba0801c0800ed100a608806e106664016e35447000180801327002a40803408006b90054188026083927700020c80780802ac5001fc485aa09246e7000018800c07bff00008080004708008cb0417a100c449d5c800140a25b0000409650430000188032084b8d100016c8006287458000433c3f0005610fdb400040806e03001614808c7ae01c00240c6ed73000004802e0800c5f7a4480800608007610044ac8014a2ffbc003a08003130183d880d408028bd003e30803c0f4268002808004a9035d188026b041ac00040800a31160b3c801e0328380084080215f006ab0801e0c750c007294b75000b608003470172b4812062117c0004080007f08002bd108fb504200803ee100522c83fe05a8c000341f6d58000c08001d3014ac0800ea0af2c002e08012af08f56880540800529114d20802a080094f0024cc8032,
  0x20a7800d80810c5b000228800e05ae14005e0802327001620800209edc40004253eb4002c0850fb10000ac802a080bfdd009b3880180acd349000008801608000f1040fec8032321dd800b8080044f00cf4880260800da3635bfc804e0804f0900d7f080827b3edc00c0087fd7700009c807482cf3c000609acd800a00800c9108f508817008410330000688052dd96940026430cb800640803b1b0006008038080028701b07080a209a8bc009a08001bb08003b90107b904140287100192080152504356c801408003f505ad34801608001191bceb8801e0806c310006848044027a24002a080401b00472080060832d9500029c8048080b0bf003c8c805a2aedb0008201b954006e82d57000e4023a98004009a068000201c9c400244c4a64000c080026507b38c8006396b48001636423c00480e34b4004408047e103fa84803a080a913007740801a,
  0x807f31002bdc80f015c94c00240446b4001008002f9008334800e08050b70112e880480800b99014078800caa4890004e08158050002e4802a33802000760f783c00440802e3903a9cc8016b16fc0002a0801159007f8c80de0b5110001808000bf019b00801a08e9095000074802430e04400b803bbec0090ca251c017c05ff2c02da6f45d802ac0800359204d50803c0800af10077b8805c08008dd0208c0804e02331400344f31dc009608002bd79b330804a154a440036163990001e1e5d6400120a9d3000541a35e800221992fc00f008053410334bc801a08001997ef710804c0800a49017ef880b4040650000214b78c00100800083080035f04964500020801bd1011af88012080026b0089a4802208f198b000060805cb33d08001e0800b650b99cc807804300401d40881ec010c08000c102817c83a20238980288,
  0x2472c00120800d870fbe0880020802c3900702480ba09f560001c080006108000fb290869006e022f5400840800955007db480221a94c0004e0801ec7000abc810a02b2b00532086f59b00009c802406f20400600a9704006c09ec22f00000c80680eb81c00a20e8fd8001201f59400fa08008e11223a08066080ecb900014480080801d8901b55481660812733001338806e0803c89022984802a0355d8001e0805fbd00199c802802ad2c000808009770071fc80360801837002240804c080184d0ed738802a1cadfc0026635b780004080008b218a0080320ffaac004208012b91d193880ac023940009603bf64054c097854006e04cc6000e2077e74001a08026c30cca88800c3b6ef000120f62fc001608231bf0000c081ac02f9180166031dac002a99a4580072081a5eb0001d4800809fe24001e0800871149828801e,
  0x358f18000c0806b8700f2e08096080051504db9c801008012cd0923dc802008051110068ec801e8a6b780028080017fa67a48803008001c9019f988092041054002408000e5080028d0a4f9d0004086244008015aa24007802116c0046080cc9100022880064bce3400d40cee6401ec038794015c29c534031e249388002408049e500fd908010bc63d000182bd520001e10e7d400381815dc0004085b06f00015c804a97bc680040024768006e1aead4006601a8700042080006b080010d39df3d00820803d37000ca880d208011e700a35c801801b92400300801c4b00363c80240c126c001408027530c224c80f00cdbed700000481ea080047f0056d083086cf14001f008001151318208044022c7800180810aa5004618804608b01e3000024808a3793f80026080947b0003a480343dc7dc003208003ad4cd8d08082080029308002ab006ded0018,
  0x81372900030080a204d6dc011408050930004ec8002080034701901080280800b930e7fc080148132080006080048b003acc8024a1545c006a01d1f00002080cc4d000ecc80702a69840018080068500696c80fe46f42004900f8ac002b4080e17f001468800c0809e0b000f4080940800449003b288006080031d0126e4801406e044005e0895d65000018802062364800a8083dea7000058804208003e513b0ec80660832e070005c8804608618d900003c808c08001c104a5c4802a2209d0000c0873ea3000188804ccdf6e0003006e04000026c8fa4000a084616f00016880bc447850000c080e97b005668803602b384009a0b9718000e02299c001c080026b080030100ecf500ae0399d800369802440192080016f01042883660800161080025f0c3bf50012058ab8000c07161000080800dc70060208082080085d122fc4804a08002e3006d78804e081e6e30000dc805a,
  0x81267d0040a480060800e2f1e4e008038080048b00a7308022080152b2d2cdc800608010932d4740803204739c003c0803ff100853480129250c000ca08002090321cc80d4080078d04fdd484980a0724013008001cd016dac800608009050030a8803631587c007a085374f000298802204a01c001808004a3062b1480200bf91d5000004800408082f100060c8006379140003208b786500002c80429cfa180046077f4c003c08268ab0000b4807a0441e000ac042858006e080a7c9000374820e080040908004c100f0f10080080769f0004d0804c96211800140800683053b7080060e144c001e08561590001b8801c08014a109f7b0804202e50c00ce080146b002b70800408382490000d8808c7c6150001046e6f0003608008410107dc829a0800883041cd080500802c690082f0844e325cd400020804205000650804e07bc2c00520800c0b042c90800e08104bf0059b480062150f80094,
  0x18d620003208036af0253dc80d6143c7000e006001001a40914a8019208037f70006f4812c04ec14000a0800a3108b03880b4080ae8f001d1080660848ac003c4ba91402f608024a10f19a081067c8a74000c080008302c5bc80068197500012080474d009564800208005cf026548802a080296f0099648012473330004e0804c1b00043c80420832300004826548006809d3b80028223ed8000c08159ad0007b0801e0802717007bb48054080009706f4bc80180818ded000f2480500800653066304800c08067cd000494804235b6a00280180000b7df0a082f608026b304637c83ba0800fbb0018808046793d0400140836b3900029c80e40801675004a7480300800119080052700eb25006a085c519000090801808012b30016208006074cf400246e373c004a0807dcb0076d8801c08001d3080038b015d81003c0800e1d220518800619356c003c0828f1f000354802c2498740010,
  0x8003d7085d04800208000650393108060080013d080015b0282b1000ad45f740014b08ce40004028c7400f801ff040052080631d0008888026040eac010c082e3f9000714800c0802d89000564820602e010002a03850400cc3d4e8400280801e4d00192c81e808390a90000c480c0bb59bc009a08b41b70000308050080dae700029080221b030c00a8080694f001fa48012080246b008238802a1a025c0002771e80006c08013eb0042b8800c08002ef00a070808a080468100a29480ae08023ef001120804e0caaac100000480a057c93c001e08009c71084c8802608008e1001e1480ee080410900eee082f40800e090218288132275a9c00320800e9b0f695080403fa170024e09325400e408043cf00a02480461086c000060829873000324807e6349c800620800ad900259c800c0800829009bec80180863b4000cb684ec006c0d1ecc00061984100088,
  0xb83fb9000004805e068f580006c02d9c00c002f274009008000f108004bd01fe0d001a080e471000a28800a080025165a5f4802cc73dfc00366b09f00018114280006646cf7c0006262168002a080157d00859c806a0802485015a8080f012b46000980800e27037190816816f4e0003abfe4ac00fe0801d6308419082c80801b59010da0827e36521c00463d3ff800326923fc0042118c700018080299b047b008042080b165002854807e19288000a808153d1003050800c080089f18ed2880100802429000bb8800c0581a000120809aeb00021c801e08108af0007808096080c7e1001e3c80082281c40004080051115ba0c801201e168001e08001b74d91e4805408000b502850c800608000ad080015b023b6902821f0f1400121ffe00002608f3ca100002c815008016af00478c80240d483c000a0251e800182d79980068027d480052,
  0x4345a0000a0acd09b00000c804e08faa1700003080aa0805deb01ecc481d221f0a8015e0828e0d00012480100dab44001a01f0b8003607951400540822b97000de480220800f07000ed080c80813d0b000800801c0804a0300043880146ceda0000c080dd350036e8803a9f92dc00120800bb70684f08092021334002e0ab9f0002c080470f004838829e0a1025900000c862c0820db5000e54803a0810edd000390805c0800cb90062f880120342dc002e0800265015fd8802c459c800012086dbc0004080005908003e50319bd0030230c6400840800295005934805403110400240800f4d50f31c80060717f0002c0533f8009c080015b29e5a0804e136bbc0018047624000632dc5800040800c953f4c808008056f900046080069d01a16c811036baa4001208005b30fe7e081300812b110000c083fc08151130005e881160800599009d3c827408000e508005cf0119050008,
  0x8018d11087e8800a080098f001e24803c0801e71004824805614cc50006c080191b003758802a08004a90174dc807608255950004688014093f2d9000010809c08001cd015ea8802eba975c001413f544003008097cd00f364804e08000d3080024b154d99001203bf8c00a00800bcf90411c82a003e6ac00b6082a6af0001288148080427300f168805c080a309000160802408d458001808003290147888024050f20003602655400c60803fad00642880a829ddb800d211985401440b04d40084a85fa40004080210d004be48036080003d513f30800c0239e8001a03c62c0004140f7c001222fd88006008001750158e881f4080085f98e0308142068fc4000208044a500f45880060800265080039701217d0024095d5df00001c801c0805cbd00db848060080144501970480060781b001262d12b4030210d4e0017208021c10042b48042026298004a25ed340042,
  0x80283f000a9c802a080013d01ed48801e0b2afc000a0802c0900214880322b2f8c00de08009e30040e8802801db6800420c9d5c003c030a8c00660800043080011b0d6291006c0801a2d000be8800208064010130c4802208bd00500003080120896455000054836608002f50264c080380803e6300b390811a082b7cf0004c4800c0805dfd00466c819002238c037a0517d0001c080003b080028304e139006e0807fc90001cc805402d70c001e080006508006fb029679002208001e7084edc80a45f56fc00460800d8b0238e080300801b65022380800e218404002e906ca800800800c73007088815a1777a401c20800aab1957508054080111530ee38801808036af004698802009ede8001c08002410e5f8080020829a8300074c806457c1d4002608011fb0927f8800a2b037402909cb81c00720800fad095cb081b41ca6e8028e080068508007d30039cd001210303800143324800040080062b112500802c,
  0x8023c9005ffc801cb356bc001e0804681039480803e080758b001a0c80580c6dd40092066310004c0808cb1011ce881d008005d51dd848833603abc400a0084155100029480800c8f2c01140801aad001634805e08105430024d88072097f60f00000c80200667e400047693ec0020080aee300017c801c080a88f00294c800608000c508001190156d9008c0801b83000d60802848e3d0003c08100a5000378801e0800821ac389c80240800d03348b7c80200803aa9061994819608020ef09b508806e08001cf0800815007cad006408000ef080071f01a8d500060cd2480014080016f5f7d7080540801ec1007c4880162a46bc001e08004810087008012080008903b12480600802be703c504802c1115ec0208080023301b6cc83c2080044f10c1b08022080006d15e57480ea089906d000048800c08005fb25bc00807a0200b400ee080014ba56f90802c03e63800c408004bd02733080980808ca70020e0801208002dd08fcb4808e0860221000060801a,
  0x43980000420807a2300219c800608003a967683080360827fc500078c805436cc54002a080004303adb8800e08850c300001c8004080008b1473248002080002b198f2080520800bdd002154801e10002f900b70080147ec1e8003a93f1d4002a01eed000262f0bac02940e252c0022da0ec8001408206590001f08096acad44001208096cb0005e0803408063f5000408801808001379647888048075918000202be7c004606d4b80098080927100b2d880220803f3b0022bc803c46a73c00661909b000aa0800ffb17e27480a00800c0b006504810408014d500bb6c81fc0e339402b8080335f00159c80cc080074f85a1fc80060ffb88003208001af025eec80300201c400460801807004b488008082c5cf0007a880544a1bc0005808004fd0034b0805c0a1d01b000008801e08006b90068e4804203d5b8001c038fa0003c0800053080006d55a9e900727208dc0188,
  0x801e4900348c80365f3d78006208009eb1268e48198025e4c026e049ea802fc0801d7d000bc0806a0285b400300a1e74000608001e700858080140800b6506d348801e08349c90005fc80400804d81020cdc800c04f344002008012bf01c75481ccaeb3dc011a0804b0b0007388014098e0bf00001080401480b000600800259088350807401e2080040c20568000ea4f26c008408428b70000dc8018080022300a91c806a05a780003e430cb400100439d4000e7de89800820703ec00e6141ae8002408001a5046c10800608013910172c48018080b1d300227c80460804b3b000fa88006080f9a300048c805a08000f1155268806e080013708a0c4815c089749500001c80de0802e3300524880f012ac5801c00804219001458828a18f01402c408018a70085fc80040800ab525c7ac801e28681800080842407000508804c09c7500054aeb2980024,
  0x800acf0b5ac0803006586000e80800a3d2faf90804202310c00380805c7700d6e4801047ac84001408493cf00024480a001b0e4000208029210035308084d9bbf800100800d8700bec88030080045d0177d8803c0800fa717ea1080ec08005ab0134388012080a039000ac48622080d8bf000990815e08a88c00667c88a8001c16605000020804d0503e4d48006049e800016080002508751c81e80800e8701223c800a025710004a815bac0004443724002a0800065065b80808469e8c8000c0800761002820802c082aeed00006880342290200026164f840010080006d1a5fd480e65ec138010208003f505cb64801c0e1dd4003c08000ef0100a480788c7c9c004a0f5150001008020290d11f0804e080030501716c806608026cb0b4ac8819485f780003a081239d001ddc806e01ec70001c0802e010906788044080dd87000130808208016390241d4803c,
  0x8001b7023348801c080050900f18080061df5bc00260ea1b8001e039bec010c07a4540018244b0c008c20e6ac007c080042703b54480c0020bd4005c07dc3c01207b3e3c01f803c39403d2024fc801720800a1f63732c800c08031c0006080003508000a70e8081001403e2d8001e0801d8903fbec80340800b8908c39480021cd29000e2bc271c004a0800af3c7df7880220802e3f0007a4802c03f68c002808007cf00e3ac80084aef8400700800d3f008db4802a02ddc80042748ac40026453988006a0b68d400608534dc0062080044f00c100805e0c41f400240a2d0b300000c84640ca4b8700000481c008003f1004f7482060801ca3026d58801608030d7004b3c810216d478002c01cba00006155d1c004274b010001c080004908006fb038269003c21cf60002a42cb04001479dc5c0012,
  0x8004d50470688022124c44009e080160700224880b2105b1c00984aa304000c0c13e51000004828608004ff0087008008080399b0016908028044760000e3b773c01ce143a880004080089f10fda08066080078b001e3c806c080003b04281c801e82b30001820807d8d0002d481d40800b6f134e9c808202a750000c083e581000048806c0800029063ea0806e170bac002e08007378cfe08801e1786a400320803e23004ac8800456e68000120812f2b00030c802a149ef800600c32b8001e081232300036c8042080013903b568801a08000710800191083145001204c6f000220bdb4c00c004320c004a59f318009014cf38001c0800655430f8080d424a31801960856fa5000114821e0809a25001a90804e0da414001659c92803200444f8003a080484700225c801e28d47800420808411001f148086080d7b300074880ca03c4ec006e,
  0x8131e70001888088412c980008342b18009c97cbd0005208011a500738c8014103f4c004044b37400c6080606501e19880a808008a500223880680811a13000448805aaf8ae400068bfe980076c3582c00540e3f6401342614fc0054d21544028e0805d4100d798801607a814002a2afe58003c6100200042151e3c002408cff6d0000548042080009d01bd50815208190a30019ac803c0849ba900020c80400800b9300de54806208005030090108022054b4c0044080280d03713c80700800c2f0036cc8054831c3c007a63f35804c67c29cc00120eafd8000808438f1000058808e080085913d274802008086410004ac801c0e3ea4005c0800773bd46f48016604c50010e0c4b3c00ea080df73000180812205eec4007c59d54c001e096c4d1000018806e081d03b0000c480840800a991d3d74804c080035944334c80aa,
  0x9fa4c00166971b8003808248d500006880520801445002ae4801e077da8002609a144b00001c800418000530c5a3c80a810aacc002a080006502b440800828efb003dc080151f001008803207bdc4001e080dac9002128807808007eb018188801615f39c00080be7ead000004801008048970009848038080416b00350c805208119a500046880380e92a8004808001f3210c28801e0802aeb031b64801c080013300fc0c8042a1880000f6a440fc00440801079006b2c80520a4268004a724b94012a025200002a097e10500000c82700804f810014f4801a5a4888003a204b4c00140800c0700bb84806c82f6540078085524300008c801c08078dd0002f481fa080063d00c308805408003d70fd060801619eccc00b60800c95005bd88076080080f001eb4805c16ecdc003001c034004e08007570033388010254fe800140800a3d002960815a08003358672ac8062,
  0x257d5400424807c800aa0f5e84005a0808587000fe080ca0800f95190bcc804a0e408800a0084f7a7000048802601ee14002a57b79803c401e4500048080002f2b76408066080b5e70006b48014080319f000a5480460b754000146e91680016067bcc003c080908b00255c800e03be8800c41d5ef000c88345c003b4027028003a04293c00140801b3104cc0c801ea8688000540212f8004c0800d2d00c6c0800203f22400160801d350d2e708026067a2c005803186c000c0a119c00aa0800419006a8880107fb55800780800445080072700490900840800373546870808636200c01c6080052708005e700613901dc08000b50160c08058088efdb00009080120806e93000924801408271fd00044c803a0800f4d001fb0825a129b84034005a45c0048486dd400060800199695a00802601bc6400600b612c0060,
  0x20b80006c089c845000018800601c89c01b20800515386e2880be01cd94005c0800f591cbdcc80180c7f7c000c08006fd5c6084800a0827427000078805018f30800ca4820340030080010f026214808008192d30001ac806ad0d4c0018c08021850138a8830c063ab0003c0ab01800080802dc500234880b8080006d0667f8808c080015109a00080840800593006358800a0811593003cfc8038080033500b554807c18a82400a40801ba7010a848006080b25b0002c8818431086000020808ddf0074448012080e6cb00014880a6080699701338c801a0801645004be8801e06478c0018080028700c8848028081428b0000cc802008038cf021304816c0cdd6401e008001b1658644804408038c5042d3480825f75b8005008007450f353880784cff78025608002dd02d99c81ac0817a0b0000c480420800e9b032740801c08001911b0c7880a80800b1b0741a88002080002b0a3394805208009a9095af08012,
  0x49df3c000603c160004e08200ef000f1c80060814f950000b8800c0815bfb000460801e0801471000b2c803a080652f0003908006080102b00366c80140802c590025248004080114501266c802a0800025080043f0817e1003608001bb024e04800e0801b37004048802459b6f00030091ed0002a0cc28400c40800455277a7c81d003957401aa0803a79002c60826a08012970020b48330035dec004608017ff00e3a0802c40d3980090081fb3d0003c8800a390ec40012028230003c08001c9a096c8802c8d17e0002816ccb00054080198105839880380379a800043119700018080144d1e5f408042080135d00546c8048097fa4002a05107800080806b2300a348805203b19c001a0fcfb0000a0fc5f4002a0801a930025f8816a1de34c017a080010f4310c084c6080035b02301c8012059790003004bdb0003808001d3030a40803c0542d80064,
  0x8010fd0010f8801e6c44c4007213006800b031130800284077a80060080034717a4f8804e5c558401561bb52000a430954800040b2b900038082ca0000a08001f7009f0c830809d63400b4ab322c025c080253d0012e480a80800a31093ffc801a08001c90f768880340eb410005a1120ec00141651fc007608001850ae528801e080f2a7000b3480200800989c8008c8058083a54900009c806808008ad0327d4802e08006d90254108194140d68001c0801c8d0b0c7080020482b4002a08053b90127e8803c0813c15000c2081cc023598001e080044502223c8054080bc5d000234804a0379300058080132d37a0a081ec080477d00df6884860833755000384802a238b18001a38d62c001808083dd0001e4806608014b1186008800408004c70871b080200875500022081b0050013bc8092042928000c61ec50003c0818c5b0005188006,
  0x80020900a3d4802a07d7180038080040970dd088016033c84000e085a8000e203618c006e08002331b99a0801e06cc640106080018500a81880440800c6d309fd080a20851bb300003482aa08107f9000dc88128082dc470000c8804022fb48020c14c810019e0800fbb0073f4807e080b2f90048b8802404b8f0000a081f2f500024c80260809fb3003d30804c1b82c80032080bdef0067c48010623db4002c056dd400820211c8005002c108005e080fc5900045c801e08946bb000060800c0800329070518801218f834010e08156470005b8812c08011630014d081b81db88002260805afb00185480da0805e7500118082cabd16dc008851642c00080a708c002848d434008c05301400105282340032080be8d0027e0803a0800c9500429c809c05a32400180801aa70034ec8008d3be54002808108b30002948014080018d01c3f48022,
  0x8000c108001610406a1004e08003291ebbb480e20800b1b117cc08060080017500f78080f208036e302bb0482aa0825a29000d68810a0802fed0050b4807608521800ce08005578e0e948012479c68009c7dc7d00018060160009c180aa801ceb9e6dc01ec08006cd013cac801601a8f80024184200000c02a3a8001e0801d890042b4808a08000c511fd78801808006fd0a35d88018081ee4d000138802c0801319267b608094080768500052880620800b3f00dd5c803614f1880076080232700fd5c812001d904010808000e34b6384815c08001990128f4809807297c0024080292108bacc80f60800f474b821080360800b150014a4802202088000a210250400241747ec00bc080035902b874806a0467e8011c080058f003fb080ea08008e91924dc826e08096fd0002408014080052f080079f003a19000608004b10a030c800a08015251d1618807a080531d025e74808e080026502d888812c0801cf3003b708042,
  0x8e164300006480941628c400e00858ed100004c84f807516c001006dc2c007823e0ec000e2780e000281087b000080801a6b1e60808016245d0c003c10001bb01ab5c805408002a50bc1b4832c0dc99c00340369e4008c703b940016134af00006a8f62400140810b2f001b1c803008030d10023ec801608003c7038130803608042e301535480060e5308006c082be070007208038170db000060804fa9017ad48040040e24004a0800f4f183af08046082c4a100009c803c0801b25007fec83360943e0005c083f2330000b8802e080a4f3009e7c80020804643021368803459e860014003c860007e0a248400dc080087102000481e6103f2002400259e0004e1727ac00020800c91026480805408011a70106b880100803df3000708803608001fd0e6484801802a81c00142336d4000c025e7c000c713c9c0012,
  0x554b40112080269b06cc188050022328000a1a0db4001e0801aff0011e8807808107c3000eb8800c08085a50002d081261acd240042080572300fd20803e08063ef00471483c6acc208002408588850000b0801213b41c001c3471b4004e08015170676988042080009705718c804202715000e613d42c005e08d314500001880063816fc000208161230002388016080229f080a54804a1241780034080002b08000bf0d7551006ca7bab8002c0818929000920802a0803cc7003b548064085eac500024c828ad82b9000a6083d73b00003c80fc09548cb00000c80b60804945002e00804e02dea401c208001b104a8a0801c08003972163a8814c23ce7000c604cf7c003a0801aad009450800e09d0b8d00001c80a80803b2100f9ec8012d78a80000a08034d3001a94809004ed440024068d84003c080025100d7f480604dd9fc003808000893ca6548004080089b02d06c8038,
  0x80092f001a7480c4081177d00467481262040780024080006108001cf043b01002008044f900dac0801202602c000c0800943001874801608058ff0012d8801208004bd4545848072080b5bb000b7080360809fa3001014803e16032800184a2378001e020dbc00100713040014080051b423574801c26c4fc004a1d6dc8027608ac8c500007c86900d0de400420801de1048cb8802241160c0038081cc8b0000ac80064cf348005a107b54006a08000470800139041af1001801fb60003208046030006ac802e0806113004560801e1999d4004e100002b125cb8801a080119b0059fc801c08368150003b4802408002c50058a480240801cf900d4f48030030aec001a455ab80024106270001c8f7558001e08446d500005480420f0558003c080024103db0080920800fb501dfb480941ed3bc002a181b60000e1fba840070080bf930001a48018038e5c0014,
  0x2c7ecc00d8c0164c00b401ce1c0018080431f04f5ac80d89d14940052081693f0000a8800ca10f1000060802db308c15480300818235000d4480180226bc000601bf7800387ec808007606a26c0006080003b08000bf0715810018080022d0406b08050080008b0cf8b0836c080e9d7000778852c080125f004c8080600800851276e4080783413d0002cca0ce8001209228c10000148016ddd70800060801faf18585c80020806751003728804002449800061ea62c00260800949031540802e7c0d640014341e2401720bac18002446b630005c85e838000a37056c000c0801b7300810c80300808db50011ac8032036ae80024080101f0011608036080006702ea24802a6f54e000a0a130a0000608111470021fc809e080138b001ac88448080279d005e0880a408007ed00bd8083540ee688002a01f3640046069588006e,
  0x80ec29005cf0801059b050008a0806ef300057c810a02e19801180800e75365ce88006080b27b00272480543f59f400245054c400e001bb8c019801affc00120800ce500660880de7edf3c009c08036f7043784825e021d7800ae39530c00161ca9d000d20804d33000474802a08007e1014328803c0a1e8000120738fc0012084039700040880248ed010003010a2b003d206c87c015c0878b4d000054803c08a83d900006c801403f22c000a0803085058680800c08025930883388002077144007602d9d8006685be940062080401b0015688004080139d01cce080142ed5a800120801085066a34806c09667c009001de1c0090d6491402ee33a7e000540805aef01be788010095e089000018804a43ab640016080003b08000c797378902ae080025f06160c80e408001f3061a14804c01a4e400180c2f1c0074,
  0x6fc1d800160802ddf0123b48006aceb10003c8ed808002003eaf8009a429f9c01220805deb008920800429b488000ecd61fc003c0658b404309fa65c00c808009850077bc819e3d22980004080015b0a4a30804808000e5104940801a18c2d4003a6d72c80108080021d11173881b00657d800120805215011e8c800801f3c4007004fa340006080041b3dc338801e08021590009b480920dd2d800ae0249f4000c92af2c006c08019db00ea04802a08009a90096c8804619e114001208022b70bfaa8801e4ce8dc002c0f956c0076080909d00a848808c0805d4f00dfc08198039770005408bcf6f000068836408002ab5555a0801209bc79d00000c80380b92f400600806367000dac8018080052f0dc00c80300b6c14003c08000956cf0dc80a20801f0d04868080040800abd001a888078530f8800ae080010121d074803e,
  0x800c91004e6c801a01da9800160800167080018500fdd500263d4350003c237f3800c0080434f01362881b0080006508f21882260259ec059c10002ab00b13480ca07ecc00072083e3bf00045c8054080112d146bd480240d8e940018080f8b7000f54801e08000ad080038b040801000c04b618002c57af10003626fd64000a0d97d0000601f4ac001408a813100004c804208001af1468d880640807d770002d0805c0800f470044a88066081449100052480040817cf3000bac8042081480000675e16c0062080254b0007f0801608007e104eda4802c080043f003acc803c3109c400960801459001b68800a1ddedc009208f42df00005081080800bc3014d4080e4db5158008a08006a129e49c837863c10c0034080076d0062ac8036080092500ada080ec080103f01f92880dc11a210004808001670199808060080001f0800097082741000608013bb00762c80140803c85000574803a0800115080018d0c3f190008,
  0x47208000e4955bc00a20802051075058801e360934000c08009a904214c80120b18f0007c080013d070428806e080c3470001ac805a08006f704dbd8804008017ff018468801e1ead04001a16b5080010080072703ce88802a51b64c00aa08013af04ff3080240a2c61f00000880423eab24000a08036bb000510801a080009508009d90182a50012346928000c08218a700014080281d8e900066080221b14e46480c055452c04aa14e17001be0bffec00280807ba100bdfc807410dccc010c0c4854003c0802a6b000bdc800242e25800282c017800267ae59400780803cf1007de4806608001f3007670801609c995700000c804e1db668006208004a30fd834802a0800c41001f9080040800fbb0264d88018053ad80020080038b005938803a086e84f000084801e035c58000e5c5a9c008a0800df3009d58803c0800755006e0080340801da5004ea8801e,
  0xa94364007e0800095080013303300104801aa90000260856e5d000044802408e52290000748030347af4000601e20000540a661d9000008801e085cac000a083e8130000a88002092465100002c803a0e2890000c09e5683000018804e023934001e859ce0009c1bad88000242d9fc00360816df3000b98801c08004490039c080aa080a56d00057482100968abd000014812408028210009cc820008076630043ac8040080064906744c80140804a6b00712c80160807c37001950805409eb98013a02395c01c608000fb015048812c080102b00e2b08008071660000a06ef64014c3ecc7400102b430400682a709400060ab5d8002e02ab04001808005d1005c04800208009fd055e88802808008ef17455880620838e6d000044801002b13400800804c6700ef2c80161642380056080025900b05480de080007108001f70a7f21037602fdcc0354080017f183fe48072,
  0x8188cf0016d0819c7044a800b01c20e8005e041bbc006608078d30046b0803c16bb5800e0161938000a2ba43c004a083112f0000b080ba2bb28c0150745d0c004c07b8040086080801d0005088082080146b0287dc8024030354004e0802add0007b0801805e0e00074c14f7801e4a17bd003004d58f0003e0806f2f00a36c80480803ec30009048006080031d7a064880720528ec01e613a4e8009408018e500dec0805c0803aa5001dd880be08004c7032dfc804a79b778000a0341f400060800f43003d68800218000170dbcbc8076086e0f3000078801429e3c0002a0273c4002a0479d80012080099b584714806c081429f00026c8004065de4000e080259d039cc88042080241900335c80a6080006713549881022cf8a40312976b00003662c1240038bc097400180629b4003c01c7cc0040,
  0x802ff50053708134364fd802160858a3300003480c0d01a0400f60af19002441f4a7800aa05debc001c08077350013bc80420801f750b6ce8801408001eb0800641013211005808029ed03c1808008080010d357af08036151bf4006a080092f02c5b080f00801a7b0b1b70802a080042500dc44800809ac7c003408001df0c5cac805609eef3b000008800608f954000a388ff8009e0a333c00660405700010080571f0011d082340893235000048824808155030001d8820e1d235c0074080618b00664482260800329182658800e87c8a4009608025930d0400803601fd3c0022080161b18a77080380c27a00028082220b000750802c0810429000ae880460889c2d00008480140aac9c001212a520016c08001a300e3b8804a95c72c001004a52c00380816d290028b4804608010f109a30880a208012b90e9904816e032268002c0234200016080add100bebc8182,
  0x804f6700a0b8806a047b74001a080013d0b509080042f7d3806c20810bd7002dec803c022bf400a6100001d080004f5605e100c8084b79100019080820800dd5032d0c801408000e308001a31e346d0016080141b000eb880080800115080059f02636900644897200018082ca8900009080080816ec50018a0803402c8380008087358000a080831b0018b4804201c290004801a04000620805d19001e3480541332d4001090be8c0018080035bcdc2b4800285f900004602c7e4006e97a528007e23102c03c009027ab00001483a6094756900003081dc081b4070004d8804e08011830212cc805a08024af000d788018829928001608ae84b00006c804a08003298f2f4880060800305009f1c806008c3a7f000014800a080042703d518801e0800025080009527ebed00360801a11000bd08030080085100c2708006078aec0084147a44000c0800373025df4809808017f300112c801c080d9250079148134081e53500143c8082,
  0x2f770005210b51c002c06eef40042136730002808007ed006cc0800808019ab00403080520710ac0032080f2ff000b188054084b00001c717e58033e08025b10014748010081c9870007a4801e08004bd223b308048080374901f4a08008321bf0001e81413c002423831c002208001a5028e7880180807e73012df880660801763001d64800e093da9b000010805401d0c804440b09c001f8080610f0008f08016080085f01098c8020080043f007ec4800a08dd74100003080140de4e8004e070bac0016b89ce0000822b9b00046083b2ed000564803009d809d00000c8068062aec02100800737bb27f4806c1b5794005e0800fd9024de080300b8b0000302861a0003829e7b0002e080015d5f3d548020bf545c0028082e0670003548024080d6a500027c8006080003b08003df18c3f100b4080041911d19880060871a4003015375c0032,
  0xb9af0003c080019138d948802c0802b6906f1608040080026b2d17a0800e0c0586f00000480060b77cd700000880360483bc00660ef540001cce872800b607c9e40046052d7000d8085b8370001e081a6080042d020e348576117308008a4812ac0024080baf100482c803641cf60000c080018500c3c88004080430700b1c0806c28b0a800623e6c3c003402618400a20958680038080366d040358801c08004e1016d1080140802cdb030ed88034080002b08000b50891c1009801cb5000300811f3300019080a8080008b0780e080700e1f0000121945a400060800c110025b0802408115b1001d8880ea4577dc0090b040cc00d829df6c01bc080001d1d7d4484d003427401120818f9d000378800802c578004608009e300417c807808043bd0004d4805c0807f8700177480300802add00b1ac80480800c5b0351bc801008003ad00f6cc802008001753885d48042,
  0x804b430364e881360a4c04001430508401fc1e41ac033617b5600200080058f055ee0803c08084cd005ea880060f235c0064081ec470001bc801a080358f01db60805408038ff00ca188142455b14002a0b0fa0003c0d33f8003008016190700f8806608014b70022448002020a880088080003b0adb3880840334e00008080030107459080ac151f68013e57ad6400b6082841100007081aa0802f4100de64806694b3d0005eaedd94001a2abfc000220801b590020ac80620802a73000788802411833002e6b98e6c021e0806c97000428800a0c0b1c001e4f1e08001a26c764004808032990796e4801cc77a0c00540318b4004808008db004bcc804230e76000a295c754005604d95001d20802b4b06b994806c0c732c0012032550002c0805b87003da8802e0894a3300003c8062822c680034,
  0x7233c006e0800557004a5082b80800af30089c081cc080155f00385880ec080010703dbd08040080089f9578d080a8080003b08000653f8d0100481e14d000bc0802605000998804608011c503e8d480024112a8006c08003b916667080102425b0008610af0c003a74c430004a0804c0100250c80220800b995ef51880782fdeb801ec080020900b3108068292280001008001333e7f60802008d1131000020800c03210800040801e0b000900800e08065a1000a04808208002f9004b60807a11e42c0004026a9c00b6022a3800c0080ba0d0048b88120d1823801bc51f3400078097c8e500001081684371800004081d0b70004f8800e080f071000c8c801008027730351cc8006080144d2b28d0803c78b688003c080585b0006c0800863e29000ba050d7c0024b4fae40076080f0e9000a08804208000ad080045d05d745010a088ed93000070815a08004630569dc802a0800abd0b8ea88008,
  0x329f4006002f6c4001a020788006cb2a71000100802a6b05b05080a80b4e40001403e7f8008a625a840016035208003808006fd080071f003039029446fc4000cc0800fbb003a8882f804f518001e08102df0006b48056082c699000070800c03423800643309f000120801f5100086482a20495080046080013d00da7c80ce080dff30027e08018042d70001c23e5d8003e0241f400160330f0003c0800511010ff88012087975d00002480384f92040042080363b0313c0802408003fd08005770048590508023058017408001b78b6500806e18502400ac0803d2d018534802608001f3312b80800a96198c000808039af03fd84804c0456cc0030080157d00bcf480380bb10d10000048018081d3cf000134802a1f21f000762f2e6c003e0dfe2800721471b4002201a52000e60825f3d000e8480520811f4b0012908072,
  0xac4c800220801f4916c92c800c022c2c00300802ea5010b3c800e03d420000a080534b00114c8012bd30a8000e08005bf09060480464d5980004402b19801d408000c108000e905a3710004080b657000c788068080aea700017883300376480004133dd000180344a00024081270700253880846efcd0001e08009e3023b2c80549c23ac00720893db10000a8820c08000a71313308028179460002431921800200806443003868800a099c3c00447c8eec000a080021d013f088084080144507c56080200800bcb5db620800a080394d001bb4801e0749100062043b5c001c08019fd01c71c800c07dc1c00360803d7b014df0801229a27c0048093d5c004208000bf021228803e9b10dc005a08016f70021f8804e08036530132f481da0800241007e08802408549ef000190800a0800869005d0c800c17d444001e0402d802b828fd58001e,
  0x80060701e798824808013eb175438807208017270012c4808214d960002a0800c9101662c801208064750004c8803208020110163948082080096b49cb0080620c1c6400404f878c00123a4808000808013df0015b8801e08739610001cc804835cc9c00a834f8dc002a02b76803fc080028108007d30063e1017408017cb004aa8800a0356ac00560800fa30030e8801608016970cf87c80320350c800306564b8001c080a8290031508002081b8bf001cfc806404a4840020666bfc000ab32dd0008a52d1cc008409c534000c080047f00929480303a077c003c0800aed1a0e74802608002870160a880c638887c01e408002e7022b6c80da080046901aef0809a08259cd0006e48018a45d0400181682c4006208006170c83488078081adeb00011880de0872c4300004c80460b73c000bc01eed8017a08045490029b4827008092e7000964808224ff30005c,
  0x804a8f028600828008076f100030082180838d6100005080181561a00010080008303e580800e0807f43001cc4801e080534501c7d880e208014d50ad82c808a0800047080006507f7d101dc151d68006a08000530b4b7c8020054dac001c43b1ec002a080169f10c488800c080224b059ee0803c0800301049038801e080c85300014480242d891c006208000b3080020b01e5e1006008298750006a0806c0803e0f00ada8811e054fe400062e41c000620802fdb049504829e0803c4f00d8c080aa08436270002ec82e608004a903d7a080b0beab40002a646f24006015dcc4002406ceb400fa047070005415ffd8001808013d90acc0880380802acd00cad8807c0802bbd0009f0802666eedc000a080127d0384f0801e08469f90003848054d365cc0032092ae8001e0800b1100e47c80960822c1500052081800800419080061f009f21017e08204a1000bf48206081c6c70001d8817e08001af03ad7c80c608024df01ee70809c,
  0x80078d017514800c08021590161048068080013d36acfc80160e9a480012152844005408011450012e4802408117ef00042c8084091a64007aa6d1b801d408015cd01a3b0836a08016a90b4ad480120800c890338e8800c08e3ebb000060806808016eb004930800c37ea8800ac0808e910004e080300477c00080080040755acc0808e05dda4002a03669000380623600070097e000044080026508002f902af89000a080c0f1006264807a02bed000180801faf008ec0801210c1e400b2081a22d000bb88108080009519fc688260083b6e700047883ca0813c1b0031bc805608054b3001028802408006cd017aa080240801f49172d988072085b64000a2e45e0001208129dd00090c8024157b3c000608021490015788080093bd8001c041cd0005c08001673e6ca881980850c6500011880120800bcb05ed84802417af1c0004300384001e02ac48003680306400b6,
  0x800fa31ff6b480b208016bd00e80880b622bd1c001231661807300327a8001e141b94003061a9ac000e6098f00084081186d000218804008005e7002868801e0888c6d000024805c0b1134000a08000ad0800101021481000208016b5004dd480060e2fd0001601fcd40030075c84003c0800b031db2fc800c037dac00720804a1d001110805001cc300004bdceb8007a0801f5100229c8004080074b05ecec800e08019a904f1b0801e0803701002f3c805208081050013b0813454eb28011404fdc0002208000f1054b04804808003ad01ed5c804e08074b70016b0805408015170de258816e0e3fc400b601a8600066b84ccc0156088d0250000f88240080004915cbd8823e08095b90001ec80320800841006ad88046084a2c00082a1864000a036dc8002a02ecec0008ba24a40070080c9d9000b1c800608151e5001ba8805c083b1b50002f0800a,
  0x8011fb014b0482561b906000a40d83b8002e18eed4009603a710004256901c00080800a8150513c804ccde8c4037a5139d002ee08005cf018bd4804c0801945006bdc8006be27b0007208001c98f18dc8038080165501372c80360809725000350801c52f6f80030022b780002080089b01b9ac80062f0b7800e87b4788000c3a5d20002408003011bc6d880200801115016198800a8f07b400320800611002c6080340481f800c806c788013c080009508000d31cc1d100c00800c9d004dd0808408100e10021a880120800029097f2c80260231e8000c3b146000361d8ce4014a0800e2721202082200b41200024080016108002c501f0f9002c080789500508080480b2d90000a45eb7400d208019cf0134e8802c080002908000590af9a100e217f19c005c03da4400820800125028da080ba08003df00f81c80320f0f3800225209ec0014,
  0x81f5dd00007880f8156a88000c080003504d80080226ed9b400605a0744000c0cb75400840da0dc027608efd6d00003081220819f0300028c806c0e05b4001244b97000281a81a000501ee740001c08012b30071b8801e0298d4003e08393d9000050801c080227f0039d8807e06f1d402a60804751000ab081744ca02800325f77ac002e111f4800021f811c013e1c4e180018084578002e0800c7701746c800202567800340800277059490800608001c9080073701020d00020800427023ba0804e08003a94d07c48036090f9804f00800623008bf880180ad4d800080cc5d8008a0800b652ca4048084bc1844001257b288000408f006d00003080481046a00050080789701408080a60803aa9004344814c0802d3b08db24801273d048000408006a30a4910801a08b01a900006480160933aed000030802476ae38003e,
  0x35cf68001008004070965288054310620001a0f466401ec02ab44010c9e21040062030d88001806bee805b0a4f5c80188080028301a6a8802208167390028d48014aaa3bc003c04288c003c3aa98c001c0a5c73f00000c800c08418030000cc801e0800bc300fb7080140805b19016c5880100a6338004808002870e8ed8809608000c705288480963cab00001a0889e8700002c802808068ef004e248032080ac61002bd880886eb0980014080335b0014608024081e5cf000c5880a2080006d0c7a148088bd42fc00020305c0005208002ab095244807408016af0221e4808808013af34406480300803eef04cbfc80480a58e7d00000c804e0800d1f254b98811096dca800880800a6167c1b88176019f1c00d2080fc4100017880e2080172306f57c80442d20b403421d78f8004202a55c00280871140078080027700633c805c10ba940082,
  0x52c400016080089f09be8c800e080327505ace8800a01adb400ba087e7000c8abbd2001b653a7f4002808003059674dc8012080027704308080e003e8c0000483842805b43a11700040089970000c0806713010ea8800e08021f5018c64802a08122b3000a28801e08d0a770000148046080001f080002f08598100c0080000b08003a919440100500810e710002e0800a34ad540006080010100e7c08014390ab8000a08001c103369c804808009234f257c824640c908001e04cfec000c12e6f40080067b7c0010081a4e3001fd480560836a03000448804608001f72dbf64805008033250008b48060053bc4003c0800025099a34807c067434000e959d5000544b18f800844ba760000608006d30135748046080000d2434988014073d20008a04e58c001035787c00180801b7f00a6ec803e0800f95481c00804e08009ef0354ec80522628c0002c,
  0x287d800ee08002ab00bf04808a080085d00526880200801297061af8801c08003470070e0808c08000a778e728802808001a301252880e0699508000c080b01b0051208012080110b0023fc805a0801cb7003e4880ee08001af07ba5c81a4080254b0015cc811c0800bfb03031c803c6a1cb40022082150500063080c2496444021a080043f006a68809e098c90100001c80841b05bc0004b90a84008602c8a0005e6e126400d8643c2c003e08004b10079b8806416a2b000147dd18800581c89d80006260c1c001ed90950002608575400121befe000ae0801a51000db480247d3a34005e080184901b3c0801404ede8004208912590000dc8522dc4870027c08e19490000288004080085f01ef9080080805383006ec0804c12145800840801cf3001c208026039cf400d208013bb000c70809a0801b2500159c801e08004bd559440805a08490810002ac80e6,
  0x885307000024801a0802d89000770802804ff80001a030c74009a3cb2f8002c0836d010005c08028080142f0070b080060800be90d047c803c023b14001401c9dc0060080160700695c809a0399f00032080b86700682c800a01fb48003c01ff2000682776700030080074b00c0d0800a083ff400122d7b18006608004cd030e1c803c08017e10b3a9c830c020a6c017a08007274db2d8804a08007d3144674809c20c47403880801d5300096c8032294db800100979a6d000018802c0801949038510802a08003f1080046900db5d00280803ec90090cc80560800329018920805a0a02bc001c08048970255cc80200800599058f8480a0091d32900003c803e45c1b8003a080008b02ea7c806c08039dd00fccc807808385eb00014480180801b3b0275ac80020b327800360332e403f408051df0147e480cc081af17000144818cb1851401080c837c00c8aa3cbc004e,
  0x8023d50008f4800608068990089e8801a0804ea1006194800408000610800313086785011c086c63100007c80c4081609f001c44804208001eb01867880201f332800240801f51008e608024168db8003609f85401120adce8010267c794064833315c003c46e864003e0df34000164b8484002608193a5000a7880160800e75004adc8008080092f00625c801e0cebd0003047de9000041e0e580032242c5c000608005570156b880b408014e31df870804c14da6800380800d1f00b068801808001bb058628804e0800ce30332cc8096080413501a5f0800c036478000608006fd03535480160800ae72cf64080080839d93000050801e0814e750002bc8004080fceb00015c808c026aa4001e080305b017948809a06e5bc007e0803929001788801422d2c001080807d590157f081ce0810efb001a2c80b807446c054208000f1096aa08046080006b71ea1c801e08002330453a8802a,
  0x8023b10028c88012080004312146480140222ac006a03cd6800e608016db0207148012023d68002a1993b4001c0a3faad00000c80b60b50f0000a03099c00088f296c047430f0f402880801afb003b74801806fa940022cc5dc00018080013901bf90802a0c003c0006021750000c08010fd004848805c02a7a0001c080013d5611c8800c08003770071d08042080028d02f6ac802a0800e214b7f6880200353d801181b3dc800561a53c400040d55dc006c080003b06cb94801434e074021c0990bc004e9f6dc000188e7e3000100800b5dbe9bf080720813205000c0c800608001df080028102d001001225284c035601fd9002dc0800fef002578805ac8f074007c01cd1c0020080226300aa1480460800035080010f582f0101ec167ce8000c0812a0f0001508030080017f55dfd080300278d0003c08013af00b1a88012,
  0xbc698000a08002d715ab848038773be40010069684001e0801343016ed880060801387007f448084030324001e0802ba50050b88048080626500c888801e0805ae5001e24804eba6b100060080ce93000210801408205b5001528803608f370300001c800a0800503004b18803002a37800024636040060080e54500093480400802eb700213c802a072b7000120b15f4004208000e90117a88006085be400600228e400020fa6a8020435d0700034080009703d158803cb43cf0000e0804d9b00086c807602bc68005a03984c004e080046317a04880200803533010a9880dc01ba2001b608bd1c028a20d320003c08373db0002f880220801acf219aec8086085f7bf0000f8813c0604e000ec08d8d9300002880220530dc0056090f88003434fe3000501721f000780801da5004d20812a0800cbb0034bc802c02b60c002e,
  0xe83ac0244082891900054c80325e2878016608a3b950000b48048081f00d0002f4801e08033a10513c0818213180400060c0bb0001e01addc00d80814be700015480ea42299001800807a0f00e0908016cccc0c003608019db0010c8801833ac08008408000fb051ae08026080e7170008ec800c85e47c005ac55e6800400800fad03715880a8094068005a080016f013e3c80300318e402de7a2e28043623a71400a2078c18003675a23c00060829d770000c08008080388f00097080129dcf4c005a080946300fa288034097e90000c031ff8008c5dcbc000120b7ba400280ebf4400960ab7e00024086e897000048802a08007c90140dc805c0800d850509a480ee080f8a10020d0800e3002cc001209ccd0001637644c002c06710c00a0b9709c00200805399000eec801e0580700534,
  0x8094e70105e0809008022310013c0801c84ead8002628c4cc000408001371d2e54801e080483d006f4880320ac5dc002864dba4001402c17c0040048804015e08003df19a86080480800b89013150803408007130060a8802008002933490e8806a08004cf1a20d4802c060704001e08007ed005a40800a042abc00ec60110c002a08529ff00010080120800fe945130c800c080e377005df480661b3508002801c4e8018257cc7c001e080474b00c968848c967270000a08e3bc004e8d22e0003008006fb3a944080501ab12000b2080ace1000204805625a810003016cc30001208a769500008c804608000112659808066055b6c008c02fd04012c0808411001604801208008bd190960801c4b9d6800480afa28002a080010700f3548060080050901e354801e08062270022f8801e08057a101c95c802a081b66d00061881b808015250f85e880a2,
  0xd62cc000808003c7073cc4802e080103f0240308056080422f00fe748052080085f10ce60804202231400e6083b785000350801e03a2d4000c03055c00528dd1b802ea085422300002c84d20801a9301596080320971b2100001c808a0800269025af8801e08000ef08000fb03201500720261c8001c085d00100009080120806811001a04806c07ffa400b60e8be8000a03924c001e0800dab170ef880540679b0006e1936f40058086a32500006c80380808663001bc4802808022bd00377480a4023d140012080a5fb000e38802a02b58c003cd7c72c001e0801345003fd0804c08009772ba9288054080051b06c690807e082c9f50007d4803c08009a90295ec80d207bd08003c0800397009120807ea107cc01826b576000ee080925700878482dc0800199322134803e0800b1501589080460ade74048608617890001688014080199900091080121fafe4003c0817795002b3c802a,
  0x80decd000344812408041110288fc82de1982a800420c08b4004602a558000c9baae000020f7784004601d370001808004bd006060804a20a8cc007608018710448e0802a08015971ce1448074080254f000ddc8034080022d855e1c806e0805abb02b660823807fc50027215d2c400b2080ac57000558809c8a3c30004a14063c009c122944011a029bd0006c69f08800160800eb90af9ec801872a35c00182a890400960800a97025aa080720805ced003f5480bc022b8c00be080002506e898814c02bc10001c0eedb80054080013901fa70800e605c44000a08077ad000ae0803e99abc403c424d8cc00f808002e700679c80be0800679004ad080d4080243d0008a880100803f790008e880a8510e5800240807c49002eb0800e2df1b40010080139f05e26c8006021a98003e087135f0000348048080151100d0948010,
  0x80006d080008902808100489de630003c0800c735cc35880080801b7f01c0a8800c0801807003070802223822400da0806155001f2880109e23680020080100f14b4c8800c02b3600010081663f0000c0807e8c2e6c006001abbc00540800709005bec801e0c41a00056080023b080024b007e2d01f2080eea30004d081784fa0a0000e256fdc009c08838401a2080016700e0b8817cc44ad00030080072700479081540800ab500304880aa080ff1d000e74800c08003f50bb7bc81060d0770003008016250fdef0803e08008bf01d93c8036100b68006008000890389d8802e14d174000c080031d005874800c08becc00e0080016108002570237c500462f53b00362a219c4003c0cc92d7000004801c08003c7003fb4800c080c0ef0036cc802c0eeba4003c02e4ec000c0387d400280300fc003c0802bcd0137f480620800373605c908088080fa000248e1e080026,
  0x624d500030674430005c0800aab00557880a8080013701b0b880a6080bc41005bd484e208007c3096b38804003ab180048080012501c90880184fdd48003008583fd000048803294c574006a08001cf080026b0131410036080abf5000f24802a0800db734398080260fe93c008a080014b9d8820801c0802bf9017988801ec7f08c0066080a9850001e0804808016e52ebff0801205841c004801aa6c00128d10080078877f0800087a1698001608008510e964c808c1c93dc0078080074b00501480be0808db5001d888014100000b80a16080040803e330026588026110b7c004e0829c15000230805406cf3800a802dc28007601b9cc017406fe9406740b329c00042cecbc001e08021fb00ad5880060800a9301659c8008080224f014894803c08007c90119bc805aa517f0006c08027370007588022896004006e0320f800360801139002a8c8046,
  0x3d560001a080a18700017c8058b29944000208000e31ed688806c081e637000220802408013ed04c4a880189e994800047eab600014082a9f70000e8800c080047f2f3ae080420800ffd028514800c037dbc006c0800b8d01651c80288d9b04003608034c9018030819e0b5854021c2e1b1401d6081f2f50006708042184e5c0040aef834000e5cc9f0003a080953500056480b6b071d00006740abc00220808c53007c80807e7124dc0056790fe802a60800c9500217c80701c9e84001a0800593669a18805206f60c00262873c80046060c0c0018041a6c001a03c668007c0802fcf000ea0801e7c218c00ec97d61400d23856a8006608f8f0900002c807804b374011a08018df0019e880360801a2d0037048046080006b093000805a042ad400607e966c000604a880001e080016f00a794805a,
  0x8b7c3d0000a88020036f5800240824be7000410800c080123703d3a8805a069a940028080112d01563c8066080008932b098800e085a00b0002ec8006298720008808008ad07233080120a7a0c004a0802273000ea880760466a4015833d34c015008082fd00a7e4800a0800a812b4058805401dee000a80800a931683908006024f0c00ce0800d790b74788258175058000604db84019e5c455001140801543100b58800a05481c0032080025902a67080185c56a0000a0a6ac4004a0812ae7000aa88040cfc31800140800dc93ccf5080a20826ab90000c480b20690180024080008308000add79d61000c670ea8002a791cf40056080074b0029f880100806f1100031883c0a6fa2802520ae48c0084082fa410005dc82c4080064903adc4803e08006fb002a088028120408002654cf64000a01a4d8007415e560009008b307b0000408010,
  0x8016d3001f7c8052080f6530011e8810a08170c02342a5ee401ba4e2b0800502a7988001c08f1637000030805a74940c00800800bb70020e480520800301026dd8802405a75000500802da90023b0801608008ef0064148012080122b152b80805a0800281026b5c805c0e4a8401f63e2d28017a080040700576c80080802285012b8480728117c0004c0999ed3000018800c081127f004a1080082462800064080159b26bcc8802a087df4d00003c803001b93c001e081155500418880b0080ae9d0017d8823e081e8cb000594825a0669b8002a080010f15df048096080425b0083d8807e08096a700392c80701e99840012089b080006081dd5f0004d4800808004bd012f4c8058058584006c0802209009fcc817c103ba401e4080078d86e4ac802a081079900090080088f9dd00024070538006a62f6f40018080033d01d64c802484af5c000608012730040b0800c,
  0x80035b0f7cc880544e17700072080fc9b0000fc8006080044901cec0801a080031d03148c80760806b4100072080480800305aa1990809c080001723cc88806c46f68000684a6dd0008e08030df00050481fa08179e30000a0805e39fb1c016e080574700061880180803cf1001458806c080049d00d5008056080d6550002ec8142080042700537080c2081b34f00082c80960800883001ee0805a080bdbb00252480240d7a64001803a63400180802eb100a9ac8028080a0df00b3f4801808039a70004d480d20800eef4f7b2082040275b8039e07025c0036820ed0000c100001d3112a8804003da88002412d9500044527ff8000a0832cb100014480240ef514005a1132680270023da800d80808735003d38804401daa00084045ec8003a080065b00adf48026080033b00b6a8801c0825d030002a08002cfc7040016bfe29000200800f95005ef080420801229005f3c8078,
  0x2364200052108924007401b38c000a08001510f2d008030080a6d500a260803c0d7f8800187b3288001408005c908009ef00269100ca01e63c0008accdcc005208031f70041e880120807aa5001ddc800c150ce4002c080028100a5ec801e7b0aa80004080157d174270803c01c8a8004e85ccbc00b43fbed4036808062ad003f4c80761c86a8001e2f22cc00ae080577d009de0808c08036230006e8809479aee0003e080179b00164c803c71fcd4003a741588003e08007b500dd9c801c08010f3005a8480600392dc00720801d75000a20800603c2c400066c9bb8010408011ef0c734081f204a6bc004c030f24003e081fab70003e880a20814e1b003524810608021e500175880c2080ae4d008c6c8036080db3b000b0880280800b3f3084d8803e080065b00b17c805e0d17000032cee9b4000a08172810000d88038080006110310880a0,
  0x2fdf0001e08044090012fc8062291830000a02d45c0024db279c00e40829521000984802a080011501b3188038080606b0133588004080009d08000c5026ee1400e5cec9c0064080281b001c74800608002e300e730801e020d54008c092ee1f00001c8012089ea97000058806a033114007209b3400092126e3c00b408013ed001f4c8112249510002026605001200801c2d01019081960614c40380080033b05ade480461aee48003808001f70a23c8805a047cd4000c45056c005a10000650d0d08801c6e091000080801da7178be080460edbf4002a08000598bf74080bc080363b067388813c0c423000920800257b48804801c0800185016fa48042082063b0016b0805008005b30049d08076080046300de3c805a0602d000423bea6400184ece0400660dd610023008024d902015080960ef9bc01da1c8b9002a00813b290002308048,
  0x5bad000787dd54000320711640012039788005e0d50e4006e182f2000900800b89845500801608031270006cc805008f46d500006480fcce4c04000608021a1000ad08016080277703a41c80543a7c34001201ad78002429f070003e1a4a3c00d6080075707fae8838c028ab004ba034a7c004e0311a0000804451000420a723c00040813a59000e94800c092004001e080013d080038b01a8b1000808018d1009e60803436f768003001a118004808009efa4a5888026080353300124480a0080022d0835148020891d7c002a084ab8000a0811ae5001e0c80602abfdc000202cab000660454e4000a118bf0000c08082b1001098802c0819171002500800c080bdef002968800c08117ef000530803a0d1ed40072082368004208001f300891c80c801bf4402fad99b70028807e8600208,
  0xca2d3c001008043bd052b8480081a134c011a080025712cd70804e0803d330054f481f65f2878009608030910077c48072cfa03800180d264800206a5c9800342c2320005c039dd801d40ae7c003e80815e35001230809c8bd0b8000c57c4200026082bd3f0000c4806408001a322245c801a039928005408197750004d0802808000e5018120803645375c007a0801cf30020008046080219502becc805acbb5c00086087336300009480ae08122530001d8825e080253d00529c80640803d85000e6480024f9570000408016af01564880127c287c009208004d5007880804608001df10b99c80320801e9502227080180812ac1001ee080580375f0001202d72c0002cef3380034100001f9b4ea080c808104b30002508258080314303b96081c008294ef0001e0824e94109c00160802e03001458802a08003fb0160148014672c7c002e15fcc00048,
  0x8f0f0001808818650000208052080038b066f248026080177b21637080484462a0010e0806065013b3483000c3c37f00000483120c6860002a39a60c00040803ba70003cc806c220d3400500804111002a5c801c069dd4003c2ddb24000c220a6400260802b6d000c08801e081027900062c80640805e73005dfc800806794c00d602c898002a02ec8c00f01220f4001a71ef3000fa96927c004808018b90e742c801a0801e89117d28800c08036af003ac0800c061e98007008002571288c8839c0806ac9000630800226aa340028080e16100012c8014081d79100017c800a08000efdc8480806808000f1074bf0809c082618002a2def2c002a080986b000710804617478c00323272200018912f10002a080565d0047cc800a0dbd08006c02985000363b55e4008a0801edd040470803c339e88005015da380072,
  0x8001cd080028301e3d900ec080033702f18082e816e07001120802345000954823a0803a270056e88050053288001c08002b32592c080480808f590003f0805008047230194f0804c0800043100004f0644e90032080092b0096ec8016b807b8008c52bf70001c08000a7080010d0b94a90048080e2ff000438806e080030100d4e480720800853107288805a080146f0a34fc800602f0f800462b140c008606529000540929d800ac08133390000f080025a09040016466bc0003008001370baba0806208ffdab00001480360804b850010d084d43176a803c008004cf0239d8806408008711cc140814a0ffdd400781725b400483f2acc005001bd54001e1000115010d30800a7277dc000c08216b90003b480080804513046c3c8006411958006a080055700507c801a080399b006e00801c080a321000df880d4b24620001c08024bb0049c880e608046df000574808e02df0000e408009c7037d888014,
  0x1fb48001808000a308004e1023bc900740b2db000180899a5d000020800408006c51b100880660805c89025674811605e820002a081116700056c885808000fb01a39c80485468a400240801741099ff4802201a28000380800c83001f3080041d7468001e532e6c001e01d2b000960888bf500006c80384fc4fc001608016e501e9d88012080092f00231c8020080fe03000514800ab0dab0001408001cd040e98802808052c7003408804e0800301d4d17480360800581008370803008000d30b0a9082d20ed68c0042080017f080024b01a8a9000a136614003208086c3004a9084b60631e401b408010691db10480180802291008cf4802c0801a4d0061b4801e08085a900042880220a013a700000c800c0800b6f15a68c8038080378d019ec480280c7164000caee4fc003c02c81400440800623019f64803c04fb1400762bde20005608031db0017bc80181f3e1c001802e3fc011e,
  0x3500000a612663c0050b0faa40022080d321000270802c0e8e5800244aea500022027c2407a029e30c0004080082309c894801a08004d50b5630800419177800260800b8d009f1c801e08005e70255a0804608021e913d70c8044080654d00800c80a0080044f00d8cc808c029e3c00b23be0b000067b2e1400120b4ae00032080080f9349cc801e08003a90069408024a88768009a02669400148c234c001c0d311c00d208002570137408008af05b000d80802b3f00160081bc080051502b71881ba0802be700461483a4083053b0000ac801c0803edb00369c8026080041901db58808e53fd5401a603f2e00016066da40036af22280038085326700030880180805afb021238807c45cb70000208002f9d51d5c805808018850088ec803c08001152b2b94806208077410143c0803c08053ff014bb8803a0844b0900033c80cc280d94002a,
  0x59a18001808003ad03b748802a03c234001e2aa218013a03cca400540a45040082080552701252880f2080464300820c82ce085ea3900028880e608053fb0070f480fc02a9dc008214499000300805a5b006e108060084678d0001b0809c44f6b800080832093000188810e0800df33b92ac804e08220a500037080cc85b2f80036080a1110003c480520802141003a98802a0d248c003c081a85700045c80925655f800f4081ee17000390805a03c1ec0084082e44500006c838008049730003348160a5ddc40200080010109346c802e0800035080026b0e5c6900080800e3500510880340803f91001fe080180804f810092d0809c062688001408003b300c850800408001fd017028802614caa4004c0731ac0038080011b3b795c80363ba6b800a001f788005c0808ce900253080303b6cf000880800ae7011460813e080222b0a344c80da08018d90014f08012080089f004dcc8006,
  0x80908b00121082c40279b801ec097478100001083d808001d30a5c40800c2449d8001601a22c0032022648004c0802a9d004080802a080006b08006f70283d5003008021850183cc8018080008b1b606c801a3219b800ac0800251027150802a59259c002408719dd00006c80064275780024080a837006360801250736c003c0800cb3172d048048080015d03339c800c0d46040044080465d00661c809a080052901b1e08060116160000e08016d30415f48004080374f02b374800ebc1fa000280800de7061230807808000f10107a08230061d80007808000fb080028708a73100b208008c30e388c8036080158f010ec0806e048d0c040208001751d236080760801dd7004d7c8266083cc95000068800a067224000c31c25400140291d4002808011f533cf6c803c1323cc00380800755db3544801608543bb000150800c080242904a68880149fe9b00006074b6c000a089fd0006c,
  0x8001190169e080145f3db80004080025f0091b080c80800d2d47dc20830a080131900f45c8288084145900003c80180804813000fcc80680806511009f34801e0800199ae24408004080cc2b0001c880320998bc000a0813c0100054080aa04a5b4000c08072fd00763c8162080222b0ac1f0801e080123700428c800408030fb0891b480fc0800c5b00188480080800a99012484800c40ed9400c410b33c015c080a57700098480ce08024190bb150805a01fe34004245fd58003c569d20005e1968fc02cc0292fc014808002810303fc81e6061830001e01f5e4000e0803463006bc880060803703007a5480540800b4703400c80963f16b8006a033bdc0006047658003675a32c0078892b0c0006080efb30000f080260806dc300028480540807d4d000524801c0809fdf001f2c800c0800295d4d51c801a48d1f8003c0cb380009008051f502b060800a0801b7f0119dc803e,
  0x540c800160f5f640090c45d140036080443f008d3082fa080413b0294b4805c705d3400f6080a3af000238800a080f1a50002c480020821e00016218364000260b150004208006470918ac803003b5dc000c0806023000604812c968da4028e0298c0004008000610800377046ec1002a24fa2c0014047dc40094080082902154c802a4f5df8005a08000df08001071b02c5004414f05c003608ede0002801a490002405176800860807ced0004ac831e4cd740003c6feed800040800511065ac0804e080312d03e28c80420800f0b2a23a0809005a900000609b7b4002a9697e0003c08002cf200aa88048080055d0d7478803c0803571002a60809668cba4016a0435e00010080529d039300801e08001f308001f700f7bd00620fce00002e0800fa707e4bc80600802e5b015dec800809b5e40072965770005a1c59c400ee,
  0x7b8b8008008e20800dc08004cd01959080020818b4d0007e480160800b9900d08080120804ab1022f74800e080040904c3c08028080368f0004508024151b48000cdb8370003808007b500ec20802412495800cc0800c77014a4080b4103438067c0281a001a606730400340802d6503ae5480080e5394000a0800833016c3880120800107014cdc803e2310b80018827578004c08000e91004a080840802fab000c488092080650b000ee4801008002ab98d9cc801a08039b3000820802a083da2f0001fc8082080092500a8a8803c0daa90006e022a2c003c166eec00300450ec0004080036d00447c8072081cf4b0012f080b008f77d10000108036080075746da4c80a00805639003b34815805d46403d00800d2d10ac7c8182082a90b00007080100808cb1004dd08050057c100012085e8f100007480160800755024cc0800e2afcbc00880852f0f00003c801812411c000e,
  0xb82750001e021dec00b4233274001a080025f0083088010021d98000e0be8757000004806608000b3051b3080220eebcc003c2d6e4c0032d85cb0000a137b5c00680830cfd000314806603e620005e071a9c003208000a30e890080940800199058e1880260802d7101345c801e90263000040800133217f68801203c6e4002402dabc003c08000d316d5bc80842ae7840030084a90f000204801a08004c7003c9880422d349403ba86e490055e14d29c003c084c8a30000448010080c103000c9c800808087590111c48034a98f8400060803e6304ea98804a198e2c002888d0ac00f60801d230047b8804808002410800517009b890014411650002e0805e07001794802408019a3001a34802408002596ad754801408002bd02946480160802a2f000750800c08f580d00001880300808b570002e88008081d55d0001b880341e4140000c03f1080060,
  0xbe93c00302d6f8c004e080010f0d3400800a089030700003c802a0804b0d0020e8803c02b4a0001406f1d80082033e340050080047f683114801008013f9004bcc802c080026900f01c80946d2a2c0032080f373004150801c0804b31031de883f6080057702e01480027fc9b806360cd63c500000480060800065bcdc70801608ba3fd00008480782c91e4001a08003fb07106080163665dc002608009a3002758800c080856d00023080640622c8005c61a690000659578c000a42aad0002a0803ebf000564801e3bd4e00002ba3e44008a08014b1009c68801208010bb0011cc800a02289000360859df50000e4800c07fb2400f009e625300000c804ea31d900050080f6dd0006d0801208060d90016e4805aa90c18003a0809c6700e9f480720824ec500018080ce9d15dc003611ed1803b8080016f00c7f8802c0809c9d00367084ec3ae6080004,
  0x80245f005a4c805808017bf0d119c801a870718002a08028970033f48004daa36c001408235b10010dc80040802e33014e5c800c1653b4003005b68c00d43fe3140108080ced70001ac800a080358f023658801808000950c8f88804803964800360803ed7004c14807408025f70e728481727dfdc000fc08309190000d8803c3fcab002d0774d5002b20800d8700390c806c1000025080003d0945850012080605f0072f0803808195790004a0807c08efcc5000018808c08a7c050000d0804808000e90b02c0800a0ce0f4004808001b107011c800808f5f6b00001480120801139013958800a080a6f700a41c801e0355c800380220e800600802f7d015a18800c08846fd000130801c08000a708001cf208849000e0800c83005d7c802409247d1000014823e08011d7019db8823a08007eb002d9c810a08001510cc65080a008017e1001b30831a08061ff008a7c809608000c50bcc308040a15650001439b7f800b49438800042,
  0x801faf10b99481aa080179b03bdd0802208001010474fc8006080050b55686080542c6778003208041bf00241c804208000fb0a5050800a2104bc0014080078d0edbfc805208003051eb9d0801e08025ab001df480380806caf005d1c8060080155f0042d4807e18deb8000a0801d9f000d5c805013bd84001c08187c3000fe48006029a3002b20801c8d00d5b485e20549480084363f6000620802c41001234801e08270310000a080340800bdd0089288020080286101a9188022a236e4005c80933c00222dc58800e405e41000020802a2f001db480040806a6700206480380833ae100012480120803e8700e5d0803c085ef27000038803c080457d02cc2080061ee0140006204f5800180802f51000fe8803618a384002e69b910000208032f309725c805e086d50d000090805614fe24011a080158f055f90833c0802a1d01713883cc082d2750004a0800a32ed3400bc0724fc0054,
  0x8002c500b658809854ee28000a0823f77000234801a0800de5018280805210000f101dcf4804808141d90003b480027915e8005e0800c7700cb0480901c3944003c08030d7023574800808005fb02b69c806cbf5514002808008c300d2e4801a28dd08001208000e914ac8c801c23ba7c01262fe56000ea08003df060abc80ae4f8db000a8105360034841f190019e080068304898480ba080170f0113a080d2080003b07fddc80140a0600b0000148036181fa800184a618800540835c53000310801e8332dc00a208160250001308018dada60008408004ff54b52880489bae4800c60803b8100148c80040800b230057fc805a236e8000080800b654372708016080e3c50000fc80d2080202d0031e08050256d000006080871f002d14806c99328c014e080181d00288080c80415300030059ab0005204af7c003e08002dd027c708018083b537000040807e,
  0x806dc3008bb0819a1619440066080402b000fb080160578c400181e3744004a08018c7007c4080b27c6e9c003e08000c159a0a0c05208001611d0f94801487e4c40028a4ac3c00540376d4000e0800fb304c880801005e260005451aff8007a15ebe4003c6cb14400dc3a89fc036e082650d0001d8805201d604007e08002f500b748800e0806db10030f4805e19e0c00054169368001a08e1e3500002c803608028f700107880640800161810b108002080094300a79c80280807f3300392480300800a7b0038648092125b78007208120d70001fc80608adf4c010634de3800120800b11110694801808011d12b257c800260c3b000822db3dc00142a5644009c142814017a0317c8000408ccb93000090801e08000c5080017f0187bd0096080013300fa08803e45d64c002227aab802de080018500a24c82b80800b57022aa48052,
  0xd52010008008047b1033a7080306bfd5002a0d515d000a802a3a0004e08005ad046d74802214ef80000808006550266b0802808006111c4ee0800c0805a0d00d0c8810403460000dc072cd801e208017b304069c833408091d9000c24800664113000080d820000040805c870115c88026315b8c002a080015108001610efd890028080110b00b5f88012bdcd7400321fb080001831b95000420802a6b09f86c8028b2974c0018080031d10322480240576fc00263488f801320841b01000094812a08003a1314a008012080035505c81480960801a111a5950820608002e700dacc8016080393d0005288002069c64004e0bbdc8000a08bdbb700003c80327892e0004e0802eb700baac822208003f101178081fe080452b008cbc810c1452fc000c0806ffd01caf48096081b133000798800808002f9282f98801e0809e2d000484806a080051b030888809c08091510004508150,
  0x8093c7000a1c80220803f3b002ad880240800d8b07dc4080600800a9f17778081ec0803a13000f48815e08ac1c013822ec94002e080d5130001e080c808005ab663cd08016106f14002a08085eb00495080380285a000340b8db8001a0686fc00f408035dd000d448056086a4e3000130804c1a99b8001a08039250081c4805a1607b0004e0f1f640456080158309e018803c131ab0008e080004308005b309ae850012059af0001808004075d51c080246cd90800382f58b8004c08001370123908086080061100293c802e030048005a0916c4d00003c800e03f08800640d63500014a9e0f8002808011800f60800dc718decc809008359dd0000fc80bc029ee4005208004930147f080960802ac503ddf480420802fdb06702081561f3fbc006616e8b800322dae7c0058088f4e500009c807aa0396000180805093003830800408072c7007188800c,
  0x800e6b1e24f080ce08041cb004844823e141f780150082bc9d0001688002084a14700007c80062f7f580034150360006e08ee44700001480360548d8000a0800fbb00b19c800608f6880054146250001a0801a7b0a0c1c80360800b23032110800605daac000a080ba53001590805c0bdf9800061bb1f40070080011b0273e4807205c4a8001eb77b2400500807255004cfc819e04ae90055c0808861000258803208009a9005d5c801c86af6c0006085e35500003080067ace5c005408004cf005c4c809604f17000621a247400460815b57000120803e0c62fc001e182a38004208000df020ef4807807abfc0076085d169000288805c1d9110010c08009250032588024080c9e30010508050692bf0001008141f50000f08008080059f1725208010022c800038080cb35003250803a01dff40032080556702c34881e41d74b002d2,
  0x8188ef000d9c8420081ebe700019c8082027228012e0800ec300d91c801c080785901aa3c808442014400260800bfb100660802a176d1c003c080a60300a834808a08002e309bec0801e0805f0900101c80520c1020003608017a50018e4801807941c00060942e7d000018802408007cd6173d0801e02504400120a36500014082be6d000098800a01ef6c0014cddce4007208008050044788048080065b006a5880120f7b44000a0ba78002900800329014120814e88ea5c032c7b6bd4019e05de90002808077590124e0810408001a33008d8806a0800665005b14807802deac00125beb70003008004554bd6b0801411163800b445740000040801cc9003a0880060801615003f848032080db6b005f78800c08098f5003710803408003fd004458803272673400461e8658003c13c5600072080005914280c805c08319e100017c805a0806d3f0009108040,
  0xa373c009608008ef106d78803608004451c487c8030b35eec0094ced27c004a0806b570041b08004022a5800180298f8003c0804e2b001aa0802408002c501c42880186d31280008080c3490036888052080044931db44801202c1f000a408eb6800900800c95008948808201fa34003c0807fcd0165fc800e086110003a0806869000f3c800c08000a3093054800c13b18c00069cbee0002c08151cd000b7880240d3180007c281238009c080215b005550803c080125f1028b8809608000652d783c82f0,
]

theorem S0 : RSFrame.seg 52999745000000 52999745997254 0x410400000110500114000114100000414410014410104104414414510004514514514510514514514514514114414514514555554114115150515515555515055555545555455555414555551455555555555555515555550555555555555555555555455555550555555551555555555551415555555555555555555554555555554555455555555555555554555554555555555555555555555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999744991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999745000000 52999746000000 52999745997254 0x410400000110500114000114100000414410014410104104414414510004514514514510514514514514514114414514514555554114115150515515555515055555545555455555414555551455555555555555515555550555555555555555555555455555550555555551555555555551415555555555555555555554555555554555455555555555555554555554555555555555555555555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999745 * 1000000 ≤ n → n < 52999746 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999745000000 52999744991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999745 <= b) (hhi : b < 52999746) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999745 52999746 RSData.cov b hb hlo hhi
