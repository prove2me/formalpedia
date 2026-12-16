-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999878
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:11:15.259006+00:00
-- url     : https://prove2.me/submissions/4f0de04b-e28e-4995-ada7-2d15a3f5a350

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999878. Every even n in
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
  0x8006b9055ecc807a08008f500f050813e7499cc00d60803653001d5882a82db288012c08007cd57f320802a02b3b40060083ba4d00015480520bc178001208004cf004a4c803c025b0c0050080290509b654805e02ab10001e0800923354324803809afbe500001480700608ac003201ee0000162ab6ac00420831a7b0002d0806e08005290076ac8022271890002433a428002c2c6c90004004e6f00042080055101167c846e08b7d0008c0808df70010a882b608046330010bc80020d4638001e02d194007e171dd0001614e53c008c083eac003ad2ade800540464d0000e080a07500182c80060801877013ef8807c0804d6b040230803808005170800557005e01007c080095903c378804208003f100d0bc803004e63c011608000df012ea8800a01e03c0002036da000b408010af0b63f8807608029e90040ec80cc08004bd01bb1c957e,
  0x34f6b40070045114003c06705c001408001eb6b8b0480660407f8002e080215f000c3c80320800623003068802a0800755606094801835fbdc0042080011b07e860804e0800b5d009884802408c77400ba08068ed013ee88048c8bf58001c080131903d680800808098a70005908028080326b0338a080060b721c0086200908001008017a50009a880140ef5400010080034700b220846e0801ddb0300e48284080052702733481ba2e2e58007adaab3c0078104df4009487a2e4008a080184d000fa8804a08ac5f700001c804298eeb000640872007000138801a0800de5007c1c80040800265035ea480482790fc002c080102b04aee4809c026764008a080009d0261f8802844e248004808e6980002169084000a0800d551d7de080240800de700fd68805c086a6150000a0803aa8077400380803b21002adc8060124e7c0156080059915c5f08196,
  0x800af1003810803e033e54001835e23400402b851c00440852dad00015480b473dcb4007c080149f33b19c81f47852040042139610004e082f34d0000c48004080016f092f9480a808000e5035fac80302c43840084298bb4000e08036cd0009b8806a0800cf117fb74803e0800b5100baf8806a081dc5f0002c4821e08021e500084882a008003d7010e58803c687dc000640392e8002a081090d0002c480c815772c003c080908b0011cc80040803a6d01662c804208058f9001a1080240801b05132978803c03435000728301b4006c080933b001b9c8008154834001208577930000e0803c0801efd0007e8811808c509f00001880f607424400560805a4d02c92080180800125302510801209b74c0042084f40b0000f8808208001332689bc82ca0805fe7005a9083c2085fa890000d480040807ebb005304801e0800a3109f8b8800e08062db000344814a080a58b0009f8803a08037f30006cc8008,
  0x8013491b46b08044086c3e90001b880460800eed0100a48068083d5610004f4804608002a10b2e6080080800c110043f080422c233400c40800e7d08ca9c80260805273008de8809c278e000016092004008402f9c40002080078d00c0b880184b7318007002d07804ec080006d0800269109321006c080810d0007c880920bf4d400120800313080037700f741009c080368b001048809617f6bc005e080dc51000120805a0800b5d053544806674b56002300295c00030027e60004c08019a9007ba88014080b06900016080060800abd0014bc801808060ad00fd3c80660800fb5001658803a3efb2c003e920068005e0920b9300002481700800565003b1482e0080774b000dbc800c030084000c080163d004494803008008bd08f28c80c2080090514e3b880a892f2d800e8226e7800560830fdf00008c83d62721c000029f5174001802bef4003408001010800373036ccd00083597140022,
  0x800359020dec804808008dd2183ec801c080024102205c800e06d868002a082c6ab00013481d208040b70005a0835008000c508001e7013a810010080008b01a160800e066964000408023530036fc801e082aa57000600806e08006fd00390480be08011470030d8811a08038c506144c84020819201000870801e0800aab5b7ebc80140f265c003c08027370074cc800a0804c0100d980801208542f5000084801a080016f0800751009fe90018080489b00afe880ac080041b4dac60804a08006f100ee3c804c08004a302ce5c803e08056150036b881200801a4d0024b880540684d002980373e0005011bb400048d96cf0000405e45800140777800012080023908002e700e135001c103bb400200495f400105fb8cc009648c6a803ba45e9ac03ea08013870d7df0802403bf88003c0800191670e308020401bf0003ccd0978001c733020001808021af00ed90800e0270dc00102a21fc0012,
  0x8018df0196fc80280804b59019ac4807e080d2110053d0801e080037356ceec82ea020ce00030080125f08a280801008001390172e0801a0f0efc0010080988100021c8044081857d0020fc8046569ad800b00800fd1047e8880b8080269f000eb880745f6740006a080017b08002b301cc8d00da0be6d801c8080b867000f38827c08000e308001b701c251001e0226b40052080319f07479080a208002335b41e48006080e257000f00805c0800655003bf8800a08cbcfb000024804808000e53b7abc8030084fea900023480665cd37800062c6c94008655a4e0018c0801d7d187a6881301796280018080ba79007de8800e08072f5000af4804c01aa0c002409cc69700000c8012b8d59800c83f1c58004808001c926454880f4027c3000fe08000a308000d3134c2500a60805da900b508832cb54410004608046a9003f0c803c2a06fc00621f48b800180b0b880016080c4b700027c80240809b6300b2d48044,
  0x82a1e70001b0830008514330000f0803208002e71568b48018050e3c0018080eac700241c802208007730c3f18800802b048002a064b14001208000252b8b80801c1b2e380092112f540042080d709000320801c03d758001809abd800060b21f400aa023858036a08adec00e604de28003a08004b1271adc81040801d7b00b734801e0800611d9058081ae36a9d40008081e2290000bc805408598070000948012088530d000028801c080050b0f71d0809208022f702c3d482045f21fc00ae084096f0003c8801c083bb0001a033cec00340556a4001ebe63380020080bc330022e8806a0802897003eac803e9cddf800340805a2f00048080600800517027b40804808001cf0a1a908144081608700139880063927cc042e0800599003340803c083f44f0003e881181fdad8001811c3b8006e0800e3b02f144801e5bd3f000040800b5d05da688086,
  0x8022db0c73bc803c080033d1ae9ec806208033ad000958801e577444004608001cf7a2200800c0803c2900e44880141714c0005e34a28c00180800335164f94805415bc64004e0d89f000c00857c550000908044080002b11807880720cbbcc004c08009c701089c801e08203150013b083fe07c87c024008696a10001648130136644005c51dc9c00a0080348b000abc802c0800f0b00625480543c719c00ca080188502b788800e084cf9100019c806008022b706c754801c080b07b002f7c80380802c23002174801608002f566ece88048081731b0011b8802617e364001601b4b0004213de44002c1a4494001265167000667bd27c000a0801a0300da10804e08046c002a7622a000840802629001038803674aa7400de08001a3035f708036080d6d90086dc8108080141b000b9480920805e2b000e9081180b6d6002160800cfb042aec8038c6f6ac021a,
  0x800fa101016c84361b6ca80042080dabd003c0c8044065534006a08002ef02a798820a08183bb000c6c812208427790000508084026518003c0816f7f001f3080460372cc006008e58e30000548042025500001219479c00ce080204710ab408024329e58001c08814000140a779800240800a853b0410805e01d4e4000c7eb4e4000e08007bb00a360800c2c5678000a0800a2135dedc801808009e3003ec480780823471000fcc80060832d0b00007880de8d97a4009e451690055e7e91c4019e080065b0025d880640878d000320800ce50015bc801608044090003c080b6080035f06b1dc801c08001cd039d8c80020809f050029d880520bf6ac0038080026567271c80523403200012194e5c009082c3d40090080004906053480602ed85c00320800a9300e6688006082132b00026c80282919cc000e027d60001001e3c0001e,
  0x2ca8bc0082080028d039378812208005cb00283c8168c002ec01060803095009528811a080ce2f002a848030080022d2283548006080dfa30001c8805c088ea000ee0800dcd2d0bdc82168ac8880014280750001603f504001426b414007e8313a0000a08005bf06a55480300820c7700096c805015452c0018081f9bd00046c800c6f79c400960453280004080123100df5080c0058a70025a05801c01f2080224b0e463881ce080004f08000ad8654b5000a08d60b1000048803018dff80008080210d0017a8804808004090101a8809442c4e00092080078b00695c80f608d43db00005080ee08083b101203c80c84fd45c009ccd88740078080398b0006448012080477d010ef8800a0802221009474800c39174c001eb6ead000068753ac0054aa7474001208002d704a4a8800c0801b2f000a80801a032ce4001605fb20003007ecc000e6,
  0x80055705467880140800aed004970801c0817711000138804808089cf00025880cc08017e91b3030803808133d3000460801e08022670095ec801605bcc800840a2750006e080658f01f38480820802653037bf0809c080013d0d2ac88036084cacf000144800e08002590071b0800c01a79800040802f7d0234f08096080dfb7000a448056051388000c0800c91002fc081ce083997300028c84e00caf94500000481680800eb9010c4c8012d835b000164b2694000802356400280802db50030fc804808148d300105c802a06ca80001208006cd008bbc8012dbeef8003008000a708002a511a3d90020080014ba636788058132c18002aa3e3b400487bc5f40012080ad530001e0800c08001d308001f304441900600802acd035568800c080001308000432dc21100e00800d7900a330803c08103db000d1880244b0eb0001608000a302c96480300801d9500657c8206646238002e825204004e0801567019b6080383bc510002a,
  0x8003a10574b0806e08046790003c4844e0800d8b3bae28801e4232dc009e08001675a4000802808014450014d08024071388002cd3c3100010205ef0000ea0b4e40010091643b000024800c0448a40036080005915777080e6a99ed402105fca7400ee080c917000168803c08045af001b3081ac080044f023818803c080100f0061a0802a5e0cf4002a08010210e04c88030056428000a0801b73005334801408008f5003fd4806487dee40012080501d008310802c3168880120630178000439def000c60805c0901d9dc8008080020b009cf4800c190f1c00e4080079d00c404800a08000b561ddc0804e054714005a080057700dfb08056080285b000b4480a8296e6c010e0800823002908844a09c6f39000014800406b664001208002e308ea8880422e2eac005a0800ab5001620802408000e908001c9011839002c08001010800233019ac100040803f4100dba88012b0ebcc001e,
  0x28b76800600800ddb1f9db8809c080002b08001d30a91a100080800d3f00c7f080ac08011634321c88014080033500b8108130080b639000ab0804408019c7034bc8822e2a038c007c0802e33000a2c803004184400ba083097d00018081fa080b387008a6480ee08052eb00a2908120080047f1b85508018314f40001a0800949018c7c8004080057700d5e480060801a5103b35880fe08020e3015d9480040b94fc000208001f3421990801e024734001209499d500001080102d7770013210000650e34cc804a08051a1016618820284156c01ce0800fa70059888020080035f00fae88088ab76f8002a0828ead000ce48014091e5b9000014809601bb20018008000bf01d02082d00850f83000040804e08005ab00c68c800c2a8c3c0042080df990020a880460803d19016ecc80480808c7b00878480300800239008a0c808c08008533b8fe48016080022308f05880480803b7b02e7b880424ee3dc004e080401b000648803eaaef240016,
  0x803a0300ce8480ba080bbf900538080d608072b3000bdc825a0d02e0001206edbc000a0801a690089e880661209b4005a08311330000d88024b50860010808000a7493a10844a039b9400843d6fa40090401a84002c0801ec10547e4804e0804087014320805a4cf0540012080021d013318808208000bf08002a50557dd000e01b1880024080283f04c5208018080769f001730801c08049730016f8801e03ec4c000e08222d700022081b4031128001408040a9002030805e0a7cc0100000c800889464c00640800cfb005d24800c080685d001164801e080023308002f904a7a900387ebd28001208002cf005eac800a0ecc40002c060598027c0325100040080074f0104708008b7ec60004e8bd8fc0172080085f14b260800212410c002a08e570f00003882fa174b540118069fe4002413ecb40018544e240090080177b05a414800e458a50004c,
  0x8042850549ec80060800c412f2478801c0823575001080802008006172432c081f2095a30700001c803a080023908fb38800c0af4d0000c080244101f1e8802c0813ee5002ae0800a35b2fc00f6080022d007ce0802c0a5188016873655800280800a9f1ea2d880b40800647acba8081be0504ac0198080049308005a7008985029a08006f70063e08004082d7310002b8800608000b3078d8c802408006ad00b2ec8014030e0c00040800a67055fbc800c0800f17185484801e24e64000503c96a0000a03ddc4002c080028101ca9c804608883070000a8803c100001790453080ae5abfc4005a02352000540802d610139c88048528c1800060803d0d00198c8008b92424000c094f77900001480400a7699b00000c8024537a8c0032b3d238002201d85c00240804d2f000654804e0800371013620804208008ef32d5048012020bf8000c956ee0005a081239d002ebc807e08000355ad6b0803e,
  0x805903001f1c80e208000c5080010107e3d9006808066b9016478814e1961ac005608184c3000260816608017770022d480a25a5d300008081e39b00188080060e336c009a080092501aac080440bfc98019e08019db0018f4824061844c00340a943a900000c800201fbb0012006b0900028550e000174080214f06f9d880920b5d74004e0619d80028080b61b00028880aa08026830092248004083b97700051c801e0815a0d000210803008007c9025cb0806c590a7800f608002d79d212c80120ae6a8008c0801d9f11ab90804c100278004208035c3002cac80261b711800ac0804ea10101108008080164f00674080460817b6700194480a8080e6ab0032dc835c0e4854021a09214b30000188066267474001e08001fd014af080267f4564003c03e8f4002208001851db81880140813f1900034081a2025a1c01e81dca74009a08119e10000d88002a50b3c0018,
  0x5f15400b408001912a3b7c80e60802653002738816c0f759000c61ba49400b67acac800240804aed006d1080120b947c009011fdf4001c080008308001c114d0fd004408075e5019324802209b3b750000188026080033501bf4480780800233080089f0087150082bca4f8004404f780000a8f4cfc000c0800d0f00137480900801d5d00d104811c07dcfc00f00801459021644828e035000001244951c001612d4d0008416957804ac09033ed000050801c329c88002c0803ec9004b40800a08008dd002b8c80200900b4300001c807601e18000420804bf1009f84800e0800dd30153e0803a0803ca700765c80140802f110018c48016817638015c2941e000d2058fd400980884bd700001c81fc064f8c006c0813b1d0015fc800e08132af003560800c0802b8d000da88030125428000c3cd8b00058080078b0bb6e080268367c400a80803481010bd48024,
  0x8006854853888050552d88001e08a1dc000ab49ac80026084f35700026c8012069f88002a069dac00b21c8300003c0800bf5011c28800c115e900032080242901156c8034080048100507c807a080fed7004270802e0e435400780804a1d0006cc8032080029508002ab012701006c080019926fb2880840800b23496ba08336821e1c02e68c4198006008ba8801080800a97106d58813aa2322c00cc074d0400d0080116f21d5cc804e080026b007050801e08b6bfd000024805c023dac001e08035e706cca08016080065300612c8026080018d080035b00bb59003c090609100005080581515000002070724004e0202a000900800c5b02dd40801c080245f05fc58806c080115f012150807a0801e1704b49c80a8092ad400f6080094d055c0080ea05984c0136080002b080018d0f594102fc080814300071880160712440012023238002423c970002408001391236488006,
  0x4be5c008412023c0028b85024006e080391d0008c0812c159cf8026e03bc34001408010c13990bc801c02709c005008c0e0500008c805e01dd9000320292b4021c30202c022e4430d8001c08006170fc8a080860f541c010808001f3017c6c80341d0934005c0879d2d00004c804c0802ae306222c800608083ed0018c08036704eec001ac0f9a000a80800eef059c50800a6366fc00486aa9f400083acc04000a0800851006138801e11aaa400780935c2900000c80ec275f0c013c0800bb921bdfc802430285c00540802335008f04809c080043f15c1ec8036080092bc3f2888060080044500859880540872751000030808078d33003a808004c100e2c080f40809a7500259880c6080037700b004800e05837000460804a7d009384801a068fb0001c08001c1021c488048080004f2d3c7880020800059034a5c80300273bc0016,
  0x8001cf11ee6c8008080159b009c7c801202f338001608008e90d1f4c802a2941c8000808006c50f9ad8800467d7f000720808b9300423c805008001bb080061100e2850042030718008808001250304f8800e07af140012036e3800300803517014438805208003e500786c8060080163304cb3c8066906ac8003208010930dc4248004080006503764480121dc7180006080030125ed2c802404bb34005008096c10006ac800a0800b2947da50806c38b6f800b008009fd177868807eb09d8c038408039a1005344833408000a7080023b0d4305015208002694c8388803a0a8264001e0217c8005408ee4a70000308068093672d000040805e0801d6906545480a8080014b03b04c800e08035a1000548800a0e09940024080dd5f00012c802a08092870001988026ca1cb400040800fa104902c806808001b74043b4804008027e30005f48026ca5c88006607cd24002e0a1d90003e08015c11034d48030,
  0x8003d100c190802a08002e764501480125317e80004080013d0194d0800c082006300055880264467c4000c08008210120148010080128f00558c801401cffc002202fd18002c097f10001e087429f0000c480600382b402b20808a0b000a90800408001156cea78800c01cc500044080028d859768802e082d697000a5c81823836780084080a3f10005c0815c21bc1800fc08001d308002d700931103184fc0a000220840af5000114807e897d20001e27e2d4006e080018d454058803a08003353a3c748030754a040036477618000608000bf08000e9042b1d002a0808ce3000af88012080661d00d7dc804e09b538003e08008cb011e7c8082080020b0e4f48805404ea8000420800233041fdc8032147c8800820801ab1011274802c058cfc007608001151b4c50804406ba08002a0e67f40082080df0050cd730c803d002a0a80062080035b8aaf3c807c,
  0x80002f62613c803c0803119015cfc8002c93328003c2ffc300010042390000e045c140028080e275000b3480aa0817a35001330802e02250c002039586401180800679002db480c208c5389000080828e0e839402aa0801b47000870806206b9d400062c1ec0002408006a102e928801608005f31535f4808c080317f00061480a042f9e400da5c1ac00040027e40001e419c64002608055630012b880a2274d6c005e08028d500dfc8810a08a87df00001c80105159dc005008c455f00001480720802d61033a008012069d1c000c080c6b9000d94800a0802287097a1080d8bd240000020801e1300410c801208025cf0016a8806c186d00002247fba40012899bf802e80800427190ab882360803ee700a94c82380802b4b0252548258080179f00d7ac80c80806c310032fc80160803749009d80800e0807c190138ec80d20810843000c40801208014a11ab3248006,
  0x1578a40022062580001a081e0c004008026810671348012082cf750001988066085468b0000cc80682c64340016080007108001bb025621002a103044004e08002330f4dd08048afe660002404384800064a745c0072051bb80056080753b0008ec81aa080276d000d48818a2ad8e40006080048b03dab8807a353774003a08013ff001860807a320c14000a0801e2f011268801e08049550259448044047f5400d226d3b005aa0801607000dd4808603437000040bab28004a0541f4000a080183b029e20802a161c94006e08013f3001f1080f408001df23c0888024080134900e1c080740800b1b5d671880b8080009d055d2880084d4a2800281557d8001205d0840002080b9d10001a080060e65f4004808001bb06cfd481c612322800080800f0d016958801e475de4001c08000f1116994804a0800a3900c46081840abe58017a,
  0x802047009388801008019b100d57880b4cbd2a000360243cc012c07b9cc018663861000c0080550700e850800e03656c00ac08195df00030c8086027c500196080a60d006d7480e608186cb001b08800c080044900778080780201d0000a0800905139524809283f5e8025e08019930088b4812a084741100040881ca080aa3b00d69c800416b42c00d2105eb800080800fad00d4d8803c080f0cb000580807608005bf0346d4804e08063f500097880de08002d748ec348020082dc1f00059c800a144828001e082354f00081c8078042bac00080807ce500d2dc800408117ef000534800808018b90042748016080123713f15882063893a4017408042c50019c4815c0802737003fa480760801343000e10805a080016101101c802008001a309088c80420690e800fa022ecc002c080091d048424801208001d301c778815c08003e501e43082e008069d3021ff0801408009d9079358804008004cd0e87588002,
  0x800959666cb0803c080268f0ad9c8801011c448001208012b9002ab4804209eb50006e0803f5f000cc480362758180052080010d08002b303672d0002080009508001670508a143f0080df4b000140837008003df042720800e03b42c001c081fe4700024c8030082ba7d000384800e080181d017a1080360675bc004608012470045a88048080059f38c3b8800808058a3000d588064086cd330000308024da64180018080028d3268088074081216d000e9080c60800f3100131c806a0236d000c0029a9000c85d8fe0001c0800d87001a888038080230b009cf8801c08004a9017b808014030e38001c08001331847a0809e0811e4b00037c8168080828500645482c20803b21000990806e08001af080026901344501360808db50002b8802c081003f0016f0801808155b90002c08016100001f0800097260a9d01280802467001b9480b402e66c019ca9938c006c080040714b284804a393d28001c099f0000560800101080026b091a2d0028080004f08000e30ecebd000e,
  0xb907c00501d8d24002208017bf01f050811608023f90cb084801e4dfd2800ca08016e11f97c4805a06042000141d1b0800240bc5d0002a031f4c003408001b70ed02480660814413000558810821ab1802540815e990000d081f20fb09c031e1dd850008a0801e4d00272c80101228bc01680819a3f000594801a080889300cc38804008000ef072378803606846c002a0804067001158802c07da8000940800a6f0055f88012080112d03f5ac8014080041b1bc77c803a052ae8004a0853b400120ae1a000c008a689d000020817808658e100015081080801f1b0058e080440801f9702ac8884bc02d260003a080008306f48c800e0835a710002f0804211b64c008e08000ef010890802a081208b00350480540813a81000954807a08016190a49c0805216cdc40002080005308000592d52b90004022410002413eb28003c08004ff03e4f080786dbae000c8,
  0x8302e30003b080460f9da4001a08037ab03ff5080100cae3000564a14240022080285b08e5608080827ba0031c08003777730888048080626500124881b2080406d00048482740e04e4009c05487c000e190c88003a0801ec70025bc805408000df0417b4801408002ef129c34802e08000d3080062b019939004a08135d70002148012067ea0004608008ef01ffbc800c8a7284000e0800607014a208028080ff4900261080142c3cf8001829b928004e080028701efdc80766c54f0008c01cd38010808000bf080015123711901c03c8958052a0802239000bfc800c080e2f30016cc8010080568902cd6c803e08c9ab7000080801e08000a302de3c804209f2c000900801d6301cd208124045f780056080792500e1dc80360800907023d408004080118002c08006172427208010100003b8823c0805c08000e5117628803027d0e8000c088f90003abe596c000c70e5f400a8,
  0x24f334001c08006a360716480020801df5001b50806a08008293906fc80de0763800030080046306ca20802a5c1edc004e08005cf96771080960a7d3c005a5932b000020504d4007e226f300034cb70780012099dec004208007f7003e40809e065abc000a0800f430245108030080044300591080e00800971004fd0805808118210022e081204471e00018080065305571080d20800d8b007d4c806801f27c0016100003584b43080180800083199320804408006fbc9e5d88048105118007c0292b00014046648004808007550031d880720707540010036114005c0f55ac011e3c132003060810349000b9481ac080184303c53c82020999cc300001880260801f91027f5c802a08115b100167881125512a40066149538003208039cd001cac804808001390408d48028080230b009f0c80563ae2480066083659b00017c80460522600098,
  0x80b0cf000144804853b20c000801bdc400940802543056d9c803c04caf400e008043a502a0f4813cc7b65400de0835f2d0007c88038990aa8008e0801537000c6c80d208071c9016f08809e080a3c700038c802808018f5000ccc80140802e390066d4800a0810ed9001140801a0a465c012624c1c0047806b550007a0805fb30243dc801808043f1003c0480340854dd900021c80200800a7501cfc4800a08000df0800269089971006608ddf75000024803808e7cbf0000148040084d4250000cc804208005d51a5ef08018080bcd5001800801a01c55c003c33511c002aa60700001c157db80050206818005808d3c9f00001880e65d9c7c029408010fd0027bc82a0206d2c002808c91ab00003c807208000ad0b70f0802c165658000a08ec3cb0000248018046d640030021b4c002c08001af7010bc800623e8d00004080b92f00376880b00802f29036a88819e08000df08008ef0154fd01e0,
  0x159efc001603bda800140800e7d0118f0800a08491890001a48018080253100423c811408002d7007b84802a081cafb001410803c080009508002dd03319900e4080008b0654f083360800b8d00678c822208002ef0264c080920c409c00724db8c8001e080080f03d0dc800a08000c702647880323c4ab40010179acc00120806bbd0084c0800c0800869013f98800e08003476518a4801808150b50016fc804e080025f0800287006a4100640806d7b0056b880c8297ea8019e0805cd100048480367177400078084c9250003508042080c11500592c80ea80fd3800643f0c30001808000352c6b808002080050901ac2c804205390800280836325000168801208053470006e4801a026ab0034208013450022fc82fa100001f5ed378801e0800b9bb0953c8028081cce700173480120d97e800980800133010bf88004080011b041bb080360804adb035094800c27890400120815af10021a88086080c59b0003ec80240807dcb0037248004,
  0x8004ff201ec4806003a05c0014cb348c00120629d8004808b4c8300002884720feb440018080673700504c806e336448000a0804eaf00090c802a01eba000240801609223a58808a06e0ac000c0801e130fc24c807a109e58003c08000491d66c080ca9f840c005005d064001c08016bd01059c806e0803f3b005128801c08000830a5b40800e243ae4001e0805bf100038880100800611003228800821e94800460800119073764807e058a1000fe080039761b4dc81ec68b474021c1193740384080014b0cec0c807c080016108001910155350008336eec001c08000ef0c132c804410fbdc00180801c3d06a7bc808eafabf8002612245c003c0203840010081ce590002dc801808088d3006f3c806c2e7994000808f52f700004c800a08007d30219788036083f8530003cc8006751080000e08022db004f3c806a0d3bf000d808006df9b23e0800e,
  0x80358f01849c8036146990001c08004a37e4c088078082296f000078800c1c5e700030080040f07c0b080840226f8003204511c00ca080003d08000479cd8f1005408c28f900001881b20806317014684822c08056ff0015b483060788a00050080160f03d300803008001c9009a60804008020ed00c5a080803cc2e0000a08074b701044c803c8e7cac0056080f8dd006148801812c90800700800bcb009eb880360800e7501d6048018360a44000c25b48c006c08552b3000054801a43025800780802f8100bd28802a0800cc71b10fc807c7a373c00428d2ef8003c08000b508000ef01e961005008000c7080012501cfc1002207c65c0086080230900bf30802a60f3ec00180294d40010080732b015144801e15c3900014080083f05714880e8080152b04ca88807ab7072400a82a627400d8080854b0099a481c89faec401c8080065500e95c801c0803a51000d4480960244200006,
  0x80151f01b88480c42084f4000608002810994b08014080016100abc8801002dac8002a0802fa5052b24802601cc7800a008001c902398882f02291a8012408020110085e0810a0800ce57e61ac806408e064500003c802c08098c300b4ac836c0e4994007c0359340072080c893002118808c080191b04526080400800337220b608008232df00030057f1000529e4d8c0036081be350008a0803c08010e707fc688026082dbed0000a4800a928368000c081509b000330800843306000307b908000ac084656d0001f881280800209014cc8840809382890000288282049a9c002e080d9f7002178803c02c85000ce1431d40058080002b12684c802a08013bb0026d0807808028c101b7208006466194000e080125f01f418804008bfe85000018802c9800200010034ec0002a08041e704941c800c08018a700acec806ca3d43c002a081374700163880b0c9dd680096,
  0xe1c4c00460dd778004eaca784003008059b3009b64802c3d93b4005a08008530ebfc080100813bb30001e0802ad3ba8c0030080022d00fb7c803e0803b9f0149f080481000011c81da0800a0804ce1000954808002dfa4006c0800ed14b08fc805204503000321fa25400120800d2101ab58800408006c5002f408056023654001608010030053888002030fdc001e08001a3026b48801202bff4000a0802cb300093080203a2170003a082a6ef00050480422114b80098181118002a62525c01ce08005cb010aa882c205517c031a0801843001660807808001bb03c2b080720801aff004e648004092f46d000024801e6f1cf8012e08005a700f85480040802b99006d5c80180803c17016e9c8044058f0c001c321dbc004a08333350000e080060e26f400340800239065d9c8026b660e00010add3000030053460006605cc940008,
  0x3cb24015c08765dd0000bc80460483d800027792e4001c2518ec003e0800bc31383b0814e065ab40192066f3000140801c4b07e068800a080710500a4c48032082c0c3000410801204104400180803d9d01ffe4806402d72c006001cac40086041ee8004e08003fd234ed480040804ce70008c480aa0802273000dd080100c111000da08001cf04678c83e808011c50056ac8038080502900638c8022084b70f0003788132080031309a9ec809e08001611b2c78808208005bf01f68c801e17710800b008817d50000388004083689500009080628e05bc007608004cd0ccae08002080d1c3003e6c80640800d8b006dec806c033f9c002a0bb1e8002002d9f8007e080032b004c3c803608015bb004ac0801c03fa98003213df4401a2c669600006055f44008618fd28014e56571c03e608412f70000a0828008002a10b766080325badec0054,
  0x801a5c000e0ab9c8b000008800608069b3000cec800c0803bb900706c801e224908004e0869bb100003480540800a9303e41c800c080cce5001e5c805e022d70000e750dac003008030a3011ef4801e08008831189d8800a01a61c001e08059e9010ab8804a08a76c0166073188009e082f30300008c80460800c2f2425208026025bbc04fc9e2a0401b22b9748006003080800040816315001e308084d756680068cec37800240fb81000180806571004b208036080109324a844801004d31c000802f3cc0030a9b9ec00540804505001534801008026270530ac800c0820c6300087c800c0800bdd337dc48036080102501e180800e0818b9900025c8016080d94f001ea88024448590001208000470a184480b408011a13a6fd4803608000e3680b388084031e90010e04569c005021d1fc002408003c720074c81d808006df01260c81f20943680176,
  0x21aa4000e04db88008e0802e0300d50c82ac07356c044a08004072288d0815e08024d9000afc801e082fa590002188006082243f00022c80280804ac5024aec802a08001cf0cece8802a050f7c00020800869113a10800608007551139ec8082080004303b10080263572d400160809d5b00e08880140807a00070081125d003d8080a808012bf04c1d0803228201c0034081266700063c802a080add50003f0802608003a117a8b4803a04cef0008c08003b35772b8801c14e500000c080055701b7388014080143300d0c08046085967100003c802619c6d8008e0801cc9001be4808004672c0064ac0524002c083adb700061c80c0080114700256480180804c0f00041c80160800425010ef082b2080185506cda484e07e59f4002a0800b2d002c888008248a28001608021fb00468c804a046eb8001c08039a7000f308044d12ec800340a87200008a6b670001808001b10800419014361005e,
  0x8026cb0bcfb481b60ba3e004f605b23c000601ac28002c080033705891080280801cb50015c0804e03249c000e0827be700006880221a5044003239d52001088326900256080014b08001b7012c3d000e08002e304b0b880040801091026d00806e20d13c003627d9d8003408000b508eb30800e025fb40024032fcc00b20819e2f0000a8800208058f900ab1480100800151080015b0597cd0050ba66ac001c08010032b9b2480602eebc4008a5c4be8012e18f35c0022083596f00010880c80e6a88007c200cd000620f7774042c022964017e0809025002508804a0800907001b8c8010637a040002080c30700914080a6080006553736c810408018eb00347c80061f59200022023094004808000c1019e9c808408009f7005ebc80328af4a0019667bfb4000e0200980012080160f00689c800a04b5a0001208013ff0022448024,
  0xb288800040800ffd0014d0800c097ab800300800cb90188b8802a028cbc00aa6121f0011877d300037408b1c3100003881a4102c1000100800c910105908048081177d00012080480800287080042d005df100bc028e58002a0800d8b001e1c80400243b4000e0a2f243000008806c080079f0129d080284aa60000660800a573d6adc80300800b9b08901c80260de36800160ac92c00020800125080030502caf901068028b40036080085900216083ec06bb58006a03aeb4001404ee54044e080116f000ff0808a0800a31ba8f94807217f478000c0658e0003008000e5040200800808002e710315080220abdd4000602f3a0002acbed3400020802e5700096880180800ac1bb49188022080010d07e17480020804c5500a9d080181b5fe00004030be80062125674000a08006f1004ec0803e081bfb5000764802a03bbd0004e0cfe6c0084,
  0x801c2d0bf1d88006080d27f00021c8050080d78300017c80ae080682d002ff0803a0833547000054836e06590002a01a92c0012a08000e3013614800208006b92232e880340801871034500804a4722f400e26be368004ecf11dc0002080c1190002d8810008001b70800209073cf900cc08003a10489308068080007f03a0a080100801eef0046808012080010109c09c80140802f29000a9480520801f67070f50801e08006cd0275648036080043f006af88014080da1d0012408060080120d104900813008008dd1122608336080024100eb14809e0800b570bdff88034477570002608029d5000fbc8006216a78004008010f102de28802009805d50000288066a8f97c0030338e84007608016190370e0802a848f6401440234b4007408043c70539bc80360e3a500018080095f118900811e08000f1080062301fe55001a0801ec702521080727917a400f42d225c0164080251905834c803601f870005a0850e9f0001fc8042,
  0x491a80042081d3c30015ec801e085198005831e1c8006631cd7c01ac080029308004fd00d72501980819009001a2c81ec03f7cc006a080122300a1e88024080438b000ba0800e037684003c07f1740016022ce000300eac00007408003d1068c48804608353930006e4835c08008ad53cfe481020800cc7007810803a08000c5080011b56168500180836be900011480120803bb9000738805a10ca6400320ab6b000060800f17000f1c809a080083f854610800808011d7033220800a08008bf6a57d48030080568d024c3c8380066d3400362b8d40002a0800259054de480347555ec00020800a3d066a008064080085302f3588030081e7b500040882280800049262d288102191d0c03720801a3f0370208032083fa9100004c801e0800977088100801208013ed001d8c8010081304500162c804a0c83c800120800d555710fc800c08087bb002b4c8006080013d0132a08034bd7ab8002a30000037990cc8066,
  0x99391c014e08002c537bd80809e6a398400160c8958002a0838ed5000084802c080325d007bec806005965c00640aae440044288844007608000df08002410397b10080090321100001081da01fcc402fa080098909e9c8801008000fb02b368804a080024b080025100928d00b80802e570005c48006033ee80054080bf5f00051080b005b510000a020dfc006c080259d00159c801e0803e2f01f7b88006083877d000204803806f74c0040080236b0027cc80740800fd30021f4802416a92c0076085b59d00009084100301d00016295af4000c084ebf50001bc803e0800761041dd0803608104990002cc801062e17c001a080011500feb08208080df130001e0805a20556c0008080067901d6cc804202691800f4138390015008000ef06b730812008005091152f0802a08007bb3223448006080398b0676b08032aa137400300803f910021ec80780800335006c2c807e0a13800054,
  0x587160025208057d1001cec80ec08007732d3cbc8004089361f00002480440986d4004e08001510701088006080248511c1c48046790020008c08004c12d2398801801cac801f60a1d2400d4cf3c14001c0820ab3000c6c803208015b50058e880160230c4006608010bb0016b080140806b27019a48806489568000b00800095080033b0a2ee1002209866400e603fb50016675b694000208062650055c0800a83ba4c00140809fb300ce3c809c3da02c005409604c002208956cb00006080c806c410004c743298022202349c035a90474000200801d3508ae8081565eb5e4003408003d1030fcc80420800d010012488012129f0c0042037ec0009053e3e0000e057acc00100802395001e2480140802507010bf4807011a684001408006bb00fd84810ca602e4005c08002b38f4fbc805a080540d0007d0801601b7bc0074,
  0x5244c00260d4080000a08001a50087b4803e08040b1037b50803408031a900088880561915040064050514025a08000b508882080de02e084002e058278004a0802c81002924801e080323507b0c880220ab6b40068080a0e5005404801e1c8a48002e080bd0d0020f4800c02394c00140807a7d0003ac81a421f28c04423fa5c0005470426800ae0827c2b0001ec801436fa640028080023b250e6c8014114b14005e0802185022c20801e33e9340096082e18000c7fd520016215e544000e048b0000b4080c0b5006cb8804c0669000078c3fcf0003e08000c7034954808a083634d0000808034267708010812f198009c6bf2b00026024b8c004208024dd0c2c008046501d5c005a083edd90000c0801e080009d0ffffc818e080080f002168800a0800a1f00b94c800201e11000720821d3300073c8226,
  0x562b00038080038b08007cd0064c100c6080055105ab8480120803491000cd08052041b44004e068f10001811d720001a5508d40078080003b1f8f4c802a0452f800c657072400520804b0b01c848804e080018506fb1c803608531e3000030802606dd54001e08013df00cfc88016d01c1c00380763cc000a080007108001910cf739003c0808bfd0003c0800804a390016008109b70000f083d40889add00002880362d82fc0046080e6e9000ab080aa08353c002e0800fe9001c2081bc080059522ff68801a027bb4000c03edc4004227ace8004c082bd6b0000c0804e0801f7b04d244800c31c0ec0026080121d305bc080844ce6580100083f271000078808608001fd05d3d480be0a0a70001a0883aa70000dc80120811cf500270880180c0db800a6083ae400380800fb500254c802e080000542bdf0804e0809acf009e64802c080316d03c68c821aa8388801ce,
  0x23ab0004c2125c8005a080055d3faaac8012080403100e0408014024f980070082ed590000788002080396b061dec80120802dc7001130804808013eb00178080280800683003c308096080406100078c803c486edc00d40807597004fcc8028085584900015c801a3610a0001e0800259005f3c83d2086fe5700008082dc08080950011088040080a09d002fe8801862b488002408002d7008a30804223e1dc005410da8400e40802e0d04cc7480501648e40066080025f1b65b0803a66b0dc001a08001a502568880284c915800604fba080036080076d0283a4803e080026940349080be32fd8400089b971c00700800c6100cc24803008024f50025a480aa0361d0003c2be1a8002208003fd04a274800239ceb00028039660006c08bcba300001880244b97800068080161b003c10804c33b4a8003608002c51c74e482b8080164f000c3c853c026c5c000a,
  0x6038c012c07308400ea29b8b800b40803a630003e084b008008a506e080801066b9a0003c0269e800180848fbf00010880420802291001d64802a08002930088e0803008000fb00e58080480801db300ab90806e08012c100940c80181ddf64003a08002a50230108044087b18002207d3040132080b9510099c08270080269b0025208060080085d173d60802cb7e63800642086800006158cf40020081c3430000a48012080d29d00023080120890de50000d4801008000d30f1794806e08002879ae0d0804c08001af00a84880200805eb70034b880b219aba400180804bf700d77c803c0809caf0009b480120802ee7008bc88074081961b00020080421b62d4010808006d31eb88480a608003e50073e080ba0800b8d00b964817a080015d00b5c8805638b9e400600800223ba1904808a04dc68000c0399e0009008009d9593200821008003d11d30e0826808f6d000aa3d454c0006,
  0x8031670095f0804607d34c0042080002908004b10599410006b79714004a080bdef000260802a03f854000a3fb628007a121964000a0836985000330808019c7b0002208019990008f4804e3000003ceb790802621b0ec002a08007cf0b34108010084ebff000030805408000c108000e303f4390038a7a3f8001611fdb40066080095509090080920802573001f0c801608005110091508026091b140040046d0400484e10a400e4054144034e4879b002dc1b00a802f69f2cb400781fac44002408001f7041e6c803c3828d400040800161280b9c807e08004cf080050b00c5890026085464f00005c80121ce2d8001ecc11a4000a08004930511f8800203a85c002a080c311006c808022080006d08e53c8018080254b013a7c800c086860900005480c6080076d6e2b18808c04511000241c5428000408008dbce250080020465ec007c03629400c8,
  0x4b888058e083cbad00006c80500859de300002c8058a8abfc00080800d870312f480180800ad971075c801c0800ddb00117c80020a75400022bbc3ec002a08016ed032898801e08400bb00003c81b0080094f13926c80260966400012dd76d4005a080134f004b588046034f5c014a27ea180092080003d03dd2c8090080080f0f1fc480725e8820003c080062f1cf8c8800a03e0040012080046300753085b40808b130002f8803408214cd00102080263edeec001c022cbc0020034ae4002208038dd03406880c808060df00099880d608373c01aa05512800440801073043c00800628f5bc00520c61b001260b3dfc00441ed784001c0fde6c002ac5a570001a0340dc0004084516f00005480140640f4004207958800ac02b6b0005008005ab07f2b080ee08621050000cc839e08056710004588204080050b0646908390,
  0x80510d033290815c09ca2801ec08707e30000e0803a21e42400129616f8003c086010004a0c176c000601c610004652cf7400842b77cc002a0383e80036080112d0c249c803e01a0e000b808000ef080037104e6f1000e0815c1f0000d4802876cdf4007208238a90007208038080008b077270800a06009c0054936954003e0800fa101fd48823e080481300359482fa0803a31003b8880020800e87001da48006123698002205007c00d20472b0001e180000755d43c801e080004319d56880c804758800b20802e79007b84806e0800c410b60a880280803847000f78800e08188950002a480ee08011ab2b470080c6ac48ec008c08013df019ce48012b25b68007808004690060c8800c08001f324491080040800af11caad88146038504001c080180700776480360800e57001a28800208002f501ed4c802408d036f0000648012078e1800cc08699110001308064,
  0x2953800085a0fb800a00825bcd00076880482b6ed8001252f3d4001a0801d4104eeb08004081c26d000d3880200ab05c100000880040bdfc0016e02258403608d4d04008c1f32bc01187c5e64003c01d3040032080550700418080240802239005dc880720800ac10083448078112244002208016552c59e0801a08f3b89000034801608002e3059c40800e08004d501528c804e080c149003f08801203343c000ac7f0b00026cd17c40034080fe090007bc8014080baf100076c8028080815f0158c48020058fcc004e080006707cc18804808671b1000058803a08007d33d5d74807a2f1830003c08047390037b8800c7d2240009008001f7017ce08070cce3400054081652900013881e804b8d8003a01fcd401f401dbdc022e08001df009d108018080013301fbe08010125940000c0800d8b00a93880660864e4000608005030dcef080b0,
  0x80298f001ddc80302fa81c002a080803f00033080605354d000480802c3500d14080060801b8317d0b480060439c8003608213e300042c800cbc9364004a0800679037130800a0cb94c002c01f0fc00be614118002c080164500139081f60805171005ebc8026379f2800300800761388ee8826208015830a611c813802ee0c016e080064100f01880140801e9500ad8080540b2928004eb3aa9c00580818dc90008c480360800ab5004c20800c5eca5800243fffc0005c080425b005d68803008003d1b1140880368bcbc4001e08004fd02e0008040080003508e680805a1a484c006e080930b0010d0849208001a502d83c80ca5cbea8004408000e508cb30807c08010fd092b68802001f5f800400518e80024081110b0010b08032080bd170038fc807c1476cc0036098938300001882ea50aeb4003c080bc33006aac80060804207000bf0804e08006070bfa748016,
  0x35240017a5adb7c001c0d346400142277340036081c4dd00010080b80803d43001e90800e06433c001c08003d700ecf4804408008a50030f4800a080cc0d0037e080240845fd10000a8801e0804a1d0207548056cd0ff0005e45419401da080a9a300210082c0080432500aa80802e0ccf3c000656dd68006e08003ad034f3480120800b8d0052e8805208026290178bc826a08000170a43a082764f94f4003e08078d90014388012080661d0025c4802a08034a50009408024042fb8000c0800cb50021a0804e08004eb0050b48004080076d008c1c80127a5758000601aab400180800097049adc80780814c390015fc8002172b5800780777c80024080036d0117b0800a0806631000ec4801423f80c00220800dcd02f250805a654b1c00e0080014b01029480f60800a5713cb7081da0806fbb00b17c82be0801bbf005aa081da081b00b00101c80f6025580002ad47eb40034,
  0x67950000720f34a4003208006230a1ea8800c09064b9000020802e08000b507b444806608001376a56d8800c1932600024104e380036082c1350000cc8126a43d60007a0950b45000014806c0800c2f0049b480524be790008a094f32300000c8132080011900cb2880ea080071300c21c81e673ff68003c0800ae502f52080da05b2bc000c0528d4003c02ea84000a080120d0025c8804a084be530000bc8036490858000619cbec0004080ae590001ec801413c8bc00d008000650cfa44821e1491b001d4080022d103678801802c368004c08073e7000780800e02b4ec006a08009f7b6c5b080120801d7100471c80560803c1100fec0803642229400cc08023bf0169ac82560fcb700174020b0801a6066944000a2af58800320801fbb14db4480223e7360000c16df28001804e97800140805999000290801c080157f002538805c,
  0x3c928008e06455400720800ac103f0a880b60854e7d00008c81360800edb09a830833c082e06f0003a88014033c100040025770006e150e5c000a089e80006e08019cf0134b48058221d0c0066080247f013368804208c1db7000054805606f3b8001c0800af1004a408008080a8d700019080122ae1dc003626cea000165e314c005a5c9dc000a80255f0005604831c00ea094b1e300001080780800829001d80807807fed0001c05dd680110082c20f000098860c08183a90000a08004484de800a801a2f8008a0801349048e7c805a01ef00000e084594f0000bc80180800d3d0bff6c800c080042528a21c8004020d8400380800f0d20489c81206106e40006086d28000a0815e210000fc80120801c5500ff60800c23d4980024823d40001e08013f900dd0480120ff7e0007808135fd000cf080660800191080046301953d0012,
  0x80048b007af4803806d70c00105e233c000656aa680054080285100084080080bc47000ee0801e49021264833c08013912ec014800e08090c100094080120b6ef400220310f800541cd2b0001a080028100628c801e0a6ac000460ffef4006008001a5033fcc80b4080051501458c801e0647d000dea8f1a4000608018ad00fe5880500f17c8008e08008ad02b23c80a4612634010c0800a131f9be481340801a7d05fbcc800a083f7f10004b0803e0806ae10008ec8196050c8800500a01dab00000881aa24d334004e0803209002ea882ce26901c004e08005e7aa4300802a0800a490189fc800e08004190bafb080221dd21c0018080309102f04c8062080c3ef0013d8801e080089b01bb84802849bbdc00080802975005eb4803c02a85c001008008290181a480120801e8902280080429e1f54003e08009ad00410080be25812c01b217d920015c,
  0x57773c00220805ebb01710080360823035000a4480f808047710298c4816814aba40034622c8c00d80801dd7002c7c802c0c4b740046025ab80032038c24002a080023386cb608058303b70000c07ab380032608b7c001e081aa5b0022b8800408031190152d0800208000b50800185013f2501060a2ea000480800281017850824808002bd009f80802860c5d0004808002f501ad60800208007450b8e4482140804a8f042774813a77d400000a0800b8901c5e480540850ec00ce27ed080022035b2c0014027f9402b8170fb4000a09c4380036080621d00078c8012118ed8004804312800500804c1b002d08802e0803e2f050a2480180990b9d0000248062567098005205afe4004408008db008e1c803a083489d0001f880b6270b3c03f605887000f633979400225677800006087a18f00003c804a080080550cfe080ee,
  0x2a0c8002e0a1ae40062080d4330003288082cf2a3c0008d666cc00220d2db000540d8198001e0801241002d6c801e0800061029eb0800c132e28002a01a9c40012080569b007f808050081732d0000a08016035bd402068734a800662356b400ac08006f72b75bc803c080011904aebc8080021c7c0088080538f0002c482c6080013d6fb6b0816c0800305197208819808005bf03fc78800251088c001093cc3c004808004550053348096307a28005091a258002a080018d00af6c806ac7674000140801d1b04dd68801e08034910031fc800c08038e30660448016080467b000e28800828f168001e0800f070022c48094080042d05d1bc817c7994fc012c0802c1700169c800c0800b7b0020bc8018532afc00f008f051500001c801c1d6e140048082ca8f00035480800cd1d40318081f22900014c801c38f8a4000c8760b40050,
  0x8000ef0800161019a6500180800b7b00180c803c4fe0e4000e01d78000ca0855add00029480481140b400020801fe70936388108028738012c1084d00006b6d25c006030b77c001802a064001e0ac05ff000008867808002e70064788012080183b01933c802e36e53800aa0800257021344801c080b9b7001854800c0804c01029e7480300802e0304449c801208009a312dc20800c081408006c08008056e82f0804408005953e5d6880be284d2400420806997000948801a0f16940028263d24001e09c108000e08036b9000fa480106f80c4004e08007570ce7f0800e026ce40016ad46d800180bdf1800c81669b800ae08003712807b480420cf0b8005e08027c50035f4812e13e71002100800167076a30815a19af0402780806d390005148046112740002c08081af00240881140801ee300104081da080024b4d0e1c801c8b24ec0056,
  0x505aa4003605e4e00024054de800e20802c2f0088a48012080280d032d9080362313cc00bc08019ed00139c82500800959001a6482a8160cdc00161722f00024080006509cd3880446ec020005205b46400266b4250006608010691e715c80340803d030004d4802a0800e4b45b088809c63d8f0004808005db0136e0806c0800f29049278800801cb5801302dfd68002605878c003005605c00287575fc001aabba680132155dec005808000d31b2d54802424300c00420bcb38005c0812509000770825839fa60025e0826491000074800a080048b00ad10805418820800125c55e4001e080122900340880441e6500000408007b5011ce8802403e4300072080025f029154802408d69c00f01453ec0032080041900e440809a086932300018c805c0800c8907882c80280802e6f002de4803008220670001d48030,
  0x32acc024064a34c01daa36608007a08054d100c2bc802e080fdf3003e58800c0830b21000510802079e9d000240800a8b701368805808003290466c8800616ad6c001a08104a10005c88112080610f0107c48008261f940006080069d18f8388060196d0800e4080f5f90004d081b008018670021d080d8288ca0001e081101d00161c80d208000ad071d40806c081fe1d000338808e080003b211bb4800c2649e4000c0800fa70016a480420802c7700dae8800808020ff0009e880242441c0018c0804b07013178831e0ad134006a080364f000858801808011d11c54c8800604d4840012080e6210004c8800c1166a0007e0800469006dec80360e57e801e8d2e668012cbc9950002808011811f07408006080aefd00033c800ecad518004c0803745007980803608ef3ab00006c80500855e6b000034800a08002870073e0802602d6f4003a100002b07356082ae080063d0074ec803c,
  0x80150b00da208028080035508003b90197d104282369c004680800eed009850802808158b100036080260800b1b0087dc8040080096b04dd24800e1be9d800be08101bd0000fc806083739c0032109e2800245e7f90002202dc84004a079d78000408000970800301023d9100061e5dcc002a080351705f73080261b9f8c002808042190315cc802a0807db70041a0802608054530032d4829a080040f004d20805e0805a850043ec802c080141b0018ac803a58b948001818769800380800373031f888070080068302fb3880440838d31000050801c5b561800f208002cf0d5ebc8004512904007e0802803000a5080a2022b8401b6080004341c1c0814c08038ff000428801c0982b000183425400038070030008e071eec002a53aba0001e0800199021294801a15eff00004080125f0011e8810e08008bd1fc7c480860800425007fc08036083f3470000ac80060806403003c68805e,
  0xa6bd8002a129c9c006c0803847014de4815e080062b00bc5082700801b250740508102080303b00797c80360802635008b40800a08006a3023a9c801406f064006a10f1d0001230f834007e080052f0fd0b08014022a480022085a9400724adb40003004a6a0000208002cf009b448012873598003a080002f0951fc80240800cfb0136ec810a0802ccb000b1880580802c39001278802a082410f0007bc81040801537002e548784080228700a644803c0822e73000bdc804208012411ecbe8805078f4d8008e0801237280314807a06ea08000408003cb2d0ba0801a148664004c08012b3148b24803208089db00041080480800be1090fa0800a080e6390020648030028f1400020818d73000358800abd381c00140253240046083a6fd000120801a08049e70004548060080071f00af0480361b2fc0010609351c002c081e6b900007c8024080098930a73c802808002f900d50c8032,
  0x802fdd004f9c8028118adc004e03b04000cc0800623011da8802002a99800a8080733d000308801e03165400120834e670000c880160e909400200be1d400100f0384002a2607d80020051578005408005cbab7550807e0ecda4005808006fb01e3e4801e053478001a08011a744083c80160af758001409bc80002a080103d00100c828003dee401d403d2fc008c0efe0c00042d1b3c003883575c0028080084143bf0c805a0800907006450807a080045d05aefc80dc07d3f4029401b174008c080208900b5ac8034081d23f000c84801208000951af088c0140e12f0000608099bf000544801e0d48e800060802e0700da748040cd5e7c006e07b9a000ae104d1c000c08453d100049480be080177b001290800607f134000e0800191080033501a87900400dd358015867119801d808000df0101e88018,
  0x8002f509705480120801147003c5880280efd180048080058f04558880202d0f6800660d59c40064080013900caa4801408acac00180801733029954803403f35400c02d1a94004e080a129000348801e08001c937233c80540802e2d01af64823408125c900033c80d223adc8037e080009d1dd234821c0556d4000208000c1302fc0802e08006df01755c800223e360004c08ea04f0000188054c607e0001a08014d5002bf48018080040f0273dc8024b597fc003c0a6b34000a12799800a40be4e0002a457424004e0800209019570804e5c9194002a08004c720e84080460598d40098080013308001af00f7fd0082afe00000260808ab500030480060805189000638800c0800097080013712011100460800c770315248002080df2b000b0080600946c001ae091d64043a08000df086ab082f2028944004a0802fd10037b8800a3c86dc003637c6f80026,
  0x8001cd1c782080e456638800b40800de5021ff080240801b9d11a7f880440499a000460800c110061a4802a08019c7120d8080060800c7311ced4800e5615980060080062bb5a6f8801e0902a4000a3a1ad8008c080015b060950807204baac00120840c3900023880240e70a000b81af67000744a621803b20800cb50b92d4847c080094909755c801208006f1048a5880160800c9100717c802008106910018648012053438001646641c001a08009eb087668801608005157d0f4c808c0b871090000048042080007f08001910249d10060056b90001cc4e3a8000c08001070800329020f4100421fbe7c00c094e1bc004e0800a852864a0800232474c001607aeb000240800abd0465788044145f60007859bab0002a08001cd054f4c8486080016f00c97080d6080970d0001bc803c0812ea500177c8048080142f002b7480740800c612daa14821008000131a3d648066083e3390002a88096,
  0x8049df00a0c08018080223901d050801c01cdb8002068bb98004e0800907002954805a0800061669298803c4ae1b0001208004fd006fd480660800bcb0208a08054080049d6a06b8802208038990004bc80140b366c006a080027705de8882420be96c00e4dc0f3c028803b1ec01600801b3b0344f481b8080022300832c8072080001d095798803c080194903d670800a0800f59029fac808a08002f50800377005419003c06c7b0007408084af002588800448ea000006044b1400741dc254001208003a10169e8806c080107b3d9ff08022080785300a494809c0808ee700da3480300803b2100110480ae080d661000d08801e025e0c001e080029304782080381267f0002801eae00098088a3d7000050805442ef68017803e418015801b6b802220828aa10004c4801605f148000c080170900216080f008370b500024081b21911c400e8344c340084080732100afd48012,
  0x4bfc4008808039910003fc8158080204d0837dc8612080d93900092880f60800ffb57695c800408028d9000bac80960c2208000608018770116c480181a05d400fe0801f490008f080060801feb00113c801023bfd400620801511001120808e32e584004408012af061c3c80280802add000cfc804e0800a7b002a3080180802fdd0253e0801208003d73d35e480620800e57089b48801608015410012248030083fdf300003c8032019f780028080016f01e9d8802c05dee000d80800065080031d0237d1010c05a4c8049208001c915e7fc807e17866801f815f8b8002a081fd770001a4809006c6b400964fee88009202b124000c087b5c005a06b31800160805b1f00066c805a0802f4500091880089d5c080064080eb3f00300080208b4540000613afec00120800c4117e7908042080b11f007a3c806a080720700061880263a17dc005e14ef50002a8bbdbc000e,
  0x80ebdf003e04801407a45c002e08019cf0021d880180804d2f0004c8801a0801af30030a4804c08022bd0013ec803c08006852fa954805a080009d07cce0803c08004938362388054080013d05100081140801381005988825a08001011a6c54810e08047c3004888817e08011fb129f5480f832f414007e01ba6000423f101c001c08011c3002304805a11937000382a82c000161fc7640014080955f000eec805a0800e95001b08800c08006230d9be080460571bc002a037bc000184990b000480800139110580802a0b27ac04c404dc8402b208007f7003f408094080018515ac9880660802a1300daf4800c08174ef0000e4804212efd00014140618009608000d3087514807603baf0012e3b8364002a08002870108408076080a17d0007bc8012080410b0358b0805608012b300d69480066bb5e80016080152509191480020800f07314e88800408000c50b364080180800eb10e1ab08002,
  0x803c5b00096c805057fed40058125c94001a054a48009009cc28021c44c6800544ca0788000c08001eb054d2080140824ff10000b8806a0809ebf0017f48072533d000048080872b00d3b0801a021b740028080214101019480140944985000014800c027dac001608007eb00fd80804a08003cb006854803408001df03b13c801e08000ad080014b077f8900e4065e800098583bd0003c03eeb800ae08000b503976c801c08080bd00978c80ec03178401c2b9e0a805be0801b25000c14803606ee00000a31416c00ba52de08000e56e4bc00160800ffd532d10805608000c708009550167754018088ca1f000044801c065b740050080127d016afc8048080025106875c80043936b400027c826000520803a1300188480140645d4007608002cf306c188066081b59f000ffc805a087eb80024c3c960000608024c501cb6c813208011390095108012,
  0x8005b311680080be080170f031e9c80b0b8037c00420801e0b01c960804e36987400100345cc006809064c00820803ba7000db0805c027a18012c0802333047300807e095f90b000014800c0800d2d27a06c8028080f1b70006fc80125d1308006e080007108000a356afa5007c080028308002ab0198550090074cf4001a0800c952e7ff081620801de100209c80287ae5240036080cb59003090816401c898012464a6400002082265d0001ac802e082dc310004e080064794e40032080071f019430802e080866300a26c805a080003d08000a30f72610126080bd9b0015e4814008040f70025fc81e422476c0162080013901e1f8804e08008db0107ac804e080014b00cab080680800de501dc8080484577300012065c2c004214a0580054080028d00dd20804c2186280002080078b05071c8082040b00004a0809e530066ec80300800edb02473c802a334328001c08002830451808008080005912e030818a,
  0x800acf5933c4803e08000e941cde08090615380002204da0c00060463500024080dc0d0037688024085f2000540808dd9009018826c2375e0019e373d3c000a08012bf19b8d08036055c2c003c030dbc022e659730031a035f9c0006195730004ea2157400060800cbb05f9a880182b5898004c080243d01dd6080aa04da8c0022064128002a01c94400d40265b4013623bce00062080022d0450c48066276c10001608013df00f084803c4db224005005e7e400540d16ec0108717e140076080036d08006bb0061f900020af91c0042080169f0012a080dc0293b800b043b7e8004613eb34003c0aa82c0074028c6c00227562e801d417e6b00228080146b06d6208006085e7a100003c804850e80c000808079d5007db480cc08038dd02287480540818e9b00052481da,
  0xb39fc0003a0800b930733148048080eeab00012c808a0843e190000a8801e080029523954480381b200c00a8080139d007fb480dc0899aa900008486d407e4dc000408002f51a3a6c801e08004070cb178801a08001d3066c7480181df05c002408009e30020bc8028080035f01629c8072080401b000b8880aa083ef4b00025c80d0020afc0056080b477004bf880060808bff000614803a02f898002a9d38cc00120829c2d000450803e08003f502741c80040bf5bc00480871a4001e50fdc0001e09be74005a08063ef021570803c042e28000e030374006a08019330045d8808001f328003605807c004e1e046001922ba09c03d608000a319adf0c2c60801a870d20a4805816f14c000852c4fc00180800e9b007ff480ae0800fe9003a288022080013d0410ac80147022ec005808005770707c480449dc0fc0028029bec002001fd240034,
  0x817795000afc80164c3dd000263e7e3c007c080bea90046a480c608022e500672082c009d5a0000408001b1185c588072080c2b300041481f4081576d0000ec80a208005510800751003029020408000e90d48008022080036d0aa484803c0800269095ba4803808017ff03b4d4803c08893c004e26254000781dedb000c008003353f403080589d2c600054080007f4bb23880240c7e9000601d4d500006080006d08004ff057ef50068081fa69001684805a080def50003e0801008355550003c080180a22d0000608033b900cabc8012774960002408001df02170880ce080319100422c82fa080155f000d88855c175b3000440469a800281bf52800ba14a894000c13be4c0008074fec000403540c00265a0de8000402898000564558e4002a08644a50000808006083e7cb0004ac800609e0577000008800404eba0002a084344b00030c8084092f640062,
  0x60e50000a08024dd01b594825a0802a4f00ff58856e080336703954c80242dfd8c00060800bcf093bb88012080a1ed001674802066b1a4006c0800dc90453f4801235d9c8005e08074b9000354801a100002b08000a70b37690048049078006a02856c00d4084ee33000064803c080b9e70047cc801c08005db03b27480420800cc73c74e88050080042d01ee1880a60802b4f04ba8c8012027a980006080018d6e0e14804e083d4b3000150808408048a1001038803203664c012c080064d3ed52481260868a710000408132064d6c052c0801231413f4c801e01d7d8003c0363f0000c0800c1143a4188008233df8000410b960003c0ad1480050083128006008008dd05d4b880220aad8d700000c80260800b5d026e58802201bcfc003268977000121922e400460801ec1019f20808409af98007208005d14f398c8068c2758c01483e277c000208009d900305080ba,
  0x1d51000660800fef033404811872abfc02c47b50ac0008129434000c080177b0073b4804e2c745800241d1f40002e53a804000e0dc8f800720808ef700217c8070080009502cf4c80fc1f68cc01223cff0801f00807a2d000a08803e08006c53b1e7480540fcb6c001c080253d00195c80242b191c00780800755011a8480060819c81002358801a08025ab04feac803608011fb02ab68810e08055a9001bec82b20801b25001588827093ed68007e3c386c00240e653c000408021d7002034803608047350003f080540effb800020254ec00120aae40001608012b5003a1480960800593003168805401ecc000c00800265285b40800c28153800266cf55c00d01930140098080024b045b8c80583bbee4000608016d3063b708006030a5c009008015b5063fe4806205cf2000520c0234001a080366b0278f8803c,
  0x7b3a6400420800abd002d80800a4fa63400f608001759f3180815065f22000080abf50002a0801981001b1c801c080300106b75480784813bc002a080001708001074308010020065fc000100509a0003c08035e70006a880600800455511c68806e080101f2c5964803c15b9b4007c08f23b3000054820c083177d00064480524ceae0008601c3e4001e0809749007f18801e0808fb701093481b445cbac02dedde9780024069fd000640800ce5001578801212390c00023cad80002808002bd791cd080420f4b3c01767774c0018416f8480032080074b0ed6f48042080069d00d310801619206c00ea276f9000360a443db00000c807206eb80000802b570001c8ceff800547c0170002008000c705edf080300fc5f0000615493c0018355f7c001e087a84300003880600a09c9500000880e20801bbf04089c8092,
  0x2f84900054080648d000418802a6fc1cc002408311cb00008c812601fe20004208002bd08005e7007ae5001c08000c5080050902183500aa0809991006bf080400805e45027b1080bc080085f0875c8815408159110000f080f0836a30025885ec600300081a17d001ce08002368abc0012080076d0029d880180803121053cf8800a0810f33002c1c808c080352d01de6c802a0802cdb001418804c01b990002c4e972801082516a800a0c9d548002408045af0006c08026100006d068794804608001cf65428880262c2d7400b8080040701fa94804e1256700044597ce800ae08077ef003de48004080135d0038c480720817d490008408008084328b000050808e08004c700e79c812c03b9c40026072fb0025808004810134c08012771254000a082bad70007c8800ea5c77c00700800c9100171c802498b5fc0026311b78000a07fac4003639124803680801c3d000ff88012,
  0x800dbd0578c8801c0802d4d00c360800e0803cb50005ec82040865cb30000a480cc06bfec01a402c464000c080073769d9dc80120800943008ba080162fd5f4001a080044f005500800408013bb01a148804208019b12074d4803c728544003c08097370005dc803008024df000f2480480805b67014334802a0800f530063c0802a080017500ba0c80300801f8501a0c4803e080349d0108d0802e0f6a2c0018add02401dc0800a61003d04808208cf2d7000078814408002a109e64082400814a010003c08014080f2db0002f880160801319032ea480200805e690044e48042080033d0b9f788052ba74c403cc0313140030ca82340002080410b0004e880360813c5d0005d4807208044fb017d38800a08012b9004884806c0800a3d002094802c080013900d1fc801e08003350135f8804c0800119014be08012080143b0051fc8002599a98001e08002ef0ee55c800408001f30800251090145003813e8cc014e0801c2b0b9a1880b0020198006c,
  0x66c1400ac03141c01b20812b990044f8804608133bd00144c80200800151115abc805a0746f80018035b280022080273508bd4c80540800d55235e5482040fa68c00a403068c02500800b11868e84809c04f34402ba0745a0001e2181d4000608005ad004b68805808014b739733880428f400c00180809c2f001434801208002f90086108002080016f01fb14804e0800c6100b1d080b4080299b002698801e036c2c0070bc5e54008c084a35700010c80060cd83800488147c800dc080036d00708080961cc08c003c02ae0401ec0805e7500813c81860801bd7007e78809c05e8c0003e211a7400760912dbf00001880240800509006210800808000970fbc00801e080259700476c801208002e7008f20801e028bf4005a08026830091f080820800d130029f4802c08032a700050c833c08017e1005e3480de36a520000a1621bc001408006c565e0f48006,
  0x80275f04a0a0807808005c9cecd30805461e7f8004e4c2e1c01b6041400015e56b0540018090fbc001c0e76e401260d3b90004a01f6ac038806090c00120800c31095da8802c088ace50000b0801807ad40001056a060004a080e7df001574804c08dfb2300006c80740802135037a3c800a090ee8003e080064d80ac2c801010e324004a080023953ec788078036058001c165120002a080091d004f2c8030080010708006df00e6dd018808099e50034dc80ee03fc00000e35909c002e152fe800fc08009070669f0800608216b3000bc4810a029290006a08001af115c7481e208040bd01022881740800337008810801008002dd014af0800c08000df08001a50440b9003c0815683000cc080f80801021379e70805e080aca900015c8056080038b09bc08801230899c000c081d9401180802351006aa4801412a804000c08007bb002074800a081dc510000a880aa,
  0x2ee060025a08003f508bad480a6081c3930001e0826a0a8954000e5be0100010080794b008df0804a48a04c0016082b5b50000908014080181d004468801e08012d1010e7480240800277065c8480182f2c0c005407cc4c0034080048b3e2c2c80983f61cc000608260ad00006880100801e6d01d1a8813a081b74004008007cf0023ac81b80cab8c00160827a930002888026080838f00740c80284043ac0006084a4970000308050070150000c0801b5500138880940805fb300051080aecabf5402a80813d2f000c7480ca08004cf0063f081dc0800161182e28812619943c00c4080d631000294805a081a2c10000f08002068aac002e02103000240800bc312fa08801e080045d003d8c801a318d2800300800cf1001438805e78399c006ea2712001508a6d400028080077323fd30801a043504007e0ce2c00018175030006a0800f47004614804e,
  0x801fbb02c3148084068d5c01f2428b8804540ea7e0000814bc3000423e5f04000402876400a408019b100faac80160459f0001804d460003c080056500c678800e080a5a90001c4802415ea7c007e57aa78003608506330000d480460802159030450801e11ee0c00480802033004d1c80bc2a148c00ca100158019ebf178c006e08002a53e8a6080180801aab00f1f080600d6fd000603121300034080a0df0024a880662c0304004e080157d001aa08104080fd310012f881000802a5f0031c880860463b403c60d7d40006608003ad01c55c803415bb7400020806d0f00d5f88006127f3c001e080037737c9408004080021d0988f8801280bddc0066042078008c082479100013080e2082ef3d00021c8066cb1ae000667b3f8400eaa2f00000b666da3c004e0800eef06c5d8805e5b0b0c010e,
  0x200468002a10559c000a08b2a83000030803008000e90159f080320802ce9037384808a080b3f9009f2880243518f0001c3e4a980014c856f00030080214f0063b0803a08002833390e4801a080128f001b38804670635c0042080004f08003ad048829000e1ddb8c007203b13800822839ec00061ab638013a24f7b401e0081f0690000ac84aa197fe00016cfb9640038081b26b000334801c080b2a9003114805a01b048005c0821b9b0000a080280800a39ab58b080120802a89007fec8018605724003208002e700b668800a02d1440006080455304fbd8802a1321bc0002080238f00f2608012080001f46ea4c80161c03500006080033d00e3c480180804fff0004448006080026500cd08803e08011f50047cc801c08097cd00084c8048080002508002c53732b5002a080021d01fe90801a0800e5900507480a60805a6700d77081f20802185000714804409bc09d000014801608007bb015c188032,
  0x3ac0c00461065d800422396ac02405ca68401b66e23f80470095f680028080253d00c2b88014327c400010080004906e82080721c4c040026d020d000240289b8001608065a50005dc801208002d7255df880020800fd1007f94801e08007d300b60880ac978540000808037a306b0308046080058f07199480320571c0003c08180530001b88094080037708bc20800222bab4002a03a9e8005a02d9ac0168069b44006c08022ed06b83c806408001af080024b0a53fd004e08000350885d880688e16a8003008006a10a89f88028a363080026021d6c001626ead0003e2c866400d03ae5940032782710002808000110db24080fc026028003829bc18075457b1f0008627ea040040238fa4006008001f7080035f03ca5d001a08025cd002c308004a098d8002a0801d0900639c802c073c540042,
  0x8000351770bc800c08072cb00795480040286bc0006329c4000362bfc2c001e069468007e87f6cc0012080022d014b0880a49f4d30003008008f50034d080120804e8b03287c807808024bb11761c809a02d5e800027f3dec0024080044908009230037b500226672480074038f90011808001911096e0804e0804ccd0108b480b01edf6400300800e2120cd048006025d18008808003c742028880aa08642770001dc8378080c8270004ac82620239a0001214d624002cddcdd4000408000610bc694800608013f30e60d0802c03b458000a080006b334404809c0800509495984802648e1e0003a026a84018608001df1e906080440803847000698800a0800cb300968480cc02dffc0026080063d38752080040c8ef80012283b3c00084d09cc0016084cc81000108809214a56c017818eb5c00080da1dc002a0800515013f008036,
  0x2bd3780088076a28008c080c719000b30825e08009e302f6bc8046080014b043a288054115980000c2810b8004a0814515000374802e70d20800185cd588003c080060d01a0d080240806caf0009d8800c2a9f30005a491bd4006c080b3270001a4800c01ee6403a808009fd0aa5448018b31bac001a080ac27003ed88042b757c4003cb32574001004c284003c21a8540054080007f08000b31bfa750032095af800060802b69000d34800a08021e90008e8805008fd73f000028802a3d8d9c01960805d670011288200085929d00002881660af7f400b0025c6c0036080102518752080040f1218001401fe10000a11c5a4000c080061f171e648128259e140052080018d04c5f080aa0813c7b0036ac800a0800bcf002a188014080006dc50b40800634ac540054080500300072480b20801ec5000bb880da06edf4027a08062e901b00084ca,
  0x13b5a000301d64c0007409def8004e080046319f89481fe0edf40012a5270c4011073bddc02ce080009501bd508078084e400054080044f00478880440805a4d00053080f00800b15604150808a8fe6ac0016064470002a0823a8900006c800608003a1031dd080900dda300038080668b004880803a050f7c00600fb64c001a08001a50184488012081830b0004e4800c0ddc84003c11de740058a7231400720800fd902c070801a106a0c0034132c8401c422b68c0046ba8d600200081220015a0800241009bdc80900804d2f00162c80e008023bf001e7c83ac08000e30456fc807a0836cc10001408004080545f0074e8804a0805fa10015d4802a041230002208028d90565748012081f2e500019880089892e8003a0812ee7002fc4802007bf34004001aae4000e3c5e780018082ab5300063881d408005fb2b9030800c,
  0xcb3b800200803f5900230880fa12893400122c22c000900791a000240804ecd0007f8804e0805e31003204809c080319900078c80f0080a9df00351c806e080202d00a138800422c740001408020ed002c48803408006df0dda90802a08004c700633c804e080a075008340802c157b08000439e2e000ae0800581022b5480629dd8c00012806734003402d3fc00725f1c30008c1832c800b408011ab015010801e854b24024008000c5080014b11004505263808c8015608f2e5500003c803e389f200052080160910e11480061257f000264d170c001008020a110b3e4803609df2f700001880606b0ef8007e082496b0004ec805a080061112a908801808008ef006288803208015f702f054804e0a0918000a0800f6b00a46480f20800ae53998808018080207702617080b466da1800700816403000f78806e08000b308001eb0987c500040803e29053d0c80140800db700358c802e,
  0x8013f300c8ac803234aa70000c0818b59001348801e0803277001634800a0802ce3002f28802472eca001080823b000f0080062300e55080060801613000bf48068a9c6fc003a080009d11d8a0800c081b7bd000108806008019ab007ff8808a046df402360804c930040a882920800ab5001d7c80fc08079c900885c82e25305f80014999b800012858e3c004604533000300800d5506b6d0807e97fefc00244f73c4009e0800089039e30800409ba1800380eded8002459fb7000240801517003d18802a01ec8c00120801147003610804808024c502dc20806408000ef0800115086a79007a0f6fec01aa4c04f001b62108e400240800757003704804608014cb03b4f0801e080f5630002dc812202a430018008227b10002508022776274003883df8c00100800fad2f9a248012080012508002ab0257e9001e640224002a08072ef00dba881a008019b108d0688118,
  0xdf4480006080337f0014d48114146f54002ab078800006ce215400161e6e28003c08008e1022a1080180b466000060828015000b04807a0800a75012a60801c080004705a708804ab62324000acb01c0001808077b3000510800e1a263c000a08000df0800107071761004e08008710b322c8012080061f0094e0809c038e08002408000e5080025704f9210044080c8e7008c0880520801db7137d9c803c038e8c008a08001c901df28800601ff74001474a56c000608006a3003fe8801e464704003a089e0150000188092079e2c00f6080176303ebe883f0080075544547883de03c64c00d20809a2500e668800a251244000c0b4bf40002081b0770000888076652df400b4080023b057594801e080063d2222e8800209feec002e0800acf017c88803c080058112dcb0800c08016c303dc98800e04ffe4000433a5b4002a080313902940080440805cf9001bc88022,
  0x80974300b3d080260804c7f0182bc804e08005110b6e1880840801a930009e0804607cb24000801b8b40016081a609000af88038080909d00051880780823a9d000308802a08019fd00a244800c0fac64003458aff40050080615b01c0dc802e08005fb24d99880143cfdc0000a0800d2b1f917c800e1aed300198080db310045a080ee08001c102565c83d408019cf00634c83543df244003a0945c0005092da6000040816a15002478801454b270001c080135d000fd8801208008db0456b4800c2205540008080349d07ed4c80760805455003a80807e08003d700531c805a3da850000e05435c00520806661000c30805401cf3800120801fff002ff4803e08005c900baf8801e0801a2f052924807c2c08a40032080490d0008b0800c2b13f8005a080065501129c803c0b54140046080014b5177a080f2080281b0d367c80fa303b2804806443b8027e080035903ed7c8042,
  0x8007cf007c5c803808e7fdf00001c801e01e6a000360801c190f9a7c80fa080049325fec0803e031c7c037eb62658029a0346fc0162080c5a1000310807223a194000a4fb8280036174f0c006208084e30006b8800acb78ac005a08008ef00456080204e1520004e2890c4000a0807039005eb080200805b0f014b108006a5230c00160801c9904e9a880180893983000048806c4bd8f000c60800d03001fa480544318bc008a081234100475880244a5fe0003208059ed00accc803403b5ec0012db435000681da7600058080032900483080120228b40024320934004e080068300661880240801dd70503a0859a080014b08003f500f96d006c692364000e10a318002408000e55d0a70807808011c500e740806408000670726788020089b7950000e8801c02b980001810e8d000323fb14c011e080653900c2108264080044f010788800c,
  0x75c0d4008202fe8000201144c00010080c51d00492080a40800761032288841e08379570001ec802004a0ec006608016c306055080120724ac004608008e9079fe08002080011b0304c481ae080014b080018d0df081001202b8cc0066080a1530015308128080013300ed40806008060f5000880802e0800b9b01d3948020128074000a080475d000930808c43a6a8000c0323e0005896bfd00074080377501d248806008016d300bc388046080170900501c80ccb5afc4003c0800e87103a34807a084aa801a208001f70b5dac84da0800aab06324080c008009590081c0811408000b3031c38800208009c7a7f954800c7a7dcc003a2800003abc638c0140800137c729a0803004b700001008026d502d72080500800595003040801e0800f5b00a39480060805e45016828806c0800053386f208006087ee40018080787900e6cc80480ed6ac009a0e65e00038086deef0000508022081fba70001bc8090,
  0x80250704d5c4800408403c00540800dd50a0ee480c80f709c0010080101f0d55dc80360807b2b0002e8808475d0e000900b064000741e7c28000a988ee4003208007eb0a35a080880800b1535ccd0807808005990131a08054392f2802760cc654000806899c002e080029579a8e0805ca5287800341b00c0001a30034c002a0800ef904364880280808e51000d98804808001c104bdc88096692eec006ead7c70003a08065530049d480f80809f2f00137c80c40801051002964838a080003d080011b47af9100bc3d026800ba080aa3900871c801208321650009408030080016702a260800c0806f7d0038f880be080033d12bbd480440e1f14017a0804bcb00a7b081780460e000420809f37000d5c80488c9064003208037f7001328803408001b76a6380802c0805d0b0044d8803608018d700979c80420918c800c40802c350012f080900851485000270802c08000bfbf9588805a,
  0x801faf003c44801008058ab0060b484280ccf885000004803c080f7b1002a7480b40828bd700010c80220800d55107a78800601a85c005c08148fd00114480040595a4001e08000c508002390283e1004208008590858cc800ed0a2c0003a0800137013a04805a080427d01b9488098108e18000a043bcc00f8087a0f500010c81740803e2f048e3c809c08028d500968c8106114048006008000e9080015b01c6c900b62ad21c00ea01b478001c080006b0270008012080090702e3ec80360800d7915c09080e0097d5fb00001080e808010f1020b2081bc0244f801820800c5f0293748246084988003a08002e30c8eec8068153d3c00045102dc00480eda4400260800fa300e3f08138087c8730001408028080038f46ec90800c080079f009f788020086cdeb0001d8802808042530003a8802402a3000012080510d0092ac80aa487d68000a086ea6b0001d480560f2a9800b408006f1006a608090080baf10002c083c6,
  0x81e774004e07c95800cad1049c00540248ac00b40806023015c3c803808018d10ac0b48396108928002e07e8dc0018129aa40008080130d000d848028080474d00065480020398080010080458f0213d88014081d3db0002c080e21419fc0036088fb00020175f70000c20da4800340803b71002c70800655b1bc000c08002e3191124801e088e6510000308002080dd230061b480401c869c003e0800923008b1083a209923c012c66038c00162befd8002408001850168608054a23918003001c54800125e506c002a08052b1029d6080180864f0000808005e700a420804808024d700f01080280800da31e8f408008158750003a0800cf700a8fc802ace00e800060811b550000e48024080008905d7ec802c0801fff01415c843076a034003e0801e010459a0803a08001f708004930112ed000c1fbe64003210d99000ba,
  0x6205000220947f1900000c800e080062b0039b0804c0800a3902329880ba88df7c000608026c902b27881220350d401b61b6f0800ca19e204003e080594d0007d8805208764f50000e4801a0800115041140800a080058f0b3934802c126a34006008027b30021ac817201ca70024e15b83c00dc08003552a510c828a038158001808093d700204880ba0807c1b005d5c80360804e2b0026c8803a080359900060c80145080b40012080029511f5a8801603a5cc00920357680028080d1e300049880680801a69000908812408000b3080016137494101020802d8900197480f8077dbc001208024af00c848800a08054b30247a4803cd86aa400a208000bf022d58800c25d040017408019b10036488062080319100083c8030080036d0075448046080007107366880da08005930947d4839004b974001208003df060cb0800405adc8002a081736b0003b480600800e4b08201480502d3afc0090,
  0x3861c013e25414800500800071064fa8811e08096fb002a0c806e08004fd00746080a0080421f007aa08068382270002e2e026c001a080e93b0008c081fe0800d0180fa5c82889376f40174080080f0097548034112ddc0026acffa8006c040b400022080d4ab0001148014129f04000a3629400066b7b0dc00240805c7700470480083b804c001816beec008e180e10007208004fd0171b4800e0800151034a90818c020b18001608007c900756c8032086b2800e805ef6800060364a4007e0606f0009e5e8fac00668d890801a408002bd006280824c08022b7059d888028ccf8e80030034698002a40c5fc00c008043bd0007d480180821eb900015c8048084503700003c80724919400036080012508004d5010e25005a0800bc3002e20800610ff8c002c1f76a400461b62d0005ca0d9a80054,
  0x805897001ef08008412f40002404cfa800060816d7500010480160f00c000f61cb03c0048080005909a52482243a9154020877a1bc01c808034ff000bdc805408028c100203480b41c1454002008003df0179e4800a080d41500403880480804aed002e3880140800265007840802a039cdc000608007cf490160809008000f101714080724424cc02be0801c190b87e0803408001519f163880660755c400b4080161b07e2648050080077300734c8024080357b00107c807012c6840066080010701e75082a8173da0028e080011927ecfc8052080010101bc6080129989ac000c0907a40002083f00d0001a08052080efe9000a2c801e0801b4700c60080240803ba7000438801e080082105f8d4801e994bc0002c0801df5008ac88024080003d1f2020801c049ff800020800a8100625c80e402048c00ba01e5980004080c88d00066080ae024fb400b4080082763f62480e4,
  0x80bee700213480fc0803b3900138480280802d07008154804e081cc5b000f788098042a48005808243f5000348825a0d7dbc007e0800407007f88800408046d3000ea08030080606b00474080180d5ff000322ad6b4003a0800e8f055cc8801208007131a5644804408053ff0014a4807e18b2f0013c080026908002a5054859008408010210012f080081e1b8000300a0a60008e2f547c003c080595d01a7fc802a08027370011888014025ff0001e0bffcb3000004804e080062303a7c881a80510d80158080017b019418800a0808065001a6485a64acd78002c62be800016110634002a080003545c000800808189ef000af0803a08bfb3300009c801e08052ff000e40802c18d4080096080eec9000d94800a0806d7f00a6f880240f5ca0000e0800c6103932c80b4069044000c7d32f4007c080205f0012b481c40725ec00940800e750053c480025d5728004809b5d8001c,
  0x8f72410000148018470c6c006008005b301a39c800c080528100bfd4803408039b301128c854e04f96001380803daf00ac70812627d31c002418979400100803dc9015fcc804e088146f000060805a080143305d09c804a080f6890005488016080313904ab74805408023c900456c80240a1a4d700000c80960800ceb07d43080440549b8004e08035d5005e248054bea54c00a6024798005a08007eb019014801433dde4001e08004a31cd0e08016082f11f00018c80668e7fb801200f5ec80042127314016a031ab000e877040005dc08013190906a8815008003fd0939d8800e080cc430005cc802a01fad8001e0802f5703f3c4802e13fce00026029614000c0789ec001217a2a80072081382300043480280801835009da48030110184002c0800ae50061848090080c641000a2480160802669089ee0803eb0ad040042062420004c3f55680056,
  0x83cde500042880d016aaa802d808cdcd900008880900805cd7007bf880de0801e17001ebc805a08001510265a8802808009053b3538808a0a18d400606ed15c00181449cc00260fcc88003c01a720003408023b1011748800c0803833000ba080063a965c003c080158300468c806c08024fb00f1448042080035b01320080927be5e400366098f000a8080b80f006b2080420805c0500b1a480060800107014e9080100800c6d990390802a08003b300bab48042883f98009605055c00063c5e20004e0801bbf002de48014036b0c01ba030258027e1832e402ec0806a670007bc81220800329012110801c08038b7026f5880c29d8f340010a7bdc4007408021b50a801480129b0f68003cbcf0b0006602e0fc001c083372b00048c8006020be0009c0915c8b000018807e02547c0108096174001e0800185026a60800ea18654000c,
  0x9931db00001c80c483964c0018031b24013808017b300cd14823a08619a50000f0800208005d5009e1480100810ec100039c80a40e9ddc0064080049d72b13c82dc0805c2f00062481a4080094901373480364dc7f0016a324ca4000c080095f034edc804e348d48004e22158400480843d9f0003d48012088f49700005880106cef28001808327bb000768801a4b031400180b9a241000004802408028f700289c8036154a30005408000a707a0d8801008001eb08002dd009a6900021e399400a8057b24002808698ad000174805008029d7025a8c807e39c3b8002202ffac013208001190154e081020800cb30042e4808480ed04002c080d9810031cc80060a6c90003caa0d38001c080038b57720080140800cb98b9cb8800606885400220aa92800142c7be000240417c80016082c0110000b4801403a214004e167168006008006c5004dd88288,
  0xb5d18800280801039004f088068612a18003c08001670186e0801c08004cd02e158801808063c1001e188024080438b00ef1080180803437050d008024080d34300868883aa080a24700021480d62176f801a634cfdc00421000029080002f108cb9003a08022e107f86c800e78a958001602624400240800e9b0016bc806c0802965002244800e09a1935000010800c01aeb8001c15aaa001ce08000ad01992c80ce08016bd007c888166080fa99000624800601a9d00050080141b015b90806003ab100070d4fbb0006e081e6a10000a480e82d2cdc035608221a1000c68805e080139d3b778c803e0800c5f00a340805a03a9f4001c08003050182c480020802f0b001cd08046080d0130012e4801408008bf6c94b480584ac994004e080768b005730802a080137b0345cc801e080425b02fac0800867e0d0001c3805c8000e0804d6b006b3c80a808000bf0a657c803008484a30000ac80520806283001608809e,
  0x808bff0003708034080060720afd880064f23b4003cd92edc007a3c4790008408009a3071108801608134810020dc80061f527000120802e9300a89c80c28329e8000c1e4910012608001150d89ec81aa08024fb0021108592080eb07000564805c08092cb0006d480100801ad50039b4800c0800c0b0016bc8020423274001e08011ab08a9a080585ea97000440f8438004608000711cbd2c80480801da700099c803c080169f1c1fc4803e116f6800240801b91000a308046090b743000024800e0803761066db8804c08026ef02f5b080900800a6300879080627aadb400540804c07001afc800a08ba3fd000030804e081dfed00018c8056082a0800cc08439850000d081200800af300ee7080f408005150030d880ae080044f0095dc81d602236002523a1c3c011a080026b01ba18801c080031d0fedf08026119734002204cd4000364d9514002012e5940034087e98f000054801a,
  0x328a00042080013308003a100d1e500dc073bb400a8027ffc00020c48d000101e87f000b608003ad061bf480c6081c8830002a8800c0800029080021d3a61e1003c08c308001024c25800e6bda8dc0010080260b00dcd4806003645c00e008007c310acb481c808142610001cc8036151de000b85b9590026c01c3e80018080035b02b5c88006082c6810000d4802aaf5d48000456ef800024348618003c1188c0000e080728f000524811408022b7000c1c820808003710215ac82c008010c10abe84801208001cf1dde48802808010a300ffd8801e08005f30218c4804262ae88002c802360000a08019b500377481020803cdd0055c880a448000028ea3bcc20408000474252488130d03b78001e0823c050000cc805ab50b18002c0f7db0007c0800527005598803e1aad940006412850003a400d7c000c085f5c00a208000e5080042d0207010008,
  0xad3c140006079838001e0ebe4c001802041c003607ec40004c0805b4b0028f8801a77491c001c074a9c007a0800f0d005cf8805208000710216fc8012080001d10d8808012080028300c9fc802a0800a3911956880140cca60001c62ff58002a5656bc00ae23008800923d25d402c40803367013e7481ec0800af1001f0480780800071080035f09761d00580807b5f00045c801e08219f1000108800e0806e3301fd5480281d1bc40014080392500127481020804cfd0005008004035ec80012082c92100015c805a021ba000b6aaad1c001c035cc4000c080787700063c807205ad8000cc0835cc5000198804e0800e570016bc801808005655722ec8018133c5c0038097b6400420803bd702e838823e0817ba30002ac81ca080178d023e7882bc09327000600800425cbe230803e08266f50002e4800c07214c0034080a5a3001d34801e04d9e8002c,
  0x802ecd0006a080246efb48002408039a7000890804208071150016e48036026720003c69609800180851197000038801e080238f00118480340801039000fb4804e08020e300943880680301280048080068510a6c8803606b174019c0813b7900012c800c080074f00255c80200811dad000f44832831706402d8082044900116c800a0800065254b08801294d8bc005c0803b8900646480480496540028080033b080065b0094bd005c0bb226500000480304236940034023c3400360f28200054020b3800320800607c88ae48016119988019401bc4001ea080049d00c5f4801a08004430a596880049791d0001a150afc00104b567c00da63e488039a08003b303ab9c80da080120d20e64081a8080576d001350802a080026500912c8074080032b080033b009ac5000c081234d0000f480100802f0b00492c802c080f42b000454800a034dd000600cfcf0000e0800af311ed2c8048,
  0x5970801860343f4024a0c91c80006063984006e0807243007490808e08005650c8f34803e047488001c1d4d200056080181300a4a4801073f1dc003002ed3400120800047080060d0627f1008c08201a1000208803c0800151029900800a080312d00056480780801675003a5c8156024f300042080004908000a3039c6d0188080049d008df4837202b2380114dd839000420804285008294802e0c02100032025bd400cc081d81300014c80a0080063d006c24800e0f11c80022059c1c00741a13c400160800035080006504aa61005003e08000460800683079fa480aaaa596000401473600032080a51100740c80e2ad3748008a082a7c016e0813195002718800e0801a17000fec802408003b300446c806a080033b0075308350440590032205139c006c0bb6740054315d8c008408016250c798c804e0802ce901219880060801ab1002784800e,
  0x80031302d4f8801237f6ec000608000df101b0880960800ceb2bc6448020080081505684c801c080018d20979c803e099908004008a275500001880141138000022080094f007464800c08007370412bc8062057ce000540867933000098801008006830132d88096081414100024c8020084ead50001548064258744004e080a8370005e8800c08032090004b0804a4060c401120801e6d000c1880c805a3880070080001f100003d2c3b99005a0801c19098db480324bd61000906a00f004840825211000258815617291400d80803b39000abc801e072030002a08cdd5300003c803c04c46400320800e9b021700805802ddb000380800611003fe0809a08000e37953fc8014080980b003cf480180816c4f0005bc801208058df0040108058081b42b000180800e0804b770061dc804204c0a000dc2170f80128080028d1e3398806494d610000808004430d0400806c08372d10000c8809608128cf00364c82e2,
  0xc1370060a081a95100129c80244568340014159c1c00a8080033d0090ac800c0bbae4003008025ab0007648018084669300020c80420804ed7038dd080460803aa90037bc803e0804333000758800c09b2c5d000010800a0aa574000608196210006f0802c0801271000da8805808020a1001f6880120986f40002082eefb00050080a205c5ac0006072310001e080374f0014bc804c19842c000e0466c000340800233024c48800809a0a800960a6244000a082dcf5000288801803a3f8004e1e71ac008001b4fc010808067df0007348174088ff2900004c80100800419056cac80140800a67025d8c803a61d1d80218080078dd4dba88474031870007e040aec000a080092305e920803608008bf00d2cc8018023e8c0072080bf3900732080381eeed0002e08013f90091bc8042080002b198b10806603e30400500d15ac00100800f6701c26c8006,
  0x800b9b001500807e54b22c006003e5bc006809788c004e033358003a08005c910bbac8018080061103af14800e0808b5d008558801008010e7004a58800664869c000c080075100356480b40b559c015e0801237008810804c08007bb008e9880140a3083d00001080a004779000060960ba900000c80a84b663c0062039df0004e084c7db0003bc84d208034ff01f9b0826c074308014a1dc224002a280b500036099ed400041c0164000c080245f0122f48050232bdc0058083e7a30004d4806c0e24dc001e080928d0010e0801808014d5068550812c081b20f0000d8801e080016100a13480360806dcf0004508078080037100eb808032277eec002a054cb8000a0814521003a5c803608000610bd9d8802c0800cf1088b50800a0865da700002480020801ec70021e880640872edd0000f0801808011270139e0800e08062d700b76480160677280282cd44b40092,
  0x80011b35bca480621bc75800340809cfd003390813402664800ba114d94011453b114001601a0a000140ef75800341969b000300802a9700867080142d5eb80010080063d04c848819e08201ad0006e48006415da001146f26280062080030500743c803c08289f900019480ba08276b500038881140806a3d00832083000802329007ba08096080585500047c805a26030000821533cc0182701ee800b40443b0000a0809271000204801e08003290c7d408038082061d0012d0801cc79d88001e158dcc003c1f6344003808a73400f609b6f8017a08004eb01afec803a122fa000020263d4007eb1c160003408000a708000c70510190054082b661000930801e0cff540012080016f080064d012bd100b607c054036c0803c010026d4800408000c7ae1ee4807e08002519a7928824808007b5003ad880ba082183f00085c807c0807dbf00ba3c8036,
  0x802e570012ec80220803cc70017d080269ef96c009a083a19500021080440803e05000d58803c8e7ed0001e080125f21452c80940802e850025bc8054080032b014bbc80ba0800425021570847c08028db020068805a028f94004c080af75004b9c8042080062b224868802a0817cb30000cc803008004cf273ef4802a0809fa3008f40805a0808e7300228c83aa08032cb000a7880663d0a14000c0803599001b4c80280890f6700002480681032ec000a080142102d8a0800203839c000a08003cb163b1880320800b1b00242c802208019fd019560803c08001eb7cea688054282240000e79d7ac0096063b38003a080a13500092480321a626000301ecac0001008032f9037f20800e01ef5c00220815703000240802408001f7080050b0115990308080042500e4f880fa080003d37302c8164080a355007fe48126080013308002ab00cfa1009c0806811010d38804808e69a7000038803a31a3940032100000d08000f14ef341405a08658bb0001548028,
  0x8112b70003c080b408348d100025880cc0800097080044907644100080d69900084067148003a080015b14fbbc801a03bc00009008000e3011660802e0800133080029300bc95006e080032902ecd8800a265fbc003c1ce5040042080269f00b9b8810a0800bc3002a1c846c86b29c000c04abbc00da0801e6d02302080100816cc70006c0804a0800065080011543c69d005a0800a750423588034091dd000060805437000564804808447d900008480ce08183b9000b088064080240507be7080141ca378004c0800bcb081810803601cefc011c2e000c0244080094f010a94805601c7f8003c0800b51054200803c0d2628006003ff6800220809f8900d9ec80e68aa298035e01cc8c001208007c901b708800e080032900d0cc8034080554f00306c803c0805147033dd4802604f910001601d514007213788000c2080020908a83c8006080d8250053b0800a080187105753480b00259ac0054,
  0x3df26000fc080c3cb0045d8803e0bd29eb00000480120806a6901b148802a0347cc003a439e000026083355700032c800601b368004c08c1900014077b78000c080546d000ef0803c08002230196e880f608005cf0031fc8028080405d00957c805608000e3080017b018f710042081b6010000dc803a129a38003e080325906df9c80460800115018c9080d2084feb300030c80540b40cc0062257860035e0630e400b40a5370f00000c801409060400180801e2b00d7a48016b51c88000c0813c87000a208038798eb0000608066e300115480720801bc50057408016080017f00be8c800e08012af00404880a80800977040e0880f608001510325c484a8080036d00648c80480801faf000f9c806e080028701a000803c0802923001028802a221eb40094081fccd0016a480125496d8001408004e1060a40801c07090800ce12734c00d808000c5036a24804808019cf002cbc80280806539000684804e,
  0x7d00401462d737000240856fa500003880820804445027b0480060800139080018d04a9e9006865886800825ed6c400060800469142f08802a0802f810005048030368c4c002c10a6d4004c08005ab307adc800c0c33e4007406710c007008013450128f4801e08000ef04c068805408004a3363ab08116049234008e2fe098006e08102df0005cc801c01a1b40026081e6370002f8838e08003e500738c8090080058101f5b480680d02bc00360818055000b30803a080cbdd00012c80321c9aa8044201f3740032080008308002f9080111002208005990042fc802c8c3d94000408001fd03471c801e0c55b000ce02e98400522c1e10008c198958005408006fb02f1d0801e08002ab235de4800a080078dcfc8a081320d6ca4006c082db5300027c810808003cb01b84c80140817e4300041c802a0802b3d01a948800a4d59d4004283130000360898441000054859a,
  0x801945003ef880960807b370033a4800a030c7800300800293052308801a080850d0007848036080018d01bcb880462962d4021208004cf0af13881ba0ec07c000e0801999001a988004080007f039e70802034d0f0008a92b504001610001c12850f083180800eb7007b608062160274003c0818d3d000154800a059d3000182230e0000608058f1000474801e04210800a408001510800287019c91004203875c001201fd08003c03d25000be89fb74002c17f9cc005a080461304886884d808068b1013f98800c037560000e080992900028c802801e0cc002a52422000861014d4001008001a5058c148008082d54004608006df2436d8800206a23400640802333080bec804408000e5075c14803c0800a610fef6c805a0804a7d000808800c30dcc000120801565307bc4801e080df990001a0800a0800665043584813813322402301886fc0070,
  0x80076d0083a8824a04025400020800259053b0080060802c570088fc801022226400cc5370cc00360800641019a1080b4080004f08001f706be09003c0800b930046b0803808918000880800c8306cf30844c1a663801020801915000a84808208000df0342f08006080091d00393c802a080048b569cd080140ae4480040080146b03ee988062c6804400ba025a90013c080010d146538801808002bd0074e880060800293005afc804e08342550000c0804e3dbf6c00140c2c2c007608b335f000030806e080195104570c80661668b8000a0d5ad40012204b70003856974000c60814ee5002fa4802e310a5800380396b80022026f040068088399f00010c882c080332500956480120c35b80056080d4a50003a480400812fc1001bcc804208388870003d88020080013702325880820a9164005401bbf4002c3dc50400280802d8901785c802a08002ef08005f3004ec10014,
  0xae4144000a059898003e888ba400120acc48000a10c86c002608004a9005de880460800b9b00774c803209e098003a0fcf24007e4ba098003c06cd800216080654b004f5c8182d5307002200de9f0025a209a7c0054b08f0c00be02a8580108080016f07e768800e2cba0c00a808000b5080010d02dbcd0004098fe8f00002480088b6f4c001e0807f8009408000650549c08032108a24003609f4297000010802408025ab0f624880340921c0007a9816ac0136026760006808218e700121080fc080d01f0006b8800a1e7ddc003c08400cd00003c80122f1be80084b3b6e001880804847004270816608046e500f4748140080040f00ee84815c10bee4004c08000e503f5c4804457b65c0028080329900072c801407c67c00760535980012025eb4000202d0a000160800977008964812e,
  0x82a478003c0cc0c00002080016f012a548024080871f0002bc80c608f9c8000403d0200030080136d07e900804e082674900017481d608097f70008188282088fadd000104804608019150474788054182e8000080802ff9000530809408000b3717f78800e0802011001d6c80040d7afc0014080026b010db483600806b2d0004fc801c0dc4c4001408009a900733c8022021e8800bc0b47a000100800aa909cc008006d125e4003808020b900934480405c0f04001e080013931f6f8807407f3a0002a080c9b50003c480a81155940022080b6b10035b880120806c05019e6c803009333c004e0800287034c98802a4da0e40036894e880006080a43b001d4c800e084c5b50002b0801039b9d000180805b0f008d608018080060d007d7080480e9ca000661e0804002a0bb2c0015203a40c00162ebe1001f408130eb001078803c08000a71b4ed08012,
  0x2a53c400a408012b5029a74805e0800cb5002bc8800808038d7004d08805426876000d8098ad0005206b85c01fa49ecc800c008007cd1a3a388012081583500130c804827e5ac00400800ed13e71748054080a31f000174806e080035f01d9e080f40800fad00dd58804408019fd003f70813602ee3c0018080155f00dcbc802474b83c004402a43c00340800a1302b5fc8084080067f03732c80420ccdb0000e148dd4002808000b504a424806e640dc800120800e171e61e480c608083330009b8800c08003f53820c08066080565d000e84812c03fe0c01fc08fb0d500003c81f40800647b5f8ec807c06e27400aa028ab0006a3d36140020030cc400100804031000e34802401a2ec005008003710093f480a808085cd00b35485260800e9b2c9c28802a085038300015c802a088b855000030800e2801bc001e0b175a3000008800c52c06000160866b9500006c801e,
  0x800b9b00d290804e080013301641c800c080d20d00402c80300800fe92491d4803c783d14002a01fe90001a01f3c4005a08009fd8800b8804015c018001a0223e4001c957da400061d4e10001a03e2c4000499a2540072080e791000510820a08214cf000d5c81380800a9905bb0c800608002a105b1a080680800251080076d0087b1017e08034f101c404803616c42800027a76dc00580800c95013f2c80141e59bc00ae0cf3100222080064100667481d808001d3027114801e0800f4f0f3c0080320800d3d0180c480a808077d500109c805a028d18000c054380000a3d41cc009608177010003c080143ce12800042671b000080805e57000800800a0800f0d4c3a348062080048b20c0d881666c50dc010e4311c00018080a85f0026108264080398b000408815208010f30534ec801e0808225003d78808203081c00140b8cb630000048064b481e4000c,
  0x801609082ad080060b724c000608a1680068066548005208007d3043b84800244d7a0002a0800959027a6c813c083e0770000b48080027034007e080015d08003010228c9460a080047f139d0482640809c4d001df4801a039308000a0805abb019d4c80060801381010188809694dfac00120803b390007c8800c067b00000608002d7006504803e080030500cab8803c08001b70afc008016080c311006ad480620991273000010801e0afbac004e080062b088bf88078854e1800120335b400360800f67087598801008083b90002b880480aa4d800264e5684003485fd7c000c285f54003e0805beb0037c0801213abc40084089439700002c803612ebb8004829a65801da079dcc041a0800607005e3081d4c8e88802760ca0d43000004800a08022e5046c3880380808c3b0010e880402eb4c800120800065033a2c80080964b4000a08002dd1bcb108060,
  0x80085d0af500802c0800a57003758801c08001f31807b08044073d98005a0800527009ca480340a12bc00140ea71c004c068274002007a6d4008e0c9ab00008cc9160001e16c754007c080446f001d7c81d61ffe40048408066730003488096080187f090b6480b6080051711f96080ac08003130166f880128f20a4004408201b300076c8016080074b010ad0805008000d3080018d0d49f1004c08003590a8a6880ba575ebc003603d908006e7e04cc000602cad0004612e7e400a469610400220800ed502fcb8801208008e9004b3c80202cadac002808000a704d124805a08008bd0053d0823a08007ed00318c8416d9b8b0007e080489b036cbc80e402729c0082093a3f500001880600801cc904f818800208129470033a4800ccebc3400e4080208913b26c803016a71c002a121790008a40e43c002e08021410024c0806008000a3028c808048,
  0x26b530011c07c9180034080004f079b3083380801813000ee080060800c1191baf4800a0d7dc0002c0807c1b004918806008005cb62e828828202960c025607f788002a0803eff041d6c80120800c5b009d80803e1731d4003008007eb00a58c801c080047f008cf4801a104828000408044a50018f0803e0f6a7c0030085899f0000448006080074b050a8880f40800bcb5ece60801e082702b000414807408002f50101d4803a09f3780048042dc8007808029d7000b288038080a931007dc8805a080135d021b2480e80800061080076d03912d02786c3b54001808153e50007f4801e088861300003880103a87f800740241d000041b7ed80038080612d0024b88048082996b000718848409246001d60801c8100119c80a6080594d003738803608177a7000204803c044f7c001808034d30136748008083f1d900033480360800871006118c0baa1552c006c08ef34b00004c8010023ebc00f6,
  0x80480b03b730816e08040df014c6480b60804483004088800c080d53100043080600802d49014930801602b41c00082181c40010056514000e511108002a4f856c00540805a0100293c8006081e4f3000eb0804e5f51e4000c9ad594001e08001b700e7e08066080187d08b53480780358dc00ac080855100ac74802404527c0066080001f080008309ac09040e3e1bc4000e17d940003604468400360800c07030808800c084da470003b0803008047bf003550804603fc840048080089b00d08c803805a8fc0040080092f03453c801e08001f700a8a8802c080a3490002b08070a7fdf00080856cd0003683dacc00120801003007c60803c08054800160803761003054801a1d9798006009135800720ffb3c002e08012b902bc68805008d628007202aaac00ca08807770000f080a40802a6b000bf8804e080008b10cfcc800c0205dc0082,
  0x80070900a7348030080092b06986481320224a0011c40001801e630d0dc015008087f7002974823e080005308000d3925d41022817d81000261b6b54005e0805ae502c508803e08478d90003ec8036080025fc5d580800c08298e500011880049dda6000b00800655007d00802808014cb1187d08014d0a4f80016080483d018264802408000b30211d480b0080d9790009948006022d0800f4089e4b30000c0809608003fd905e74812008005ab1d1ffc80d45f154403ba080238300b04881920802c8100701c8012355330000603e18c001c16839c001e0809cc10007b08030080036d0800469004bf1002c080cd3f0015f880300801e131595a8801c08006492e9e6080e49dace8007a0c77cc01f20802ba5000f80802808007570de9308002080c07d000adc80289cbb5c006c541e840006080052905e878801408001c916a690801c08029a1013c388186080009716185c804208001d3ad3b98851608011a700c8648156,
  0x80024b00f8048044080ab1900035c80a008002410546b4806e080001f080015b508931003a080014b08005cb011c1d0032023cc800344a2b3005c60800dd5019264814e0c085800488537580036549e34001a082dcb50000b8809a08028bb01391480020804855001b80801e34446400180bb84cf00000480463b9b98001230699c00140f20cc00120801343036c6880120266cc0028080078d0948248048080010d01faf4805a0800167139f208020080085f0140e0800a5546f4004404273401b00803e330097ac80d230ed8001cc0804f4901072880c808363050000f8812c08013d53779008382027dbc009032775c0060503e44001e0804e8b0005a080088b7fb0000608065210022dc800a261e10002c0801aff057ec8800c0800b6f088040801e3b72fc00580800655367ddc805a42cd20000225de24000c0bd451300000480460206b8001e0800371036d8c800c,
  0x2a2d800300803bad002368806a0f762c00560800af322a8a880040801c091bedf080327b3c7400d2081908b00018880b81d28780312081a96b0001bc823a080006108002ab106561003007b6c000380800083026f3080ba08009fd0204dc80101e2634000205fb780058080128f2f28a880c608001c901b384804a06195800065d62d4002406457c0018435064002408001370800257017205010e0800463008f00809a080aa59000bdc80362450a0001a034b2c004c165564002408016ed0770c48098225184002801d25c0104086e02700005c8276be3858005a268ce4014a28031002a6080021d01aa7c8096164ab800162ccf94003040347c004e06303000020800b47008cb480280819c3d0004ec8062081574f0002d88010b929f8003c0811237003b4080540801d7b008f5880661cd784003e0801b6500aab08198080006b0bbc608016,
  0x80281f001904800a0818f5900192084f8080040f0042f080145d831800361309240010080146f00516c80140826ee70005bc801030d0a40378081190b000b4c80e008039ef001e94804e1da3580022080588d02dfe48026040748001c0a7760002a471ce4002608000f10800313052581008a080018501eb8c801e08001610870b0800409b7e5b000018806e41bd6c00100ad364000c080137b06f414802c0408a4001805b7cc0078080043f009e8c80060805cbd0028908004032c28002c7c5a9000fc0807b35000328804c08004cf027ba0800e080481d00747480ae02658800100807925011d188114045ba0026a080013d08004250117fd0278080035f006e8c80b216183800a4084985500035080d8075f400016080e2af0014dc80260703e80022080033b01ae4480bc0801bf70732bc818a080055d0a063880362a7e6c000cbfd36c0002080b015002810805a080eaf5000c8c8012,
  0x125e3c00a0080748900315c8270033e9401bc604524001e0801d531c0398804808011fb023e08803245ae8c002e08009232f23f880180802da1005838801208002096a293c807a08019790339808030080e1ad001c60804e080969d00085c801e0803c0d000e38801c24d11000683cbd4000120800c9d0565cc8004081cb230005948038085b8cb00008c8018091bac0012839ef0001e0809ebd000bbc805208001cd180f908108640ce00066025ddc00a20802f5100e13080c0080ced70019b08018227a600038526db0009c0803191001748802805e5d80062081005100077c8024215c74000608020c3006a90802a0801dd7060a6c803c2bc48c006a08001d3495210802008fcec90000508018ccfb80004c1d2338000e0801d35000ae48040080193100bf4c800608000c539edc0801808010035c9af0800e02b0b40070362a2401163d9eb8003c0801025004c70801e,
  0x8abcaf000024802a08007f700b5e08014b3e778001230ccf4000620e0a8001c037110000c9397f8002612c1dc001c0807781002bd4800e08006fb009518810043f0f8006208075b5000ecc800608005a717fdc880240800949098e40804606e94c001803225c004a0801f1b001870804008148a3000b1080d8080015d0800335038341003e083ce4b000064803a080477d012630868008015652b41b081140809b930019888070080003d22594880484a87280042a4e29c007495551400040801f75007554801a231fb000887e5b80003005a7e0003e0297d4000a0802f7504ab5080540810409000138804e08007cd065934801208006b904af888050080f4130014c8801c0800b51075e10801408000a710b3888078089b78002e8141ac00a8080043fb087c480140801091025f04801c08e6d4100003c80120808d9b000888800c080039710cc50806860ce20008802a3f00392,
  0x800eed0997f880022bbb3c003008ad6c50000a48064080568f001a1c800213d1e8001ebf497400122a387800281afb98003608007370331d480260803d0d001270800c086d3630001a880160989c4001e080199300a47080a80805a0100f4e0800690b3dc002a58674002d201cf3c0006942e90007e080078b00381480220804207046830810815d140001a08137cf00307480060c9800007c0831edf0008b885780801f0d00113880062a64040040082b0f10001bc803804049c00100802173006144804e0816d330007e0802008004bdb20ca0802a05320400422f9eb8007267af2400162de74800a8080ecb90045488030a38e2800c0086da950000488048080046300c6d880421e4ca4008606b308002808003a10f13f8801a058034004808223ed0000bc80ba080199700092084a242e844036ea226c000760800d851b5db48030,
  0x80038b103c8c801e177420005a0802e07019ac4802c063ee4003c08001d300bcbc80a2b803a8006408008e90ad610803c0373980020952898008408044bf0006d08012080aa1700c6dc80b2080074b02c538800e08252770007dc81b603748000280848bb30003f0806e08017e102a43484a4080095500cea481fe08053db0095b0800408005cf2fd498802408000650800107029041000c20f298001a80b7fc011e0802875019bd8801a083e5610002bc807c08007eb00393c813a080073700f5f8800c08bd80001203a9dc000a877608002410b000004201d31c00200804681002644802e0810e890002a0802a0803b530049d4801809326400420ac5a8003e06d69c0024080307d003a7c807cb7d2cc0156080150b112a70811c0802359000b9881f608897350000b481b0087be1d00002481f401fb8c02c80804645002d54800e0bfeb800060803571001e04800a1685e80018,
  0x800049042a1c80240800623017a34802a0a1168002408123e90001608016080ab89000294807803d7ac000c080035b010dac801e0a4bb0032601a17c028208004fd2f18e0807808007cf00b95082b602634c013a52357000041c3818001201da24000e31c58800220aa87eb00000c801a0800cf102425080220820e0d0012cc801e16acd0001e08001c14382ac806e043838007c0800eef0041408020024f800004188388000609c007b00000c801215256800b608066cd00277c805e0800b6f002d60800602418c002c08130cf000eb48024080012506524c804c08003f103242480140808b0700a30c8004080772d001c8c80a806e64c047a2acb8800140594400358080006708004e10385510092080a5a70002e4801225cc4800420800089080035505df45005408cdc4300007c804608002a1080058f0123f1000602f28c000608149a7000528800e08285df00028c8088080127300cc9c8018,
  0x80052707cd6c801c07637400660802273118758802a0806dcf0006b480327d45c00024065048002e08ccc6500008481e808010c100cd8482a60800049415000813037bf600024029838002a03d7dc000208009a306530080120be814b00000480420b2b20b000008802209b1bcb00000c814a16098000f208027a700248c80b81b85ec00380800ae705fbdc807c35913c01441630bc00600800a67641c4c8020c2707c00460815d37000ff0800e080430f000e0c8036083c2c9000088800c1ebdb000640893b45000078805a3dc0d4003e021b68001c08001fd080023300d7a1009809f9b0015a08e1fef00002482a0082918b0003fc808601d530001e0849db100005c80c4080002f055e248408028e84003c08001df1ac5a4807e08005fb0288d880cc08008150acd70801a033b2400480800c6d05026c8048052c54001c08297400a40820d59000094800608009f5006e508036,
  0x800e9b005fdc801208f9b8007e0591e4082a0800a7b0023088030605498002e01eda4003c2b2a2c003e080b1110001b88028080076d24286880360802dd3014e14802cd3eb6c004c01fbb4001a08007db0248d881300810123000c78800e080220f02848c80281105ec00140267f4002402986400780800fad0553dc800a080683f0213d8800eb77b94000408ce89d00006c80140800511110ccc8010081a353001c8c8072080944f008568807e260154052e080022d090c608036200000d8a7614c3ba0803aa500264080140802fb30006888010124188003c083d0000e0080093500ac40806602872c001e128e18001e1f196c00100835ec900012c8008bd65d4005ea49c10002008001f701d810800a2836a4000e1ce2e000060800133040b5c809076acec00360f7538006c0805d0b0043d08034080015d45ee98802404c0800002,
  0x801b25002480801c091aee1000018800608011e730c4148006025b90001808000bf036300802c91d7980064083233b000060803c4fd4a80174080009d08928080920dd11c00780800cb5313bd4804608071fb002760800e01a95c004c08084af0165e480e6080004308001d3049de1001e02130400dc06057c007208008f9001c68802408000b349f5c080504fa4200034080412100559880920856af10002fc805e080228501c03880c8080bbed001238845c05b5b000060c15ec00580800773057e1c807e0803e11000558802a08003df0da28c803c348834000208093b5000218808802b00800742faf50019e0825ce100011c802a080c18b00550080540800f0701f268803c0e1260000408179ed0002b880de080092502ff94811608a79e300007080606bf3b000582e93800008080010d0128908004080001dc6b688802c025db0000408adc80012080006b2027f4812201ca20000a,
  0x9d47000ae0522b40012780c3000482294a0001a020654016208008f50b3ca880be034dc4000208010f1000ea8863c0806983017a708054025808005887ae1800d207a42400080804a410006f48012080d1d50002c0803408666650001688048080001708001011b1009003e080743f001f6c8024080253d00b1bc800c6b3894002e065f1000c008015d7210cf080080805f3b001a8080185f83f0000a06ae9c001208016db008778805008033fd02fdc88064c297f000e4c6b6e8000e0ef30c002a91e458004602226c0042080201d007ff8803e0805dc10005a4805a08022030022188016080637d002334800e3961d00034089418000e080010723cbdc8358080544101b864808a0800b9b37ef1880b608001a501bbd480482702d40312124ad800eac970c4000c043c3c000a0825087000be880da02d734001c14ea4c000e,
  0x8d2a0001808005650064b080023073e4000a0829dd9000468801e8410bc0024080050b01d13c8036080018503c0d88062080136d0eb1e4801e08009f5002578807808003c70800577007a49001082a838000c060cc000488d03f00044080f931000118800c080521f015a30803a04464c002c16649c006c080025f2fa50c816608000e30587a085840e1c2800de082114900159480f001c1fc00100c2934000e0800dab0023c080060805a770021d480285df26400843b360400500356d40006081037f0036508010080007f076cb0800e2e47c4002206d7d00014038998000c080289f00d4b0804008008e1009bd0806660471c00f04dfbd4000c47e23c0060797b14000c08001f300731480020800af1025790801036cff0003c08be3d5000048804847e39800260400dc0024083555500031480720801223006f1080107894b00090,
  0x85e80b00003480060565d0002e4a208c00da080028d04edc08042080083f006494802e08002dd3184208050080116f03cf408064080025708003fd01ba39002c07f5e000721c05a401f2080003d080012504e86900a2ba2ec4046801a3ec011aa5daf000e40800a1337b658c03a045594007439f6c40004080224b002a54805408008dd601bcc806697fe30001808006231842c0800c08002950764588020080069d01d048803ab7b934005047ad4c006408016130093e480660804cf1016140803e0801b9d001514801e2ee6f80010dd5ba8008a080085f00d44c8060043d34001462671c00100ae984003028f704002a5ffe3800c6080144d006b4c801a0803ff102f3f880a60811651003f0c813e0801e8906723081dc0801cb5001c888036080ac45000ca4808808012b3000f6c81ee11ec0001a408003010203a881240960f0000c080214f140c88805a1a139c0042,
  0x9dd97300001480c05260dc030a080684b0054d8802608049d3000aac809a080051500436882540800469015bc080721275bc00164e6b10001a08068710002e480f40802e7f040f5c802c279a6c004801ff540054d59d6c001208004d5035860800c0cf6f800c40461400080080031313a0c080460800869001d94801e0d7718006004366800420802395056a5480120271b0000c09b7a800fe0808c8f00176c808a053a380010080003506e1a880b608127610000dc81900800fbb016e548234080024b07512c83c6d9c6c800020800287b29a0c804e0ae808009a08075070139bc80ba080016702f580800c080187f088f38808a080095549479c80080800c6d004f3c80160800f5907c12880182ea3b80018080202702f4d880140556300054080314505298880ba075a64001608001df08007cf00b0b9002c27ef3000060800d4f5372bc80541a64bc002806bd0c0008,
  0x8005c9002b3481062a9ff00002080189b0011a4818008004255b201c80060a8aa00024a10e28003a0811851000774800e3502e8006aaa1924003e08005030121888022082172700026480063b16180030080404301f728803c101550007e0800b2d1dc0c480560800647017f48800a03573c0032455830001c0bce980060080006b0800151037ae9006227d12c00a0080025700c384825e08104990022c883fc080000b19a100c18008008ad0edc00801408008690165e880d20c3bdcf00000480120802d89010450803c0ced8800226bf3f4001415806c003c0ca298b000004802e07a508013a13e68c000a0828dff0003308014080eb800060800377516a9480482cf4f40006065b0000460800d0104ba5c80320800359008870801e080f755001bac802e46ad1800423fa1c4001808008cb01d154800e0800ec303c968802a08296bd0002e4808e08003a9823068809e,
  0x800445066cc08006080931100aefc801e08009fd6cd0f8806e080063d011a7c801e41336000360c6094007e04af9800d2088eb7100007480f00810ab9001fdc80f6ca0598004e9ad0d401480800e3b0dfe6c801e3bef2000d405f64800528dc4ec00360818b570004c8803808475ff000158805a080bd67004e44809a2e7370001e389bec00180800af10078fc801a0954500028088f98700006080b60802a4f0011bc82da1cea8000a4080051500d2e880cc36872001f808021f1005bd0809408005cb0038b880360828bfd0002dc802cd07ac4000c080134f0396ac80123cf728000a08040a300363c80a20803401000ff0810203f6cc005a08056f301c7b8801a080eab3002354801c1d60f40006026400014008012b5002c80805e0800a8b37f59c80c0080095f0c825c803801e0dc00e408001a5048c14811e02fe50004a080f54700023c827a08033c10004988206,
  0x48b3f40102829a4000480e05b0000208243f50009ac8078080102b0663748016053e50004e0801ecb0020c4807458da1c000a088098005617bda40022080241901b408802a1d8b8400141c74c40334080004916202480320828f5b0008c080120c5fcc000c082a63d000064801e2ac628001e0801d7b01dac480580408840024bf35d4006e080169f0656d880100802c39091de8855a0901b4001805941400b803128400aa0eb250000a080093500509480020400d80018193448002e08043c70004ec802a0a5d38000690a3a4003208042cb000508800c0800c5b002d508004317028000e08002f508004cd00e0e500b80821d8d00023480b630ffd0029e02487c003292245000e2080d1570063248020081152d000d9c802e660510000608004931122e480560fa898002208001670109d480e40806d3f0004a48276,
  0x6dbac006421693c005008e95c100002c801c092382300002480422a42a801220802ce902558c806004c67c018a08000b3080011b018301001e0802bfd004fa48024333abc001a0aeda8005a0a93e4001c5241b4000279e2f8002a1691a4003a0800fd9001d1080840807eeb00505880bc0f5a50012c027a88012c08010252c0920808a3228f4031c05168400bc08004fd00444480641f893c00241f9ddc00aaafa9c8000c2315e0000a0cb6c400aa0d770800520849e4001408003770ca90c80120801051004538800408002b307c44080424250f400b6085daf10001308028080041903e88080240800ed10134288036085a9400a8080385f00828c80720856093000318811c0801d3f0036e0825e08047990003bc805e081106b000fd884aa080366d0004a480123c2c10001208014750a4544805a6c016800200800653246968800a,
  0x8012af000c608012082357500021c8030619cbc0020080227503e3b4800c08000ef08002e700ef6d00120801b9d056fe0807041b4400026085839300008c8076284778001a08071950018f48042b83850008a080314300121480fc08dfc1f000014844208000bf234240804e081bc55001b54800e0c390800105e039800660806a7b0215ac801208001b70083e8800c080997d004ce0800e37976c003a08009eb007f50808c08037d5001f48800a02dc84000609bd13900001880900800cb30914b8807a4bc1b400720670a0002a35bc7c003610e2e001b60802b690a03c4800a08000e5066a2080aa0834f401d4da49a40022080260f05c520803c44152800120807e9b000e04801208011c508dea080b60804fd902b58c801c1334f400300800355037b9c802408004690783cc80180800e2121fb7c804808060df01bbac81da08078d900102081b20805b3d0024ac81185e2bc400cc0800d2b02e254805c,
  0x20177c00f011852c003409d76400e604f64000280801cf310eb70806e0800ddb5ffac4802e0800047445728801408820e5000050801e08042c5009a9c807008005b3112c5c81b0080046311bf2c813e08011fb42ca688222c3fedc007a07e5e0004602b58400541d216402420ddd580030080632f004cb8801208008cb20ef4c80520807967003480800e02ffec012c080adc30058cc806c1ab81c00a80824bf500080c8016080e38005c082d1f7000200801c04a748008a08001a500d674800208001f701b3d0804208006f1004034800a0804483007e7880562999b40022119cb8003e09ec38b00001481183f431400e001ed04020e08185f50014a081d4080c06d00046880922ae924001e270788000a08026dd002a54801e0540480038080edd90006b88064080090714cdf081bc080166914f0e8828a080b9930007b4803c8fede40030080680900037c8046,
  0x800f43094398803c97014000080800035080007f04d231003c16b6f8002a16cf540030072a7c003a080006d08000ef9c63f100020921ac0006035a80002e08001cf231984802c067b1400a202163800be08006a3082bcc825a08031ed00861880ca08092e700123c826c3f3974029208000df029d48812e03b80c0006080007f6acde080120800a39002434800a0813c79001668803c0801e71006510804a081a0a70002b4800c04d6240046080028d012738808c074e600010080006507c740807808000c108003f1057f3100300cdcb0005c080044f005e8880e41581b00070afdd90002008035330006b0801c0800ce3001e788120080a24d00e7a8803c08009712ae0a082360808f9f00482c830a0a18e000300800397008e80805c0813fed000128804cbc8e9000ae2c3a84001e08002870a76588050080011b60aaf880841e0650002208003a900ce3480140ed76c001608000c7080028301d7190002,
  0x8053450038e08034082642f000d68802008000e901278880060803835006b448034390f9c00560829e8b000aa8801808007093a78d880100806f6500bad8800e18f28c00880804fcf01185c856419164c0032082ac2500031081ec08004eb05d908807808063ef007918802208000a30177e48050506744001c0801efd005e1480120800acf0017e8802c8b5bb001486393000006080034722ba74809c021dec00440805c40016129348003c71ed10005608012371d0d94802a2ac130000c1b5e58003c8f5f00005408ae115000068800a08046c903bd24800e08007d30038a880460808ac700207c814c08009430ae7fc801069d7dc02c4064314030c0883d401da352e900048c6c9000050021e60007621621c002a080036d1235a0800e05761c00060800119015ed880120803235000674801e0811cdb00258880427a67040024086c6b9000034800a,
  0x4638a8000c0800059165c60804a8da60c005e01c8300090d675b001b008056b1001b9080440828115000068817805407800200812f9100011880d0080055101e8888060080017b0a3668804e080125344eadc804408040670035d48034080031d00b28c80980312ac00c60802d65004af08436080650b01476c8036100000dd0e31880141c6130001208076b500f9d4801208000bf03ea08c03008001c9009b98806a084144d0000848018080cc1d000e04808c04582c0006033be0003a080016102340c803c09de48d00000c80080805b79000adc810c081244500024c804a0bfca8008e080a3d50006fc80060800a8b0467d0805c0800e1701ed88806c01f7c001a8080174100ec10839608002f9027c3c84b60800a7b020118801808714d9000048803202f5cc0058080074502682c80020443f0001c08c6095000078802c01ab0000120801b8300253c800c0800d2d05d24480400993e4700002480960800241015cd8805c,
  0x14a67000363a283c003a067110004e0819817000c3c800608032150016988036950ff4000e08004eb00c860801e047b64000a0801229002070804e15cd2c001208001cf041bb0803c08006cd003528802a1a7cb4017c08006bb0191cc80ee0800bc300b2b083600808a19000330802028def00094063408004e08000c5c8d804803002c79c01820b163800360230a4001e0800eb900fca080221bd38c012e0809073005800800a08000fb1b423c804a1d5c58005408477910001d0801c080d5970035e880e60d57dc009008002bd06e2cc8006483c8000300800647002de082a00bda60000c035b5800f00800679098248815c08001df08001fd058611001c080096b008da8801e125c1c0056048d100010737850001e503cdc0048080115f09201c803cbe752c00300302dc00200805a0d000314800c08097d9003e0c804c6a9d340012,
  0x80049302d81880e2080188f00d1dc80ae093a7a7000018801e08007570106d4804a0b35ff3000008811a0829ebb000164813e0803e09015848803407c950002c05c0d80028245808006e379e64018c080061f002eb4803a4eea600008a1f090001608002d737cfa4800c08312790008f4800e,
]

theorem S0 : RSFrame.seg 52999878000000 52999878997856 0x410400000110500114000114100000414410014410104104000000111045010004545400554004450404511051440455050551454101051450411541515450411551551115555554451555510451554511554410545155510411510455414455554551555054555455555551554555555511515515551415555551155455451511551554555554515554554514545554555555555555555455455551554515555555515555515555555555555115555454554555555455554555555514455555511555554555515555555551555554555554555455555515555555554555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999877991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999878000000 52999879000000 52999878997856 0x410400000110500114000114100000414410014410104104000000111045010004545400554004450404511051440455050551454101051450411541515450411551551115555554451555510451554511554410545155510411510455414455554551555054555455555551554555555511515515551415555551155455451511551554555554515554554514545554555555555555555455455551554515555555515555515555555555555115555454554555555455554555555514455555511555554555515555555551555554555554555455555515555555554555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999878 * 1000000 ≤ n → n < 52999879 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999878000000 52999877991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999878 <= b) (hhi : b < 52999879) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999878 52999879 RSData.cov b hb hlo hhi
