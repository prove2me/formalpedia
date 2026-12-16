-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999840
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:46.261352+00:00
-- url     : https://prove2.me/submissions/0c4685fc-00b1-4b54-88ed-d78f2c7e9452

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999840. Every even n in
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
  0x6670b00002031f1c00120810805002fa8800c1169b00030081e661000cd0813e4481740042080ce0b0002f0803a080038b0f131480020836a9f0000f8801c0803b1101f8c0800c032538003807cc18006c0f34600088080296f00fcf0804a1373d4001e0d7300013804c630006c11b9b80072088274500001c82100801f510007e486060805c75000598804ec2d22400460801279043f80802a0ca6a40024085a713000054800607dbc80060073fc8007208013d90046d4804a0246a0000408000fb080013d2be799006008013ff0045a880060805413000cb48006038f400008080180700143080240800c950d7008802249293c002a0800727b1a170801e0802bcd000c6c802a08000df03ec408032081ba19000674800c0800ae50c7edc802202208000140800239016a98800408003970686d0801a1c9654001e248aa000060805b3d007b4c804008049d3009744962e,
  0x80ed37000d80803c0800f295696e88090dd31d800742add00004031548000020800133080067900cf7d00188d60ec0018080fa6d005fa4806003bc84000a0801bbf09c2588056026bac001c0802f75068a0c81405a5a4c04200804511040d7480d60f6198032616fd840040686e5c00300804ab10008ac800e080044500691080780800e7d0173c0801c08d1f090000188012081a69f0014dc800c08079cf00e8a48042082b69f0004c88020044048009602cfec008408019790109fc803409e47ad00000c81280801d7b18d79c8090080ee810006148046080219500c4b0804208003d776f6ec8066080028d01212080260801733090c04803601f4980022080057701088480aa02f110000a062ba400380c98bc007c080022d00d98c80f0080665b00087c83c608006a103ccd8805474904000d4080090503e28880d0599b98001a080013d736dbc801851ac1c010608000ad069ca8803c,
  0xcb738002a06eb54000c0d1cb4002e0f9630007e516a1400a407d70400360802c23034e80802e28df94001a3eef10003a08000950827dc80608df7ec000208014a1006388800a08001a502268c80c608479650003a883860800d8b003304804603408000302b49a0010a031fac00c608004190cdb80813249f5bc026e0801d4b014640805008073e50006e080400802a2f000a2080127335240048080c2cf001d64800608000430800679050be1000c08005c900a7e8800c08006110e34f0800608030e5018d44800e831a88007808177010017688060080213501f5b8804e13c67c000c0800959202f24826408002bd2c0ce4847202a198001e080215b0fef4c804a0212d800d22c3c54000499f21c000c21339c000808007511921b4805e08008275d2ec880780812a630001388014080143304c88080240815bdb001af88042029614003c080102b00d9f4805e,
  0x801c8d0046f88068081dcb900009880ca0800d01012d2c800248c02000ee081f0f100065480a803cc9c000c08001e700945c80020bed380010058b78002008083cb01164880521818e400020805b490139108010080232f027ab0809808004e108005a7005f81002a08050ef0050448078187cb4007203015800b40805d0b0006d08060097e80b0000108006080021d0800293025f1d01182281d40246080009502710880780c78d8009c08000c70138c0837e484b9c008a08002871fd79080f01b07b000446690e800661b3104004608000c108002a101a311014c03f87800420801537004d2c80060801f910093c88028080264b004cf8803201f63400220809535000570802a08001bb08001d304b385003208026f50139488018080274d087508805a02a26c00300800175024f348030080a05700aba480223ecdf0000e4ff544011401be0c0012080011908001cf011ab901923300ec009413569c0182,
  0x2982c0004810dd30000e0329a40094131f4c007aa8704802b20208f4005808001f300d70480240803d2d01920c80840845f1700003c803208061130009b080400802275001c5080b008007c300c2b0807208002e7030074802e080f1fd000c30803c01d3580048080b80f00454880240bba40007e08000df40484480240ecc3400b40800fbb32cbd48014080046900b0cc800a047298001e16cf7400e407b6e4001407c5bc001608008dda6338080840e2e480084115bf00158b00d400084094ec0f00002880520800f5333f21c800c02a0fc002c0800a610241fc80520800b2300d20080480808e69000270804e080d84d0039e480e408006fd06998480d819f50c0006086b8f70000f0802c07cf2800220804c79003984811c4020ec001208000d3080039702d989000a04322400781cad5400180845f3100005484200800047078b7c807ad401500034,
  0x8004490625f8800e08c0c9500002c818608000fb010760801c080019101d538800208003cb009d0c8034070a4c004e080017f0455a0800608acddd000024802c4316d4004c0808da700129c806e0aa49801bc4b02500076339b04000c08024f500087c83e00801fd300f574807811714c0018083c355000044806a0802b270b3b08801255c5fc005008070c7002354800c0800dd300310c804c0800089104064800e081e833000088800a14aa5c004213c9500012540594003819456c004c0800565004d94801208006df014a6081040260a8001e0f3e5c005e0806b95001620809c01b018017c080224b0245b080400802309004ad080380c374000340800a130052f8804a97ae34016e0831a0f0002088040080051701b43880120241d4005a080153d05fa90809e080067900620c817a036e60001e5a41fc00b86b321400260319480022088a0470001148072,
  0x283c7c00900247c400340800527008f0480140805fe30004f480281390440074080a31f0002bc802232e5a8005034a2b8009a201834007808003d10686f48038230f5c027c0802b8d00062c813e081273300013082760857f5500013c81c208003f5004fa080c0047720000ad5f264002620f200002808008590e6970801e0800af35f6cc48042084170b000210802439e298003271fcb400040800a81025e2480240f0384013808297bf0003b48078080034700711c8026080166f0494a8800c047390006408d2e6b000018801ac14da400100800557003aa480420800425027150815ea78dfc009608000fb08001c11201d90064080386f00276080026fcbb4039629b3f0028e08023c9026f2480cc0800f7f005bfc802801c22401b808005d103bcd4800608066e300ead080404020f000060802cdb0064a4801e097a8b1000018800608002951a6094802a10000e50223988060,
  0x1d6ee40012080016f080db880660806997000aac80be7669e0011636787400e8080307d00fcb486420816bcd000120800806ce50006c080023b00a528800a08001d3034ddc800e5d840800300800a8b02a0b8803408002dd4e900080240800647176cb8803c080bae300564080140830ed1000848809a08019a3003b04802c067f6c004608020c5078300801a0bdb24003c44a754001cab210c00960830af300045080080523a000187712b0004c08074a7000258804404ab1000185728a0000c080125300515881023623b4003a08000a76649508062080183b107e6483d60b05e00020c06ce0045408019810071e880b40848d3f0002d0802c1d357800b21e11c4002008016cf085d8c800a0801675075600801a080161300c454803c01d1140022080033b161e508032080815f0014bc801c07b21c00380801bd7000c74806a0c15f00024080019908008bf00b7490062,
  0x66aa04002408000f103c03c801e0800a810ae498802005b17800a60802e93000ccc82be0800c2f009240800c081c5df0000a880063ee32c000e0800e95003d00800c0802c770405f8800a7fc3d4003002e35c003808036cd0126948190080006d08002d709c54d0054080048b01cc5c80442a637c00de080024100a088805808006df0024188080080b8a5000da8802e080222b01e414804e0800a57004d708042080107300abe4807408008c3002204806c08006d9c61fac80883f099c0014080110536e824802e05ff5800380b8768003a080025110cbcc801aae12a006d0080cf65002040802a08004435133e480a8080db430076148020080004f08000f157da3d004604623000300b59b000066564b4002c08014cb0752cc80a008002ef0f9a1480c87007a4000a0cff78000c02c3d000260800a81060844807e080391d00153880280800f532abaa8801a08008dd00ace48022065e8000b4039df80026,
  0x80310900512480081bc0dc01020802e97005500802a0800c5b010ab480580801a21230c94801208103e10027a8800219b1e4000c1fb6a400762a2f1000261fcae4002e054018007e0818fc1001cd4803e080c7bd001d9080940480a8004a0807a1500923c80300801aad06e96c818408019c7002f1c80c00805345000eac81dc0b38b4013801bea4008e01ef18008a0800b150492b4802001ec040012080719501dc9080160857ac0026981638000c1df8c000a208007db9b4c5c802808041330003cc82300816fd90013e481c805d9bc0016026550008c0802345116918801c08003293cf3c08050133760000a08001330362f48012072fa800960268bc00380909f4020408017f5004d6c81680816ed900010481f8080bab500500c800a08dc30006c0964b57000018800c08016c3001c80804a08093970057d4800408016090172ec8006083beab0000488006,
  0x8006170bddb0804e08ee5400440800b655fbfc48130123e340020080a6d50021f4802808304c70000848032174118000408003cb10e2108056080405d00095c804293a4e003880802417022110802412b9e8002c02fe30006a04a844004e080033d346c80802c0805855000e688030080715f00039880d60a761c004408067c1008ddc814806039c006ea311c801a4d9b020019e0f7e3400281b74640014080013906c08c801805135c002e080080f08a420800e0e9a040016546ac8002a083ceef0002dc80740804b3b02bb04800a0801ca5003168807e0c6b0400182665d4001a082e8fd000068803a12b0ac00f608004a9156858800c39d230009e080133701282480480235b401300807d09004a7c8044858ba402bc0408cc02d2065de001a808001c908005f30119d1001eba2cf4000e0802bfd0b6a28801008000c508003fd0536290042,
  0xab5458000a0800e090834fc805608020330225c880103a9e4800a80802051000df8801ac06cbc00a208020770fe60080540807f33001408803a080316d00165c8012c1944000a408005930027f8806008006bb42588880400807e2b00031881860465e4004e080042d2e8b70816808004bd0462c0801a399844009c1aef6c0012082292d000d3081ea392f1c014c08169a500046c8040083b63b00039c802005425400341bc62401460813bb300061080061244b400040804c2d00b1848018082180300006c8006080046300b940802cb266e8010208092210004c48004080033d1ea9bc824e0f8440009a0803f5f00075c800c08005f323cae4809008045c7006a4481da04f320005008110c5000200800c0800851008ea8806c08017a5085c90800c12a048001e5499bc000a17f3b800620602e4005208000b34a574080b608003f16fc704810602a01802f60844f090000bc8046,
  0xaef778002217601c007e08010690036a8804208030a300249c801e0800e7d001908802608913c900001c848a06faf8001a0f52e4002815a02c006c4ed67400060840d59000180804e8a82bc0050c5a37c006c0800599004e5c8022080079f0024a880361455e40066080010d0b9730806615431401280651340112082ab53000450802655e1dc009a18b0d0001a080057700aa14803a1302a800321353dc00ca6f6b700048080262700330080d802f190002054475000120816e0500041c80360812ed1000b80802e08015b5019ac480d208004d5400f8080740c45f8035203ae3c01bc080016102d804814c100008901ca0c801e080cc1900011880341995c000500d3fa0005a080cb3b00066480840816ff90001848030202c34000a08002652155b0808c74ffa8019c03492000323ff1f4006a08010870037c88020,
  0x6b2f8001208002d70a722c80600800f472a6bac801808003d1080044500ef35008c0800a1f008b3c804208010f100b858802208001f30696fc8038082d133000494800a082a82900009081b80a5bc003ea0800d871261b4818608017b9002da0801604c704000c080038f007b3c80083a9d2c001c081421f00012c812005739c0042676d10000e0800049080018509a8a5001885927c003a0282300032080880300b414803c0802bf9010a2c80840800dbd007a5c816608001bb0286e0802c0ac8aab000008802e080052f00a6a4800853f1340046086cef5000210801881546000241d5c08003cd162e0005c08001cf01137880d6080341b05f3f481320801ddb0093a8822e1ea98c001a08b888001c19dd300014080158300d4c8812008007bb010478801e021d0400b8080138712c4bc80ce0ba4a0017a033ebc00c01d5b6400580800125380eec810410ed6400540800fa10018348042,
  0x7ceec000464e7cec01dc1c51c4017a0384580004080065b284b80800808d84f700005080280858ad10001e080980832a49000070804608bd87d0000548012080010101dc40800e6076dc00400801a0506ad0480a2059a60005a0807d4d0128048036081cc5100024080ba0594fc002608008e114a980807208006df003a9c808214b668006e08008bf00200c84a4c714c401c208003fd1035b0802866de600054080588d00fa988006080438d00201c80a208003730347e88030080095f08d108801e2c040c00120800ffb05b548809c080150b002e5080240801e1300a8488030080080f1f2018801a0809151001a3c803aade3e0004e04d904002604d1b800520e6d0c0002047cf0003a0802fb309b85c800809d6b4000608015c504da4080a608001154d10fc80180be86c000658cde800621ae3240006080091d0dcef8800a089f25d000024803c08075d9005d9c805a,
  0x820e0d000ce483de4da030002002da900028080035500a080801ecb2dc40006021168001a03781c0018222b5c00d807c154001e8bf388006008079d50010b8803c172690001213e224000c08007e12f3924800c04648c0064585fcc002a08040eb001440806c080004f1efc18830c08c029b00003081ca03857c003608011d1033110804008e8a95000030801ea51a1c0002632f90000c080041b0108e88058080152b001c98800208009c7290e94802a0810d0004eacd134003c73f784000a08006cd01f0c880420800c0b001854801e0803b7100571880f208085870003348052080006108000a335d001009808005650216d08172083514d000324802605af2000e20989f1900000c807408001e7d5b4bc801c08008332cc6f480bc430c4c00f0080263b0740a480dc0800f5b00198c8030080bbb1006c6c807a0cb54800160944659000024801208000890f35e880a4,
  0x1389d40018a62e24001209422800121f90c400886265d400260356c8002a0a67240090c1402c000c0b32540022080017b046638801a0800b7b0eef848036173348002808866450000d8827016aa18005c0800b1b7b1d8080280801c270008708008050c20000c08003350b9848805408008ef006be080d80800d210179308054027aa8000609874c0018cdecdc012618ab8000282fb410027808023090035c08064046578006808825801120801f67001164809208335650008e08114080263f05c008801617d9cc003c080006b02aec4800608037070018188020449738005ab8ea34011a08002e3027ca0810c08000e52b0458806c0ea630005001e6500036080014b6af24480ac080032956543480601dd954017c0807e6b0003d480521cca70002408014b1045cd8803c119190000e3e6efc0184,
  0x85014700015480700804b85001d648006029aa8002008011c50b4898803408003e501fda0801e082c8190002c480b4a76de40038234974002208007130f78a8800c08000e301029080900800cb53bc850802a055f8c006209bdc5b0000088070080d943002c8880a808034af00c618808416da00008007e10001ce0be94c003c080031304e64c8108040acc008208000658d1b78800e04e1b4000a5548c8003607ff7400060250b0000e08004194f624c800a08000710800305052b01001208000ef2506d4802c02a7e4008208015c100108080540cf108006608002658a99cc803c0806811001284800e01ce980024080037700d7f0808208009a90c1764808a082fac70005e880542ecb30016808291d9000060826a080413b010a7c802013b66400a608001b13b1fc085c4080842300031880080801f9d026fa8800c096f6e7000010802e214ddc001e0800b29192eb8800c28e660001a,
  0x5da7d00056026d5c00360b6b0ed000008800608028df0021dc80180824cc001c0aa85c0186081c4a7000168804e0808a4100054c81081224fc03cc16f64400180875d81000114805c080116341fc6c805a597928002a080f377004b34800c082384f000184800608262630000a080120800097033664807208221ef0001e8800c8b6d0003d008002e7012a2080080800c953b11d08054088fae9000058802808007c3235d88809808b7ee70000388018080163903aa0880640219f0002a080119b03cb048012080010f31bb58802c065b60008408008210086a88030081745500015880460c6d44004894cbe4006c08033a307644c802005a5cc0348080af750091c48018081374b00047c8132080ef2f005ae0803a0801b6b035814802a080684d00478880963393b4004a0800e2700b948802808097eb0060d8808c0801c55000a90819e02d9f402760808861002458802808061c7006498806008005b30129788002,
  0x8009550137a0800e082d4ff0000ac8016080252701c3f8803803f09800120f84640048080dff1002954803408011150023048002058558004c08002f500f0f080541974480012080048b11e13480421ae4a0003e78d91c007003f15c002a02e0b000080808f53001ee0801c080245f08f7788014083af67000140802a080881b0018ac82ce0800a8b01a8b0804e080079d00360c8006dc1538007e08003ad0089948008879194000a0827e8000c08036530039308050080c96b00023080c00803b03004bd084a80805a13005b80807808005bf114690800e429ff4003482d3f40008030d34002a028528000408b4a0001a0805461016094804e0810b7900079080ac7e6eb8003208004d5028ba480540cab50d000004806c080183b01ae9c80a005ad7400420284d001fa08220df00090480d208001df29b168805e0811fb3000f6c8002080033b01b2d8800a08011a5025bfc802a,
  0x8026d500a7f4800e68f908002a0d7b04005412098c0028d0bce400920802e6f003ef8802208001bb037be480961291f8001404db10006404b22800320803707040e4c800a0800683013a70803016a730001a08000a703add4801808003f109232c801c13ff74009e0879b4100003881f8091978019608002592689bc8194082c8ed0001c4844a08003e55c4680802808004499ba4b08086a942840010080059f09a7048036080015b080018501ed6900301e19f8000809968800583a4bc80002c4a84c00900b4af4002e080079f792f48803c0800773751980801e08035bf0006548078080823100d32c8018080080f7be07c8012080017f08002770a2001000812bdd0000c080006b0800097843dd9000c082899f000c4080b8080015d2dacb0801a080df1f00349c801808046130029fc800411ccac003e08483b500008880040f0c600038bf9fb003660801bd900e2c483c00824f7f0006948202,
  0x80e0b70030cc804201f6f8009e080038f018ea4801e08042e300a270802a12a35400220808ab500e2988008260e88004c08fc100024bbaec8005008000a7771e68801c02c8b000c6080055709da1c83d208008ddd9ed208410bd2e40001021c3600038090470001208019db00281c801e66fb3000e808007ed019c80800e08016ed00154c8076080013701ba68801409785000340800251054888803c084d11700021080360804505006f24800c0404ac000206d9d8001008008f5029a48800e03f5a400c6080366d001ae080a206271c01720800d8b0011e8802008071cb002e58806c05c36001a20800b1b645b048474080b65f0052bc8096b2bdf800660a931400085de51c000c08e452100005c802e080cfc5000228804208003b905fa24809608021c702560880565b7ad40036093bec3000010802265bfd40014080a4570016b480840800dd5038f548004,
  0x803b9b0691288016080145900189c800c0806f6500075c803c3923ac001a0801a930018b8804208047bf031d1480ba9f7db004120809f2f00017482ae23cb300016080069d009bdc802a0805df10003f0807489d6e8005209cc0c00186e50a4001417bd740022081618000e06ea940016080098900cd8080c215f544007808001070a2334801013c3a400067ba3e0001e01ec6c0054054414001a32331800841040c00042c194e4002a97ac98016c0807ed300741080140801ce104d3d8801208034630011cc804e0801c8d0764f88022080975100419480380f36740046080003d0800049c9ad89006e080b2b7000604801e08167410001908622123f54014c0845e5d00016c803008006654a4e4480ee0801b7f18dd8880360802c5700069c802408011ab000d14803e08000e508001f7029799008409ef80002425cdd8004808004cd01db78801c08003fb1889108042,
  0x800cb5069dc8807e0800acfb01eac811c0800c9d2146b481f6080e4230010c8800808f4980082a16b14001208000c50ac1708048080160700b0a080260838c770000dc80b4080092b8f10c48096031d80005e080b62f00363c801a02d730004604b03c0018080007f030954806208fe9000a608017cb00192c818c0901440056062c0000340817c80014032750002808001190296a08006083ff59000084800208017b3015c70801e08000ad080030101fd25002808024f50048e4800e1ca1e800900822a870001e8802a028eec0052060b70027c080038f006a3881b2081117300475c814894b90c000c0832a2900015c804e237030002a331014009c08005090055bc8032080006503af4080720cf77c001001d76c001408077d500d16c8066080728028208008e92d5eb480240800c8900211c802a08008410025a880300800d210034d88022092ee1f000024800603fe880050,
  0xa50240006dd8f68000808277eb0000e880342e1d900014081c7b10000f88030350e8800a239776c00b80801c130027b480c8080160f0028ac811807ffa4000e080904300045880420801541009eb4800602e2f801200dedd801ec0800fa1002ff0801804ae40002e08019b11b258c803c08024fb0c921c80120800c1138fe98804e080e14f003714807816b2dc004808072a30033848050080aca900022482be4cc9f0021c080569b020d8880ba2112040022080b6ed00036080120800e2f0040448066dbc8d000620801cc902ea24803a08002e38d8f8880120c3f6c00860800d0f5d6ba880245b89800042080006113bde48082080521f00a4288044080156704235080581d13c0004e083639d0000548084080033d131ba4805a55804800e41e8220007a08cf5450000648016b3d180003c085bb79000048807e6ef1e40084155cac006e0683f80070,
  0x81116d000240800608044ad002d54803c080118d001014800e080b91d004de080520803b7b00ee1480601201ec022408010f30921d4802a0308e0001c080028103eef8802a081ef290000b4801208003ad02a27080b4080082757e0e8814c080004333e69080845d401801380a13f803fc03748000220800b6f0018cc804a1996e80052082740d0007148024080011b046e9c80120808c470005b8801812d308008401c9e00006080009d080011913688500263e9c080088c250f8007208015cd043be4802a394a4000200800a57045f8080343d2b58007408007e10027b0808208000df01863c801237a2c80072080730d0003e4807e08000d3248028802c08001910306d0805a03ec84000c0236b40006080188f002b48801c0800b2d0150c080d82cd9f0039c0da6e800c0080371b0018d8803208003592dc9048016080009762c748832c08006470d8190801c30f708001a0800f0b1ad9648028,
  0x27368009408001c13e3c7080620808e250019b4805a7724c8002a1c72fc00280800c6d0d65548084080874700bf1c802408001c97fe504801e080067f0062e8803ca5e790002608001610800481021fbd006029410c0006084d2cd0002a8802208004c70226a480620f26b0002a080076d02ae0c80240803a400b80801ab900aeb480380b6b84010c0861879000054806008013eb03de2484e00801e4f000f6c80f20800a6712a118814e0999fe500000c8158584c8c00b208011ab047b088008080010701dae8802a09f95c000a08055ed003cf080023d67140028081fc3300018c800602301000500c87100036086366d00003480160808bbb00c768803208015c101f48480060800821007be881260801231002794802808026dd094e24801e084d4cd00027080680808ee700326082be065a0402e8082fce1000674803689e9d80048397178002208008e904917c8024037794003608002ab0732608030,
  0x280c8012e1af2f400a04b4584005a080e7df000978807a08000ef0800443015d3d04de080033d00ade8800e909b2c006c0806f1700023c802a08022e5002b60805e0802197001aac800e08006a3002248802808029f300226880441281d000b20a8dec0002100006b35fb88805a08003df0099d482e64f3cc80044080185513ba0080223629f4001804785c002408093dd000594801e08003fb3377588032080413b000634804c40590c012e0802033002650825e89ac0402f8076a0400242416ec001a0388d80082081002b0001a48068082b4e300005c807e035048009408c5b000143a6c480004080109d3740a080480800bf5002250801408001011ba318800a0250ec0062781330000c080031d37aa58802e0801ec1022164803208095350001b880a0082757d000168800e8281b401780804919022f74802a83680804344e35b0033408022a3006dc88038,
  0xa7e3a100000c802a1baff8005a0823fd1000fb4816208003ad00cf60815c08000a30482b883fc02a1b000aa13c4ec000608e1d9f000010802433da78004e080f7550032d4804c080389900108c802a080002908004e1120481002c0a826800280802173090f48801a081a099000104804808079ff0002d48030080d1b10055b4805a080fc4f000a00800a0856d3100003c808608009d900d2e080b80800d1f063cf0806e08875b100001c8022080064700603080ec0800bb7029188817808016151900f8805408000e50146a0802008005ab03502080ae0cc2df3000004804c080224f00d32c808608020c50f4760801c0811ccb00139882d208001150133dc820eb8bca8007a01e0d4006a080010108001250d91a10014366868001608017f5000ce4801e020fd0000e01cb14004608007792807e880260db734010c08003ad1160ac802a080004f0800083032671002408000970800337054af900020806b230002bc812c08003350460b48018081e21b00034c807c08000bf01bf3c80de,
  0x2640801b07d229800d06916f8001225389c000206847000d008004eb00891080240808d5b011028806e08061570011a480407008cc00360800abd0496e0800cc22908003c02cbb000f0082b3070002708018080018d059b80803608002395b6d7c80480800641040b6c802cd58614001808a9bd90000c48060080008b08000970266e5009a08019b51ac5088134080026500c62082b0080002f0800119482ac1004a1c193c00f052f7bc013e084da3100005080de390434019808005090bb6ac8054080125300271c801e139280004008030d1002400807233e964001e08b2600096233f040030149b8c0126098a78000e08006a30086b4804008006550092948002377ba8005e276b64002a0c48d8007229cf94005a07df400018080021dd70a30801a01ff6c0208080232f017664803608001990b66a080147672d8002a2027cc001c,
  0x80078b06337480060800a67008c2080460803d1f00978c80063b34a80024080005304308080780800d3d0082508098167b6000fc080150b003038831c0e6190009e0b9764002a0cb7a0008a0e9c0c00100800175080023900ea3d00500bf00c003a0802f2707e078800c08017b3000fc080443ee7a800280862c802b808014e3002e0881c405de30002a08002f500b3d480061456d000101532d00096c4f5fc003851a1bc00224239f000180800f0b089be0805409fa58d00001880c6d7add4006c080152b0a752c82de2cc0d8007808000a713e2f8802808e5bb5000018802002e148000408003290db3f0800c080010f080043f010f69000e0e3534011408225eb0010f4808a0da620001e080080f017cbc8052080020b007bc0803c080006b0800281058189007214c6f4019408009ef46917480dcc5f58c022a087790002408007db31272880e2097f71100000c8056,
  0xb17ec4003c080ac9d00052480c408004d506201c8054080925700492c804adc3100003a03b31c0032080648d0128688048b18d08002a10cea400fa080139d004ad0804add2e5c005e080002b080024169a80100380800e5d0d9e7080520800de500102c80fc9cc48c00444d600c00340800f31005a54800c02312402ee740d9002d007e1b0006c083cad50001f880c61f6c74005410dc94004e74bde8005c0818e030000d08006080217d107b4c80480804549001c3c8012080015b06685080780800b6f019d20807816df50001808015b5009140804208006f12642ec8016085526b000090801408003fd080092300464900301374280052bb122c005026abcc00060800161d51fa88040045408002608116030002e482700800bb7009194802e080007f0591f084bc966708000c3479a0002c080834100554880220804613022ee48014080064d0351dc807019a07c0008,
  0x20c0c027c0bb01c00400849840008080538701943c80280824a2d00018c80302103540012080473500d1588036080157f0591e4803c080170f03f0b4801a08013693dbaf080420bad3c000a0800b8d463998803601a31c000e1f9cf0000a0802a2f0016a4803c0826d4004e08000c508006fd027c19005a098814003008434d500011480146c8bdc00160cd8c0004e080106900a9bc800c0817eff00012c80080800e7d00140c8070080063d00ed6c805406024c003c080017b080062f00c1450012080026b03bb3881740801693014fd0827008001850800463017551004a03d2bc001e080011b080019100fac1000c080e4d3000598805808002091b13f8802a02726404b6195bb80026028cac001015510c00681c6ec4005a080b69f0013b8801e0800f290014e4803c08337a900007480060800ce5417f288024081b18d00014080340800af1018a6880667658ac001e43ba500008080006119a4408042,
  0x1c12800a4961930001008002cf00cc30808c0802065000e48802a08000532675b4803c08135f5000974805443606c001208002092443a0808e0801f0100977480b007f81403181cf27c002e080026506c768806e6a9a2c00100b1d5c005a081387f000108807208011d1000cfc818819576c014a080856d0006e0808a08009590dd90c8052080015d0c0648802a0a8744001e080de410004c8804202562c005008152c900022c800405f964009c0824cc1000264818205615000780804a0f012680822c716538012660ebd400e61393f001300800a6100fc9080ea04e3fc007419b85c007e080285d001648803a442c140056080033708003470079e9000a5de6dc003208002870e1c2080402097600006096476d00000c803c61967400020802fb302b13881443d03d001c808002bd00c1c080221ee6340006c2a15000141720280432,
  0x699a08010e08000e904f0a48362100006d0dfa78805a0802cff0829848012034b100028080ebed00084080ba020a3c000c100000708001158ab9ad0048080f977001e9c8104080986b004b048030080d8cd005a8c8012225e38000c0800347008480803428036800140801d2104ea9080340828a390003a8804ed51b84006608001a5027de08038080040f037a50801c0800ef918ca988056081d219001b6480b4080004908000bf06a1d501261cbe1800100cadb80078942a08008c080c4cf00013080ae502bf40208829bcc00180800f170439d4801a080263f0108a0805a025c1c050e080110504bed080660801d7b0045e4800606bb98004e1faafc009008008a500606c80027f0598004609461ef00000c804204eb8800121c29cc003e0954927000028805a0800d79225bb4803a0800f5902c5e080240800e2f01d298801408054110015b0800608db47b000014801e035a9800340800ce30408c08024,
  0x30550002a080158f0277848022096687f000018802c3f06a000340801f1b000888806e01ccac0006080179b0214d0803005917000700801c550b15d08008047d40005208002770847ec8066180000b14b0b0801202db7c006608079930002a0801e15267c00b4080001fc0bfc4c14608008bd002b9081121de08c008005f99c00a802bef4000c080170910c96c801289fc00001824a3d000160800617158b2c80540c0bf4002a08001915150b8824202578c002e08aeb9f0000a8809009a2d0f00001881b005a25801c201e38400e00800e3b52825c8040a4bd7c003c0805a2f00d08c807408de7ff00002c807608028490035b8804e08e5e401f408005ab8df20c800c080050b07d83c802a08002952862c880426970e4004827e834003c374aac002e09792000380803457012190800a08002ab005acc804e4cf8c001dc0306f800a0,
  0x35037c000c0802b3102b68c80b00800337035adc8066083a35700005080beaf26fc003c08010f10132cc81520e075800284f3d58009808ecfbf0000288084082452d00043080c4080c29f00094880ecc196d0028658488c0014080a52900044c812c5b26c400b808006853f95c48006087421f00007880080807e910186388088081692b00049880e4080f0010004808002060fbc003608006470d0310800a080101f002ba4802a08001cf080037103e239005408007cf05d300803008000e9214ce0801a0803413000f2c802a46e178000a0800337006dec80126ace6000140225f800541495d0007e08003130114dc81500dc00c021a0846633000240852e0bea7c0048031bb400187675ec005a080020b08005290087910024100000ba116488008080ff801300808687000498802608026050066bc8012673318000c9a78100102080146f0209fc80540570f4001c0802923004c2c803e,
  0x8018d11fc1b0801803508000040802d4d00e7d8801a0d5b6c004e027148001c2a0d50003008004254f5810801a080129731cfdc801c080078d0053c4804208000a705f8e0804a080d9450002cc801e08083ff00973080760800d8502f88c801808001c1011484806c01e9540104434dac0046094b18022208004bd00633c802a08082150017708546353bbc00020437e000280803a15008e508042080085dd00e84801a078b48000a05cba400062ca1c800680802da9021158804e0986ec00100802a7302577c80fe23527000480634a00018022eb0002a0405c400482eb58400780b33540042039638002408000e3080016110a3f100220d76dc00ec085739700025c80c60806c5b01af08801c0803eb90188d0808a08009070923ac82d201ba58001c080017f01a4c08060081456f000300815e0672740046080a3a500e5988038080186700c238800a,
  0x8849b50000ec81d84e44f4000e080013721b88880127142d4001ea32968001c080004f06ae0080687bc8f000b4050428000a05159400182b68fc00180800b2300e874805a08003d700dda0800c0804fa90014e8804e08014450184448084081954002c080014b01d03c8036080076d9c7d20806002d3a004fc08461750000d8804e0819dc900032483960801da501a220801408003975337e8801e119e64000c08017cb04eff480060387280010082ec6f0007988038090f02d000028803008003a900fe78802e080a11100d644800e3c16f0006055e430001e0be084001e0802e7f033e48803c38f200001c0810cff000138803e2fcb4c002e28df7000ea08001b727462c803008090df0018fc805a06f7c800d80801b3b0079f8804a020be4001208065390033e081120800c83070f1481fa0494f8023408183a90001a08252080ba0700038c805e08038e10015c08008,
  0x82726f000174803208003fb010228805408210df000940801e080021d036d648088080079f00384c80240801b55001c5c8014080279d0053d480129f4760000a03669c001816fd34000c08bdd4f00006c80122ff52000c008000e9080017f0161a10012080036d08004bd00f8650020023ffc007e08032f3026c0080b80803e2f01e51080080801d63005080825608039af001af481d0051c4400221bf81000420800191080032b00fbad013e09322dd00003080060816ef100225c81680362c402e80e11d400620800059028780800a082edb900038480080813f070020848072a196c8005249e5c40030a3bbf40032080023901f370800c08d6e800040800a8b0b5e90802a08013af001a04800e12a5800030217b20004808833000ea08017a521047c8216092c475000010829a0800be10b240c80240807051000d3c804608013f30e4fd8806212950c00580801381003f8481f208011fb15e0d080c20804f7b0009448024,
  0x80f94f000d28807c2333d001680a8e40003203d0640028080066534f26c803663b520000808005931badf08018080172725a7e080060801afb00169480164a2de80098080010f18362880360a38ec0016139f20013a08074ab000e6c808827beec00ae15c000039c080018d6ac8a8829a080eec900096c800844b7fc0034c3a674000e26b300001608003cb291c248078081b2ed001cd480440801a5106b1c48010080b5870006fc80b00800641481ad4800c0800a638272f480301185dc01660b2c38001ebf9a84000e0801e1703fdc0801c08025930038b8800e08f707300005c81000893ce300003c80140804e5f002cec802a06b9b0003c0801459111d48800c08ce8a3000020800605d5fc00960802ce9004e98800c08004cf003d3080421d3f0c00040802beb04eb648354080082300465c823056f27c0402080c18b0001b88012881144009c11cc6c0028,
  0x80ff8f00071c801c08071c3019c74806017a66c0150080005308001010ccd45021673ec4802900822f9f0002f88030087752700005880240b9750002406254800e8089088001408068710007f08024080860f000508807c0800287029a3082b22938a400f0dda174000c01f164001e3526c8000e0897e0b000044800a2d0318001a080095f00697c8006080485b000988801e04bab4002a033b6800ac080099b0cb04080302056e0002008c187300002080228e80fc03120800acf04b048800679fcd40014903e2c000c48cbfc00660800665027fa0807e081a16b00008c806c076c4c003c08005e7a0c0048060039034003a028da0006c080118109634880da2cf9ec007208020a111f5f0843618540c0062527900002808006b91992f080b619319c001c01be4c001a0870b230000f8805801d568004208581ff00020480ce,
  0x82600900047480bc1f558c002208000c708006530160c90152080144d000f14805408096a900296c8126080043f2d93e081920248ec0016082a7ff0000908074171898002a0800529af238c80180800b937591c480422682200004193c080024080025702de1080ea6b375400360802ec3014b5080480800611009d80809608018850014dc80960807b55014e38806c02e350008c0807a9f000aa882bc0800469005040802019118000ac8657e8009608002510169d4801a352bc8000c2d7210037e1f83640022065070000c058f98000e08006d3171f8c8054021dac00f62e0558010c1313d0009e0800ac1be3214803a056e2000320e38fc006003359c001e080001d196a80801c080033b346a58809c417a50002a080a35500a08c801e081f139000780803206ad7400520919ee5000018801e08073f300228c804870032c00300aea140008,
  0x80273701f4dc804e08009fd0a1aa880b008044bd01ac78801c12e04000200802329001a80806a08010b101e47480fc08007791cfcec80060803fcd002fb88002180000d08000b511c2f5002a080357b057370802a0487dc00305af5740024080a0990021748016a22448003e101e0c004e08000e308002410cf531010807b10003c0198280014a0407740028080008b08001cf05e6a500300802635018cfc807408037a9007c048018562a9c003408001e700942c805a1c45380096080e3c90002f480122e4958006009c71fd000018800e725a5c0028080316103783c802648fbc0001801c2100040080943f006cf0800e08005090063a481c2092570013e14b39c006408005db008b74802608de23500002080be511fa400b408016330274bc801879da54005a2e7dd8004e0fa8fc0044067e14002a23f5a000b811ccd0020c149c4800cc080f2570017008166,
  0x8466f3000094808e080152900828080aa3e520400a641136000fe0805383000574819e083824b000268808408006fb19a5a0807cdbe3e80054020700001e08002c500ed0c800608009898a3eb88014092e9000400deab0005a077a8402701d01fc0008080004f14030c806cdc30240090307814005a1067c000824b69cc005608045a3002bf080060807dad00ad9c800a02d2100024dd4438001e08002a50ab144809e08019ab009950829808006ad1ab50080200800d8b005fc0802403ee1800f408021d700f5d0809c0822951000e8880a40800067080024b1b8cf1000a0805107004b0c81468b0d30013e08004690ec0ec80d2065690014a2098cc005208001cd4439288002083794003a08002590081608078080d6e10020d0804a0800ab50022b4803a01f2a8006c921b7000a8062580007a5f675c0052080022d08004cf0088990002082c3cf000a248178,
  0x22b798015c080009d08009550197d101d60800f250251d482980800c4100a9bc800e0801c090008c8809c1a9cc000060800d8700ba2c80a030af5c001213a730002a0620ac00de0809ea10005408014224c38007808003130124e8800c080944b000250800401f728017c24aa30000a07f35c003e08005cb020800800c7cc6d800960929fc000a051d6800382fe8080010080061100517880060800df362873480a408035710004b4803072f3dc010208001510613a0805a04324c001c0806c0500627c80060800da37be9e8806c0e5f5004f223e464000e079f7000a609347bb00000c800212bec000ac08003e50043c880a20811fcf0002ac82e803114c00200800259175f0c800c0801505153cec80120298d8001c0ddee0001a0802051004b34800a08fa1e10000188014080079d00607080060800d2d0eab8c802a677d50002eadc634002c,
  0x763a400a4021f040118080071f022e548198080dd8900114c8002441440000a04c1dc00e002cd5c004039f93c00260501e0001e080e521001964800c02fb5400340800db7004ee4806828e494008e4f846800cc3335a00030081a8090001808008a3ce100052570a5c003c078864033c094ee4000c33bd6c034e188178004a086afd900007c801282fc3000fc32d068002e080045503ec948060070a0400b00d26f4002a081bf2f0008a8802e08000e5020034801a36b548004e08017bf21cb848042035cf8000c06086000729cc2bc002808001b701731c80140800623016114804208000714f6a0080480337900010083c7db000570802008a990d00005080460cd1f400cc0b054400e008b131d00005c81243965ac0026080e125001078806408000890800097084a5100420800e4b014ea48012,
  0x6493c03a258235802b80803d03004258802408012df007490803a066894003e08045490258a0801606e6dc0014022ec400100802ec101205480061ce420003008007270792008006082d7250007d4802403b7fc001e080c71b000570801a080241700085c80480eee14017825ba2c00020814c8d00039880a004c518004e493bfc0036362250004408391ff0003e8800aa961f4003208f973900005080940800119030c48808408010a303f0c0800c066b880210080045d020328811a0da52c0020039cd401d4080065b06037c801e0801d2300707080d008005b313065080e00802dd3000fd08024080137b000c58805a08001f7016184802a087394b0001008064080303b0527b88056081ee89000acc8106125e80006676c3ec00122eea50008aaed434000e080089b0147e0819808068bd0063108078038540001c402168016e080083f0b9c348060,
  0x84bef90000488036080014b022f8c802a1c9c3800140802af1060f40802a068da400120809cbf00075880040800fa1046740800808007c3018890805a0e9cfc008208001bb020ef8800602a2dc00381b6ae40018087936d0000f480284ecf6c004a1c9078009c080017f080024b0798d101f808019fd00a0408262080130d00f9b4804208393130005588020086f01100011880c01affc801ea080087135ed7c80ce06fc68014e08486dd0000e4803e023c9000640f535800060802bf9003084800801cdbc00160802e0d03c5a0805a0255e4001e19b630001e0802f5707ec8480320800223091ff08016081590700026480440807295000e9c80280805d79003ffc8014427034001603754800c60810975002094801e0803d2d010b30801887d2c0001a086d495000064801e08001c900ea10800a06a7ac003204f1c800a29f430c006608011ab2922f881b60800517400dec81c8,
  0x5f7a8002633431c011208009ad0bde28802a0800e7509bf1c801a01a7200054080102500c9c88018080141b017b18802a0828e1300060480120800449726490845a080260f005bec80ec081656b001f4c804203c080004208091f30006f480660801b83001a50801205c9cc000a08027b300ee9880140803c35007f30803c08001613518f8801e2e7ffc02da08002c5022e48803e080061f1d1b8480102881140014066a5400420800649002560800414fce800a208000830d076480120800107350c10802a08008158da554803e080265300146080460a34ac002053351c001243d9f000d008010c900e01084b85f85e00046089cf4013a08002ab1867608024b4d91800040804e0b009630801218c84c00b608001cd8aa900802e2b91c40050080042d18442c809c08006650322f480b8080041904e24c80aa08024af001f58802e080293f022e6c801804e03c01320612180078,
  0x4009402ac1778b401540333fc001413aa5c0034080052705481c8032080451101d948812028dc1800e20800599141a1481acba4534001c3f878400121769d000d40800ed1104528803408025730015c0800c0800b890048d880c2045aac00547b0db4002857dd7c004261d6e8000c0d64700168080413f053ac0801828e690027208152030002e4817a0830b1700014880420fbbcc00460861d8004208002dd00a17c8054080fff1005bd4802c080060d0e7de480060d3d68000403aad000788b2c600032080033d218d3481b00d6b640210080202707b1e4804c08000950898ec801208047e100c60080081959b001720802903007ddc808a0800db706b56880720822283000b6480080825d39000e9c808e2dcd6800a283ec8c001a0af190004807e760002e6c3b4c00ae085227700004880783741180030,
  0x841657000260800c08013451f2278800c08003c78995d080e2793a7c00a21d413800962487cc00e079915c00601bc7cc01c0083b03f0000e480969f6ed0000e0801a3500613c803a0804d1b01fe00822ad668c40096080155f07b08081024626040082080045d7d0e088062080030105e8bc803c082013500058c8016091c50005a08003f193c864807e08000710308a08020164720002208000bf0eae7c801ad095f80070082e4270000a880b6080a87d00c4fc815c0804eaf000bd4813c18f144001824e874004e0808cab00a6e080963672fc01f26e883003360803c01000d5c801e035a480014080108504f880807c080242900c0d88042080009d097f2c802008260630001ac8012080080f00ffa0802a080023300ac24806c080051b0041b480660800a7b1cbb988060080082701799880241e48200030080457700fbc0800a0800745005e2c800608001390800191010aa1003c08010910765788056,
  0x80080f00877c82fa031ae0001ec57a0c0006088448d0000c88048081d1cb001c1880280d0a28001e080238301959c804e10752000180800c83002310801892dc00005a0802519004b9c800c11e464007a08bd44500004081c00800101080010f015cc1020c0229b800220800955008fdc802c081e1370018948030080ffa9001dec81ea0806fcb0007f8802a08006df0404dc800ca34c7c001e07989000140b5b29700000880229f4104004808005d512285c80360800de700190880323c069401121365c001c408018852659a88154080623b00c7b0800c08006fd003108800221847c00ba50168000760802a970023f4802c0401a4003422224c009e0800aab013a18822c08001c9072840813a01b60400460866faf0002408020040d00004e01a0b4003408000df80cd9c801e080730d003540809c0807f33000ac88072080040706f2dc800808006d300f04c806c02c5c4004e,
  0x4eba40012135f10001c72bd1800360805d170040bc80561fcb40002208018df0015b4801208bd71b000078802008005cb0b8f7880ba080271900121c809a068610008a080025f03de3c8032291c38003008016b5001e3881c208002f901ec34859208020c301a4908018027fc00038291290007e08167d7000e9c808a0800977002d408064080006b080014b022f69001405155000160809787004a4c80300cd9a400180800a2100a9a480b4080a0c9002d0c80320816c8700021880240800acf7d5b8080100800a9f04c020801a08004eb096c448018080b56700196c802e08008f9040ce0807201aafc00080800c9d97be6c800a08001a30b33b88014545570002808003fd00426080f8c661f000520800db70307bc82f00801597002824806c08067510059e48010086a84001a08001375a1780800a0800287441f548006080c9cb00096080020801b65010e44802e0801433027f0080e00800209027040802409ae680252,
  0x20294009a563fb800140800d550e5f908048b964a00130405000006001b6c000f2083e14700005c81060800a390519908014428cd802b008188c300103880383a3718009a26a1bc0020080f0c500014c801229954001f60883fab0000cc81d0b3c2c400f0845494007c080007f027d8c801a0827e410008a8800c20a0d00016080021db411dc8042450a20003c80f83801081a5cf80048080009d08002a1071569004e080368b01095c800608009adb195a0800e0803be30007f4800a080003b08dd50805606ea7c001807b88c004808001af10972480060802ba5000fc88154081b059000e108612095533b00000c826a03d998001e07ae740014080024101004c8060080086908272c802405126c0004080be9f00057c8020162d6c000a08003cb0728d0800e08214e50012f4801e0804f09000358803014952800780800e35077ae8800608006d900836c8054,
  0x9a1aa5000010807e88789c02640801855029be480a001ae8c00cc34b51c02c00fa90c00f40801471026574803c0800e9b007494800621f588000c13a1f00020080007f080062b030351000c0eb568002e08003c70092f4814c82d02c01b6080109d0031d8805408025190249b0801808005d54884808028080051739c27080240800f590b0b6880420542f4003c080057734425c80540800e870011f48044073f0c0336080824500f79082ec080121d006ac8802408005290196508024096e00d0000188042aa8a3400200800e171c38bc806608001a33a51b8801008000ad0faa288048080153d068a18801a03344c00362d9b08000608632ff00003480ac1b9b1c003c0d43dc00120394c8009c024990003c08004c1050f5880328a999402b802ef7c00ca0431d000f808021d702a80080361076a4006ad2294000300802501054ae08048080046903c0f080c2,
  0x16036c0066088f1001960800eb7031614812e8b0ef800060d8c04003c037cac0016080040f15f4c880300fc408000c07c920002605822c0034081e38f000294808c02680400122263d00064080341300c078802c0fbfb0002a08006490138c4801808002bd007a9c80640801b6b0ad3c4807208044ab001aa0802408018d70025c8855a01daf400240807e470002ec803608029a700cd7080100801ad7000ed0801808007cd21bee0800c08038c9006d3880620807b4f0024ec80361c05f801660800d877ad03c8026081d03b0007008046081c1870002f4807a0800e7d023780801e08084f1001a5480580809b2700654c80bab4b3a00104080048b00ae5880306bf16800c4038bb000140800955d1ac0880049ecd00002408003e508c148803e080309101cffc80d208038e3000988800a080038b0f1194803c08a30010000b4803608004e10152a08014080015d08003d70391a9004608173ff002394809e,
  0x80086900c7cc80a808001bb01c00c805808002870cdcd48074080267b0471a4809a080015b0268b0803604c7f4002a0fb9d0006e01bde4003c07ccb40150080202d01147c819208003d1092e18800c080006708002f509bc01002808003f57d5650800608013df01ce6c800e08001fd013918805e0804e79000444807e0824fb5000930809c0deaf8001e080015d02e46480080e1a1c002e080045502b23080180696c0000619e68400ae0800c5b0085c88018081cf15000408806cce3010017608017bf000f0482eca9dbec012e2d1b1000640818f490000a880140a39c00036080062b0373c480fc01bbfc006403d20c003c01e5640012036eb8006e081ffa5000994801e080085f00682080640901080024080013d08001c902c6d1002c0801807010dc8807208000a701594c800a08000d308001a3091201002406f76801ce03195c01a446d64c000c0800cf11626e480380802f11058d448018,
  0x477d08000e02120c00060800fa302d7f08006080006d0ccb14801e08004d5038518803a3b2134003c0827e5900053480420923ddb000018807e080374f01c8cc80305525f40038080060d0026bc804e0802e2d038110808408001b1100f58800408027a7002fa080180800f5304e3f080c8080027701b520800c08026b30006c881680800d0300d418802e0800a1f0e0de480d4112c9c05fa139900015608425fb00005c80403b02bc00240803bb900935480060802d9d008e80800c8b393800420800907434d84803c082e873000b4c8036080263f05e20080087276d000780804963001900804050ce80000e0816e830000f48022080012509cf60805a0ad217700000c805a609be800c008056b1000f48806208001e70169c480120801475007210810cc03be800ce080010701379c804c28cf44003e5538e800d0080028d0e2f688084080064787cf6080f81298f0033c0801d69000818802e02c0640008,
  0x1d54400180804465001404802a1be7f0001a27c43c0022078018003608fb5c001e02d150000208002ef02b2dc8066027a0000a008136490009c0806e108f440028847a34003008000df02358c80624c9510003621df6c002e08060bf002bc8820003ddd800040800355022620800e081f9a900022480f0057644000c080187d00c1848496080023901b5a08044080035f03d5f881020804d6b000d3480d60800ffd001b48804e026d0c000208029e900bfc8800408046c901938080480801c9907dcd08020080af75000b50806c254978001608003c70b952c801a0811501000148809a080096b0350c4809208096c10001a08088080044f4514d080060e3364000808c957b000044804c0816145000e94822409514a100001c81e640a7f801f80c9a2800a02c785801c402b7b0000a69b364001e080539f0219c0800608016d31213bc8054325b3c014a,
  0x463d4003c14321400a20526c800200800035080004905bd99009a080340f000e94802a0801d5300bb80803c0800f4700124880b6a0456c0084103d0c00c4080017523f42481380c7674017027313400040801c1900345c807408007cd0024a4800a1e4a88050021cb1800340800aab03e4f0800c080059500e1d880f8080009d0312e88012080080f001cac803a08009a9010110801e4b6204000608016550332b8800835d6c8000a0cc684000667813800501f1a98002e0746ac014008052810028cc818008006a321ee34819c080153d000f3c81c4172c4c026462c254003a1e7ec0009e0804d0500c634807c081b4750011ac80560851b9f0000a0802808000bf0228308066492fe4004e24ed48003008084af00055880201a06a800c008006d313bd78808808039a1013fc8806e0809af700200c800a0800d850471d880d4c935600016080035b1024a48060,
  0x817e57000e00806c081a33b000158802a09df7c000a0805d4f0225c0801a080015b08003c7033735008409d91c008806e81400c0080064d002634803c080016f21a1c480128ab898002a187374002a0800ac100aad080240800821089e38805a12231c0038d107c400e4030adc001e08001f708c74080520800da3036e648036272eb0002a02333400cc0812adf0019a4815e5d060802ca080580f004e7c82222a385001680800af1001fa08010081b2d50003c0800c1d98c80008673fb8003a0800a7f004314807e09a1b8005a087808500006c800602d348002a08020c302145c803c08000831ed5b4802a08000ef0b42e88044559ac0002e02dc9c001808008dd086d54804e8834e8000c082a8d1000d8080089a33f00022080fe9300027c8006253aa0004e1bba9c001e4a19a800680802e3f0279088012080f0790001cc8004084029700009c8024,
  0x1d8080068452bd8005e08003a901e3b4803e18f2e003188d55100082080006b080008b8ee72d008a080007108000e5703759002008022210061d8808454391000785ebee0002208026dd00458480960caef0002008002e3012a7080460802e2d009dbc80180800bfb001d94801a083c097000500808e08148e7001d1c803008001e700cbac803201efa0000458f6f8007e9342fc0026081eaf3000e9081680e710000700803923001c20802607f30406d808010fd3679dc800a080003d04c770800e186b740012498850008808023b100f240805a1e7824004a082d6c10002188058044ef8003e080653900a36c8010774c0c0014080377f0004f4804008005f305fbbc803202b120004603cfcc000c056d6c0072080010da73f88801a080189d0183ec805808016db1ad4a4802a7015e0001a08023d50150a480be08003a9003cf0806603750c007a08004a30bf2d08078,
  0x8008210647c4800608009e333dba880362bd6ac00060800935021ab080020803871004f2480185ee794003a033c18006221b3bc00360801d3f0049b880040398d0002c0824c53000bf88030062ae800ac0800833004080802a0593c4006008018770056f4800c1acfc4003c84f1bc00c608921a70000f080080800b8d010ac0802e0824b0f0000e4800801bf4c0012080026500ee7080228878ec007808016bd1d36f4808c6de8d402bc080043f521f4c8116131fc00282080085f00c73c8054094e18d0000348106083db9d00052881f4117a6000460802cff05ad5c802a0802fcf07074080200801d410b3e0080040800209015198800631991400240804e370006cc803c08127070004ec80500803f4100607c802a07bc8800ac2584e000a80800049080035506189100023357c400040924fc0014082f71300038c8052138eb8030208340070000dc80401ae7640006,
  0x800fa1007dcc8040cb1dd4009208004cd07cf3080dc085578035c08000bf080014b311ae100e808003010b0c7080120253bc0036043b0000429568bc00780874ff5000114804a450bd80006314e3c001e0801279008c308022027ec4007e2b9230002c081320b000218800c080017b097300800608015410111ac800a1c07a000620803c7100098c802208091f1004f98804e0af88400de080028100768082b4162658004002059800a4080134f00409080b4088fd8055808004a3202d08801e0c1cdc001c1aafb4003222d660001623571c0050125a340018022a2c001008000df08002f904ff7500080800d4f0143e48004080048123817c800808009f700170c8016080006d027c30803c08033410006a8800c611d600018080121d1d415080c0a0c3500018076380004a6f9c340078080077941ef84817e0800fa3000f00852a08c6fb900003480dc,
  0x3022ec000e080098904da98803c080004303c610801024a5300054080110b083c58815618b24400e00804d81013594825cc707dc001e08016a901b318824e210a64009a08004cd035808801a49abdc000c080014b0672dc803c3d6594001608001010280f880021338c4002208004bd225900803e0808a23001d74804e0803db5031b0880340800359ad4a8080503f99e0029205a63c00243b4ef4001a08001012402c08046b6bfd4001e0800265123a688062084f5c008468b99c0130080b66f00513c8254080006108001d30cbd050310080033d042ffc801816761c000ebbe2d8001c080160700a500802604561c00060801acf04d5288004080388f0082e0801a080201b004ff4803a080501d0003188024083fe59000090805a080f58d000144800c08003d71f7fac800208015173767e0801e08032350080748232080da0b0009c08026080006b080011b4b564501ce0d38e8006a02e3740008,
  0x31488022a04068400d2370100003458aad800500207580028d3c0c8004e1a286c001a339ad80010282f18004208097d9000ec4801e08026270c0af8800c080001faf25a0806c080ed8b0007f8800816575800a208002a109356c80cc01d33c02a40802fdd0041dc8428069ae4005808487ed00005480300801475011904800808036bb005d1480280803e870120b4807802d90c006608002e7008a48806c080006b358c8080660800bb700210c801208009a3cb0af080480800e9b17bb008020087c789000040815c080028d005f78804608016e121cbf4801e080a9bb0003c0801808011810054f0800e0c770c000a0d9ce0000c081033900043880080818f73000128800c0805b87015fe080fc0811f590004a8817a08148400a2081e9df0003b0800a0442ec006c039e7c003608023630a90688056080071f025c9c8018082b2d900048480c4084323b00056480b4030cb40144,
  0x3e940000c08018eb01ac88801aa862ec000408617b1000114801e0a6ad0001e50ca840012080017b6c4350804808007131aeec0804e08000290a4d6c8032031c4000300920d1b000020805e08000951abf14804808059f5002de4800608044c90306d880300514f800420800251009a1480300867759000024808002f6fc01d80800c5f008e5c81fa4842a000b8080014b01c590808402a2b8003c0803b8100dcb082d6081e52700120c804408141c5000cd480240806593000734800a0800577098a60816e03f2dc000e08024df008078801e08056ff0011148012084f645000088807006400800420801b7f001af4808c02a65c0046080013900c6c0809005fe20018208006650b460480160a33b0001208003df099da4802a0800137080041b021649006c02fb20001e08006d33ab27c800e0861b4f0002688018100028300a9a8806608005270a648c831e513ad001320424540028080a89700042c8072,
  0x8004bd1c9d04806c081659500057c806c0a74cc009e32feb800403c076801b001e4680062080033720a2fc801e2406b8005208004a90426b48144080015100b424807e08001150d71608054080e7cd004788800e080033d1b570483fa0c4f68007a04b074008a080012508001750119e1003008419bd0000808010080246b000a20808c0c2158003a080034701169480380547fc007208080470035808028080580f00ed908006080025f0129fc80140ef8ac001e07bec000521e22ec003208000358adce88034384cf0000c081580f0000a880180802573036558800e10b484001e073b7000160860b57000084800e61cca8005e0279540080080283f00440c8078080028700b98c816c08370f300017480ec16a3b402fa07380804f8087399f00003880360917839000034804808023ad013b8c8004a5834c00a4024a24005a04c7a800062f9f24002e,
  0x7ae0f8003008007cf022c3880026ce14c003008001cf02b81c802e080004905d648800608009491d94b4803c13082400185b929c00380801dd70e2c5480580801a51001adc801208000950800097039d5100c00800db71fb2d0803e0800ab5009244806a08008ad00e6a0808c0d36a8032e0534b40014080226700157480280800f4f000fcc8074080340f003a34800c17080c0006180000b7abc1880183b0908001c0800b9300a140814a4831a400482f6d2400ba1f0848003c0802239000c90804208024af0e063480060800a8b006360808a3053dc01fa05378800240800ad9ccddf0803008082f900f3d080462894f40024080f65b00018c805008016750bd82c808a56b298006c080a5a3000190809a20da44001e0982e000626e1d6c001001c914000612ce70001805ef800024080009d1315688018c78c180006035f040036080027700a830807e,
  0x8179e300011c807051050400b408062db0014dc80660ec3e80008093968001c080d2b30050108036080046300465c80020c1b400036bacb0c007c78249c02ea0805975007f88800411d300004403c9380036080b65700659c8004080050900ec6480360853419000048800218782c008801c67400500800c070045ec824c090d20100002c82bc7a3f04009008005b3003abc802a8b90e0007203f54c000e080351703cfe0806c01b2d8005408087a10038208030082b201000580816e0270bc02c803366c00021eb750000c0800c41021758804c079860001e6fa11c00841d00340024080be070003e4801a080c0f1000c20800a081cba7000cfc80141e7dd4002e0802441008e08800c087ed0008008001af12f6b0824c082470100029880a2080e95f0006a482941b484c02880802f6f00266c8010024bf400560809725003bb08004,
  0xa49cd004e0088dedd000030807a060ab4002e0802405000960803e086a8530000a4805a0800cf7034610801cb87dd8001e080669700030c8026092e209000010801ea3b6d4001008004c700d86c800e7cc448005a086e4f70000ec8082081e8d500024080020296bc00c08ef144001008028c100195c80480800b5d0776dc8008d4680c00a208006a302cb28803c0803c65001540801e08005c93064fc8046022e48006e08004fd048ae4817433832c027c033c1c026e10000671aaae080f80804bdf0016f0806408015f72d88f880ba080040701be1c801a0800107080015d029e0100364691cc0046235ba80014080e983005120802898241000b0112b50003a08077e90100ec803c2ba2a4001a2ee610000a080065501d49c80240800b9b004a4c804e49a028000e0a6bc4046208001d301b0688004083dc870001b0803651e5ec003e08052450080088190092b401000018800e,
  0x8019c704a050809c8b16c80004080010111e8f08344080007f02bad88028081dee7000f1880540822b4d0009308062217b2c000c0c6d34001e0801d890092c8802a97996c000a069ed0000e081707b00065c802a01cac0001e08368570000648012080348b018da0806606200c00d21a29d000048b11a801440803f0d01cce0800208000fb0586c4809a08009fd007038802608014e7031304801002b884006008130ff0001bc801e081f46f000240805408ecae30000188158081af5300009883b20800c89004734800c08019b502a51c80800802e3f006db480420c8a080010080ecd7000528802c0293500072c1c54400160808d5f0001e0813a0809a25004ad4803a08007515107f880260d3784001e080064700a370806c5ae9d800280800a13001b188006080049d42bd0c8012080142101e198801a08000d30113d48040046d64004e0800013413b38800c0ab210009c9bf1480204,
  0x805117017584803c4e311c0046699588000c01f1a000d22c20ec00a80801f7b0075e4805ca6a83401c802d1b400e2080e053001b6081e808002b301f030819c081f7e100040882880804b0d00ff48803e080424300444480400800bdd010c14802006cc640030080d2e300643480849904e4001214d580000c728fa8003a0806d3101e5348174080003b060e64805a0503e8000e3f952c002e0800035150ea0800e080c6dd001ccc801c08d21c003802176c00dc0800dd319ffa481c808001af0593ac810208bd28f000030824c0800773016788815c080c7bd0001808002081f8a9000154800c08190330000f4802426a8fc00600801d8700245c800408005272ed2bc801a1593a000060800a1301e014802803753c002c14555c0028080033d5d5b44802609892e700001080125d7e4c000c0e6174000c08011ef16d02c801e084e1ed0001c080765eeccc0032,
  0x4d55c03ae0800de500f6788054080071300453080140802f7d0023f8804205f23c015a080b0cb006db080fc0a6c3802963287d400040800d0f0aa25c802c2294cc00101cb8f4000278efd8006684ee1c000646cff0001e0517dc00220858be3000090801408010b104a188801e04019c00580236f400c60801c45000f90806008008bd008d3080140803bc3006c688058234e880002080011901b08c80420800dd30156d0800c04bd180016080085300c264801408002a1046bc4801e0806427004c7880303b1778006cd98b90008a0802fdd00088c84a8080baa30004ec803609900000ae0800b6500588c80560bc16800280801b4100091880260801433000bb4805a0826f33000298802e06dc5c0150080063d1ee7b48090c41c1c00680c75d63000004802a0806a2b00cc688030080541100fa48800c7b5410008281e1e4001e0806d250009f0801a,
  0x282f8008a068a44005208003b30f8e80800c08a85e90000a8803c080020900a83080ec0b6273100000882bc21a62000fe17e8940078080663b00bd7c80640803cbf00cf0c806208000e3016378800a080199915750c8030096db69000024800201a9f00034080153715c58880301dc568003201ba6c00f4080058f025e84813e080820005caa2b08000a0801a690080c481320800c5b00c5d081ca0800b5d116f44800c08000c10ecd74808a04bdd000161d17bc008cb0e1a401f20e5af8013cad76f0007e080052f0321cc8044080669501e1fc80280207fc003873b55c0058080b37700389480960802605032d90804e08006cda3794c805c0a72e40102081381f0002a8800a08055b100297c802605685800360800089065384803a0dc1b8005c08028c1003760800a08000a30b144480260debc0001e080ec6900620c807008004810a34f480080ac2c40160,
  0x554cb400c408045d901dab48048026dcc000e08160f7000188810e03894401c808c12070000148016080173320d900807854c8d0003c02dc78005a080038b01035c803e0aa05cf00000881a40800293030a60812608002bd00ba1c800c0800d2d5a86ec8028080062314de94803c7cc7ac000208019db006d3080340801e4f0f8ec8801808fe413000018801e42a7dc002435ba6400d208001b12b94d0802408000c503e8c88012c179dc001e24feb800a20cc5c400fc080279b075e648258080051b00c5f480241541640014053984001e01d8f0006008049d300cfb0802808002ab0dc4a0829408008dd001938800e82192c00844b8674001808001cd0221e4804208002417990a080544b05a8001011f328000c3000003a14700808008009f702da0080b8080337f021e10809e03ed3400c008154400c60804dfb0006288100202248011c39e210006c,
  0x10f2680018080189b00a1a8802e080004399b4e480860671e0014a0800cf100169c804210be48002812f64800c032395800900a054802221d4174002608025f90346a8802ab49434003c0807d75001784802a0823280154080031300b940826a08c38e100003c806609f72000a217417400f601d01000320801a6b04342c806608004c127dac080ac0cd9c8003625c92c00f00835983000054801a080aee5000178801e080011b08005150296b5001e0804177041c90801e8d329c0036080016189d0b88066229084001208c7e800c02782d8001205caac002e0255d80096031d7c004208028210318a88026099f2c00720801525000b48805aadab3c005a8199500024366968003c080062f00b2f080227d7ffc004405326400220801edd072540800808070f900061080a00801b3b1ec8d0802608028df08866c83cc,
  0xab66c0003c080ada5004d5881620800a9302e68c801427a24c004c0803a1503e9f4842808bfb9300004c80540824d6d000074802408036f7002f848012080522702f4a080060e4224000c08314e100008c802296ed18003c08000615c5b00801208008f506630c806e080019900b0008012030fd40048089ad8100005c803009a893700001482b6224880019808004fd021270814c080d6e10008a8801c081b93700048080c0378600000e08224bd000d6c800408063eb0012e4801e080203306cf60806e081159d0001948012080082309d760800412049800800803f41046fe8815408005d1008850820a080024bb838e4801a1fc4a8000c06ccb00042288454001e08022f70019d08082087504005c2264740004a90df4005407809c02180823d8300078481e6080094900dc2880826320f4008608045a3000968800a0f813c0006106a58003237922c003a08592070000608014,
  0x1f8e800040e184000140800ddb0094d883f4b61ed0003674f21400600803fad01b594837a08032cb031b508018045da000220caca4000608004e1088ad0801408020c30010e8801c0801df5038a3080260802f11030c14809a080022310a910801a08000bf02777c802a08036bb016e5881144000002c56260c02208036e9007d1c805008005090d985c8124080cff700024c806c2d98f4006c0302dc00120800a7b10bf0080240801a6b001a88805618da4400340802c6900717c80501792f40070080ed3d002fc4806e4224e801b6080013d093de48330033754000c3429d400ac0862f15000114805a0800b3f00c8b880383de298008408005a707652080d00800d2b032940829602191c00040801cf307992c803c0247bc005608097f7004ee88018133d38001c08082b5001c80800c7561f8005a276d44004471d394001c726d5c002a0f1aa00030,
  0x989d0027e08074dd00067480d0081e2290003848098080bff30039f480c60800445259ce880160ae324010e028fb000020c4454001c08053ef00b8448008b92e04000c032114000a1bdcc8000c08017230670e080540802ccb000d68801e05106c00184287e400120806d3f000348806c0d8e7002360816c430000bc8108080132700ac7c801e08001a3009788809a02648400e40807cd50003fc803608004690233d083c80835a950001a0808403a58800280803d4305e7888006195ec40048053f1c000608014e30086a0801e081571900057c800c08271b70006cc809008029bf00b76c802608033c100dfa0806c033428000a08058f102b3a4805008002691c84b480220804b070003308026148c9c005810dcf400360801b470c62b8801e08021af06021c8078080465d00c93c80b408010030a137c80e41aa95400560801c13010e2081300822000020080008908000e58090c1003c,
  0x805ba30022b0800804d1800036087898f0000a480241648340028080387101787480020379880046080b65900891c83241a567400620d4720006c08016390021e8801e371a04001e1c5f7000340800b9909c4f8804401fae000220825b7d00018c800e039640000a080370700044480b6080004908002590ce2c10012080067f0034dc80c008001df03b7048018080062f0d732c800a082655500028880424dfc4c025a080a1c30035e081c0082090f0005a0802acf000c0026144880001c082f69b000a688024080224b00480080140805ffb0013b880b8080004f5c9328801a461f440022080c3c7000270807808000c5214500802c0801aff0ac408802e09396c0056395860001808007eb00ed70804008004b10101108020080003b08000b5205eb101d40806571022c28802a2945a400ae147b1801ce0b82a4003a0859d4d0000a8800c080062f38f4f0803c0801b250370c8808a08023ef021fb481aa,
  0x9a1c800dc21a020000c0808551000a68801e08016ed0035f4801245643800dab6f70400ca080002f080004f0c53a100fc08008c3025368820a04e3fc007408006531c5d5481bc46f00c02700800edb01353480ba0882a5300002081fe080adff002fb48012080027702a70080761529940036080005922fa2880245ea2e0002008009f502eb208010080006b0e4900800208040eb0170fc801c619b9c0036080735b000be880c6037a6400140801a110197bc806602a6680046080a0db000d14804e6bba7000900a76d00044478e88001e6055c400060800a7f00d9c080c00715c0003a08016090185ac802401d5d400c60277f8009608009250d650c86e0024094003408020ed036fe480120800e5d142980800c080004708003470b8c990044c06620001e08001c902c31480340800c737c6b6c81c2080c6cd007548802c024aa00084282968000a08063b300d1c4805a,
  0x4d9e8006c083d7b70002a0806c08002390218b8806c0f86d0003205fa7c005a16f88800ca3501240012080074516b42080aa080109100930480a2080305b004a3880160800151080037300f63d00a8079a04006e080243d0104f08316080006508000e90920f502e272a5c0014608001bb06790cc00401e5f400d20800ec30bcf58800cb5329000080815a0d00076080240800a8500ccf88114080028700a0f080701615b0005a08007f7009924801e0800e17001b60801408016bd01b9e8805a0800c9d00c4948066d3cb58004c5cefe00158a9d29000220802afb0047c4805c080142102e25c8004046ac400b010000175c5a4481120c6c1802a20805c2f02e30c81320800859318b0080f008002330134e081320802bfd003f34809a0274380078081a80d001128804409afbaf000010800a08014a100a314806c0800a1f00e4fc802a0800c25245f70803e0811d0d002a7c805808169990024fc801a1d25b0000c,
  0x802d6501ebb8800e26c914003621e09000640905e9900001880500808321000a8881a802557800085cc4e8003c080009d08000adcb3db10096080c88d0001f4800a4ab41000e625fa6c0472081900005608073e700862c800a0800373011640802c057868000c0801a030250d080126361340072dd62e80058080082300232880180801d8700316880060800bcb0017ac801208000c10ae16880fc1262400036084f5bb00005480427afa3000120800de50062c4803608006415f10c0804808860e1000150809201e604006c3ab01c00dc055d1c000e0802665046b2080940800685002c8880500201e802dc123e6003d008004e11a49c0c0323bd53c0010029e44001a080098900705880900802c090a524880d0080010704315880bc152750000a08004930111fc807a6eb768008208001cd0d6f1480203461fc001c081bfa900018c8008cb62cc0022,
  0x24344006a0803853002e208060592ce0007e08013af00693c802006382c00dc06150c00320ba3e8001c080397d0004b0827804fd2000c4080134f0184c880b0080006b186908803c01f3c000240805e0d002fa8802222013400060800071031218802680dbfc002e0801ca300108080b001bee00136080008b080016f04f86d00903d7cf4002c0800371030374802846446c002c3afbac0100030b3400a20800029080003b56d8d1019a3af1ec002808002d708003590050dd003e080568d000350808808000b308000d30c5dc102ca082e16b000054808a48aa58006203a6340004bd687c008c0ee15c00940801381014f648048087bd0d00002482ae08025bd0419e0800c036e98003a0634a40002080001d790130805e0981e4000e0400b80016025ddc00323dd998004e083589d0003dc800c022934023212a4700042085eb7f00006c802a,
  0x8161b300034c801c080008b021ad48020080a6cf005a74801008004d500857480660818ca1001b308008080472901b4a080420800493037664804c05b734000208cd49b0000808060080028d571240800c0802bcd0042b88018446c9800400801d35001878812e9c2c3c02700856af10001b480b4185a0403600800b1502aa648022080008b07d4f08050a49e90005817f7000062021d0c00040802821020e74800808000e90f0f14801c08843e50000cc81568bd940005a080b4e50017ac80540802a4f0201b48018080032902be3c803e080017f01dc18806c18f46000600800ddb08e42080040e20f8004208031ff0009b4800e080bc5d0046b880161fec6c005a0d17180078080090719fde88116087eccd000034818a24148801461072c4000a56b8d80006080083f04e5f480560807d8f000af0817e08002691ddb1c802608006d3004fd880360716e400d008a4d400f608058030008d0800e,
  0x8013eb01d8b08012080032b402aa48014024f7c00220809bf9000600801a3afbec0112087fce500004880428c544c006c22f17c00660caf8000200310400012085784700008c805808b35c000c090a42500003c803c08000a3128acc800c0801da50076148042afbb4000180800c77225b70803c08044bd003918800608005f31aed7c806e08143230001d0800c0805a4d0002a880045591100060583950001808004cf031b60800e0f8314002808000c503a70480146d8ca4009a08272b9000c4880300800133049818804e130cd400021cf6d8001cb332e0005c0808f530007a880ca555804079e2602f800a808dc0d5000078801201dc1c0050080e1f7000afc8054080552b0003048012c71c08000c080004f24d720802a08165050008748040082498500006c8098080157f069f14802225fd88001808004c103274880140c8480002a0bd434000c,
  0x22ca1001dc08019db236b78807e08075d900080c805a1114a800223b48dc003c56129400120801253001188801a081b0590000a48040083101b000114805c080065300410c80940d0ecc008008003cba56e8c80640d15ec0018099bac004a21b8d800240803b4500c980803008023350012e08016080277303c63c80327c33d0001c0800eb704ced8805a080115f001ee4850c16bb84019608005770320a08062088f3ab00001c8018036634013e08046250016d080ccb48558001808001a300f328801808003fd246da8801263d4a4005a0800371006c20801616ec9c002a7d256000f80800047080015d1da131000a083ea40038611a1c002808038650030e4800c08004a301755c80120802bbd0013208090080004f080035b062b810024080f93b0001f8803e17c30c001c080144d00edcc802408000e5041e448026b5229001fe294d3c04ce97ae88005a08007db0060c4800a,
  0x80c6eb0009d8810804f758002c0802af103ea50807e1f67d4006c0800c7301cdd480940800455013c2c83720820557000ed0804408001c116767880120478e4000404dc0400020801843014dc8801e4d587c006c6c608c001208125090015e0837e193b3401d40267d400602a5a340052080076d0037c8800c322380003e0803c0101084480100806ddb00099c800c050bbc002a08018b301315880260801fb502fa04804201bb080018080010f8e1b78808808004a327dcc880a20326f400080803be10009d4805e08064c7004cc88030075648002a09591a5000024803c02cc9400121de728000c05e1d000f00800b8948f6308020682b50024c080006539f30880840802ddf002510801823c000001608002e30156e4805a08172e50001e08018034c50004208b68c003624660000bc080642b003c0880240804e79000d4080be080035b06d944c14a,
  0x81761d001f0480040707040068170aa4008208003971b05e8800c0800139079680803e080387100976c805a0802d1f0021d0801c1e6c48000255def4007e03c63800544912300066a5bf3c00dc080433700078c80d20801a7b00d2a88068080040f0909388298085ddd5000138836c080481903a170810808011fb02c5e08006080bb91000cfc807a08006537388e0803c080dc6f00101880302fb1980052080183503465c802a0804bd90003f0804408000c705fac8809001af48007e0804f870017d4801e0db5b000181fd780001e0209e4001e082fbb70002c8800a07f20c00120888f00044080566b002738801817c8b800240801a69003430800401a3e8002c56ed30004801d42000ae080027746446480dc08117f70002c4839c09f96c007a036ce000120801bc5000a04800a1250b8000679812c000e082e2590002c0800a08002091f21d4802a,
  0xb424c00a80834c730002ac80503d1c3c00700fb9c4005a09ff0000300802cb70175e082ea0b0854060002bc7c00101f96a4004a28ebd800460693b40054981d5c000c080d44b003da4803208006b90930f88058080056554ade8806008006530d19b880060800cc701980c800c76c29c00023923b0004c38cef800080374480018080644f000428800a0800e7501140c807809b79c000202809000220800047033e9480020810ec5002648801e01cb7400520800665389fe8809605db1c003c080d7bd000d74801208000a70d3e0080360802d9d0037ec801a01b9e006421197c4001c20fb5c00120800d1f011e8080202cf240003a0801f67003d44803c081b65f000f0c8078059d84005408096a900a704800c0801645102324801408008ef017954802810005990092dc803c08005dbbc13fc806c0800e9b000f8480b005c0240084,
  0x8272fb00033c800cdc2bdc00d843f31400200d4a4c0328080028101c7dc833c08002a500f2f4827208008150160d8800608001b1008a34800a080139322594880b40800a6105c4908002484cf400160800f59003ea0801405a358005e082955b0004d4806e3a1b600004080021d02da68801a02151400d201d900002a08000b37f399c8016d19880004408408fb0001b880460a8534001808142b10023c4800eade1e000466d3bcc007e02200800600822f03000078805c08a11e5000020883a0830551000314808408019a90022c4805e039ca8005408002410579c080060abbe9500000c801a21a70000180bd4d0004c08a5347000078800c0849d4b000360801401ca78000a08163db00255c80303903b400980858e5f00003480120b5f90002a559264002a0800133060f98800a080010708001fd0384fd000eb827b8001008134c3003e88803004ddd8002a,
  0x80072700882c808c0800133080023900ce2d04a4080027763182c802e08005cf017e208078550bf00018080016719368080380479b0001ca1af7801160800e715c15d4803a080368b000828800c08001eb0376e080620c01dc00224976e8006694746c000e01ea700022081d03b00129c80300802abb06cc3c801259f6b800380803f670007888018083186b0004b880060800dab0033dc80600815f0b00051480720800b3f0040788112080357700c96c807e0808a5f001218804a75c914076ecff1e801020800d03004a1480340802fa50005dc801808011d1001224800608017951807e080020d9f4c00600803a6700fe54805e01d0a000200a76e000760d59fc006619c938001408008cb005ec08096ddbe1c00240802209001c348016080025f14d720801e080501b034bcc80082d6c3400127d0bf00034080024b0586388018108918003c080138b1c8960801215a5fc0078,
  0x1722cc0062080028300bef080121f138400543c855400826ce04003440800e35001198803c0804ccd005240805419b4a8000c1458800030095c9fb000020800a0a2da40060050db400fc080213501ce6c804e0825f45000108802a080298308657480320802a01008c00800a0807597000474805408000e5051ccc8006634368006223cb0401361bcd98025408aad47000020811805487004ac08a6af3000028800a0e9124004492c8dc00289fd5b4001808012c1021c248012081f3bb00016880080662c8001608069430032648066702bd0002609115f5000014807c080acf90006248080cee894001e08007ed1ae790807046f650000e081b98f000134802e080221b02e698802616bf74002a2441c80010132a68004e08000ad0800151028f5d0042080035f1ef948807408006cd02b75080b80833d9100018081e8081e17b000a7080d20808a0b00097c8058,
  0x80023b134694802a6e14f800120800065080031306f9cd00420800095023400800c068718001e01e30c0008080063d006f94802e081041b001440800e0802203000c7480460801537000b58800601ff74001a080003b0800049066e19004817d5a803906a5098005a0323a400ba2c3a80002a3585140010020694000c069ec4004a28e6e000369b19ec039a49b9c0003608216f7000324809e09a258002e080394000c08016b5002b5c806c085f74d000054800e41cd100064080003504eb2880240800511008a6081dc1b26d8002404a420001c033bb8005408202af00084080aa01a024017e55cdd0001808021c1081e40814c0913e8000a0800641de1584801e0f8c28006808006bb49eed88060080035f88b148804840536800241c35d004aa0801fe1060214801608010a512f810800636ba3c000c9012fc003c,
  0x1a64c0003c0b23f8064a07483c00b208001c1366c30806c081447f00019880f6080276d0017dc80420800053061d28809008080ab000678803208050e300079c801c0332c40066020100002c087a207000088803604c4e4001e080028100a400801c080f2ef0046c8806208004cf00df1c800aae1dd000202f4c7000187da880009a0801a9308306480140801c2b0015ac805a0801a4d001f30804c23275800921ca0fc00be116688003e21a934004e01e460046e0800a8501516480e2164b80036e06bcd40016080085f0053e8803017f328000e051074001027bfc4001e9323a0000608210eb0003cc801e028a58003c080075505aa20800604680c005c0812f1300037c804258c5b8002a08004cd0190dc806c080065b0c4bc4800608002092b30608028080006d0800397049951001aad087c003a0838f4d000498800c0802e57042bd0802a,
  0x80028d2a3384803e080e2c1000c6880340800737a5d26080080800d0120a77080063f92bc0046084e311000288806608024a100477c802603c2e000dc377da8010e08be90900002480600800c83198e7c80720354d8017408000a308000b502508100860800b510106cc800a080006b02442080c2985804002a090eaf9000028802221a5e40006080038f0111488002080092b0946ac80480803d7905c71480420803e1d00082080220802e93007974804a085f9710000b88016080026b39e70c8084080146f005a2480ec51e83c03e40800acf16a854836c02768c000c085a51b00009480120253a000041865b800d80800b930028c8803008560110001c8804208004e11de4dc80181ef86400240801c73009174804418fadc0078080dc9f001b8c8078b9a034004e080412100138880047fd4c0005401d568010408001cf8ae270807001c2f0008408069b5001cf8801a4178bc002a1403200070,
  0x834d350002f4807a072c5801009ab16800540d3500006e0800ec311c0bc801c080326f01379480e467de1403aa08011a12ebb90803413b708006e0802b6f01a39c801208070190002d8801e055dec0088081260d000204800605235000480801583336d808012080049d004074803e487c6000be0800d550567cc8020080f8f900016c800a029cd000322139d40024a272a4009a6c69900128051c2000a0025620028232c57401820800c5f001af880040801aab0cbf10800241329c00960827c9b000620801e080b573000a04818a08000a302a810800208002a108006110091b50004062f1c001405c8fc01e6080393d00677081600802e3f000bd08042a8147c001e0800c95010ad0806808006850160c080524cf4ac001a080cf79000118802a091b16b00001c8070c02b7403c808030950014d48096474518001608010bb0072e4800e080141b051fb08016,
  0x9292c01140835cad00024481240800bb7004e9c801e0af5d8002a22584c012c0a6093900000c80b408817c002c0804e190002ec800476c0a4017a0805c1d000f0081eebf8b4c012008007bb320a1c801e0814233000278800a0800c73003fb4800208dcbb900007080040800049092e388024083f5bd0000c0804e080bd400062b411800060923f400aa22a288003008003010800611005a09003a2cc07c003602fe98033803b9d8024608004d502509480fa0726780018080296f000828802c080287500ab80802248639c000659c0d00086100000d91b31c80341e540c00c830a22c00581e3564006c86e4940032047a4000b403ae0801b00ea3c8003a01f554002c0801c4501bf74805408011270037e4804802fef40016d02f18005acac29c004e08007bb0060188054080070900cff080e008020b904f210827a,
  0xda0a8c0082080bfad0083a080780800151045b10800608005517606d48192080047f124080808c0804ecd027da8825c080356f03a5f0814008003a121d1b080185108000018345b50001608032a701a304803008118610030cc8042080035b024e4081321aa36c0230a5e86400ba080fc9b00570880160818abb00132c800608130cf0003908092084a3ff0000a48042035318000c0806ff10187d08006197ec400965f39980070080033b009c1880660807163002b8c80065ad2600074081a69b001918818c0802b7b0006e080b8080044f0090f0813a080a53500998c803408143d7003624803c02a33c01860801faf00087081ee0805fe7001294819e0e7968011808042cb0011b880062dd0a40026080063d0de23080b40800d8d004478804c08026ad0006f080182baa000044d22cd8009a01fa4c005640daf8001690a56c0024085b7e90000e480320800e5d01a8c081b00802ce101bb208126,
  0x8009c700201c80320801b23028be080120c994c005401b6c40042544130000a080026b0d6f8c800608008f500c8108060080a529007cb08062082839f000a9c80061d116000120802f1102c644807828c38400100800ab5072714808608010f33beba08142da62ec00ba455da8000c0801615233fd08002aa018c024412900c03201001fc02981de074000e08046b1008828801e0801727297de480769ffe70002008043f9012c10802e0800907001aac807a080030504ad80803c051518000405040000720801f4b00096c8024080fb2f001d64801208008690e3370805a08baad3000024803808023450012f48126092bc0002808014b70a9b90801e01a22c003c181bfc00140804c570133dc801e08002c52561a880dc03e2200078080202d07569080960800ed503725480ce0800ae50654388034080001f08002332e680100b4080050300b838804408020b10ccc508028080010f208bc0800e,
  0x8073bd010c74801e4f0fc8001208013430893f4805a1800017365370801a02623400360a13a7500001080060bb30ff00000480c42c052c0120080014b0369e480320826c7b00006880060bdb5c000c0801bc502123c814801b8f401920805c750003c082d8081dc1b00101082ac143a28006659c01400040f2844002c0802c390b6eac80060809cbb00020080460e727c000c20cf4c004e0803119000cc080600801867009000803808057af00a0f08016207f540048025ca4003808034c901750c800c080405d0015d4804c01f9ec008c16fedc000406231c009208004a900e03080d80802f2905e1c0810c4b211800e608003e508003fd0042ad001c0818167000a14800c021654009e08003c7009290804608373870004ec80fc02b01403080b8ab4000a020358001e0e9f7c01da028ae802be071e8c0008080709100460c806051b08c0034,
  0x336d74007801d994005408358a50000e480240814a2b0001ec80c008009d90acd648264c62a9c056a07e31801640b362000300800d2100e30080061fb8e400b4080f2b30007fc80600822fb700048480460315c0001a02501c0054080065313075c801c5347a4003c12cc9c002a08040bd016ce0802641104400060a4f1800404fa6b80002080baa3008fbc801008005a70101948050081870700256c803c0801d7d001324802a03992801ae028c74000208006cd0061b880063c1ff400220808119003618804208004c70e05ec81b80e054c0190080a8e500b8ec802a01c26000080800c773735708030201910000408006d90c33a8803001cf9802fc02a4f0026a08004cf0ff6ac802497018c000ab00fa00054080d48100013880021f9c64006a10000e551612080200805579003d60803a0802e0d0051cc801e08092150002d08036,
  0x673ab800020801993000b24804e075968006c0801181000f8080100828157000ea080240800139080014b0560b90030032238013a24f514022c08002a5130d0480920801a1701730880ee025a7c00bc080595d003b2481ce14c8d800160801fe100123c80860803f91038f608078172510004608012b500c924800c0817f21000294802c11af5c0004080c6dd0001448024080066500852c80120800209013d4080500803341000b20801201e2bc001c03903c009808784d900008c800a080023b080042500b40100c608001cf009264826c080d7ad0007f4835877bf4400060d70a002fa222c3c00ec9d6a3c000605a868000409570000d80ae630002c035af8000c8d31a000040800b470056288032138ff400421cd3b0001e8dde34000c04510c00120803805020e18803014748800040809df1000270809e0800fbb00f6a48052025f500006,
  0x6de9c012c0800dd3018a448056080063db578a08022047b5c001a080016f02903880d808003a114fde8818a0802cff0010ec80380828dab000154806442d254000e0808d91001330801c0817195000df880b4019ef000080801c8115aea080580800d01010bf080a408001e702cc7880820937849000024804201cda003ba0800d2d6c76ec801a14d89800280f70c8000e025c94000a64ed6800088bfee800820eb7940474087370500003c806c08078250004bc8042087ea51000060802c0ec31800d2080667300aef48024ab950c0024080183705b1bc800408030950955d480260802089004b80801c1511e800320874ed300008c800c080ceed00029c800604a8c0000c080011916ec98803c0831e8f0001908016080c101005cdc8048313cd401e8080026907b0a480b4081c40f0000f4802a1b7b88001e10f924000a1af23800e608001b103c194803c1c59c4002e,
  0x294fdc00ea1d12e00334062838028e08113810004a4805401a73c0032080f769004750801016c950000c18000053106c880c8080006b080015d021a49000a05d00c002058685c007808008290b2ba48016cee3c800c89ab1e8002208002bd031224805c439a2c003006bf3c002408004190046cc803008009f733ad8c80120801d5d048260800c080065505e148804808009590027f8801289da8400580800eb10dcf8c80843e2f14002608000c7080016f02cbf1005405118800720cb7ac0072080052f022760806a08131950000fc814c08008db05f744809ad44a80039e070864019004581c0084076734001a082eab900063880240822021000160809a080094f05844c802403e69400c608020b1081528821802bd98001008207f50002b880080800ddb7e1228801250bbbc001e0802f4104ba788004080071fd1343080120c2f7c00ec0728b40118,
  0x800aed2a8c54805e080131902976080e00800607005620804c080061f23b458800c080010f080051501b7b1002c080d7bd000e68804e32ba8c00640787d401523cd930015c08016e102e9588324029570004808010c914e580804c2245980002081517f00016c802eb67af80038080230301b2f8805a080248502488c809608047390055a8806008006c5002558805227dac4003cbb79f4004e080020b0468c080a408000fb017fd8801c0816d7b0000c080120800fa7002904803008000f15ff874805a221148045003d638006208002cf00d08480ee08000a704a688804204cc8c015c0800eef1c6674811a0244f8001a0800fa304ed54806c110e94002e080467f00141080080800b89012320805208268c1000234800e08040f90106a0803408005ad025d28806e04da1c00d00801357219cfc8032149db800220800e4b035e1480020810dc50002f0801eb869ac00a89c8cfc000c080025f1aead4809c,
  0x802d9d005f38802e0800095177b04801408000350e702c8028080c02f0077c480e60805a77001a68800c07eaa00088096b1000201f5950001601f17c002a08e6791000030807e080399b03bf4c800e2bd12800060800373042554800a1150f8006642f45c000c3b73cc007401a93c000a08001c135ef0880c0049a88020a15711c003208021a105e0c0808226ac84004401fab400060809a250006f880340800a7f27e340800e08076db001c54814808018fd01536c82f0020f0c02d4616b54006608001252727c080020802f7d0013e4804e087c3e50000a0805a0813c91000244801885270c003008000a72166f48012080009704a76880ca08001eb024f6c806608008ef9a0bd8804e126b7c0014bf0b4c001603b2f8008c14f0b0001c0800c9d001ae8803008824800cc1fc1a001980800503055530800c080b9e700049880c808018550018c88096,
  0x7b372c020607ad3801fcbbeea001ec02a3a8003e0800bfb16e3dc800a080099b003bb880180800277007fc880180672a80008080111505a2a88054080070918e12080120b4f1c00060826d29000110800a21b0f40006095ee49000030805688dfec0046080010d04a71882d808468e500003880286e1678001408016cf002a10800c52d39800660877dc000a080129720fcb88350080285d00089881d808434800bc08000b397b170806602b54c001e080014b08002bd02eaf9003aa7f79c004e031ea800c20f675400060800be100ff88801008002dd0b635880262a01e4002408546590000bc8054080102b002e9c800a036cd8007808298e5000498800c081503d0001b0804e07185c00300801aa7009b64802c0b074c00d20802d1d0a2998800a08011a702c5d48378080193124ff3c82300cbc2c0330080038b015f5c80340802ae3083784801808125f50011f48032,
  0x806467000244806c7a6f54004808000bf01ce1c837008002e70800427011f95011a0656e80006039e9400cc048d2c00d230285000020820b690000d4801208002a130aeb8803008004cf02ad28800408001af129ea0802408001373133c880729773ac015c0848e5d0001148020043ce400060a5af000ea2c8f6400f6a03ed000580803a13000a80800e697de4001e08019b5002c18800a0ac48f300000c80d2080144508e470809e0cf10c050a08526870000a080a2a17794007604c770002c0f6e48001c080014b0604208012080337300443480120800e4b22d088800c18d80000b408000e308000f1010d89004a35e6dc003a841e9000b008004cd01a5f080840800e71138f58800c08001cf48fef0806c089b693000028809401f650008c080c5c30064b882200e41c80056080c98900028c804608000c50e86808006100002f09138c80120a0b3000de08030d1000bdc8078,
  0x80315d02970c803602fd90003c080027700ac98801a0801c450418ac81020b43e0030c090647b000038804204df84001e080187d00bd288012083b1890001e4801c0801343015b9480960841bc30003c080cc5660b8003808005158725a8805a080030551bb3480160703680012025cec0054666fe40024080008903170480360800bf506c9488024044bb0026408000e901bca883d2bcc9c4024c0800b9901c65c80a22deda8002c080911300b4b080460839a1f000054802c0800709027b74801e091f371000010800c0802c9f0248d8800c03766000061b6bd4003c08056170156ec8024080029500ee648040080205100374480fe0e1308003a08082c002a08034e102e89080020b554c00060806dcf000a00801c08022090083288002080a0e500076c801e080470500a2f88012bf770402047123cc01365d477000f00800be13f993080260cff5c00600803a1f001a5c8048,
  0x22e75400103a203c0020105f140132080c12b00103080a6034c2c008a080463900b0d0803c05c6880050080217300ac48806608013d500437c800672628000d0080052f002be0836608021b5018b1c80420804393000750804a0800cb50cc55c802e16266000380800a93018f108022365bec001a4ab208007208012af01249c807e0a43f8010e0803623004844805208004bd00349880501379f8003c08069b30094008196054c3c0086080cb290006e8801e0239bc004608001250c630080620800a810062fc80123af8f801ec08009a992be408016080416b003f54803c06bfc40008c846dc003c543094010608018b303e478807808004cf02485880120209f400260802dd3015548807808000bf198b188004067dd0006208009350051f4800a03adb8006e0803f5900da5c801e08000612e1bc082f25b08b4011c6434cc000a030ff0002a,
  0x820fa500006c80300791dc005007ce64000a0879bdd0001808092076a540048aec25c003a0800049119b98807e08000ad09b544800e0801807133640802808002a501a43080ec0803e630150088438175ce803601fb7580004080011501056080a20803b7100ab84800805d844008808002e7035bd480860801543053290804c080089f00bf88804a14da64005801eb7c0068080317f02eeec80100c759c0014080ac9d0008d4800a08d4e3300007880f2080251301901c803a060db000480800dab015a8080420800bfb003414803eadb880004001da000074080002508000d3dac5790046080009dd3edd480020800161085538800c14c410004603e7cc00d808002a507b084800810b19c0010080a99300327c81c2216180027c0804919018ee88366069654000808003e502cecc800c6e25bc008e2ff2c8003e0800f4d00304c807c0800133080014b09e79d002c08f524000c,
  0x8016550012ac816608083530024488002a0201c00361bb0f801da45677c0004080a6c1000594803e01f7600040866b20001e08015c100255c800c080008b3b013c81442af78c001a080982f003f70834611877c00060801a930676c8804201a25c000e0863bd5000038818008da81f00006880360803afd000dc480c60800acf043c6080900809e510082408100080004f8cfdc080441d26b8002208023ef006bdc804e2c4c78003c0807fcf0001e080b60beac6d00000480ba0803b7b00cc80800a0805c47000cb480660800509020ee080300805f6300144080147b0208009a0800bcf0035f48044d626bc009476ff1400060800371013b488036080d48d006b4c824808001d301e47c84060800fd105b1a08044080f8590037788058105f480038034858003c1c270000045c821800365a6ef40032084146d000058803008005cb00a7a88030032ff800163433d40054,
  0xa91000076080189d099dd4801808000ad02721c810ab8b2b0007c081ca210006d88002083a0d50003f4807808970af00001c80c4080551b000ec481620820fbd0001988152c75244051a04c5c0008603176c003a08006f71c23c0800c1c5ee80060080159b1dce68806608001a51c7d0c8032080bfe1002cd8800a0c1a340018080024b0068348036080003b18d3f8801408039e50585a0805a0801d4b00475c804207c1f8007221c554002e0800d790ed1f881340801edd088780813208009a30800a1300173d011201efd800120804625000ec480902eb84c001a080223101018080c008137990002008070027660001e081e77f0016a4801e01bb2800420801ff3004d9480080b88cff000004804608001c908bab882540891c3d0000e082862daa64007a347de0008212fd74006e0800e6b0d190080109d09200048080006103309080cc080871d00067880380828fcf000208803a08015b53357b48020,
  0x8165b90004b0804a07008404660c9db001a61a0b9c017e04dda8015e0801a2104406c808806f0cc00a808005930123b480140f5cfc000a50e7d000020800655010324801c080070902805c80184774a40042090540002008000e508002690dcf01000a08010f12bc44c80a41e112c00040804705001aac802c0801297006064804608e7b9b00001880300801b3706cc788008cf31a8003c287f9000182f3720010c0cd488006808008530080c8800408018d9147db08020520a30069c082a91f00021881e0a88938006c080025f92a86080280294f00072080006b08001f3028a3500320808b9300a108801872ba98002a080137b09f2a4800a0465f00030080035b0059708002029d740004085047d000114800608001af080025902dd99002c208520003a080993d000aa4802406b46c00480832c4b00029480120fdbf0000c086f0fb00016880140e28100078,
  0x800a3d01098c816a119488003a08002c537968c807a02c350042608000972cc0b480b89844d4003c080b0050006b4802408018d100897c803c20c7fc00180f91bc0050080215b02b9cc833001d2b400040802cef002fac800622d928000e08051f70024c4800a0807f390169c880660800d2d00eb14804e08004cdb9e8c08002080080f0fcb5c801c04e21c0018094c74002a08013d9003a808018065df00066080078b0b25fc803208465310000a08004080007f1f4ec88006051c0c005a08003711c8d38811008002f930c56882da080205f02b71c8006080d4e100022880480800029080005314b33900260804c7f0013e4803c08000654c61bc8192080013706ef0080b2099e2a7000024802a0257880020021ad80006402fac00420802eb701568880280802e01005508803c0806aa3018b108012080074f0042fc800c08078070164648044080156b006a6c8012080ce93000de8801c08005030dad308084080f067003f48812c,
  0xef29c011408003df01becc801808e825f0000348012ba0f10008804c140011a082cdf50005dc80080e479c0042080109109bbd8801c080368b0027c0801208014590010a48008080378d01c6e4801e046f3000700800e35488910803c08000b50800295018859000cb057a0000c0801741016ea88042143bec003c0ff924001203b298001408012c107ea008028042a50001843ba8000300800cb30018608030080dbeb007a408032080406d00b4c48136081dd1300015081a408003730166f885460800151104e5c803e0800241009560800ca686f80058080044f6cce888002c28b6400160806703008238800608002a166f954802c08bee4100002c801e080735b00b1888006b952bc002808000c1dd4a14803c01cd0402240802b970070b48048b354fc000a2c83c80084b36ac0000807bbb000360bca8c0006037bb800720aa50c00762e6d88004e,
  0x627c4002e4774c8000e083659b0004cc8042080649f007498808e0802b6902d8ac829609bb7850000108012081101d000b5480640a62fc0014036de4000a08004d500e8f880025deb6400429b3f800016081769300074480300b70cc003801f1840022080007f04ee40803e0c09f40046080222500d368801266c0cc00ba080163900102084c42febe8007c08000fb080017b299221001810000711256d080ba08002b30800347007255012e0800e5700f6e0801e0800c61013ed4803a08342910005d0804204b8dc002c08000b52a8f9c803c081056b0003a48048080387d01d81c80180814e090007cc80b408047ed01e70c806c05e21400420403d800420c99340004080102b247d9480780802513063864800c08004c103b22c806207dd40006402bc38001837b618005a0390fc002408121d90002c4800e15a67000840800e3b0184d8814437132000ae07dedc04bc,
  0x8000df03194082f4632d08017e115134001e0349e000080773900004036918001e0805107008604801e02e470004233e82c004a1df788000c79dea0007e2a3eec008a082134d0006b080e808051a7012c0081e008004e1556a4080a408301610001a880b801a1780066553d0400200801f4b000fbc81ae3509a000f80804d650003708058080028702a4808146081500d00096480c408042d3002b5c804428ffac00220801c2d0094e081500804ce7005100807e1269e4000808994eb000074807e03bd680040045738004408001cf0b4d70808408013810e243882a020f608000a08000bf6ea2dc801407288c000a10e01800560801159012fd4801c080fda90004a480e00802a6d01495c80520810b25004ad080b4d876f800320938d400180800199423dfc81304b810c00e402ed4c017c08bfb8d00001480541193d4006c,
  0xa6350000208008bf00a54c802294ff080020040538003a0b25e400f6081adc700019883960800dbd00fc9c80c6080025908006fb00c5d100207ff3700024029f980016089b19700003c80080803e0901e614805e0800c5b2299b080262316440012082fd2b00094080181a31b00024029848002220d09c003e04875801f04cc818031a063ea40022080025f04d9d0802a028f8c0030d7dd14007802dc3c006e295390002a0812f71000ba4804008150910002ac800e08186970010c080a2090937b000014802a2192a80052080275300171c800809ff34008404859c02da75a90800f0068a18000ea3fa3c007e0803853000c40801008003f5014be0807a021a7c002e156b10000e08593f500004c800c174e140010108bdc000203c41800300806c91005488813006c64800740801c4f056ef08048,
  0x80075501bae080140802fb3001508802e03621c00487cef0c015e0668f0016c0800d3f007a8880960800d2100303c827608000bf08002f503f7e1004a9eb28c000c0800095104fb4802a45dea0002a08038e10010dc805e0803c0d00ee50801a058c6c003a08017e100d9c88038086f307000068807e0ddee4007c10272c0294080003d080037303c71500ae08054530048c0800201bd04005e23d7800060080013917c4c08006080129700198c8078080003b0cf3b480020800a93003740801e1160740078083511100005c802a8c3240005808048130122d0806c081096700070881c208006650049d4802c0802b6d0a35ec80421c30180118167da8006e3eb19c01181dd42c00962fc010012e20a9640012080af5d000190803008006ad655190809c07fa48003a08025970008dc807a08008590643d083520802c2f030f6c803010e00c0014081637500043480a807b7b40052,
  0x33df54001c08008dd004fbc80ce080230303f5608016088284001408078250021d4808ecadd900002292a9c004208129e5003cc880c00807735000878800608009ef001664802a0806ac1000de88076083cf470005f4800e045980005a0259c400421104e8002a080a0790038a480520841b4b00039080488b6a40005a0fb10c00ae0805aa100db908092080262702f93c80a8080e1c1002f3c82dc0800cf7004264800a082890001e0802ab900117c8006080005307cb7880440800df30015a0800407bb28003c08004cf08652080420caee4008602695002ce8305a401b00add9c0050081c3cf00081480160832297000318800e08121c10004cc80460ffa20008c0f29c8000611bd9c0028058f44000e07439000a2080017f080018d017495000a1bbfe80026080968f00340c801009ac7400b00802e070060f48154080038b0427d48152d805200040,
  0x80110b01b218801c6f45c00056a57aec00460813d510002e8800208115010002bc80284214f4000e080539f000548805493d490004808080db0038e08136080050b3b685c80b40800bfb06c2dc851c0804db100180c80180a2211500000c804453e6840034080334100705c80382d91cc005a0a41d0007c08001370c8b08822208115250005948014043bf4000c058cb4004e0800a210044d8802a080050921fe44805a081f435001310805408027ef0acec880300d5ba8001e2ab72c00241968ac0022081e7b50008a080620f55b400360801b6500f61080220800175013b24800e08000e3080013d01bfb1001003c45000020805e1b001d9c8022087b923000138804e080d82f0017c484200801835002dcc800e08008f5006370802a2c920c001209be18000c080033b0635e0803c080e453002398807e0800c5f0053fc804808bd7400ca52a74800380800959578488806608115ff0004dc800c,
  0x25ebc001c08006c50350ac806ea982380064080028300eb508002062b84002e08009eb001fb08078080071f004140811a08003f5005fdc81769ae0a0018a08002bd7511ac81e6071dc003c60800bcf003624802a0812f5b0031e08080209ea0000a08016250023dc8002080083f20d42880340800199016fe0803208025810d21ac80180802a2f0016dc8010080075134c64480080dc44400120676d80090750fe8001e088092d00003481260c6a3000460801fa505f7b4803c4d496c001408010b118f7848036080094301b93880126155bc00b8080091d17d2c48024080003d080006b2533d500a4081e9cb000c04803a080152b00f2a080f20803cc700090481a20800ce312d1888074081eadb0007f081420809f23002094801459fbdc011801f3ec01e208001d3055310817a06688c015c080097104fb3480040800e7500183c80260801c5509227080d609be3c300000c80b40a84e0f00000c8018370cd4001a,
  0x1ca7a80026217f040016080163d01e6c080301358a00044910f78000a0802fb300c1d4805a087a93f0000f0800c080132700c108804262a0cc002005b8ec001e08007570a6f188004091a1000cc080013d10c0c8801e0801e8f0191ac803608003d108006a3007051019204ba5c035c04ba4c00402e87d400062206f800680819bbf0000e8804808012290613788046080161b010734804e080009d8031c0800e08101ab001a24802e25ac58001e1080b40060080151f0a0d4c805008008530023548004031eb40014036a34001608000490310b0808c082116d001388800ab162dc008c085aeed0002bc80529734580246022a7c024c0805aef02a81c838008069710080cc805a080326f00061080460579fc00540800089020d84801e09a62000020801c1300122c803c0fa27400060743d8005a0a652c009404cd1c001a1b3ba8004e,
  0x8004c70079d4817a1e7c9800a208000e54aee24800e104af801360877bdf00005480f008035e7001d1c82be080006108001b7059a61000e080188500220c8018bcfadc00100313a4008c080159b022c3c802408021fb002bac800a080c5d7000f00802608005b31430b4806438ab04007a0807303003c28805808003d75c86c8804208000e31859648080080038f1d656c81840803cdd00146480140898b4005204215000020821ad50000a480548bd284007c0805bb102cf348026080015b226f008022080705100132c8032080914f0090688006340bac004e0801d69006670802a0803e29000cbc8004088946b0000cc8080133934007e080c4cf001d988010080370101a9b8821808016af013d0881020802c81002bcc8240458ad400221e60c0000601db5c0078080c3c7002ebc8162040f80001e957a5c00240801279000ef480425b957800b649d0bc011416897c0126080031d0063e88070,
  0x12ea9c003002f46c00082abda400e4cf9274001008017ff281e44806006d7f400300615b4001e08541a3000138802408176a7002310808a080316d000c54824c54054c001808010af046c8c80300805cbf00041480600801d210023ac807a1095a000900802b97003400802e0806f9d0056f4800e0805e5701fc28800408005291e948080c010000131e5a00809808090730030b080240a79c800780800af11b85b88624081023b000d70801c08013c300196880500800359009db8802a08030a90026d480300809e33000c048028080296f077f1c802408089390028a4803808098cf00a06480b8029b140026062900005808086c30020d080200817e7f0000d0800617f18c000a08000c508003c706e5b100060801cc90030548008054f8c0030196d2400b8082f3bd000054803c0801541000dec8026080003b080069d091cc1001c05c7d801160b7c7400102721fc001208003130226f8801408017f50022d081ba,
  0x8005f302471081ce04909c001c0800065080035507944d00120e8f0800320804c1b0155a480540c5cea100000482560f7920025a08514e70000c480a60800a6346a820804a01dec400a80412c4002e088c19b0000608054495af8004e566f1c00a473b41c004206fd10001207aa64002a4ad7d8009480ac900024080850900538881166a4c84003408000c50c0cfc8006080025f594e58800c08004c11ef57080620b01bc001e43cf1000360c5834003a08018c10012f0827e08000c736a984804eb236b8007e28130c022e696e2001500409000072080006b08fe3c80707159140042080157f021f48803c08003551746c0801e080008b01dcf48002080517901b400802898df90008c0a3b280028c7d898002a08000e90e56bc8074103934011a0802db505ee08826408058f1001a30800a0826ba900048c803c080068544d03c803c,
  0x7eeeb8001608012b5006c5480260806191002fc0803cce2348002408001c903e900802e0801fd30d484480ae0804bdf01a5c88048710c28072e081352b0040e4818a08015b50181f880020651d400060809f8001675435c002608023bf00334080120271fc000a4810f800240800d03063cc080780800905010830800608006df00585c80140803481007bd4801c9e1fb4000c1df93400360800e3b044b20803c51ce88015c080047f010a7080b64031ec0006080019906ba5880040422d0004e080034731098c8014613d5400161d6f400018207570012814554000421c42c4003608002f9188ff0809a44547c004a0e37c803d04393080156080f77300012c801208000d3080017b0119e9000e04e274006012863c00106192e4008608018fd0833908028080c02900024080140800acf00c448804c047a00008c080058f002b28806c,
  0x159e88003227d24c00c6080d7830001d880040852a1d0000c080f208002c54e934c80ae0d8f80000c0800be1281d3880226a63440036080291102227880320b1d540064083f10f000444800c08000a708001eb1a43fd001401a20c004608006410038408030080991f00042080540616c8001e2f1abc003208013f907a66883a851b8480420a0b718006a080868700a62c80302ba1fc00ae08008f57cb0d880601be4a80036080245f001df4809c41b9440006043f98004440a300008e0800083080013741676d00260a17157000008800c080107914bd8080220a2f25300000c800c08021dd0e59d48008080a87d00340480101982ac0030080931f0077648008080019108001cf00b84d0034081c6c002008077210052cc800a08785800740208a000d0089e1e30000c0809c090a98006c86ef500006080035f080045d0121a500423c56a000600252600086102d1c004e,
  0xcf31080018554b0800140d0910019e0817ab900011c821408001af00983483b60800119017fe081c6ceac6c000c0bf07c000c080033d00fe3480020802c9f00826080280800b891eb97080860c224c004c281e5c00060802acd0010e080302d5f40003243a02c00421c2f08004c0800ed10012c080a8080078d002550806008058df010d708060333330000e579974000a157bc000060804f3f00daac8050099c64010e08601f100002880640801efd000870805008117050005f0804008048b900c330815808020fb1147608016879a740012080462500ff30802c08000ef02c408800605c834002a08088ed0001b88012275644003608002e30062c880842ce1c0000a8bf98c02f4633684002c08001cf0522348384080c311001cb4803c081f3730002d480a8080183519d824801e160520003c0800e7d003a78800c08006a107769080365267d40016,
  0xf686c00240803497000ecc800608007cf007328801616611c000684abf000200266b000180687a0002e080dac9000834806828bdcc00220800bb906093080320599a400168f322000480810ec50001b0802008005fb002e308046080002b089c6480b0084764b00008c805a0801fd313bb9080282092200002087e90b000044806a13e67800b62ac4fc002846440c009e080201b00afd0803c061bc8000c080786100064080f0aa8ca001022847dc02dc1d64ec030a036030005c080092500b79880460851c1d00003c801e08000df089fd0800cbb642800ec0802d1f000f2080602ab360001c0804d81002808809c08119e10015308002049b7400640d1a9c004e080014b529cf8800c081d20f000870800e08008c304cebc8046080096bbd73f88008b9afb8013c080025f2b16408002083797300017c8046272130000e02ab540046,
  0x8002f50052bc820003380c044e029580002c03b648002a08f2593000014800a0300c0004e0800bcb23f6ac8006d121e8003608016d308c874800e08035d5006bf0800a04d7cc008a0800aed005b6880085c0f3800b808000672b6848809282e5bc007008000c10800773015505000e08c82800242f8280026e0842c710002dc800608004eb0350b8801ad4758c00060964a97000028804622f95c001e020df00008026a80000c379ee800400473b800d808002bd01b0a880c61e9ad4060842e74c006048e3b40048081a7f1001e8c801608334090003608008080163d0ec9f0800a073f8c002605e930001e08002770165dc803c05aa9c000c080142f041744803403156c00620800029105f68803ad67d3c000c08045ef0200948008080040900895480a003963c007a080005308001750893c9007003e5680192081190b0010448644,
  0x1e6f98003608041ef00040c8006083020004e84d45c00767f5af8002a080fb0f00015c80960bf20800440804c7f006b308034096dd0b000018805a568a1c00b0080033558612c80040814cfb0019ec870a048e3800125fab24000a082b5130000c08006081e1ed0001148048080061f15e7e48032c22f4000040607f8004208006f1322b0c80660802c17005a4880120419c4000e03ee48001c0803167017550807e02c82c003616f1280032080076d03b9e48024080628d00543480be085667d0002a081140800293007e48808c0806f83000260801c080aec5001db88020080156701aa58804c0239100014083356b0004d880460805afb00a9ec8044074d7c00ea080071f763000804207d584002865d33c006604bd20000c0ce1d800600eeab8000622850400240271140012082156300051080e00802443000dd081b43904380066,
  0x47fb1c002208000d30877e0801a080022302948c803438193c002a286ad0000e02cdec0028080083f002a84800c78c6fc000e2163b00004080059300bfe880ae174b7c044a080002908001616dabc90390080a91b0005b8801a01eb140018088abc000608001eb00b1b8804208013f919d7a4809a080079d054b10813808001af027420802a08002bd0673d48032084b80300003880340802aeb00b70080089b653000240803f5f0315f880040818eb7000120805c080109305334880245072600036081240700019c800a4a17e000082922700070081e5b10019b0807e080095f071cdc8018093b0c100000c803208031c30080e08046183cfc056a0800e5d2718c080a82657700176080023b4fb21480060801f39001198800c0803d970506e0804e08347d10000ac80060a682d7000008800a0800a7501ffec801a52927000d20674bc007649abe000f00800581063780804a9923bc002a,
  0x802a730007a4801803549c000c490a6402608f87a4013e88793000160813c750000cc803c0224c4006c0801f0d19161c802a0a9080001404c94800a60804a6b00252c806817137c000c01af0c00060800115080014b06aa1900a00800f6700dcc88078080146b000d988096080183b091c44800c33b39400420f31e0004207986c003608071830030f08038080004906904080720809e8f0001b4800c57ff440022080067906cd80801e0802681001e0c803c0801f0f01afdc802401f6bc002a0df530005a08005bf0d98fc808a26b8a800c008000b3367fc880080fa118001808017b904be4880042c72a0072c0c4bd80012091af400b6084362b000178805408011d702fa70809ca9e12800a602d1a40062054f980072d8fa9c003ab35dd0005a08027370312548032081772b001b58801808037d5000908803a082c8730006b48008,
  0x224510011e080ec7b0041048056782768001c08108a70003908038031900005a243a3400343140ac0054023f7c005a7c507800360800b4700678c800e08006cd022c0080580375f0005a080024b006a2c800e3cd7800114979f7801083672880210db749802b80800ae7001b38804601cb54007808007db2f2a04801455e25c009a080006b08000c10274e1004e08029ed00155480021b6640018408004a941575880020f8774000a080085d0286208026084047d000064805808050ed00ae54802a0805c09002fd080840803bff027af8812208183d90001ac80660398d801da0242ec002e0852651000048800608005f307c8e4802c08004490040cc801c2894dc001e0800053a105b0c0fc02af1800aa08003fd553abc819e0800259057e9883c008055630004b8802a080ed9500085c804608009350047b8804e8b6fa40006080a715003e40802639b36c0010,
  0x97af6d000010806408005959f3708805608003d108005c9008355003c080b311000e9c804608000ef013c6880c204788400a017048400261aa66800c40800089693600812209c1f400820803e0f004728805c08000291f7200801c0801369080808840a0801a4d017a4482e608008bf00772880320ce9d40024080188500094c80487b961c00120800fd95d9b988012234db4001608180ef0005288014080d2f100109080162adbe4004828731c0032080082900881080420ff58c004002ba040216138840001808006ad7ee1f08066080430700e724808a08000e50134d0803808036530007c080a008000c506c0008020080091d4caa40801208003df012e5c80480803b5f0062d4812008005e7007f3480462f5a40014608023bf01a36c8466080095902050880140800a212687c080180c99d0001eb5939c00d6600498004808071e10014288044080ecf30006708072494e9400165d108000f8,
  0x46938000e08024fb00088c801e0803835000fd0802e080059902565c802a080008908001b70c95a1001e82a10c00080e8724001608004c108005090053590020132b9802400801b8300575880b20801c191237bc82f00980971000014804608003470047b8800c0818da50000c0804225e63c0014080268f00359c802808037010044048038082ef5700077c800a08004d5022440804208000bf03959480ea4317a801d416e9c001d4080016700b298803e080156507b974801208110c500183880d602badc000e0a0c2250000108054a1e3d8001c0800cbb00e79080ae059d9c001a23a64000121f8a0c0060080aa5d0038bc80fa11491802d60812ef50007bc8030500454003e20aee0002a0b68fc001e0c45d0003c0830aaf00005880ba1d2d4400060a09e8002e022e0c0020081193300018480163548d0006e05acc400365215a8000a0853e570002348092,
  0x4546d400204525fc007c14e9a400200d300400ac0acc59700000c801e080035501bc008038080374f000bb0801e073004005404846c00b208000c534e6a8801e3afee4013a0a02dff00000884a20808fe1005064800c0b4aa400320801f51008128804e08001cd01c8a4800a08000f101c638802c030b50002208028bd00260480680bffd401aa080107b003bf8802808000357cab6880060a9df2300000c8006080008b08000bf04dd01005a08bc98d00003c804e080166d00beb0801e08003d70499a48002030a70001856e040004e0800949002ec4806603a5f8000404ed50001408001851c5c98803c08005f3003ad0801689144401d60659c802380331c8004a2c911c01ce07935801c60b04fc002a0f061800020800e7100f01c80761ee808003205b964026a080006d0466f080360a99cc00a05a2ba400120f6ea0003c,
  0x1d2f400520806ca9010da0803c081acb70001f8801a0808495006e2c80280818a4f00062480380801613047bc4803a0800059059b808006744b34003604f90801a008071ef006a7881601ae0c800e6761bdc0034082b6850000e4801208002810285f0800c1ac118006e0ddb3402b001e65401e208d7a25000058801208006d301a7d4800a277c20000e8b14d4000a0936c19000030801808035ef03510080480800137080013916daf100020800287080036d01317500169474c00042dcad84008c034364001601e2b8002a02460c001e027a6800ba080075507f65c805a080052f11e2c0801e7daf3c0026a230b800de080069d2f7fec81120803b21044e9881040300b002e810918001360800be108805c82fc64487c001608012bf04f5908068203860000c0259b8000a08002f508004c10095c5001808021f500afbc802c876cf40034080036d04392c80fc,
  0x839289000128803008001a50599988018080092300d8888058023688002a08030a9009c9c801408013670381d483000808f590013948264081dcc500007c80100801da50059c4800c4d2ecc005008005fbcbfccc801608a24000440800f530323d880100804b130259c8801803e3b800120328d4009eaffe28002a15f3c4024c08df4590000348108d1416c001c9db9e4002c08088190005d4802802ed3400120e62c800a805764800360800b931de64480366b5b60000c080130d13e7c880360c6324001e08025f90007e0800e08000e908001eb010f95002e08044170012788042049854002c13e2ec00be0800a8105ed1080240800119379b78802a0802c2f002fc480781c4154008008004ff00a15480b8080927500023482542f812c00220476e8004e0802c090083dc803c080696b0006e48030049e6c000e08d113d00005880060801ddb008174809019c4d40114,
  0x828ced0000d8807e1b31ec003c85322400061c0e1800080e4b68009408006bb03aa708020080b9a10003b0802a388f7c00100800529002b5c8066081edd50001b0851649cca4003012a4ac005643a938002409e7d0004c08000590abd3880b69fae2c02bc08014e309de9c802608000c50800191024299000408016bd003d20809208111e500017c80180960bc000608121b1001900805a080b0cb00015480180fcbec002e3000003d9ecc080680803c5300bb108006080010d08001b1021a0d003608004a9064fe8801c0800a49d32b4080062ca744003c32aaec00320800dcd003698802808539750002b8803c0801f9700ae3080360803bad0328448002080edf70003a080d208008db009be481e060721c00c61330f001b401a4a8012c08004a30d71f0801808673c90000c0804205d81c00921cb50800102c4d6800184b3c18001e08070ab01be3480385fb66c002a,
  0x80010700f5a0803e080013300df6c80480817681002894800408ce2150000248014323d440004080017f0226ec809808016e12b01fc800641942000360805a17000acc806a08000650367e0887e0802bfd038f6c800a083861b00033080260806427004a2c80063667180010048258005603172c00480800fb50155d4801608015290012f080560def440004355a94008608270eb000430802437cd680004045a20001e09701400567359b800105fec68000c0ee8c000c008074e10002408008080065b006730800c08076b7000bd88054080026508006cd00ba7100106c7170001a080003d107e1c80707c9ac4007e08001b108001cf012541023c0990e803660556cc000c02435c001cadd93c00f202ba38002a0812c4900092c8046af11d800c68024ac014c04b274005e080263b003768803e08033f1064d5c801653f6a0001a0f692c0022,
  0x790bc003807b02c002a081578700104080400800067100440803c081c703000288805056ed38009a08000a70376ec800e08003ad010178803c030ee000883ecf7000ec59c3c8007c36648000140ee01801da50705c006608389dd0001a8800a202cec003808000650310c4802808000d3011db4803263d3a001a2039e64008c1b5c8c00343e5314009e0d17a0005e08002cf008a24803802c93c00041056cc007a0806283001538805a0800151902f5c809404835400f2061c28006cc8416001840802e19000ac88198080f5802044616a002ae083d19b0001cc80040800f5b0e6b148012d32ee8001408022e101e95080100800fd3054270800e1b09140078020a74003c05e2bc001e0a919000b4080013702045880100483d8004808000b50251e8806e0ff85c00461238100078,
  0x31bcc00263bc8a0001208019ed0011e480ea340d980006080a9d90006a4800c0c54b89000004801c0825b4005a0424c80068080c6350035088004080002f080008b0fe3410032080564b004cac827c08002ef00c7f4801c0801c99001d7c802a0d36c800d825f5a8017c0800b03009fb082c8089af7b000060804408008bd01c048802a0813b890000f480120801dd70898a080048cbc38001408034130053b0804e0804f25000d9c80520800251080040f015031003c080079d009af8812c0800097026b20800607f4f400e02a0e2400280802861005f4c80c608017f51b6ac8802408206510005d0804a56777c006408018ad00093c806e0823e270004188010a87bd80054080215f087090801e0a182c001a1a1b00000c080417b05a3e88078080503f0003e8803a5a7d3400720c65a001b608001f30194c4817c215b4c01300807e71000cfc804402dcec019263fcb002020801a7b0035048054,
  0x2c320000a39daac00200c0a09300000480a808048010036bc805808003590111fc802c0847c4500010c80426aa59000a0080013d02607080260800ad9a28e3c80220802ff9000de0800808003a16fd3d080120809aeb00041c80a202307800fa8bb8ac01760804e53037a38829a089533b00008c81c6292e18002408001df3a7280806608330af00009c80500249ec0132080143b000e508006087aa1d00004c80880800c5b0084e48026027e08005a76273c00289ba3e4016e27c4080062081d6bf0012f480d2056c00000a080085d00867c80060800f4d013fe08024082bfd3000108801201df7c00560800125055c1880520806f1f002814846e0809f95009dc8817c0800d3d00139080180800c25004fa080600800287007de0800422f36800560839709000094803001aac400100316d4002a1976e8019866dd5800140744800106080401b0007bc80de080038b0047888066,
  0x800b7b3e5178805e080955d0006b480d40485bc00660803469062e8880288ba20800082ba36800400800517142398804203fe1c00120800b1b01cfe080060909b4005424abcc00e60688a00064080004f08007eb03fa69003e91553c002a080079d0073d8827c8f8b50045008408130000708012080033507ad8c80d008158ed0031a480a208002698a5b38804a080082300b264805e0802ce10004f88048050b68000c0806c31000f30803c63a3c8003c0800c0b0a4700800609bed4002008ca59700008c803a0582c000a2c656c4004e06df20002a080e1d10010a4801408223f900062c806c06e234000c35e9f4004837af0c000a0800241080025704f111001a08030e500182c847822ba2c004e11c1f0000c05bc6801860800b7b01c47c806201c3b800dc070350012c08004cf004d58802008001cf080038f033f39000c08016752c5ac0801c082b0630003a88014,
  0x133a10010a084d2e500011c80780800abd1d6e84803c1be5e4000a1cd8200020487e200070084ab070000c0802613c9b400284924ec005a08001cd70bb1081b8080570b0055008022080069d13f1948018080022d05255480560804adb0010a080462ea4cc026608a660f00009881aa14303c0114080003504525481080800593015f5c8186027230005408008db887f0880f60800e950adbdc802208163750007988002080071f02aea480040800199022bfc8018080d04b000c54803c08007090524648060b6ee54000608000650b8b78802614644c00180537c4005813608c010e027e70000c3a24c80078097af5f00001880b0081763b0006e8800c08015bb00bdb080400801a03129810801208d81c0078080275f0214d485600825ad100086c80460802f11005fd0800608072e3002a3c800607a9b800d408005cb66a130808a080373f0008fc805a08a510f000028809a0803517006ef4806e,
  0x3082b4004c0801acf00456c801a09e83b7000010805e080477d009d14802a0800b2d1914008008798a7000460800d0100b13c801a344c90001c0800d69016548803e56d90400640815bff00011480540839bef000234800c32049c002009c8bed00001c802a06e4e000a00800751009120801a03eb0c000a08000df01cea881ca080c7bd0013548232d38f60024e1c6e5c0030080079d003cbc809a219450007a08053ff0003f4803608002091f8d90802a53dff400b21c86d800061cce840078c97b5401620858f690000a880925d808c00ba0802359022c4080160800277007254800c2e09d4001208012b9012888801a08008bf00b3cc804c080201d00159c805a08090b9006768804e0800a975c2b848002172a3801a40801d71001e1081440802ccb0088488010080771d00ff18801e0805077001314800688248000780842dc10000f080440802627009058806608074390002e482e6,
  0x8000170c96a8805401b87000ae117444003893dabc002208be60003616effc0060080c59f005994803c080028101edec80240c5a54004408c653f00007c80460800059080050908bda100300800419006cc080323c3fac00dc0800e9b00300c812e6d817800a60802923000bdc838003da8c002e020b200080cb9660003408002f5006c48818e08f3ec00040802e3f0155348062034b7000c613370c000c07574c003a68a4f800023303ec0084083c5bd0003f480702af21c001808028db09893480500ca6c4004c09f38cd00000c806008001c16a9adc808c0809e510086ec804840760c008e01f1a00042080100f1e9c5480081f3dfc0006078f40006c04d768000c092530000a083c7270005c4806c1cd93404348b8d7c03c408006c500bbec80020800107080026b02cd110046567e340006095f88003e,
  0x8040df012e6080640800c318c680880c201cb3400280800067b06c1c800e0800d850354e880b40801acf003080804c046ae8017408002bd02c100818808004bd06bcf08148082aa003541aad08003c08012970015c08146080068308007c300313d002e2bb078003013f0c8000c08093ef0004208032bd578c007601e810000c080f60b000d088042087be6b0000b4800208f5d0007608035e704545c804a0801db70099508018080da9f00044080a20cc6dc000c0400e4001c02b854000e04e1d0006008097510005f08030a524d0009a08006fb050d6c838c088634b00008c81680816ef500053c80a008001c900821482f603a2b8003433fcc0003e08be85f00002c800aa82f70004eb3a204002a0d9a40002a0800a57006bdc8054b48d84003208ad7a9000020809c5f7e78009a080141b0235a480e008006f14e52e480be8bffc800020803067078c5c802e,
  0x800eed06de4884860548640038082fcb100010c804608002392d489080120528e4006e081ed190005b08064b21a1801be965b94003c080c2b30084f48108414b84004e085c8f30000c880c60819c550003ec80287a39340006080085d005d00804a08061cd0004dc802e10000135520f0809c08017b30b812880080800a67002ca880de08007eb8d0dc4801c0801ea103f414801a,
]

theorem S0 : RSFrame.seg 52999840000000 52999840998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014014414100004414504514014544140455510555554514515514105514545545414514554515515515545115551415414155554554515155154554515554554514555554545540554554455515515544154505554555555554554515505555154515515514555555555554555155545545555554555554555544555555504555555155555515555554555555515555555555555155555555555155545515555555155555555154555555555555545555555555545554555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999839991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52999840000000 52999841000000 52999840998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014014414100004414504514014544140455510555554514515514105514545545414514554515515515545115551415414155554554515155154554515554554514555554545540554554455515515544154505554555555554554515505555154515515514555555555554555155545545555554555554555544555555504555555155555515555554555555515555555555555155555555555155545515555555155555555154555555555555545555555555545554555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999840 * 1000000 ≤ n → n < 52999841 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999840000000 52999839991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999840 <= b) (hhi : b < 52999841) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999840 52999841 RSData.cov b hb hlo hhi
