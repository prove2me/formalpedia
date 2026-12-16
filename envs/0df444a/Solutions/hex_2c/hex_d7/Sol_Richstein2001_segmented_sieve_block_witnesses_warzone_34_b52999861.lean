-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999861
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:09:32.645024+00:00
-- url     : https://prove2.me/submissions/1a1ef178-9e4e-4be7-b34f-ee9b1a312e4e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999861. Every even n in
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
  0x9acac00420828e0d00007080520803ed70013ec800e0859f810000d080f639f79c012a0800a3d00273082a249349c001008001010f000c80200801675025f1c80be0802b3d00e790802a08000c10800305018d7500b60207d000a8080012508001610c052100240df888005a05327c006a370b30003208000fb059f0c81bcd5865c02282a9af401306a36d4004eca0308003c08668e900003080140857d49000068803408001390146a0808608037030240d4802a0800d8d004c4080160698dc00840801e0b01b96c804e08002c50178b080c008253000082cbf6001e69ff3ec01060800959062b388048109608004e0803109000564800e080115f001b40801807a5100018ba4660009408000a3080019901ed990068d36c4800a00800ceb001968804208041e7000834800c08000df206ea4802a080468b0242b8800e191764002203b1d800260806cfd000a64806608002cf06b74095e4,
  0xc113d4017e90ee8000082ab2900040080e2fd0001b0805a080d1b10011048014c062a4002a116740000a080135707fb24809c78ecf40216083618d0001c8803208047510233bc805a0dc63000588f4780003e080d3b100014c802e0800aedb43408804a3f7fe40022082bc7f0001b080c855c8400136080dc6f002acc80aa07ec80009a7b73bc00203af6fc0006080bbed0005008052080001f08000670a25c501e60810f0000e0800e5d0154cc802e0802a1d005dd8800209727d1000014801c08cc25f000024801870db7400320c36e8002a0800ce30043fc803641625800f008008f9006da883f408012d116b840800e66976c00580832a3100078c805a080e219003b408026790acc005801d79c001408a8b35000044803c080085f79caec80dc07575c016e08000e5080031d017b510018086e11700012080480800e59030b1080140801639150fb8802808035c3039dc88002,
  0x2437400018080000d40e6d080360806ca10071ec800a0800305011cd0802a080ea6d0004ec8054912a74001808007b508c8748032080004708001250cb80100400800a39001980807e4d2314006e0813e77000d2880721eae9400461354f800fc210cc000720a377c027608000354969b0811c0808bdb0059c8803049f4a8006c1000043612500803c04b0080042081714d001ec480540800e09006b9c825856ffd400be080068306c2d0802006b210001c082feb50003d880d20800175021bdc802406824400f6080156b004ce0808a09c924004818996c0002080518f0008088016080008b021b1c8038080618b000604801eb44e200136080017f01575c80aa129b200054080155f0043b8804207da14000a08000e902382080840800409524628804208335110000fc80368c7d6801b60805a1300047480020377d8002ad4d8a4006408151cd0000cc8062082aaed000748834e,
  0xda2108000a095bc71000024800817502400840800617237e0c804e08018370059f0806608019db0009bc803002203c001c080015bb14734804a080491f0027c8801e027b2c004e0806a3700e6c080a0096c00001a496b2c005e080946d0013508020213530004c021b8801a6645374012008006c500a244850e34ee10001408442570002c880040800049049fe08014081ab130002788004085fb3f000030801e08018d905f54480e40350ac004a03041801120802dd302a78c80209f6d340064d21eb40026aae8e0009c08045af000b38801c0800565739530803008001df00d4d0803e0806a9300b0ec80be0800d2d032748815e080151f00124c80122753f800040800e350067508030034230001424e81802f409ef00048c05e508000a055ddc00de0800d2b030108803c080006b080008b0a4521004e03ac2c0008080150501b79c804608001eb080044f0095890014,
  0x34a3a400dc01da8400de0431880270098c75d000018805a08a83402a80801039047d94800c040e34005a08000ef023fc880280830cc50003488018080051b006f4880060800ac101890c807808000b3065b44800217ce1800060800d13004b748036080033b032ef0801c080123700a398800e8ef54c006a03d608003e0891b0500002c8012aa9e480004080000b0800419288001009c9d75380008080164509ab888024190ab0000428c488000c329790008c0800e4b0043a8801602016c00304dfb5c001e08005290039308062a0f50400f60803e650028c080a8081b1b50000b0803c09beaad000008802a080010101298c80be104b3800d80805dfd025e1880d408026d5018f5083d6080ffef0048cc80a8029cc400f80401b400be3d43e80018080005908002dd09b239007408021e90961908016080c20300045c804e080023904a8f88048d0855800e40800641004650802c,
  0x988f8001e3d353c00aa2978980022084d5e700033c806208000e5169ea0807c0fab4800600802593093af88122080003d54c194803a08049df0003f080180827400020080f7bb001880801e79dc240054498f9400420806053000ba88240080065504ca18854025ec580058ac46e800140c5fc0003008002cf09a420803a080010f0b1f5480ea9e776800840800ab5046b3080261d66ec000a05ad5000120806e93000b04800c12b3ac001e080080f0661c88012487ac40030316074002c0c7c0c0048034d540154080247f003b7c80420802f8104a6a0801808002e700fdb0800808f1af300002080160802ec300a314800e080269f01b388800a08020650062dc800e08008ad001a488010149058010a08017092a87d4807e0803fe9004bc880464656cc005ab79468000208015bb02522c801208051f7000cd0800415a0c800360be23c0338,
  0x34c19c03a60802c6902b320800e467e3400b40801f990e21cc801c080038f00506480440855c1b00013c801608460fd0000f0800806a0a00022080d2fb002bbc802a4a90880062080166d060a6c80160800a316146b880380800329017db8809a08005b3014724801808154d300057c802c133ffc00122ca7b801ae01ef3c003c027eac022e873b2802a234affc001c01f2fc00fe08df717000020811824891000386efc800130080011b0f2520803609e27b300000c800c0802e01000bf4803e08016f71ef52080880802b7b000f30804a0805c0f00048480242887c4001e080089f0028d880720802807007e8c803a080019102dd20800c0800071055458804408029c304b500807232be94005a080042d17b9a88148080ba5300019880b408004fd0047d0809e08017b903514c803c821284044a071528004008002871adbb88032080222500072480582884bc001e4b66a80030,
  0x57a10013c0804c79040d58810412f250023847e6800248bc059003a208008f90177d4803402084400060806929004218802c08015c1006760802e0804c7f000a8c80120800c615f7420800238e564001608003e500fb10800808013d5022f6080700815e510006c0805003a220000a024024006c03da7c000e0828d8f00027880400febf8001470c9d000160542f401020804b65002ac0801808012b500231080e404bd98018e02906c00fa0fb598002412b37000080800d3d002ba0804c080120d002358807203030c00240802b6905b3d48066080179f030390808601e7c4002e08005ab01e61880c229573c00b208010c90c9480805630904c010e08005cf01d48881f8049b58001c7673700018282960004442836800122d067c027a02cdc0005608115570001048016080021d02ea28802a080444b0087848014,
  0x3b17400a0080123700cfcc803c0800647138504802608af60d0000c8803408052e50003008188c04bb001d4440698019608847450000248024080008b0256a4805008000bf07e1f4801e427e28001c08001df02484080840827b510000d88014ac86b0006c0805c51000538804608182cf0008948008080033708ffd4803c0ec504000a08003f118cf90804e176154006e0800bb710d2e8801608003e501971c8018080a7fb00017480500811c0f000cc4801c0805ebb0007ec80480727440012086351b000030800601dd9c00380800dd302c674801008001cf02a60c802a080726700024080200801b050308008058080201d0012f081740800191023b98834808007b506fd988132080c19700756c81f20802195003bd0801408005d5101218800404dfa000380802ba900a990809c3d2a780010b76b28002067d2d800121e3f34005208039bf0015f0801a08016ed0099c4806601c0700082c172bc000e,
  0x806ca900ef08802808f155500001880600805bf1002c88802a080671f009f5480200e8154004e08002bd02525880464db7340056298930002a080abc1009efc801e2060c0000c0800a31001ef883040800035127b60833c080266f0087a880200f32a8003c37f7b0001208000671ff474803a080083f0021488012080247d00062480020a7d500064080028d078ca881220807d090025948078080ba29002fe481d8080e61b000c2480380800977a602dc8142080024b1918b0810208005d103b9f4804a685558011408010511bdb10806a0800aed01c7c482c608008bd05e3708006042fa400ac08000b5080012531c0bd00300800d0f00459c802c0800f0d002c84801001a4b4003c1d838c005404ad0c003608062510003d8800e0802d3b0008ec8048339904001c0649d4003208007c301d260809602698c001208e9900064087fc8b000078804e01cbe40078080193116662c80a408004cdbce5dc8384,
  0x4f7a5c00100812a4f000dd4800c0800e95002c3480603b1c2400184cf56c000803938c005203c228001a38a2a40084080139f2b375c80be080076101b7b0806208003e5032bac867e0a9c9000cca268f8001008000e501d808800c08058f90192c0801ed8726c00ec0774f400281de65c00200800a9907c6b4808208009adb9a9d880cc0804771001c80802c1ea808000a068214002c080dc7b0004dc801e0ea680000a04fe6c00c00800c6102c03480128784d800621bd12c00040801b23002f7c807e09150000ae3e69ac00b043e4dc00661054e8028ca6aca002600964dcd000020801e08397f900004c801208002e30152c080820800fd9004ac480360827dff00027080620803b710582ac800a0800eb138f7d8800c648d200012054ce4005c080357b001d2c80ee08002f9032ce881fa0851cd100005c80a09daebc0056,
  0x801777212c0880361aee5c003c0801fe100cfdc804e080489b0063f8806001de5800600802605000fe882081ca9e8004e08265fd0000e4808a11ce980080086c8e9000098803c0882e0052e080204d0022fc800a080fa9700105080324a4314004633dc8000060815bd1000a8c80cc6cd0ec00ea3b1138002a01d8bc0014080033d13ea0c80223660a80006020094005a04f3080020080011b04df4880781c2e9800060b573c00060802593034fc080100e4de0003e01b08c002e09a75800a2081823300021c808a0801565002bb080208d5090008403ed08006008566ef0001a881ba0806631002364832c080607301a5e482d0505714001017571c01ce083db9b0003c080200815b89000880801c13d148002c95b5b0001e9c1e340004031fbc00181a2ac4007a08e4c6b00006880467dddd4008c,
  0x803d3703bc40802a081286b0002dc80245f5a3400a4339ee4008408000e3035c5c800408015b5010ddc8042082043d000228805078c448009a0800d210335dc8218318a34005e0800b9b02be78816208003a9018b7c807408385ab00005c805a65a14800640802a010080a0804a16377400841df5f4002208006c5002700802c080079d019b2880060805e450003948054080b7470064948006301438000c03a6100036080266f014344801c0801f85002c7c802a08ee7f3000048802408000ef01923080260ade0c00340802519020d3c823419b42c01a421e1b400a8080483d021b0484080800fa1003894804a0331b800ba19277c000408001c90449dc801e080085108ec808020156440003609ae0bb00001c800608075eb0010b8800a08cf74500003c800eb734e80012080aa3500bc9c80240800b8d10bbe480ac080056525aea4806c08055390036cc80540afbb400620805345005e10803c,
  0xa03acc005a107900001c0260880008080594b00822880820805ddd00ae24802a1c8de0010a08114c100352c807221737800ee0800283010914800c117e64000c08164ad0012cc801a2272e8003a08009a9002c0480744f30dc00420831e2b0004888210b5928801560800b1104c9b4800c01ce2c00b20808bfd00b40080cc0944f4f0000188012081064300282c80fc080089f099c2480300334d4003843373c000c0b480c0036048118001c08021a1002c40809c080f1150005e8807e0801583056cf4833c080033b035c7c8060083052d00024c800e0812ea7002a38803a75402c000219e9400084080763300abe8807802e9180118080093500349882de0bcdd40018062024008a0808233001748801e0805243002b848046471b7001f408000a31349f88058080317f03bbf880320820e330006ac804208103e1000110802e080062f02d384800c0810e1d0000e4804e,
  0x70fd90002e4d05440014692e54002205497800680806d3900294880480359f8000c080008b037c708066080111501cf6c805e081937b0010c8804a080061f02593c803008262510000648034080030504730480420bdaf8001a4c0f940150080442301228c800a08003476257a0804e080215f00b22c800c0803f5f009d44840a081ae2700047882380800e09001548803201ec7c002402cdf4006002555c004253513800301ccc780028080a9df00667880560800cf100a844803c0c3814005ec9256800600800e9500b17880241eb220002a080022305c9dc800c027f6c005001ca3c0006080080501ad38803c08000e30380908004094c68009008d40e7000018804a020b9400643f4ca4005c719cd40280080058105e644830619f9f8020008018c10cf1e8800c0800ae72372508096c7825c001207b160000a4c4f64002c,
  0x803701041bf88014405b90001208f1dc005a080c757000698804e2a880c0012080015d06b728802808e3bc1000048801a03c91400060471080034067740000c082885f000a08801e03873c0038080cec90037b480700800d8112fec480d208000b308de888024b64e10003cac2408005c08000df019f0080c0a64a80011a0800ce50650b4801e1737d001c00447900182080bc4100037c84ba08002511d70a8800e141524000a0800b510069a8802608006f101b04480580805b79002eec80920800d85005ae880240800011163780800c031d98003a099e940012334350001808218dd0002a0800c0806c5b00af988032025c3400884780ec004e08142330000d880187491480024026100000e0802db3000524803408005950fd7c48024080359b000a8c800203995000662476b4000408000892239ec801a16ce08001008019fd001068802c,
  0x805c1d013388806608003730139f48432a4e7a8041e08024a10438fc804e080157d000d20806e081059d004a24800c080469d000a1c802e08022090016508054082207b0000a8801252d8d400540748d4006019080c011a636588000208003470052ac8012080531d01a440801e1815bc002a27aa9000120c1b82b000004803408bd841000024803cd57b9c001e0800065080051b05f07100144c5238005402cea00048d79150008e08004eb0399b485be4466b800b695367401800800f0d0046f4803415cffc0008080285d0009d480101d56a4003608005d1077568802c512c90004cbd2e08000208006410025e4808a144b80013c0802f41021c4880b408356d700036080260bb775d00000480240ada040042080227f0c86d8803c0800557011950801c2b9f68008c03c440001008145b70004e0805412610800601648c804da0808d790010a48306,
  0x49cb740030080032903ba7480340803335000ad48030080556702a6fc800c0a37ac00080801da50008d4801208020650024e8803c6efed00034b6e7e800200806c83002d6880280801877054b58806c08017e10789608030243fc000061462bc00c60800779004cc880020800c7392ce4c801c0801a0500fd2c8002085f6990001a8809c08e043b00005080c008002c584f31080465eb27c002a0810d110016b0823008046c900089080d61605fc020c080007f08002ab04e73501200800a93001dec83a002e9bc008c03a6940004080e84b0000fc804408027550042a48040072264001a08003d7014690801c08df4b10000188018080033b080077300463900440da3e0000408007e1006048802c080021d015100800c0800445039d2880640804a2300186080264b088c005e0936669000018801e293d3c0002080094d7ef308801802498800a201e49c00280800dd30288fc8032a1fd10000446d6280080,
  0x800ad9034f7c802e0804ed70009c0806e0d16840042080002f08000470b5d6100721d53ac000408038e100cb7c805058465400360800b3f0119f880420b82bc00be0800a4902e9f88014094f4000480c39b0001e081784300071c800408017a51fedbc80b402478c00421ba08000c8c00df00052080246707200c82e40801d09022ef4801e0804a87019fd880100a53a8002c0800ab500a97084080800b1b1ae9c082a420000058ce608c00208040bd00043c802e097188009608004ff067bccc0360801c730055808006086b2e100009c80060810fd90001088018bedcb8000c022920004a0877f59000134801857aa2c00c00802e8507e6bc800a081f037000258803c0807ced000a508018ad06a0004a030b54004c081216d000bc4804a060ca0000c0874edf000118803a7104fc00200805e310041b4807083eefc057e083eda7000088840c0812a0004409dfb8001e,
  0x879c8009c0a9f70003409f94800080800a6701c438805e082952b000114800808065210045ec80460800dd57d6220800e080ed11001dd4803a078990001e08010af00270c8026080058100809880340598e0004401cef8001608049ab03158480602adddc0032080024b08005fb006279008e7a718c02460278a00390ddd6c001bc0800e2702f17881b80800161c46c28800a08005810180e4803c19bf9c000208e6a3d000028803c08000f1012d90800a0d1574003e08000b5080011b056b4100107498e0001a0807f630094cc800608315410008208036d3ae54005e02206800060802e5b0185f480360c39c00024080014b08002bd013879000e54952c001808004c1011054801c297624003e02b74800789b73f800ba03489405c2227fd0002a08005e7008c1c8006080051702f670806c112d28002a08002690119f480d21087e000200800b65014ae08042,
  0xd29bac000c0817d2b000fb48194080005903e79481140800f0b0042f4805e180000bbf09e8805a362634008c0f6a4c003004e53c007608000950203a0820c0804ccd002bd88114d5a8e0001275e29c000a473ef8005a0a2f2400ea085b5a10002a0803c081069f002e38826ac9b79c00260d87b8002808000b5080032b07a839000e02761c001201b5a800300801fe70217a8804004e28801e80800fb50a2b988028081b3e9000348807208168d100014480802eed04002408bba4004c1c91dc005007bff400880800a7b06ed0c800e028298001c0800f7f0fa6508026080259300aa8c801c18c42c005c0801e4d0119a4823e0806a2b0055f882a2ab990400040800347080052900bb7500b4223e6c003e0807e0501181881bc3fa73002ac08003b92c5408801629966400124e835800200801ec1008948800408081890148e0809008001eb1b2700808c,
  0xc888400305254dc006a1210980090080105107cc0880360800b03003ce48350080035f00cb0c80e4080071f7e6794800a061ef00018af0f200024080006108005570484f9003c0816a59000360804821b1f00018080035b004620805408432730003a881ce080e969002634804413ebd4002ecc838800080410d800100327d8004a083306100025c804e08010792166c8803c0800295050e608066026ddc00963482780070054318011c026ef0002e08104e700048c805498a7a4003208066c5000928816c1a30d00404236888007801bc880040080069d006a38808a08000ad082ac4806c0800139080031305ebb5002008083a700074c8012080f0cb00011880760809d150056ac80b00800773006484807608011ef007470810e086c34018208002b338d85080420801607005ca4800401b1bc002a080905300d6b0807a080682d0216f480660800373c7625080240800a810cc3f88076,
  0x800779264dec80060829591000060801a080757700b89c8004080003d080006d0a58f50014087fa8300002c800614bdb0004e080012518acfc8082080025711f790802c889ef8000c754120002ec892a400fe08023d5004078818cc69fd0000a0800e270c759c802c14a5ec00220801bd1001c8080fe0803c65000d1c8064460efc001a141ff8003c180310002e05c964000808005c9023fa4805808007270050dc806c080020911958c80e6080016144f450858608013bb000ef4800804d24c0034080098f00a13480920b070800160821d430000b480680802b3f001e2c805e242490002cc23e78004c08001f75670008092907904003c13712c005e5b46e8008408572710001e0802c081aba9000218815c08005173ecf50800c085127b00008880720fa42c000a080004904cc80800c08003a908006c50057a9000eccdd7400220800c6d027978803e13c69401d80548f40008,
  0x83e32100017c8004080042d0a43c4808608011ef0d3b28801008018d100d6f88102081a82b001ecc824e080097102a5d8802408050c900e000804c080015b11a9a8803008000950184c8820002b9d8029208001cf532d64807a1c7b10000403eda80036044f1c00b00801d6305e4cc8024080082117552c802e114f1800a8080caed0005888032080b5ab0005548054a2de8c00602d0184009a01e0d80044080028d0366a0802208097a50011ac80180ab204000208178c300165880340b76c00038089e0a5000070803c08026350b29d8801008187d90023b8801808253d5000138802414e14000f608eddc0168a50474036648370801ce0c320400020801025000f0880460802ba3000b648014be397c0006362a68001824665800240800259008a20806c06dec8006004c778000a08031090020f480925b15d001de08003a91df8d4824e08028df0025b88046,
  0x807a7d00171880ee12b7cc0044080b54b00745c809c01d02c004e0800977006f20801008001cf578d00801808024d9006b708074098078002e080df2b00045c802408050e3003ffc801e2aaf08017c08007db053b10801801e760009c080a0b50015b8809a27bbec00083b7634008401e544002e080003b080013dc4fe01011611287405463dc0a80022083af9f0004148062084afcb0001408052059454006e02854000be02a30c003008001990bfc3480303506ac003601cf38001e08022bd0019a4803ec135a0009c08072ef0046288048080056500f998804c04d10000980f8110001608019ed04047c803e5cddb8009a435d74005c02ce34014883d1ec001e080a9370006f0805a75d92c003613b810000608071590154bc801e01af58018805d4a800fa080040f01aa54805c9f6c64011e09f1b0007a,
  0x800f2500c924801e0800065410388805c0c2660003c1af408001006c408004e7e00e4001431e7e4007208001eb00f620801cc0b688000c080244d00aad08024080843b010de88006080047f0044dc8032081e917000cb880a808013f304a798808808137d5001b18800608022e50015e4801e101010001e95c5d4002c36af1c00403c95ac017c08011a703c61c84fc264144005608014bd0012808022180a5c00560817245000530804c080037701849880840806b41001cb08020084120f000070802226ca9c003808022ed000694801c08071cb01c7ac8008afa6cc0012080065b380c308036080580d03256c806c04f4fc01f2938db8000608028ed00407c806008661400340805aa30022bc800603e5c8000608021e5098b4480321460d80054095beaf00001080a60830e830006b4813e3bbea8000c74d45004c8ac002000720823ab30001448032,
  0x2038c011808001bb12620481ca08b282f00003880064fba84001208015d7000aa88046080cfcd0001148048d924bc004e0a9620017a08003cb031704803e080016f018050800637c5a400b8151aac006606a75800145c93000046080030102910c8270d766ac00560259a800c608006bb8eba9480880803b21005214804a080c77f000ce8801c0801499186780802c080622700164881f8080090500dbb880dc0807d1d00048080ba103044001818efdc0014080be93000cd480480fa0dc00120819c81001100806a08001514f0b54806e0801c8101aff080640807c8b00091880ea10db2c0002080043f029770801ea78ce400a00801af3070044801e0802c8105f11881ac1a37a001000b406000140800e210f44c8803c5ec700003c0800a9f15539880220856e0d000084802c080032b1f532c813e03bbf0055cc85158006208004c1008c8c8052080014b1ab950801e,
  0x9f56200028047430001a080a8b500373c80046a80540038080177b01c87c805a080ff0d00055080461bc2f4000208008ef040de08010023c40000e080092305011c804804cdbc001e0800a61003c08804208013ed0010f4802a08260c900038080460806155001a94800c03c93c002408008db01235480260800c9500251880102e98d800327221d400780805b19004e048024080e1ad00701c8070080095500318c8236084606f00004080040803d79003eb8804e5697e400500803db50066448046080a021002df080143d00b8000c4cde900030addc70021a085752700006c852803eb2c001a08c3f8001e08404870001c480281a7114000608001fd023280801e08023b1001824803e08007c304bea880061ff8f4004c241dc40012255c0000082d9650006c02408800040800dff510030801ab672b4006608012df00451080520817b390002f48170,
  0x9695f5000024800c0c587400267ae2b0003a0832fcb0004ec8026080060d0029508156080051b0081c480c02cdba400fa080078bb33eb081b80801a6900092083300800ab534e140804c080552b003f188044920d20000a53781c00b6926e60005e8a984c003c05d9540014083b4ef00010c80280e184c005a08b1400066080082702097c80120802aeb026af0805a289eb400f008008cb73e96c802c08105bb0002d4802a3ec990000a855edc001808047a5001704808408000e501e8ac80260526d80046020cac004a493eb8001e0e876c00a00800dc7005a0c809839c0dc001e1de6700022083de29000204803e080124703ff70803a01b474001e0256800084080136d000e88802a0b7d5c005c08011c30065d4804c08000ad01ee4c8188080280d000a4c80a648e6e802280803ae500115885c6084793b00005c80220d0f68005c,
  0x49a94c010a124040023827cf30008c083ad9b00008880280809ce900ec288026447154001c08017a50027b4801e08003c708007b5005ad9002c02db50000c08af8800540802605007ab0803c0803191007208800c33fe0000460800cc7024a2c805402a92400140bc08a100000480461c2c4800c66d986c020a0801607004878810410f730012001e4f001d83b6e80021608060ad01d7fc803802e28c0004593994000c080727100ce7c80080806e9500709c80040c6c0c00260801ead0460a0802808637c10000f080960441240026080416b005b8880240ce8d0003c02cb18009a080077300c5dc802001bcc400b208014d51ed800803e08002b300f26c823a0800af30055f0819e090b0bf000034810e0800445237658815006e43801c60809463000bdc8006080000d080011b1ed98100200e56400058080051179bf30800c08007cd02c9b880240b0f7000ae,
  0xa1384039c0904a2f00003480ac0fb00400260bde6800345b158001800800fa7646f8080326ea7ac003c08028c1000d6c800a080045d00b2b0808c6a75b80078373b28005e08041e700165c804a0804aef0073a8801c1000005d1790080c80801105005c3080f002003000b40cfb98008e37f74c000820308c0016a176900006080018506357c80600805d670007d481d4084f9c0594080155f13dbd4802a08113cf0020a08032080067f08007270044ed001e080118d18be40804c0d6f080006086c1b7000024800e0809aff003680803408010031ac688805408022750009308014401dc800be388944000608019ed003fc0803208014bd00422c80040cc60c002c080027701390480247f1d9400424b8a7000400800301014c7080084a732000d2080026b027eec80600801cc900b23c8096034a50018008010fd000f70820e283c740228080664100038480a8,
  0x861d53000060801a08004459b21d4800423262c0030080ae49001c2c807a08044d7002510809c080098fbe8a488382067314004a080015108001df00d9410066080014b0800347011cb5005408005e70560b4800407cf2c0084280e840008083dc8700034480101eba0c00ec79decc003008004eb0e56ac802413bf4c00248179e4003c635fcc0024082ba83000adc806608000591904c880280b6868006608001010ab534802408111400021542b000520a902c00c60aae2002dc0ed2b8009c26bfb0000e086cbf300004480181bb3fc0052029f4001200845d1b0001808038082b871000c70809a084e38300009c81c4080044f01e794806605fb78000c9ce1b0005408019a90763e880b40bd2600034126a38000c080092362d420800c0801c550020b880aa080269b00268c804608008c3003b5880f80810795003218801208026cb00085c8016042c7800f2,
  0x8310c70002188216080071300403480180bc0b4008224cf18003008001bb09b208803e05ca34006a30b74800ce6acacc019812ca1c05c403a7bc00063e27c80088080e0d5000258800c02250000a84800300026083a45900020c80700803299011ea4800c080667d003a74809604e6c0000c3ad7180008032638002a12155c00120800e57001160801c08001c9051e28809e09833c100001c8010023cac00080800dff0169c4800a601218007808006659c430880660adcc4006e0369d00004080337f015fd8801808008e101a4d8801a1c112c003409e5d4012c3be8cc00c60809589000228853c0800de500196080220b910c00420234a80192112d1c00b4080017b08005d5011a6d00aa1487c8001232d1ac006a08007510028808032030544005408037d50047148036dde838001e0c7c34d0000048016,
  0x5bb0d4001e99f190007c080230b004b188002088cb4001e6846f80028080038b079b18801a01e76c001e0808b570101088036086cd33000074804cc495b4004808026f50774cc80a20800859001ce0800608004a3388614802a080a5df0072c080380999b0013c0349f80662080102b03568480900ef35c0028080432701776c8014b7c274001e08345e30002c08046080014b2833d48032080010708006b901f5d1004c080025f045b88802a0800fd1002094809045143400260801e25030058803c08039a1004400804608336d300018c803c4b563400380229540034b61d2c00187d87ac004e027be800301704a8000c08002bd005ee0800608013d90031bc803c08007eb01a64c80980807e61002774802a04dbd800a8b68078005806db480038080177b000cb8805e0801e0102e3a4801408000c5080010d01c75d007208005e7003320805a03eeb400280806629000c3c8002,
  0x346a4c00141f4c840048095dc4900001480483c45940016080a805002610804a08089b9002084804c37c1f4001208002e706e16080d411e7d800d61438740032165a4800342000003d24740802008004bd024500803a038ff4012e08001eb0800305028e71003a080015ddde1f4806e0800fa3049660803c08003f50188a880480ddb88000a355884044a6f04500224082061d0008a880242a4de000420800bc30106e48076056a3000f008001c108004c101a791001e08055b700659480200803095039d3c80c60afdd8001008000b53267d88030080003d29c4d88032081b9c50009f4801c080280d004d1c80365e104000b02aec200172c8166c0068c7f954004293db68001206587c0010082438f0001d484880dbf04029e080f18d0006d8808a080244100063c802a080019101c2308014080438d003f5880183426980016080634f00fb7c80320800d79043648804e,
  0x8605ed00015c8050531a1c00be08011050357c080ba08001df0771b4803e0863a910000b08082080032b005ed4803c09e6f40024080121f0057b4800c080046301bf6c803e084fd51000088801c08064210003c080900605a000da080028d073fc481000800e270071f480320357b8002e0800d5501662c813208000d308001cf01cea900ae08010a30070748104b5d3b4023e08007091f6e48815e08001b100d02481a812cd74009c08000fb4da3fc802446e78c00189fb3c4002a080004f0fb0b880321404ec00180800d0f00f394800a08184eb0005108086080bfdd000644804801dca4003c081387d0002e4801208b7713000038803607ff7c006608005b3006bc0806c08005ab06c298804c08079ff0009f0800c080018dd5121880d20b340c00200801529002c8c80d20818c5b0000d081840802635089b9880e40ab06002c008b808100002083ca080900700174c8092033f88004c0afbf0001208006d901c0748024,
  0xa0219400100800d1f030bf48068080155f01145c802e100308005c0800971cdb6d0806428a118001808002570082688044c45d30000c0828d2d00090882a6080259f08e2dc81fe7902b0001607fd04001e8eee5800120816df3000264805a08071ad0025b08020450850004608059030007d48054081205b00015c8032747e68005a0806661008c6c80880807f330005f480f6573e880014084a9ff000140810c0806c310003788096084ae8d000444825ac40f18001c08011fb03a290801a0bef1a100000480820806109004938802610d174002a02ed680046080048b29fdfc854208006a100543880340809b5900f2408020100002508000c50749810018080e71f001cd0800a0843b3d00006c80660a1c70006208000f12f33b4801e0801d71000a70801e0388dc009a0804c0d003f00800208035a10018f4808215e5380042081a4590000b480545919b400426d5948002a0833e15000504800c,
  0x270ddc00520800005a8c00080de08006110800647005f4d01340800ac1021f3480187b4f3400280801b9d009264801408478d9000184803a080708d00324080020824f2b00119c8100d58964008c08ee2c009622a768009a0871155000054806016f38c00205f4e5400c0080253100433c8072977ea00010a910400114b475a8004a09577b100002c8286080085901894882160a09d40018080042d0074c48086054610004802cc0000f4cca758001408001f760db708024052ad8013c080021d08005990087f100320800737039fbc8040080300103e5d4807e08003fd5b1490815213fd5c00100800eef006744803801c96c001889417c001846807c002ea417e00044080011b024c288160080007f07057880260893a4004e137ef0016c0800607005838816402e31001620801f0f002eb480047dc30401080801b2501f8b48042080010143fef0800e,
  0x808851000aa4802401c94400aecbda80002651c334001c04af4c00962ffa3000780814be1002ee0802c05ac28001c2afed0005c0800aed00a91880d02ceb48008c080048b00572081c84626d00084080ad81002e188046080042708006a1006b1d002008007d31154ec83f002fef401740802ba9000af48034035694003008004d507458c800608005a7016b60801a09be1c000408000a30ec7248006080229f02ad688014022b7000364d0b1c0004080083300f6b4805c05bf6c00820800565d4acc080780802755059bb0801e0806845002e448038080005308f1c48034080357100089480300810763000744801208033250019388038080152b0cae5880040803635009b408032d0ec5c0018bd83cc003a0801139006a688066082d77500018c8060083f16700023480d20bcbc800180800871017e98841001dd6801b40800cb9002550816808006790637808024080109d09ac38804a,
  0x800137403e6c8006080625f00bec880d40805e31005de0800c0b9af800d002ac780114363f00013808006550cbd90842eb4edbc00049afc14002c040594002a080187d00d480802808000f13c91508078080d157007440802c0810ba9000f6880a80802f11048fb880dc080032b080033b004e6100a22bd42400120800e3b01cc0880200fd118001c08008150aa700801e080161b00aa7c806e08021a1000da8805a0301fc002e08009430026b8808c048f40009002f960002405a36800d608ee3f100006c80c6080116307ab20800808013df001e7080100804bbb01f6b08038100006102f080822e080ee6700019c82ac871354017e56871000e00800829010b50803c0800577104a688040339d68000601f1dc001a0439d8004047fb980066080003d06221480260803f590007c0807069e6a000542d8e98004208002cf16b3cc805c30a51c009c0e420c0010,
  0x8010f10065e08054048b68006c08002a1018fe080ba218764014e08029d5054f3082ba2c3594004608003d700fff0821208008590051a4825c0804a1d0439d480120800a67010c50801a0cc104002408187c9000df4801208428db000310805803ad40001e080153d01269c803c8510c400782509a4001486c414009408222cd00068480c208006cd028a18805208003970800409010c15007e080aa390037c880020b9f78b000004802a08085a900d99080423028ac001c90cad400380811fc90015948012080cbb3000b0081000806c8f00030080de080051500dee480300801541000c0c82c01aa3a403ee25a568003612b9f40002080534700d89880060806d9900053c801ea1d3d000223198b4000e1a0d70007e19f3b400fa080121f07728080060800481008304806e080026508003fb0121d900ae056a5c002857ecc400b00805b4b0011e4801e0ae970003408ee90f000048802a,
  0xb1439000d68769cc026402601c00ba1de27801080f1cc8000808046d50007188030080079f442bb8803408000c1080033d018c61003808004a908004e1007931000c0ab6f8003608027b90015ac804c01aff400fc67fd6400440800a9316a224805810d76c00a408010e73036a48006b241b001e605006c0162080046308c440816803631000e2081cab300051c835c08cec6500002c802e0801dd703bad8800c10cc80009c0800b2d0e1378802c08165b9000170801e24055c001c875c1c0050080004310c124803a05bd28006648f8dc002046a48c003c0826f8d0000c48012080035f0088408052200000b243b7c80440e7c5c005857fa8c012c0813c1b000d2c81a408002e3142aac8066080580f0016f8800c08000ef08001f3014e2100240ba8e801380e2608000e08065a500037c800608000f1045880801802875000580f6d20002009c6e00060,
  0x80338300166c801208000a301dea8811203c0fc00bc84d03c01b00930040028080017b1bed84805a0800cbb038328802001b5780130026bf8006e08071cb008c5c8018649f0400a61c9c20004808009851e2c10804a976cb4001c05fdcc005a081dd7700183080788c5620005c0800fbb0052888028080178d08cbf880800802173031a6881b008088a5000718853a01d854001e080173318a048802e084bb4b0000e4801814808c005a1464d800060d5e4c006e087c21100002080407a6fa000500e4740003008c960005a080205f00489481d40d53d40082080cc9b000a808006086af2100009c8018080ff1d0002ac80361d4af8000204b82c002e08183b9000d98803208000c7039cc48028104eec001408083cb00c544807808007610f7f6c80046202d400ea4eaad002de087e06100002c8094080028d008034802c053ecc0072,
  0x943b750000188042084e2ef00005481aa08017ff0021308122546cec004e0800d1300275080c004f4b000c40802467000f78826008007e10a218880a20807fc90018ec801608015cd00c2e880021f019c00b208014a104125080620490fc00f408032170900fc80c6191f58003c080358f012780803c06766800500802ddf03e368801e0638a4000604226000280801871013530803c2202d8004ad16d64003a08000251790d080da01ad7c011208002414899a8803c0c1500010a080029301135483520800b8d3cc8588056026054003a080f043000228802408000e5030360800e39b17c001e04c8c800060800239080035501801d0034080001708001a5aaf85d004801c3ec008008009eb0e1e74800a0801e89000870802008003590557508024080085d0117c8800404c6e0000c0803bc300a8188122082017700140c814e080019101acb880d843846800f602565c00680633ac0060,
  0x80685900b68880260800abd3bba148022090b1c100004880a40614200042082aee300009480b408012532d815c8072ba3550001008004bd02919080c20802aeb0097dc801ecd26d0000a38e46400200234ec0018032d7c0010a6a34c0036273660007203a374001e0800071147cc0808c0804c210024f886b8020a18003603a884002608001c109cb8080400f420000aa28b99400120828c370001e880de1247fc017ab7885800460801a2305fa84800c0801e13004a948036190998004208005d102ec4480923457600016083cfd3000084802443c65c001e5044b0006804fde0001c02a37800629d7bcc007207c9400160263d00001e0801fff04f3ec801a1e66d0004e39c064001e906778007c08004cd10b240807808000e505691080c6080ffd90005dc80320801bbf0f7760804808001f3012f108064,
  0x237a800440afde0002a080148d008d7c806408003df2e33448102080144d000e4080180804d5100b430800205329c007618b6a000200802665000b6080100297c00054080006d022f08805008005d500c938809a0803aeb0397a4805c9aa68c013803bc6c004e0818ed5000a00801c0800167133a2880680378280490088470300007882342f8e3000126a43c4002a29f508000607eedc0008aa37ec00220802d4300055880ce08024190085b4809013ad34001e904a60001663df5c003606efe8001808003a10139f8802657bb4c008e0800dc90c6db080560803feb0073848046080c047001578803e08024cd008d2c802a08b5580046246444004808645490000fc80ce080011922637080b201b08400860293c006160801183009d448014254e64005873c7340060080164f00483c80120801369067f3880e408001b1008bb0800c,
  0x42bcd000269cf694003c0801af307f97c80300800d1f1398dc80060802a5f001c40872a080314303144c804808000b308000bf01f46500c808006a312028c804608003556de0c0802614a19c00060251d80012445544001007d6ac00480b598c000e0822a5d0003b88042319ebc003a08034450022808108080010d0976b08012090e34009608002810063608012080622100024c80026b73f8001608000a703749481680f3e040020080024101f4848006080118d1f4b908040080686901c1d0802408003fd046de881020de114015e034228003c0802e5700103080180800cfb009980804eb5a6bc0064d729a40032071228001e076214003a0800277080033d02d589007a2a7754000a08000b501d100802a0802eb703042c8242080005308001372646e900369ceaf4004040f014004203ad2801220822f490001e4817a022480004e5522740016080078bc2ede880a8,
  0x3ee54003a08000535108d08038048be0002e0802fe7001194800c105bdc003e0833a2d00013080040e32c80038080831b001738804c0e4a2000c80816f6f0004108052812f94004208000290800115556ed9007267a3ac001208004fd03af2080660a0b9c0012694830024c0800425095d4880367707b40020081970f0009a4803c080377500508480060800c83001ce880481ba4c80010056898002c1d8de000c008007e1025060803c0815b0b0005f880d20231ac0298080062f277dac819e09340800622afdb4000c08001cf1470ec804e081e17b000e6080581b4fb0004202b914005026053c00540803e05008e04800c0800d3d008ad4807008007511329fc803e116d1000420806ee9001d248046080002f12912080080279100010240ff000e401e768013e08b2a7100003c8008083480b0000ac80c0080107300139c80120282880004,
  0x90a42000540809133001558801208f9355000044809c883054002e080038f00a740800e87f59c006608b136b00002880dc0808e000d208002830219e480da54a3b800be080127101b71480e003de44005a965f98010c08000e311b5c0804408023f30be5f881060807edf01451481020809d55001218810e080207d00e6f48002080307109800880360a874c004207c0d8001e08017c90090ec81c20801f0d03f54880ac080025108005770157810038092b2b500001080a6080114500af5c804423caec000c080166d005764800ab9e9b0000e4c8ff400ca08009d932dde080a2081d567000f548156080020b798090831a03638c005208028df003048800e0800e5d02009c804202d7a80028080003508005f3090df9002a06ba0c0048080017f06801c803613db3800fe198a6402a6080022301b0d080ae17aae4006437d3640006080096b058f20801e2f67b4002a08013ff000bd08026,
  0x25c040088080dd17000abc8074080914500a67c82ce0802c9f008b20801e0c39b4009008004d5007b2480080800b8d011774800418b9ac005608019b5027b0080160c822c003008009a9003534801408396df00006480300e1e54008e081405d000ff080262db06c003408025ab05ee848048080420700135c829601c820031008001a3198e40801a089944001202cc08001c05bd100008080064d1fbfe08006080299b003b8c80120a1d70003408014e718f108800608007b500873c803e0800d4f0db08080780800dcd021eb08124050fb800cc4240b0002a08045ad008e44807206f1380062080254300163c80601180e4005e080118300de78802a080033503fb7c802c080092fd663948270a864cc00101caa2400600805a4d00759c81340d4a5c002e7b2058005a08003fb33612c819e081f093000888802a080474d00f3cc800608286f10001688078080004908000590923890014,
  0x82236f0014b4801608017e10fc8b880026faef400460800abd152028806cba1e0001b807a6f001cc5ee46800503801280042152be4000c0a07f4d0000148034a85a3c00b408004eb08005ab002e150002d7d1e8006c08309190003d081d4062458037e08004d510f06480040ac824002a085a8050002d0801e061fbc000c080253d000d2c80920ac4475000008803c0801aab000ee0800440ddd8000608033a101d49c805a0835cd10002e8806002cbf8005008027d100099880ae0802c2f00604c800c01c444010c1e56ac011c03796400be08014b10788b88006088933500002480321e10480088080f7550055088012080a55b00044480620801d95089ad080344113780084380fa0016eabd07400c23abb800018080983b00b2d080b4080074f0071c8802e08095750059948012024318009c08007e129085080b008007b5056ed0827c8331280012,
  0x80003d080047f07f3b1004239d104000e845c3000045f05380042083c4c00a4080421f003e2480ba08000b501a8a8804019d5c800180800f290022c880620803ff100071c803008843830000ec80a262a25000fa841ee4004847badc00aac210b8015c080184905ac8082320800cfb0709ec800c08000a308000b512cb4d00800820fc003a060450007a0809c2b005f0c8066199030000a08080e700063c80440804b1f007c3c83e80800139059184800c0800ce3027564801a080b9f90007a88012383a7c00220280b000060bde94002a0802221000c3080860800e8f00703c801008014e305f7e48008144af4006a0800119080032904c741044008000df01eac080ba33a94c0022080a0c900a90880125acb34002a080099bafeb1080c608008e100657c8014080373f00cf1c80360800e4b1664f08010080071f011df08050080033500acd08018080107317dc80807609ec95b00000c80620807b2b007030801e,
  0x8004c704c6a880345a77a0000c0801a03003f1880300793c800080801163001a68800a08a189f0000b4808c080020b011d14815408437b100003c80a40c46717000004800608003d70c9b3080220809301009774808a50dee8007a14983c017808006f13c279c809608133c70002588032080050300c2248036083292300036884aa080326f00beac80040800727061eb4808c33b6cc00fc09f0ac00761194600024080006d0675d88024080128f08fcd0800ed065f40006a1df2800540800c5f050180800a07a7fc004a0c02c800a284f7cc000a078d8000380803e5700e8d08130080014b11f1308018182580000c08118a3000348804456aaa0001e0630f4002a0801ce102e9f0809a0801e3d15636c80c24c1a28011206abcc0030086ce6500012c85c62456d8003c04d7d00006cbf09c003a08004ff005c70806e6c9a0c0046082c0bd000408800c,
  0x8070510006f0804206b664000c0822933000bf4800c084dfdd0002dc80ce0ec74000463a06a400ec02300c01e608002930ed35080223c9c24004e5124f0003e5cb31c004c080083308c67c80c608024170b6d90803ed4da64000a080001d11ee00804e40349400748cffd402fe95bc80003208018d90235b4801621c390003208085510003ec80be080056500db308060294d5000200307f0002a0c64fc002e048de000660804e9500fd5c80861f3c2800d8320c08003c047ea0000a0801d89009114803e04ea100070080275f004170835a080189b006c2482b402b6640028082bfc10008c4804208001671c5c0080542c9b98004a080b5ed001f8481c80918cbd000044804c0f8cdc002602d4d0005e080018d00e70c801e04f968001408008db10f25080b201d1b4007a0da57800280801e4f0018488080,
  0x8020b900cc2480fe07673801d408053ef003da080d808020e30885b081f8050e000024b1a838005a6a0d3c000a0800fd3017490803699c2ac006c08002a106ab6c809608000c7019c8080200801da70013c080340804c07018318805416635000b408001df01d298800208397b7000064800c080003b0c359c801c03b2a40066080445101495880080800d3f35abd8800402ccd00018080015d0800239082b61000608007f700240c80140802c59024ee4802e0800059068970806608094b5006534849e0807685001d5881dc080b5870005f080580805ba3006120801e056cc40002289e200016083727f00036c80060803b8900094880020800a210018748028080654b001644800217d9b001c82a07000150080011b03a5a080ae087c48f000034800608022030026c8802e0801df50e63ac80c0080013900fe34800608044c900183080560d4dbc01bc080004f16deac82ac08015670839248046770118001e08013f9005b44801e,
  0x8d8dc1000028804e0fb9a4002a0816c4f0000c8800a085f7ef00003c801801b2f4009e0801d7d00213880fa0804d0500081c80a210f2f0001e061adc0018469854003e08002bd0183588034080ec1b000480812c080357b00f798806202b96c050e0801421002cb881bc08052c3000ed0800e10f7cc0034080065b08006f7003325002c080283d001c3c802a78da2000fa01ba44000208699ad0001a8806c0800ef9016030803c080949f006ce8800c080040903f740802e08012b513316480741107bc001208059b301ba1880120800d81004c5480480802197003a1c800c081d4290004f4805e080043f0185d080b4080024b05023880200803d3f004498807c0804955026790801e0a68ff300000c801e080028777a10880260f663400760800595022b00800808db8750000708004080bcd50024a880260803aa900a7e4800c7b9aac002a0800a8106de10800610f8c4001e114fb80052080874700053480e608019a9003148821a,
  0x80305904a3088144465a70053208080ab00060c802403413400660c5b6800ba098bc1b00002480325115a0000a08009a301cf2c801e0800409058b3080140c2af801089fa658004e1dae5c001c08000c10800125058e9d005020c6cc0028c6cabc01260802f4b05e008802408004c106ec40802408000351d1dc880080a11880030290d88007808001fd178dd880300470f8000c01f360005e08013df1240d4804a384c70001008002d701da308006080135d0347c4801e08006233da388802a080100331bd8c80d4080348b007b14801808016c30040b4802853f49c00245e81bc00180801afb000ad4804a08d460009c0800bcb01d1f8827008080e10002d8801e08405950000a4872c08048310022f480060801b7f02a538801c08003cb0984308012080001f08000d34cc50d401208010bb00148880060806caf00117c801253ee4800262deeac001c08001370d3e9c80060d49e80038,
  0x80010d0396d0800a0b3b74001e233dc0005a08016ed0049a48014028aa4007c0800133080033d03f835000608554990000608036154824000c08001990800557012d2d0050080027700841c80a208031f7001048823a2a3c34026204a34000840800989002bc8804a080067f01244c8036684ec80024311dd000285ddce000500810b610004008016080015b03fe1c800e1a0d08003a08bde0f000084806c0430bc0084080d945000f0c801a1d6db00130064a10022808001df3c858080b0995f20000438000036d6308c03208001bb01440481d208000ad08000e904be11042c080742d002dd88032020f8c00820a3170000e0802a5f039e3c801e02d128009408062dd000c30802a020c6400120800b89007788800809f9fe5000008808216707c0002026fc00012086abc700002c803408065a500b8748002080057709799080a80800fb504e160801c0800821037ae8802a08041b700a53c806e,
  0x803cbf0016a48038bdd5d400180e035c0010080a6f1007d348348103c74000e080079d038800856e46ebf4000c1ed50c000203c568002403604000187a1e9000a6b4e25c000608007c3002a48804a08370670003648066080431f02b1388034080e7170001508026199204004e966cb800881951c80006043134003208877d9000118800c3c35b000601a6650002a0825d03000d3480640800239011ae48014080cc9b0001f4809402abf405de08005cb5b3e9880369b395c00c4080009508000e32b5ad5001208020a100099080141e39b800ae10933c000c080103f05c7f4802808000c508000ef0b3365003c8dd26c00360800eb155db2080b41fcc38000609abcc700000c80181bd68c002a08000712542988054080003508001070d7e81008042b18000340800e9b1b7248800e081133b00038c80640bdec4002c565804000c655574005a,
  0x23a9fc000809eb24005408012af000d3c80280800d810016748006080022d009678806808133bb000a1880460800d8724a9ec80505f0a04004208075250145288058409e780054080290500d86080120800cc738b65c8012080028d15bb08802c37bac0003a0f585c007208005cf39d908803602c34c000608ce16b000030801e0850029000084808049d33c000608044ab009c088054bffc8000d806011002fa5484f4013e080014b6670a08372dd719c006465f8ec0032db9110000a0801b4f01089c8020023a9400700800943001e0c80620b3f317000008801c08000710781e0801e08003f100918c8012080037101f140808602b0e40048080043f043e14800444b3ec003604abb0007e080033796bf1c801812e75400660804fbb00130880540841b7b000150801a08001b75062e480280995731000024801203c2b8003876b6b800101482180036,
  0x22a5540150080116916555c853240b8580006080051701aacc800e0800ce5008cb0802e0803ab702c04c804e08000970577f88056080d8e9002e1c809608024f5029380805408001f709c208800411c9d0001a0804b4300228480847ec28c001c372b6400c0bd674400840809521004f2c80081ddbfc0084c8221c001c0a431c000e5771a8001e0234440012485c18001e082a23b0000ac8300d83e0c002206a0c806a4b07a400010080103d249960800208001c908006fd009d3d0034080928d0003b4802c02c5fc004008379430000848006233c70003608004c100ce34802617a2c8001c080009508001b701ae21000c0803aeb0017e8802a2eebdc002a080015d18ea608014081cc49001028801809df611000008806608006411f9154800a080095f0018d880ae08016db00b6ac8008080050304ff3c806408003d7d50d44840408d00e50000148018081708f000fd4800a0802ec300f108804e,
  0x2266d40024080fc65002ab4803c0801997000ad4800e080d5130006c8800ab0652c00060f78a800180465d8001408009fdb35840800c07b9f80052081654100231c801e08254f500031880200849e11000088800408000471d0e8080060801ab1012b3480720fc270007208017d529ad5c80203c96d4000a0cae480018097f38004a26ec6c00be080016f41659883b4077b5001c21784dc03180f113401740804d2900621c801e6787680044405770004c081689d000408803208011e702b97c80060f8488000609f754001c080311901185c800e2dea28003a080138b2e74e48020080298f037a2c800c0800d8b00976c806c0375c4000601bc080018080d84d0041d880120945d21000014801c1fe0e4000e0a2fb0002a080230300092c80541db82c007846a2840048080650b003b9c800c080069d008d1c80e20cec28015e,
  0xe23140024023dfc000c08003df054fb4801a62bc5800d208051b9000364800446c98c001a08051df007bb88016080055dd18044805c09c8d4047408002cf017fbc831e925c70001ca2f0d8009602238c006e01aad0002208001f7031a948026460f0000040653b8000608018c101a34c804e28c830009c0801b41000a3880300804193000948802a0801349003e34802604a638002803f58800380815df70007e8804c091d40006eaf16fc000408fc4c000c080fd51000654804402a80c008e08002096fcde0802608002b3b1a2bc818608039230013b88078169048000a0800c950186fc8018081a35d000264809c080a9a300078c802a2a42480036081bbd5001fec8060080812f000294805c080049d07cef482a6393c58043808022250057f8803a08006df07548c8050080e58500034c800a05a0c000502034200024080aed10018e88022,
  0x8041f3007a5c8010080035900912c809008015b52374d4800e024d48000a33087c001208007bb002a30804824024000380875455000170802e1d238c02240812acd0000ec8076080003b08000430a4c4100da080122b006ca482aa0805d3100034881800803a4b02536881f4080099b001cd080125790ac00060801e490231a0801e3ada4c00880800c5f004ddc800e0fc1280022035de400201d9a04001c049c74002a08003a905350881160800359135dcc801c08000c7049aac8014277004003a1000013b7868880208721e8008a0804fcf02585c8010b2d28c02ac083ef2d00024c8228080a7d10015cc8252d2df6801fe992b14005608013d90346c080120808bd50004dc801e080011b018320801001fd40001808003778c73908068b06d40004e08019b1162e5c801e08006fb0ece78800408001f7175fe0801201e0cc00ce69b560001808001f308f7d0801e08003715daec48034,
  0x800c6d00fd488016081912d0000fc80141d6d2c00066357c80070924618002c0806c6500e2a0803a08067e5003bac81888f7d5400dc3434ac049a387af0017e0806be100069c80720832989000210804abef69c0096080e6ef0057b0801608000f108002870147cd00140800a1300fd24806a0801c4b011d78801408000e50e2400807001d160000c083c71b0000d88072088c740032b75540001e46f094007008011c300102c80081e5edc002a08007cd49ad4080d608003fb0430a4809c5e2c84002a08173330002e881700a74b802ee0800049080022d03a7b5000a080061f003a9880a2111f54002a080089f21ed60802602c8cc01a4080072703101c80fc0806791004c3c80ee082638015e0804c150274cc80480399bc001c0c8d9c000c080001db4504c800e080010126d0808046030dec000608227dd000d38804488f82000520815f2b00051c8026080036ddde8508006,
  0x3b5f04002403829c01240f8f34006ea05050013e208dbc0138080750700026c837c0868daf00015c80300808ff9004bb4801e0800dd3008430800e080b4b50033ac807c082298b00008480723647b80024080353b07a4f0801808005c909210080200800d695e3f40800608002392803ac8012080686b0137b082f401d01800640801471124920800608d0b9100003c803e2ab1c8004608031a9004d64800808007c30a8994805e10000974050008080080068305110080280360f00012544aac005c081aac001616345800380807c8b0004d8800c08000ad03c6a080c61b973400040812e2700114c8032ba0718000a99275400bc085d9410000448058081517500236481ac3b31f400340836d330001a4840e04bb1002eadaf2cc012a08030370807a88012080348b00bff4802003d2ec003a03ae300014081d65d000cf8806655d5f4001062b4dc0002,
  0x8b84db000078803c08003cb324ba080488d6e70000c26c9b800540803517000e70809c081fdf90000d88140033e98001e1939dc000a03d0c800623846d4005a080017f04f9f080be374784004408001af0136b4805a080621d000ed880a208f38c0058080349701f464801808fd4fb000024804e1c4b3800608c88780024ae8f7000320326d400ea080033b6f3e688354088565700005080e40eb92800a216925c00c60800da343281880040800e8f0029d0803c08106550037f880300232f800360c97ec004201d628006c2ed9d000360802755000c24827c8c0cf40146080352d033740801e0807d4500025480100800a8103c654803c080af2b00693c801e2b4df000a40801ce1012448803c2b70b0009a0824fcb0010448024080052900ec948012080597501971080501a91d0008808810f5000060805c094bf6700002881c00f45780086,
  0x2fa5d0002008024f70022f0803c2139e80012084a4cb000104802a0801271000d40801c0800f430123188002b558e4003c080398b00088c80160804879027ae0800608007b5002ae4801e0800a1fad10d880ae048a1400240c489c000c08006851ea044800c08009232156348012082757d0004e081ec0800fa70b5e188026b7bb0c0082080b5ed005478845e080118d020a1c803a08011ab00319880900a61e8003801de78004c0801bd908cb20802608a423700002c801e0802f2700a3d88052083d31300009c801e08005e736c768804216b00c0012101d3000fe06765400c607389800f05610f800ae0346c4019608000e501a22081520807a570038fc83c46b90ac000208000f10b1b50805e228624002c2c49140010612b7c0006080735b0009f0804408097b700fb38804c200cd0004808004a9d8ae008062024a0c001e1363000018080c719000e50801c,
  0x801f0f0b365880144b8810004857a3a000280800a31140af08072080e7cd00096c80060802aeb011b20800204265c001c01faf40054087b340012080c77300091880380986a80028080020b08002d70113e9000c08001610800277034801004a080a39f0002b48022049f680038080013d024788801008006d36739c88032cccaf400be08000ad5b7a48820603da74004625a460006e23ecac019008000bf1c2e34806602f418001408002a12279f0801e080629f0002e4801608024c50740e880b60802fed0019f480040853b9100006c80ba08014d5006a2080306e8c80006e0c73b8b000004802e08003ad14e668802a2adadc0044c0e97400ca08005c906ac9880da08473410001e4827a051e70005c049f88034279457c00160813a9900070880120746dc001e0934cbd0000188048677a780032a30a0c00360a097802340d0e2001b008051d30008c08028,
  0x2ecd6c002a206f980022b4fa5c003608006df0068b8804206c1a400da08036e904d0008076025bfc000c0801ff3002f7c8042083fb0f0000a88006023e44000e58487000060709ac0058033a1401040802345021ff48006080085fc4e880802874cc10000e12d40c000a080018d02130081b60824b3900120c82760800fb50deeb884740800649005dc0805008008e90056e080580834ad70000908014080008303de588072080439300139480a679a148002008001cd03d4788016080276d000b4c8006080582d002be080320f3acc000a08023bf025818805a3042cc003e08db2d70000288048080cabb0011c88070520038001a0802e2501016c8018024b740030080142f00614c810208009f573ba40801629820c000c5936dc001408003f5003914806c080146b04d97482f4042cdc00c408025f701cddc81820802b9906fa1883ca01fdc4002c08024850475648022,
  0x80241705e5d8801e08001b700a5b481620295c8004e085680d00009c83120808c7b0111a8806e0800607189f8c8040080071301f884806216b3b8045008008bd03a078801e1456dc000a8da2a80008080016f0142288016095403900000c80142994ac00102b8b1c0012080067f0a32c0804215d5fc006e479b60003c080041b1adf08802e02c40c008a041b3800f2080210d009ed4803c0801445004a9c80be0a91a0001e06471c00cc0472ec002c035f740036085c3ab000038803ac3adac009e0928b800360c0c1401180a6d7c00481f6be400086c4d24001c08003fd08a1ec804401cd5c002408486f50000ec830c08b800d00005c82562aa2f0002a098cb8300000c800e04bb60009a080016f0d8a8c804827f4a400180813edd0033fc801e0a15500020080489700073081fc1e832800e6086afbb0001c48078,
  0x80095f01f94880160690fc006208019fd00861880d2042e74003418c71400420802a010142f8801408012b5003700803a0800443027b94800609048000360800da30013d4803e065d3801d8027978002608219b500116c8082cac7b8000c08120b3003d80806c0251e8004a02c2dc002835769c00860812d730007e880040800c11001650803e080047f01b82c80061fad8804c60800fa71e5b448024081357f0000cc80ae080090703f438808a08d66c00bc437c7400280809ebd001f7480a401aa74000a05874000300801f4b02fee080320801a21002fe48040080b03f00126c820c0d3fac00ae0811861000688801008129dd000588800c080062300ad70804e05012400e008004430054bc80846254a40060082dc1900008c8012080b1b3000238801806f4d8002e080317f000b9480188c9ba4000c081ba070000848012080141b009570806008000a70800481069151000c,
  0x8046c90005e880180ced18001ec49ca4001e0f09900072130b54001e01a5b0005a345b7c002a02b5d8001202aa2c002a0800043080019905e171004a03ed5c004c2186ac0062672fe00046964f5c00da08000df08001f702206100a206c4fc024a08001670800265011a79041a045e64016e08285710004f880121ed35c00480860cef000174804208000835abf408066094359900000c8096634e78007e03927c000208048f7046ca880360803f91023d74803c08014b70d3ed480640801e6d0156b4806808036070007dc801008039ef001fd4802c08000c11abf0480100667d40056080013d02cfd8800c0357d000600801f01008f308052080151116d8d4802a0800dd3042bb88014080018d014770802a1042f4005e08000df65820080200815b29001cc0801626f01c007e080153703bd7880e0080015107830881ec0801837006d0084020801d6900148c80281a87f40002,
  0x8462010000748046149868000209b35b300001c813609d685b00001882340800059080030511d301028204cb6c000e08e720009408004e1002ec880200a3e19f00000880cc08029a102bfa080240b26280006080010f07de9c80300800347d314c4800a08b89e7000018801408294670004908006023d1c0004188b44005604ed3000c60bf2bdf000004809602fac8001c080025700b7c080300802e6f00f7e0805cbd1618012403a560003e080443f004c1c801001cf5c0008081ff990015c480480801c81014e9c802a081f69d0000b080160800fb5003f6c80140807d5900a0c4801808050a10003448052417648003c08001190800167015bd100e00801e010011f0810208001cf0096a4806c750b84003c080082701d0ec80cc080d8ad000364810803c4f400040802e330008f48434200000745f5d4801008001d30df284802601da68004e080052f002cec801c08382eb0001bc805408003971ce66c8008082bf6900008c809a,
  0x8c0f5801bc08000430e4600800e080e29d00127c800a113670000288be2400125dde6800120841a710001f480700809c9d0037bc804414125c00220e3e9800ce080a37900544c802a1031a800240801dd704d7e08018080079f03e4d0802e080047f15b8bc8006068b380024080118d025bc08002b3d5d4004e08926000120801f67020884801e09340ab000040802448da18001208046df00aeac806c09595c001e080d3970035c081420821e6f00141c8320553a74012401cd4c03ce7d61e800283fbdd8014c080121d09bb908018088a4f9000080800408066b900685880660801a110058d4801e08001fd080024b046051004e47ed6400060800595005d18800623643c00025096f8009c33c380000c08007d300a5288004026be0001808000a303eeb0800208005cf125e1c8054080c03b000644806c087450300002c8160100000d080003d3a2175003073b4ec0014,
  0xa26e4c00020800239041a5880240804273048cb080220542dc004a08001336de9e8801608002f5080e44800c0801f0d00707480080801c4b0687048016402be8006608043a90075fc8054055254006808a538f000044802e854088001808006853300a882be098838d00000c806808068d100421c85d424d59c002c0843967000364801c080f23b0002f48006151488000e080011b018aac800c050174000608006c5010888803c0800ed10071c0806608064490099f4803a08150f10007808032080327b00166c801c03f63c0054132c6c003ecb27c0004608005ab03d35c800e01e4a8002a190564005a353bd0001218a30c00fa3b43d8000e45d654003a08428ed000078800c07d970009e393334000a080007f0a41008002080064d55c90c800c0800ad900840480460804b5900202880601b4d88004a080022360a72c804e391b28004c0802f2704f710872c,
  0x8008ef0186a8804808001f700b328812808160b1002ff880ea0819c5b00013c81c25cf09001501b48b0003a31bfe4004a08042802825e5c4c013208006d9317180804e0843d57000074800408006a100530480e408001cf01c76480ae01b048005408001f3dab2f0802a08001fd3cd14c801e318a80004a45736c0058080008904aafc800c45bea400180831e2b00024c8084080305900d7dc801404f7a4013608005cfcb6cb8c05003419800160801f0f0366e480420800b6f010b1880360812e6b00020480146700dc00fa080024b01d5808042080319f00093c8036080615b0006f080d21fd7e4012201e008001202a74c003c08020c3002d64801c080020b0872ac802c28f36c010e082a7e100016087ba0805435000744800208db69d000058802408028210055608016d27b0c000c045924002008017e1001024801075752400083897d40066057da00052,
  0x53722c0076180a68001408009ef0218808034020e0805d0b29c080026080008901cbc48036080091d090040803007e8e0006a08005030cb6348014021e5c0010020fc400927a54e0004e08098f90003a4809a080a0610001b0801a0802a5f0487f4801625a490005c0806f17007ef880ac100aa00392100001389ffb480240800bfb0039a4801803e2dc00cc312fbc001023237400180800cb3009da4803204dc180064080e42b004a70815209905c036408009ef513d8c800608128a50003d88024b4da70000e0dfdb400120be670006a051984002c085febd000284800a0986d000240814917000228801412dd80001002dba00008082314700011080940804e2b005898802001cf78002808023270518288042080f0e9000b348006080092b08c92880060801dd70008ac801808005ad002d848026083336b000080806c0a77880070,
  0x803be1013440804e053cac00b0080109d056e0c80643491dc004208009236a0ae8806203df2400785af164000a0420f000de08008e9001fd481f40905bc03120e22e800a804b998001e088064500001c8004100000b080015b56f5150030040e0c00020800d69001b10801e5485fc003a3069c0000c0800dc90112f880f0080087105896880380800abd001b8880180801051001738809c800590003408002a50115f8807812c34800180800b9b001c388042081402100012c805a08002d7048b708104319b3801c2b2e92c013608004a901f608800e027b5c002808025e10009b4804e080a1050009f080f6080007108001330a064503060815eef0013f880500800503058c588006080dbf7001904802e0801c4b00255080320800d5500c3a48006080096b046b408030079a60000a0818ed700066c80240dd9f40060abafa4006c08058d30012b480021b42e800b808029ab000fd88032,
  0x80011b022d94801e7ad870000c0804b77014598803c093d80002031b4c000221e19bc01a6085b8a9000050805a08103cd003fac8334080010108001a30104650044130a540040262ca400660993c0008a0806c9100057c824c086870d00003c8002d1b0d000060802d8908c4dc80a003ab8400920931a61000020803637528c006003cb5c000607aff800de7d8e14000c080b5af00110c801008000b5080045d0521ad000c0ad3e0b00000c80260800aa90291d080480be880001008015830025e0800c37f2a8003e3dca2c0168067d44025e080024b04fdc08046272514001808018850064ec8012bf05e0005c0805f350024888058080170907cc6880e60253b400e40822ddb00013480520800ae713254080860d9d5400420a7b70015425d6b800080892b8008e0800e570397ec800c9123e40260080015d613dfc800413ab74001e,
  0xa40ad0046c082a9010004088042b186f4006e135628003c08e580004e080153700199c809a02d810004808003730580e0804e0800fef0529bc82900802ea50027648048080002f08ab24801608001bbac0068803c083c1010001b0800c080021d01f1e88012069bc4002408002332feb9c801e0803cdf006d5080420800a1311bf2c801409d844005a02d29000120f5ad4000a080078d1f4508805aac421400f806a16c000c080d5c7000664801608005b300a350804e0a5f0c0006106c68005c08001fd10ddd0808250ac6c01080800d2b003e04817604133002940800b8d0354c882f49f0e80013c0801999000ca880180214c8003808170ef000208803c0801675001090800408f7043000048806202c2b4003008003550145b4803a2a141000380450e000060802911023ce48004084692b0000fc80543e8d7c01aa080346d0005d0800808003fb3b6240803a,
  0x80189d0575a8803c080c81d0004108036086bf450001b4803aa1127004ca08028bb009c4c805208006cd005988805a04356c000209e900002eaad1bc00b61000029321068c05a080535d0039bc801c080bf930049a4800e08008f90736d080f6080b66f0015ec8088080a2830070d4810208000c11c69b08132069cfc000208003b3080047f009129001e08009a306629c80040800943019ac480680c172c005a0808cc5004300804808005f3590ab0800c0800c1100e3388078081180d000448806a032dcc00a20800a99004bf0804e0800823080b8c802a08086c30079e0802608001b7470dbc80040800c892e47848008022024018608013f90019f0801c0800f0d0047e8800208002231226cc805408017f300541c816c2b8cb400921300d0014e080017f080021d03e1b5003e08036f700a3e880900a4fa8002e08a804001408016a9021c8c80480800a9700718c80124d81e000541aaef8000a04dd0c0008b422fc00d2,
  0x41320001808001510b075080dc08013bb00667880ba080059f0299dc82c00804553003a7c845a0804c33000630801a020a34003c081e26500027480a6081c919000ca880720801c81006474801203df50007e080063d7125fc80020807e9d0009b080de1de0dc00120800641013010801c080039701d1488020c7a218000a100000790090c80aa08bd0ad000050805808003fb01596080140973a80016426abc000e08001cf0d5cb0800a08013af13506c8072084c319000048800c01b8a0004a08040db00652480060500000028086841f0000f0811c0299a8025202636c01e40800a7501f50c845e038ef0000408005ab140b9880187ce58800ba0804fdb00f00c806c02e7c4001e0802c41000e7080060453fc001a0800d0f6ccc508022081b25300008480148cd514002e08011d1011fb8800e081be3500009480421237b8001008004093043c8801408004a969fe60801e7fd834010e,
  0x80160f01247480262a0d0000180801ba7002330802e0800e2f01656c80080f3164000608b3e8006c13e5800076080079d04aa9c80e0bc58ec00ee0800b990066d88078144618003e08001b70800239011675003a1090680050080894d002ee882620fbeec008009748c00b8080a9bb00024c80120805437008fa080080800abd0018b08012081da9d00010c800a46ff98001a438dcc0058bf45c4003c03bf94013e08001e7726f0081bc5ce968001e1d70e400560536600018147610002e206f3400020804fff001870803c08002770312e8802a08000ad08006f702cd7501ea077fd002420800e710a656481e608083b1006a6081860816e7100037c804c0804a87007764808039f08c001e08002a54659408012080a3d500418c803a08167ef000ee8805a080044f00840c801e08170db0000a880900416580038abe218004008003d7005238801e361d1c0026,
  0x802af1000998801c079ce0000c12bb380026a7a34c001c080770300cf6c80681316ec002408029650012ac8034a1207400ce794cc8005232fe74003e216238000a9aeabc003201bd70007001fdd0013457e9680336080260b0d2464815ab75c28030e080092f001a5c806008058bd0030dc80060804135011e00800a03cc3c00728653380002121de4000a08003d10782d0802c0cc50800b21ab5fc00ec0800a3108c84c8004080004f030c9c803c04b024002a070b780008401df8001c080030108003ad00c6c100483dd370007a1a385400120814e61000b98806002c39802e008d2e9b00001880620800fbb001274844e23e63800360879c5d00005480482893bc0020c4c4cc00460800be93ac0b0800808000970fabe0801c9bd4c80036740f1c003801db1c0022482298001e,
  0x80018506cb94802021de0400cc0800089026a9480400800985017f7c80fc04d51401da04a238051e23eea4000611f7d000300800c9d008290801c0be2a80020081b10f0000e8800a239154001a1e89b000040802803001728801a080014b1277548054890074006c067b4c003a08001071d19c08020080018d228d0081bc080061f006a88812c08c29000242a6bd8001c08004cd00fab0800e3b6f0c000608000ef26a6088088c64038001801a7780066080023bca2bdc802c05ebc4000a08022a3029c10801a97c1ec005208100c3000fd8804e0800e59007cec810408002bd014a1480220cae3000505c3470010c0800be10033a8800c0801349005e808068082303b0001d083340584e804440800593b4924081bc0803e1d008448804a035a4400420800f43001b1080760802e5b0024fc8038a09724000c061c9c006613a210000c,
  0x92960400964d9130004a08000df04c7cc801e0802f4d009e00804608009770090e4806c2daa34005c0803e4001c026ed4003208433f9000188802e080068301c1f48014085413300004c802e08001c99956e880140831a810005c0801c221178000c083f4ed000330808c05d5a80022281f6400180819ec50000e4800c08004cd6df47c805a2c8ab8001e0800fb304260c80ae17ee0000140800fa3131ae88016020f9400e602a7600022084264003cb1710400060801d530071e8801262a74401fa08005ab022d00837e0dcd7401740800be137ec04802208052c900289881320804a0f002f9480b408000fb0129e48002080be27000a48801c080025f006270806602657400260802329024d8880707de668000208000650592e480124dfc5000780349c00064080042d00a1e88024100006d0d76d08018239580004408026f502a418807602acb40018,
  0x80204d002c0c80c60803b7b035ad080880342000002ac3474000c0a36cc004c01e8040060363e94003c04ab44006e25e728004e0805eb7004124801602a270003008001a529fb508006123594005608451e70002188036021f040088080c0d9000ef4800e080006b1405408070672d2000c808004450234b080547b13780012044d6400300820cc300141480fcdd347c024c295a2c00120343900330794bd0023e065ab400180801e8f00192c801226cdc00036080060700587480248b27d4002c9f4ccc00640800eb70064d480803b5f340030082aab50001cc800a0801f51011e6880120800f0b66aa34802c0808077005a2c801608008e104e5d0803612398400020801c090284608046080050b05454c80f208016d30018d0818c0874ef700003884ec080872b00ce80804c092538006c082ba8300021080080800515005f008082,
  0x6f174001a080006503c0a08054ab3b98003a0524c4001e1eefe8002408006230040808038080177b0054d0875c08829bb0000588216ae4114004c07dd54001a080c3830003a0804208001d301282c801808051230007648042635f38001c50a030000c05b6080066528b9400149e3abc002e58dcb8001e06003c000608088370042c0805408003350409f8801abeacec00460db5e8004e08007d3005bd48002297b0800040800a314351b0800c0430f80066080c8e3000204804e080094f0019508084080052f03b4788002085623f00007c8006080147100a168806408027a7045510807a08005170049dc81c02980ec01d40f40bc0060080076d004734837e08007cd01abc88078057888004211e47c000e01c61800240e3b60004c18661800188e2b58010408561e30000b0800672f40c00360825b8001e,
  0x9444bd000014810c3b585400544bd404002a086cd030000308014080038b0085b8800408004a3009840811a0b3fc40012080074b004ff8807a0803ec500134c801c08003a1006ec4806e08001afd976208060080004f1c6b2080600813f6d000fa080180831ddb0001708118021f0000bccb024800c6081aac50003d48102103dd8031c08018b90186c0804208009550c21b4813ad128c80022650394003c08002390d3cbc802c9630dc0240080562f0002d4800a04c3e0001808001fd080038b03033100f6966bdc00924bdba0001e0c38e4005408019db000bb48010033ef400240985bc002a080588d000cc08032047eac00340800281080035b00969d009e188ed800480800be10043d8824cc02b7000ca2a94740198080038f1b4d64800608000df0320408014082c0ef00009880160800233080030503cdd50012941298000675212400421e45d8003e0803127016d448034,
  0xbebc300074084b9430001b8849608010af0ba7448042080003508000474db639001208015cd161664800608017f3001a588024080163d0738c080261eabec00286292440110080a0210058848210261e8c002a08002816b3230802a5389540076081909f0000f0801480c578004808124ab00321880600800a8100171880100800017493728801e0aae4d100000c80360813171000150800e080045d080051500418500a02ffcdc0030751d7c00021319f0000608009896cc8ec80163baa38002008230950000b8814808002c50c2cb881d008038ff01a78880100807a9b0009d880901d32c8006c080006508005d102d0910014082a68b00014880460800b1100ab6c81b86a011404ae0801a87000870804e08007c90dff74802c08004eb00d4548064080ca690025a48002080058199871080541cd168000c083972b000550804e08fb0cf00002c802414a184000408153af000864802a0800557c09bd080029df7d4004c1bab6c0098,
  0x5a19f0000a214a1c009803fd3c012a08453ef0000788014084171f000190801c0806fe3002448803808006f7356bb88010080273500232880660805ad302e3a4802408002a5080032b00ab0d005035fc4400220b841000086c11000028087a5000da02a6dc001e080018d198140800c080b6330022d88054080089f029600803c0733280096025964001c12e94c0218af20f401c807634c020e0fa5780096080153d006aa480260833407000170816094de50001450f258008e2e80cc001408013190019cc80a80822d410001548004080010f08b7dc8062879868002408111470002c0801808037030143b080880e130000360c36b4002a080224b01014080309d7520000c0399a8004e80f87400120504d80020096bf80088597df800900800751d315c8807a080560b01e05c819e0516e8002e0800493a7cf1c801e,
  0x80018d00b628801a25ae4c01b4080df1f0006548044081b1c30010dc83ba0805deb0020b08058080524500078083e0c20d40002e08006fd02d48c800c042504001803921c009008024cd016d94801e0803aa5019740803208ce645000034804c05a84c000808178bb000a048006d2c7a8004208009075ae7d480b40801e07058f3c800406950400480801d350226148014094ad400400819ba300048c801abfe8e8007c02163000060806f8f00378c803c0bda74000835fe640034080002f0787bc800c0800af3b616548060080afab00630c804808ea1f300003c80ae0800fb52f9eb0803808007511e56e0807025944000320800f6b3e705c802e29c88000860802e7f0016c4801244d8b00070922770002a080028300d1ac802601d71000be029a0c0192080452b0279f080441567a800120800f0b00508c81e40b822403c00801c2d0ab264801406b1740042,
  0x20b7d800401cbbb80048132bb8013a03c70c02a0081079500010481da08003cb08c84080b8135b10001a1de79c005e03bee0002008019b1003ca08034080004f08000df0b2ba9008a07bcb4000e0831d6500006880040800047042f00802a081522d00120c806821813400883cc864002601a48000e8064410003e081cc8b00091c82464f3b6800be0805a9d0002f4805a080721101753880864358e40046c66c6000d20801feb000ad4814c251f84014a218450018a08003739b8914813e08000670800335054781002a01bfb40044080144d01d5fc80600268640048080159100c45480120652f0000a0800d4f208824800c10000530fddf4805a08000610a45b08044084838003c080032b00c590800a080157f07f08c806e08016f70356e0801e0803b03022f7c801608072d70129a88008080880300102880f007dd6800160865c410001a4803e08000b508000df02e061004c,
  0x96182100000c80240498fc004a080125f0eb778801e0801a2d05b87c8006080043f006280802490cc9800dc04218000780492f0003008024d906d6b0803832cec0000a080894d00a19480320801981021fb880240801163032500809651573400121d8b1000462dd4c4002a080008b080035501f951004a468c3400be09f540001408268cd00060880b209590400e605cd3800ee08001a505ad5c804a080037300a7d880d8097559b00002880e4080c253009080807008006f16ca7a081e80803ec300da9080cc0a5c649000008824a0800083080011b12e51500201df4d40004084d4f700006c801a01efc8006401d2e0000c08001a3027f188044080006b066440800a0802443048a44811abbef4800300800151038478805408051d3000750802c2d0038020e080314300ee8c8116b6fcf000fa038dfc000266fa18002e8b45d400180829d230001d4802c09a7c5b00001c801e,
  0x41670026005c21000481ffee000a0497760000c08007c3279be8801e3a968c0032080c4d3000658800a27a554003808003f501624c811808001d37f5fe480500800bdd13fc7c8040143f64008a928080009e0803a6d0008848040085d85d000174804201d4c0004a03985c004c0800cb9018aec804a577b8000dc06436801945e5c2002580800fb300bb1080ba37874c021008003591a2d0c802801ebac010a08011c50076a880ac769620002c03e408007c081c987000150803c06c738002a080021d5bb33c803208042b504cae0800445d488003608002a15eb81c8038080366d02eab4802e0800a85001fe08026080540d00036480062113e800e40b78c000be0801bd1001ac4815c04bec4001e0802051011fd0800e08006ad00898480fa08016e104794084fa0809b17008d1c803c021f140052080006b08001f7031dd1003208002cf00544c8094,
  0xc0f588003204eba4002e01c09800680801a11052b58803a080064100888c800c08019b51007f480780bf04c00081167f401ba0801cf302a94881a408034a5055170813a083a80700011c816c13e2ac014c08109f700016c80060802fdb058a20805808015c1020f1080140b144800102660580006081307f0030fc800e0647c00094080079d8d28c8802614c9a4001c080024b2e89e4802a0815a57001a4080bc0801fbb003938805a086c5530000448022037fb0008a17a354004e0ba9600038031570017a0443ec02ec08025e1091d34807808019a300092480540800565002dcc81d608000df00ffe0805e08145e70000fc806801a4f401020800755002170801e03dc34002a08032c9018b8080a6080045d675ce4806604d1480008099398000a4b74ac003e0800101080013d24b289000c5b0f100012566abc00ae3705b000d201b39400ee,
  0x52a33400200803853001a54800a08005a70dde50803c08bd3f100007880a208033b9010164804e09d698000e08003f5003c74804e08000c504ff408030d09ee0004608015d70014dc807a081bdf10006a0803402707800560808c4701249480341486bc0024080033700543c804807a094005a84073800320802e9d001964800c02bd9c00061b0b900048086aa870001408028080006d0548d0802c0adc563000008802e2d12fc00962d9e7001580803aa902492080040c0b28002c057400007615831c00a2a56030014a01e7d40560080016f0109c4817208007bb739de8801806214800441da2e000182374300024080029302708880360cc5343000004801e08000d3020b40801008002c5006ae0806e088439500008c806c080775f001a9c80063731e0001208005f301810480122a19a80030081374b0000e8802407ced00040023b500024,
  0x9498b10000108010191af00032027fbc00280741b4000c080024b0891fc802a09e0100026cebbac02c41f0484001808017e1001c2482623962b8000c080d427000ab08018080024103a74080242955d80036115ee4002a080016102a5588062080e72f0073248010152244000e08010f3000fe8802e086bb5100009c818c080952d004d1c82588185bc00840820239000e7c805c02063c0036028178001e08016971c558c802805a14400b005a5740010080677901476c8032080062f02636880220819db30011f4800e08000e908001f7038759003c0800655003e60805a2221c400240943da300003480180800a1301b40c8016080008340b70880980801faf048658802e0800043080017b2726350002176b7800641bfd5000a41860e8038e4b0dec053008038d500047c803a08022030226c8802008082d500e5a880120212140016080483d000a388006055d1c003c,
  0x801e0b00666c8068d87a540022043a70000e080009d02aa84801e030878000603bb34002e026df0000808005d1011660801008340d9000240808c2973280004276ea0038c08084130005788018068cd800ae0800ac102ea9c805401af74000a080028153b8c0805c080011b07658880ea08000e9025cb4800ad019a000200800185198160800c0802e3900a91880100801b830037088002415ce4002808006ad18ea0c808a08192b30005408006080098f005c6480266934d8002a0268dc000a239d00001408018fd00b03881b406987000f20800c25001834801208001f30114b880527780740078080205f12abfc803898636c003c0808ac700128c800a08001512c62c88038095158008216bd14015e01b9c8045c0244f0003603162400880800607121ac4800c08003f10066cc800c3bf72400140817d190010dc80604346bc0066,
  0x8272f3000600806e080384b03289c805a01e110001c3fab78006c08001f30079e08066080013d02e1dc80140800b7b00310c8010080092504632c803c2ef56c005a16c9e002a2083d22900064c80e209c4f8006608004e17db6bc806e147a30000a080189b21c5dc817c0815c730030ac80223450600050030080001808000e948a2d0819e468de402bc11e5e40032090afc30000388088118a88003206b53c0006501d78000a05e7c4006008016691f746c803284ff8000ae08006530032fc80220803c35003060803e02e07c001c02cd5400360e55c00042080bb4300095480b0081cfdf000ee4804008dc00d00006c8104080d45f008524807801e904002e08003fd00ae488032088f1a90000a480361a652801aa07cffc00b2080004908002a503be8100c608001b726e4f480c0080653900df8c844a08002ef020ee080a2080307d02a114801408131990041ec8058,
  0x802bfd00e58c80083b4a1c000601a648000c0ecdb000540800bcb1bfd58800a04af64001202e290004e0802a8b004c2c8054242e8c004e061d10009c04c2a80014080112d0278f08024080052f0128d8804202713c00580804d510275ac809008050e30008c4801e0800f1700da28806623d05400240837b9b0000b4802602cb8800d816355800420391fc00be01d26800fe0803b210147ec829208016330af45881980d3d88006e3a4ecc0072080055100590880040802e3f0343b080b0020230000408006cd002778809808002950d41e880300445b8000a0804dcf000414809803c0dc00660a5608007e16d8dc00540842b1d0004fc8070560e74002408026c900891c802c01be24018ca11a6c00fc50a61c003a0803373013ec0812092778001e20805cd102077480220800595607c08800608220c100030c8036,
  0x8001f3495e4883a81e04e80022080046307707c800c13f254001805f6c40042167538001e082df9700030c8104086ba9d000104808208003d118d9e08026221054000a0e3280000e04741c000c080fd51002894800608039af0100408034081a1a900040880120801b5501a9dc80081ab05400b81808c4001e080013900ea18807e058a94030e08004e102c5608208080019153b470815e08f7a2f000014803a083a193000060806808102df0001708012066db4023e093247f0000308026367e4400600808333000eb480400800d8b00306c8032080cf790013c0802808033070306f0802008000e9017d10800a080026b009a5c80126d6ab8007a5b5b3c002208008ad03e640807808026d5000990803c081753300088880741bf370007e0800101018254806408ebfc013a08001f70b8508809a2948c400b00805f350101fc85e0d588d4011a08002690b33d0800cc16668002a,
  0x36a9401188eb36c0098080006dd503a481c2c5828000160b9bec001e54934800121fe0b4004a08bd200006083059b00006480220a0d10007805aae0000e080279d0048d4801608097b1002f58804e27b454002a08000c508002a505584900540804d8d00e1c0809c0805a1f02cf8880da08092b9007dcc8010746514001e08023bf018bb880a80802e0d001ae88152081e239000424837e04ee6801fc124bf0006c080092b01e25880360801e2b00bf64803c03b1cc002608005e70533088006080a2af0062e4802430af4c0010086a1270001a4806e08001c908002d7008729002208102290009cc802c3d4f74006608004690a7530801c080138b0842e880060494dc0024d1bbcc00906558840018315ef4003808024af018f4480102730e4000e08005b30800907002c0900a6080081504ba148026271b100052273f6c0026080037100bec08216083070900052c83c6,
  0x80008b145d708140080013d025a3081b608008cb04252481ce080134300269880520800655003dbc80500223340052083664300012080121a973c005008001250800191018eb50076080093504e390801e82d46c005c08237c001c24e1cc008a080a8e5001170801e15b22c003c35a3e40018dc1de4001a01fee80046080d5350018cc801e08001851587308018bd0720009e02f8b40064080005308001cd089f1d027008006df15bd0c81820800c11003278810663521400428e8228005603ca6c00064320b0001c0af9f8015608021f501a52c811c081bee700016c801208069d301285080840800bdd871178800a0377ac004a080057720ee80801e232cfc00046aeedc000c0851599000054804a70da70001e2ed1ac003408018130d814480c00db144018e24f6d000a82629000096080312100297480721b6a30020808002690d64a081be,
  0x8b42b400460800b995d0318811c08034ff000860817a07d4dc00c00f596c004008065a500042c802404094400180803b1103360c802a2a7920003c08001152a83e8800e08ccfbb00001c800408025cd00081c80500800647132cdc803c0800be9001fe48168080293f000d3c800408072cd00ab3c8024080d9790001748098080143b02452c80481750040190080275300a38c80de0801039002a9083c008010fd00bd30810a08011d70628f4801e0802851028be0800a124134002a08002810257e880a80804b0d00a6688066080ae4d00207c803e081330f0001a0806c080860f000cc8801c080050b06a5908002080085d001ae48064049fbc007a08006fd402df0800402233801400800f0d154798801602c7cc00120801609002928800c0a82a0000208662400a8080037301fd9c801e05285001ce08031a9009154819808009f500b93c802a02327000060808d79000f04801e3d58480088080014b01cc988024,
  0x24bd24000808050ed0053d4808a3af558001e0800c2f0b137c802a08018370041c880820809287002724808608004a323a2d8806408008ef0037e0800608002a50241bc802c05ef040054080add10001e480520800dff00159080a408001eb42ec48803a0802717002994800c080028711df0c80ec01b79c0138081b14f0006d486a6083c7a50002288024080913d0003c080aa08001b1800444800408091f300234c8074080061100373c803c04accc00220800c110048c080240800853584418801895c958000e080450500047c800c0830f830008fc80049a1a0c000e08002830143f0800ac1266c006802d01c000603ba80000a08007bb01e1d4800c030e1c007208e540300003080440803a51003c5880060a735400100811f630001bc804e08003a1009ea0806e03158c002452c14400fc1f3a74006410000711e099c801e080763f000f008044069ab800223c264c034482d7a40264,
  0x8009070021fc819a0801edd0011a880ac07bf0001be0801813064f4c80fa0804357006ab0805c080f7910020a8800a0800287034ddc80081cb76c000a0328e0000e0d4a34001c1ebe8c003009d98c00600800d0f113664804a0de2f800181c6c48006602c14400760813589000ab083c2080020b080052f00d24d005e0802f6f000570803808000b50f080080820800f5b006bdc802407dd0c03860b24d800e801b318011408000430a0f50c08c0827283000208801c08229e100042080140808ed30003f8801808d2a4500005880120fc74c001e083db590000c88016cddd9c00140800a1f016ed4805a11bbe000480469f000542b364800660805cd702d9c480361bec5000280e3820010e0501b4003c081b7bd0002ac8018080121d006ffc821c02eee4049202de40017608000c101c5948030049b74005808028db000fcc80ba080020b01bcf08012,
  0x80145901bd148044085c375000074801603a2f0008008404590001108046080b9a70005c48048080006b08000bf09e6c500ae8ddf9802700801e1304dce88014080184d00b33080040801aad0021d88038080092b0860a880ae081c24f001114808ab7b8580004040fe00114083d367000348817008011ef2e6c488220080001f0ae8e88212080038f0383d4800606c24800180802a890007d880580f1518006620ee0c0038080051b781c9c80160800595089ee0802c0801e9500f1a880580800c07004b4880201a40380310080bc450001f880560542fc00240800335080062b009ed5000408001a308001a502cd9d000603edf00050084577b000050803604bbfc009a67db5000840828697000078805c069cb0003419fff800e633bffc0010085f14700012c818e082fab5000580801876f3f000a6080094fa9a43c80e622e658017ec433bc00660804e670031508056080005308002e7132fad000a08006470059708192,
  0x440a3800460800fa3004cd4800e0801ba70008e0807808176b30005b0838a11be8c0018060a1c03d80838d770001ac8006080229f006790806a034f14007e08000a31eae60801808006850122d0801801c80000de0528b40020041f84003a02c9700012192aa4001e080009d1dccd08038ddf7400010080239505cb208014c4e988003408099f1001ad08024080b041004ae8805c0800c9d001e5080360800d55002adc804608007130d20488012b21034004e08006a1366f78808408029e9014250811604c34c00cc0803e1d0159ec816e080006503575084ce0800ae7006f7c804653fd18003602f60400260805b670057708060055e50000a0802beb07ce9c801e080004708001c10b274100bad3fd1c0012b63328003802e1480016080051701557c80540804a8100188480300800449ac2f0c805008164a1002104801640573800120807edf00195c808c08073c1002a7c801c,
  0x801fe71355a8800602254c00361a93b000a0080be5b00063080c608005d10117fc8138080cdf10034a4800e3ef9980034080008913f6508014080006b080019126fb89001c08011c31728f080842a9f1801c203456c009008046f9006f848038082001d00049c808a080b705000e008006083294100020c802408013810c574c8034501c9c00080803bb9000e2480cc08150fd00022c810011a6fc00da08001c100c2c8801e0803fe9001c0480100800e3b0555fc8038d7fce401c60800b7b0792f0804e089fc2300005480ec09a8ac0108080391d004cb481c20282b8009408006f7090420806e080325d0006a4801c0be92c005a08135590000d8804808015050390a88216080006136654c80300802975047f1c806608008ad0d4bb0801208197bd0000fc8014080071300e5fc800608000613a2ea880060eef94001049500c005a08010c9002238805a23670c001808e4dc000e53a0680070080075700bb088068,
  0x80193105b7a4803c080a24700eabc8010023634000c0800e5d2e58c4803e35c7e00046080293f00c6cc800c0805245007fa48068080027709319480420800c8900203880ea0800a4902fc0c848a42c480001e0e7a2c003608001bb08002cf0623e90090084b049000048802a97cc8c01ee145ce80112761f04006808001393923a480786ed9ac006008a36400520801c270198c0803e139ef4000a0806aa3003e10803004bc30005c0800e59357c9880283b2d28002009423a90000388030078328000c029b90002808008bf0615c080180800c25080eb0800c08006530224e8803c08029d7093a808068080219713b7f0805805e5000012080f13d001554809e04fc60037c0800035080010d049369013a08034d30100e4808a01b6a0003a05de1c00200f9b5402ec080490d01217481da08001df05d06080180b3a900018072180003208011ab457a3c801e0805c7d001a60800c,
  0x8674b90000708022080179f01bf54806e291bb000349057780206080283d00db148096080155f00d7308010080011909fff0806e6a2e7402320800f4d01ac70835a020e5c0018084234000c08038ff0317dc801e4e4db8009e0805149000ff480161677300030080016f015b70800808000f10800287068d81000408000bf080011504ea090050070948004201ff7c00782800005792094c0ac16059c000c0803209000c848008d3139c0024080aa150002248060080254b0afb5c8018081b713000af4805a8bac4800cc082737f0001a080121ad7f400407fd6ac003cdac4b400e00822f210007fc806408037f700552c80aa0800d13285ff8837c08000671a9550817008017f5003730822008569650001b080500b3e9001ce080144d01fe4c809405d14400060803991000420802003e8a00090361e800028080100f125b50804208012d100882c800e0800af31b9230801c080259304b97880e6,
  0x80103d1428a880320801c8b00248c800c08003ad08003d700a91d002406d98400342d80c4006608018f50015f08014080669b000da880d8080130700557880fa0801a6900a26c82b4080089f002c5c8154080010108001b1055375000611c3b800028e23940072248f20004c08007e1084eb8802008025b1004108800c0cdb5000460cb7fc001a080013304fd308070089e3530000308014080f08f00015880fc0803b1b000b30817a286a840084dd6aac0046924b5800860393f40160057fe400260800db7001af080b8080061f00d92080600800c9d022fe080780a4fd000180800757009e40807edd364c013809135c039208e444500007080e2080004708001372c34cd008c081a4a700010481204e170c00180800c0702021c803c034de400660805a0000404e708003611ec14002408003050095ac800e034748009c0806b230020908022719f6400c60801d5d008ac08008,
  0x803e8700fa2c8026214f600006080050953bf6c801e08556150000888024080071300731080060a01925000014805408083d700031c827a0800053080006b0fec89002a080061f7fa2748008080083302b1cc800c08059d1004394805409b75c01a4dce1fc05080c237c001a3a5418000673e43c004e08161710005b0802e057bdc000c2c7aa400440800455040244801e080116902b2388048080bb43000758801608007790a287c803e0602e0002229649c002c080006b08001151a1f7d0046080357d0068e88002080153d03d1b4800a0800167010560803c0801b05017bf8807e0ae6b40096b1bac0017608a0b4700002c801821e6140106080002b080023b0fc559038610ce8c018410cf5c01ec08025310d6eb4801a08098290002d880180504c800580216d8003e4cc93c00120891e11000028805a08003771a5414800402535c001a080080f2a9dd88022082342b0006fc801208004493d73a0803c,
  0x807a93000c10808e0801e8f0048e4800804b85407440f34f400049b5b0c001208000d338b1708036080642b0034ec808ad625d0005a0804c7f00096c8038ad925400241ea754001008144ad0000b4804e04b28800fe08027c100c07c801008005bf00843c800208008716c4cd88012080c240028460d64001408001b104fc2480660238c0002a080a3b700104c803c02b9ac001c080095f0757ec800c82028400440802bcd02a7c480048e36ec003008cad6b000024801208002cf034e908068080111503814080545fed68005e08006b9166a6480f208001ebb7bba880f408001fd00fe70813208005aba192ec823a11e2d80108083a7ed00028881802628d80080080039700e678808e148c2c01ce1f44f0004aa3e43c0024021d0c005a08136430035e0803609d0f4000408bfd5900009c803208000ad0325a8804c8f6130000e0c4b1450000048034,
  0x173090003c08005270876b880180800833d5a1c881260bf0fc00820802ce30011b8802a143b74002008108cd0051bc80340800ce50c56dc8006055d70003008006f7033030802c049918008408005570de5f080240818ce3001928800c09471a500001083cc0fbc0800183025e8039c2d8e7000101bd0b00140080670300ff108004080051500aab8800c4694d00036080094361b0b4802a08001a30b9cd08014080004708002d7034f59005e080bc33000174801833f51c005a10be2800140800dbd007d80804808006534544308030d64e90001661883400620800185076fa08010080004308000b5425281006047cac00048100d7000060800377006d14801808060bb00239480f60800a7f0090188048ce69b8000c2156a000020bc7f40024b88274007807a42c01060800191315a688012cb22e400f00dcd34000208004b101ae9080100416d00050,
  0x800b1b032b188016080060d0044dc801416226c000a111f90000c08001a502b7b8805a510d8c0158262b1c007e046c4801841bff9000124f9e6c0050a79c5c005a4f2658001608001b100e364803008006bbb8c0a4804425bfdc007c080a49300d464847a088b48022837561800320804ce1000c94804802c44400fc2a46340082b0b9f80006080657100102c803008006411dd6cc80b601bda0003002b10000040a1268003810f9e800d2081d5910001dc80481827d400340807ed300042c80084839c400780801f49013b8c8064080057701296c80201078e400a80825c7b000e2480280805f5700f1a4803032c424009208078790005c081fcdde87803fc0804043007fb0811408003df01a208801a06d994003a08003b302f40080480415b0004a085edb100010c80160a47900036080393d022dac801a,
  0x80327b0603c084400290c003dc3624780032160bd4001e081d827001798801682c05c001e080059f07860080020482bc003061bea400160800e1d043d1080a4041338000c0800443027fb080480800af102e28080066b3af40022080022d010e90801a0a464400c00220c400280800a13056e8c801408003a9003e4480400dbc0c000808004a3041ee4805a080804100a6c0801615ec64000608009d90036d8801408009fd038ae080700800f4300858080780802e370025b0813e0491c4000e985d1800a60807e7d0010a4817a08002f50c1cf88036094551700000c800808001011261b48040081c8f5000e64814a03d81800ea087dc6500002482be296c8801a6115694002a03d708001c08040db046800805c083daad000658800607b41c00541d3ec400180a636c00420258e000124a729c006002bc54003c08003f5006a3c8156,
  0xc3ab801660891d6900008480060800aed02f9d0803e0ea0c400723a57100300123430004e06b65c0118080010762154c815802beac013208064f7002cb0801608008db0063848014082930f00009480c408019b10015e4804a28000077a480080660800443080052f00c86d003605bd680010101bf8003020359800240fde00002a081495f001464804e01a3d000660802d070916a4800818fd84002e632ef8003c080010d01d160801ec96da400a415646c00340800377080042500be8d408409aa92f00000c86aa0617a80004080011504b270806076adf00006080009d06c6e480cc01fc2c00361e87c00008127e10001e606db4010c0802fcf00059480aab83138007c080258d001110801a0964cc004639d6b0001a5b7abc006c080025100743c80349f189c0056081cc510001908016084b02b00009c803209815350000208070,
  0x8014e300264c808c084417d000194800c0801c4f027b9c800aa8eec8003c082e2d3000420807e0800b031f8a74802acbaab000027225e40040045144005408002bd08002e701fb55009601f788006008001191537c8806608002b302583c800208014990058888016a16334000e0804df90009a0801e081e26f001a74801008009076ae6b4801e1ddf7800e408003a9504a8080300b8560019208001af080072700dcbd04c208001eb9f157880126607a4002ad1a600004415e18800100803ba700dc0880863c717400220814e5d0001988024665f400020080016f676d8080180800f53007b10803002b6f00024027338013601d70c00ba08040f901f6988150080044900dea8800203a114004c03e604000e080c349003ad0802408009ef17de68800a0804b430030e480020800083565a90802a08016d9005324806403a22400480803611006264801455006c002408006ad002ef48036,
  0x80026b0a3b48800694f9bc00723311b800780fbe6800140680200054080021d031b08800c51cb6000040335880006080124700111c804808014bd16a3ac800602361000180800061208080802409d188005006557803ae080043f5bf25c801e1b67000004b42658001822cd28002c0800b03a136b083129b249c02e80802e5b0054bc801c0800557031e0c802a080009508000e902ca910006081fb7d00027c803c08000fb06fe94800c0802f0b000a14803008039790007d480360816217000be8800818ddc80016096b4c007a07b0880004080089f02bd7080320749a4009c020a7c00b2080037106b010809602a08400060800e4b289e18806078b958002608d17c000c0b4b84000a08000c5219a20806cc92b9801340801a350082a0823408017a500161884fe27a16c00f609cc6210000108028c70e00005c39fa580016,
  0x9f1f80002080138b359f6c802a0800a67005900804c7a8f980002d0ce4c0036030e18009a0ea69c002a0837ceb0004b0800e0814d710001ac8004084ca7b00009c806eaf769000900cb590004c0800805008178807a14afdc003408043930004d481520802e2d03905880a806a86800e80891c9100007881d008ac68700003880b80800ffd000eb880de080061700468c8446080b449001ac08004080015b00dd888006080b80f002dfc801a1c6088010c05466000149ee7a8000c080276d008b608012513fa4001608008710020d0802a3e9de400260822fbb0012708034745e1800146c1fa00012080543b006f7c80408685fc006c440484004e08000f10902b880fc18c4b0080c925498000c24e3e00042080f5b7000cbc803a0801843004bd8800208b6b6300008c802a0800679055810801008008cb992c7080020800c250808f4801808156c7000134800a,
  0x8000c701b43880321094a40028080ea35000264800ec2a2d8000a080a723007af4805c080048b005fb4803a080079f002a48800208021e9005dd4801c01a58c0002145f78002a8e81240058084b33b00003c808008001cf080023308275500de0800c6d001568805808022f70011b8806e49099c059808001cf116fac802c080b713006184800a024c000054a2d998001e05d7d40074059c84009a080021d00990081580a60f0004844cec0000408013ed02b57880360802273001ee4803006507c002002cd2c00520801345037ff8801208053450006b4805025371400480800fad00297480064516b80058080033d0a9668808608020690048dc800c0801105003a54802e080078d0318a8805401e75000da08041cb001f9c84cc08025f701d8bc82765a37c8000206dc6c0006213418004608ef471000024800c0422ac00360809d5b002fe8807408019790117b0801c,
  0x8d8ac012c0dc4dc00f00801a21000ffc8002080775f0048a0802e8e0134025808c481d00003c80aa080004308000d339d001002a08035bd020704801c08000b30608c4806802a1c400060800f4d00dc7880180801fe100d928803063261800240479c001366fbe44020a5c724000300800233009ea0805a08211c7000534812e04e430012a080279500063c80720800049094668c02a0800cbb108c9c803208044450095e0803c3a76a800b40800905027a00812607912c00d6036d9800c80801997008d08803008000c7147aa88052d2408c00120341700014080010d03216880040803b21009a20807e080c577001cd480080803f5f01de54801608004eb0061f8800e25c37c002e080019902e9508008470aa0001001ca40006008008dd0142808162084647100005482400800d551412ac833c08049ab002484805a0800b5d0217b0800e01f64c008e04d1d801941ba430013c,
  0x10bad400200800a9701cff48004080a4d500042c8020080184d009ac4801c080138b083d84800e080015b016c70809607ee4400100868bd900006c80984bb4dc0004ace3cc0012cb0f58005008077cf00114880e40ba6800040051c000024080010707fff882641abb90010a02935c014e0429c0000c080160904f6388044080004908001190360e1002a0800239053b348012296408001c08001cf00d890802a0800f4702802c806208029230b4cf8802a287b9c050a082e0cd0003d0802e5cc73c00662a31680012187b84003608083d700580880080963980030b8115800161217f400e6086fb23000050812633ad5400646dc10401e008004190565448092052058007613605c001808003fd039294809813993c0042723aa80028bc6e98000e0b84e40010083be15000474806e0771a000c60d562c007c,
  0x9d0aad00001880e008000c11288a88030037528008408005b31d4a9081000833b690003f081f402e44803161e4fbc0018080230900096c804e080015b080022d0626110078080000d7b0c0080440382b8001e0811545000674800408503b9000084803208005d104dc5080160e1ffc00246e9844005408000250ce1fc804208008290fc990804a04ee84002208002e39b25d8807a080187d04531c8078358414001208001612bb350803c083cc4d000098800c0805da3008fc0820a0800abd03a594806c0800ed501bddc803a0802969004620805c2a51e8000c24e15001b60800a130720ec81ea080031306b0d080f8285ca0022808005d50034308118080065344e260804a082d73300007c804e059e10000ad74b0400480541ec000608042d3001e00802a02115c001e08052ff000570806c0805c2f000ac8801e0812017000384803e080013300ffe0801603693c001a08003f109038080340dcf980456,
  0x44355800be080139f09030c8042083b9e700016881625a13a402d02cc8a4000808002830272d4808e319ab8002c39c8b0002a08002410859e4803a6224580006cd6b54005608004450036b0800a382aac0018846aa4000e0801ff3006550800c0f8d68000ad75014008002b6cc00549c635c006c0225ec0012080135706188080fa0c206400c8dde23400dc080004705439c81463dd13801aa09617d300001480a8135314036a08634d30000c0802008166370004008090080005303586080222a281400c803a694001214f7f8000a08163f900021c803208002bd0ac6708046af422c001208001cf00aec0802a08001b1009b6480540802c2f010adc80cc0807d77000414802ac58938004e0220440060080142101ab14805008001bb011c44805808070a50003b480260800e6b042fe0801228d08c0064080f7d300203481fe,
  0x271c8000a8080723b0008d080961434b400f6649ab8003207bd6c000603c0c8002a97c7d4000608069b50094a88078080b477003068802e4696d4006e080061f47f960801008005b3006900801e0807bb300567c806e0803a87022858806c06ebd0003c475e38000c080128f020a80803c4fb0280090080018d278638800a08005ab11cc1c800e0827545000098800c259d6000820804e9101e654800e080021d009b80811e080ff5b00012c80f808077a700069480e84576bc0002084a57f000080847e0810e2b0028ec81f4c3a78400105b041c00900800cf1115c14800c08016d3001a1c8054080049d00b4fc80141422a4002a0802cb703b920805a08155b100035c800c08005cb22f9c4802a08006d900310080580229b0002a08106eb001c1480240290f40072b0c5b0001a489cac0208253a6400ae080490d0038d080126bd24c0050080144500103c802a,
  0x61c2fc00620803ae502ec60809c08011270217b880060ddcec0040ac22dc000e475700002808005d5006e70803e0acf3c0040a5da4c001a1a4f80000a0800755004c8c8078b93274002c50608c00040200640038082b9f90001e4802478b6ec001836ba4c00060800445004888809c049d900108080cc410008e082020d8f24003e080f0a9001d6082c4081373500014883184c4618000407c7a0007e84abfc00a80801543027abc804a23e540002e0801b9d02648480720801147079980801a08012b5000f1c8006080602f00ed40803008001b7080028d016fa100100803d190018c080060808aa3000504802603542800280450a80084080015b19cc50802408001eb08003d10128b900080808cdd000338807006f4c8000208007eb6744448028561da4016e163e4804d408063c5015f0081aa9702fc0014080051715dde4800c8761c40076,
  0x8008f50027988028bb88b8005a02ac3c005c0802441001de4801008005930873fc80c218c5980010080074b05d4f8800c080b4c7001290801408006f702565880940673e00008dc96900034080026b0e48b88098d38598006038e058046c080585b0045608086080025f051664802808001df02979c80606d28c4001e080091d0171d8808a01e00c00a40a3cac016802656400160801d89000bd080300800f67636510803e0802e9300462481fc02b3d4001a063a78002801a988000ccdcf8000080809bbd003fd080060854b17000074802408005f305986c8030333c1c0022080015d00c1c88020630e78001c080475100660080660800d5500c66c80ae0800e35033fd8807a80672c00640801ff305fab48242953e78023208f475f00003c82dc286b9c00aa08015d712375880a8059fd80058082216b000d08800c969ab0000c4b8f88002a,
  0x80106903ceb880380409e8001801e608003c08003b300adf0804008000e30800101118ef100140d3b38000c0345d000340428b80048080fc9b0001088006077c040014080b4e5000244803c08000b308002dd015c5d005a08001c102811880be434f7c048216f0b800181fa218005e73b1ec004e03fcf000c229fb9c0006116d40001c4aa528000ec57d340070d8797402360597e00016019e54009e0e0d58001c09e280006e088168f00005c809c84ae4c001008030d102aa4480660806ceb000d808030125ca000b6049c1c0066b01c5800364220bc0096087bf000180805c390012a0802808010910326708096081981900174c80de04f0c8022e080161522cfd4812e085d4190000b080d0091c75b000030820a4e002400140453c400040803bb700086480560800089042ca080240800b11977a988048,
  0x8003fb33910880023d295c011e08002511d53f88012029afc00ba3f41a0006209de74002e080047f01f980807e09b6e2900000c80540fac74002c1a83c4007608000530800277165cd900de12a1ac009c351864043403597400c4080139d004efc805a4b0000008c0802821064168801608002f9218a84800208014cb14834880100800761002aa880140801181014690801608018550fb13c803c11a90c00f804ad1c002aa7e588003093645800160853261000054800616abb0006e098a1401440803f9100a9e480240800679091454803c94549c00285c964c0186080030147913081aa1555ec0104144c14009a08027d1008b20803e0800d01193da4800a097950006226da0c004608000b50b7f0081b23b0e54001c0800a8505841c80800800f292b0364801610c818000c082f429000060807801ce90028a031bc400ca,
  0x711f3c003e08088d300024880460801bbf048b1c83120daa48023408023e3001290816808188b90019e08150032640000c031ed8005c084b03500013080061e529400120803a5b0047c0800a080066530561c80aa080c23f00095880360802b6d0006bc803008075b50040c48018043144001e080240b12f920801816cdf0005a08114a700320c80360783b0001201aa2c009a080176329e42880180801229013ba8805408000ad2237a080ceb39fcc006a09c93000380760c000186c671000224a244c012e08023f9006b30801c01e108007a080204d019d5c80ca0f0d5002721ca48c011a381e6800b4c089b0020a08007610040048024069854002a080410901b08080780803fad0081b080160801ef7030594801e0349f8008a15f1bc00141c99f4002232524800da080210d010dcc803417c31c00300805d6d01c02c805a,
  0x8009232effe0800808036ad0020b08034038658002a08000a70cf7a480120b3b50008a7a061c000208f9a800180801d7b000b9880a80d9f180654080141b0085d081680800293031de0802a1afa14007634092000440561580016038424008407e3fc004e0768d8000808002b30a6b088064082ef75000690800c0800905002868803caab620001a0803be3000674800427855c002419cb6c000c080101f10db14809608011150118c880360a5ccc003808002cf1f444c802801dfc4000c0213e4000209f35000040800a6700c168802a08007eb0ad5d4800e029de8004608096a9000eac8006b76d8000a20b240400145287f400520c507000304defb0004e06f2ac00841492d4001e0800517036450809808014d5070f00801c07f72800de08003c71eb04c80d245b8080006212d0c000c,
  0x805777000450808a08005adb6190c8020080051504415c80b8059d9c0066bd3120010e05af3c00540880cdd000054836e0802303011680818408001a3193728808c08000e3080013707cba100e80b0490003e6c56e400dc080421f0175ec807e0d3fe0003cd86dc8002008000a30cad688010080026b080046901e6d9009c080095f005d308014080016704c49880240800d810a0820802a080a0bd0030048042487fa8001e080115902aaf480b80801db7010434801e0808957005e20801a080baa3000e54803c5648b4000a080065b134ee0801e0800e7104ac3480380801ff30022fc804e0f49280034080305b0071d0803c080bb5b0004c8805a0805455005c648072026a60055a0803ae100877c806406a68c0128032914002e08a408006808024d910fa7881e6081e94d0004248138122804008235f5c80012144eac00080fa28c000c0929b400340802f75000bdc8048084cb4d0000548042,
  0x1c27800080801349000bc88088080044f004f68801205fb740060080038b00a02c80240800f0b02bc2c801408007eb00f4f48046080a0e5001f38810e080067f00d28480cc0845d79000054804208000ef08001330269a101500801fb5000780802c080e369001f288078080b31d007ac88028080004308f47880060c6e1c00500800b6f00292c801808007f7155bdc8036470920000c080043f01001880de0800bb904007c80dc0401ac00ce080944f0054f880a6bd9e7c03aa082dd8b000188813601dba40116080067fa648c0800a8be8f4002c0802bcd0007f480040809bf900141c8036080827b00f42080480800a8b002d90804a0800fd301f69c803c08ad94000a32a75000420803e57009084807e200000b1e13b0811c2f73e8003c95938000c6080fd19003dfc803a08006791cea808050b57b6000b208021f50008c480240801ca30e43b4805a673f80006e08027b900515c80b428f71400360819b73000d908010,
  0x131b10001e080067f11d194800a080004f04e4208012027c54004e0902a000c8080275509b530808208001a502121c8042080141b248b688024dd6d000054077e68042214f4ac027c271bec002ed75a40003008022310281a0802a098378500000c80180800b5d001adc800e08010f10070c0802808008e106915080b4080059509ae1880740a0760002e363d2c00081877cc0006a3b8680040080289701d148807408001af16dbc0804c080042d0051d88050c5ff78006a080004f1b13a4801e0800fbb02d168804801d568002401f6e0003c031008002c08002ef0474108076086553f00003c808c080336b003c8c804608000b301734080720800a8502184c806288fe9801360800241080042500d98d00140825bc028208001d308e780808808007bb952b30803e08037450010b4802e08035dd008b088074080486d0011f08096086b15f00002c8010084c1650000b48008482fb4017e,
  0x229b401e074cccc0006081e3ad000088805408002f907d800801c023208001e0800e21109794801408012df00402480040228b40054080eab9000e34803e08000c508001010c22190004081023d001a1080860826fc0034279d2c004e08496c7000060800cdd4528000c045f90001e0800b6f0092dc8002080722f013d50805e08002a1008244800c080958900a4c480487e5cdc0006123fc0003c080038f00982880420800cc7001ca48036083cbad00064880360801e3d04ed74802a0804d83001908807e08005cb087924802a1ccf68029608000b508002870207bd04c008032ad0010a4801805202c003608027af0b5f8080b408003050ad058800e080248508016480464f1250002a0804f7b030b7c8012062ce8008a080863f000a1480020800a992d392080c001a6e00018083a07b0003b0800c448fb8006cbecfc000fc09f9e8007c07ff500044031bf800ca20124c0062,
  0x4d70000060800c071152e4800e08005bf00f81880420800d3f0047848028b68be40036387ee8000208076b70022e480120805f7b0163d0800a0800e590420e4807a080221b006208801c08000f108001cd0108910026080008908001a50311b5009a08016ed0072f0808a08015430fa83c80086099c4000cc21784000608dd78008808003130076f88008082df9d0001e88006b85c7400607d3bb40042080025908002e301074900a00804357006888805c08002dd8cb30080f6080f82100262c82160800a39002398822c0801d6903b070800c35b6c80050080013308003ad0187b9007808010af001b5881f80a05b80054080013700c550805e0dce6c013e080040965f1a8804403ee30000a0801aff06a0bc801e080008b080013303bac10038029e10002e080013784e61c80360803bd7036e5880260806b570006748028080043f05f73c802a08058c70044b8801a09bc127000014801e080077300593880940800061294a8083983c96100450031930001e,
  0x83d78005c08001bb080021d0362e1001803acd00088080023b09cea08036080058f00ee8c8054080016708001a300bdfd002c0800b23158354808208000df08003df0202510062080214f002e04801208025730098c8813601e48c001408126a700037c80be13a1a8004808002e712301880268797dc001004ea2c02526fb778001a0231c4009c08025b10ed5e48030080e76700064c8010080011b01ce9c801a082d69d00048880ca080288100de3c806e035168044e03165c00a8055c5c00300800b7b3522e4801202344800320837c7f000134801e01e148007c0800013080015d7fe84100260800e171d40ac80040800abd0cc3cc801a080008b080049302af59007650fb8c008c0571f4004202243000eebbdf94003e405248008808001df3e389881700801db3000db880160832ef70001a486ae0814c650001e0800824b1100040080016f0c603080c605e77c0026081a7d7001d088024026bd00058,
  0x800161080040f033d81001a08001a50090dc80e208001f31cfae882963408ec001008009f763b4fc80500bc20630000048072080146b1087d8800c954e60002e0802fcf01bbac80120807eb9005d60807208006f10118ec80120803d2d001ba8806e01b4f4000c080732100e92c800c080625301198c80544ca3840112084c0210000c0806e34395400420800b2905f720812c0800d012714088060080195b0f0128800a080672700057c815c08045ef000d44805cbc3a7403b208002595195a0809ed8e36c017801d82c000e0287480048bfef28001602df8400240a5444002a08009716f66c08030cdc02000020800509004a9c81f80244c40028369fe4000803ddfc002883fd6c00429376f800c20c0d5eb000004810e080303700081880060264ac0022042af8014a08007370a089c8032080142f36e870849008011d10069f0800c07a5c800563f1994000a,
  0x797dc00fc0800ed5005e1480900800be90073bc800c0802bfd048d8c80620820c110001708096095c8400de080f3af00020880400806fa30010c8800e06c064038a08000e90633c8800a0a0eb4000e8550680022408114003008045a3008c64800208060000108347e000360879c9100015c80a2082f2df0006f082600801f7b00f4308250080003b080004955e031007e08001253d02848036080011910b2288006080013914f3ac8078080004f02f10c80480800a9f0d96a4801225672800144f259000ca31efb4003e284680005a080df33000b8480120814137001cb88016398f1c0060124d6400bc160424013208085d30005e080e4155e18004c3c8280003e0800cb5028d0c801e089af800168fd09c001e2744a000080802f7d00235081e4893238013e084d03b000054817a08000b5446178811c3b67e000d002e8c00008080050303d6d08058,
  0x8089801040471e0026808011a50103b0817a01beac000c08a46bd0000b485340808d0b0003cc800c0814aef000174800608036ad006f18800e09091c001808017e11253bc800401ecfc0062142120001808007ed0200f0801008001bb08003b9026251001203312c007a080480b00192880540800cc700b2f080066119bc0018024ecc00540839511000394802a46aac8000a0453e4000c081dae30000cc80060a4d60003c1800013497bf8800e0800511004ec480840800b57005624803608017f302ef28802202502c007a0800a210086e08060088f0b90000a080580832a0b0003f080060800eef0d635c80b03b617c015c3384a400f40801f01007644801a55d8700040267450009608001fd05007c80320800a13cf75e0810e080085f969e54807e08074b900a9a88006084a9e10000ac809008018d123c09c81501ac51c00d208012df0424b8801008001330b9208800c049fe0001e,
  0x788810000a303f6c003807544c001c08c081100008480600ac0a4005a080034722584080964501740002080f9a30005f080645189e800ae080b9cb00312c800e0206b0012608012d100362c812a080708d00e970801208d3ee900006c800608000a308002e30813010006394734008401cbfc00423b68f80020020198001216e6d4025835a8d401c2171ef003900230f0000a03591c005c1470dc006005014c000a08022db000bd08002085bdb100026c8016082508d0011a0807815f990004e949044001e080977f00a7588002024f4c00780808edb002834800a083fbc3000270800c08009c7017b6880260800b4701911480820807087005aa8806c0800ac11b32d0801808003710609608024075cd8000c076ec0006e090afb100001c803a83e0500098231dc00046084e75b0002f4802008032b3005a1c8006080290500ef388040,
  0x8000c5098a58801808003d703123880721625bc00520800c25003de080080b9470000a22dd54002a0a5e880014028b400036080013302690c802408012230025e480be080004f080008b45c631000e2a020c00d0080539900696c815e1fe038003a08052e50199ec805c42175400286c15fc003c96d5e4025e261918049e04617c000212c3f80006080045527afdc805a0809805008a588010068e08007e1bc4d400aa08c528003c1b5300000c047fc8002a0800ddb02771c806c0800ceb0215a4811e032580000c080143b01ab088054080025139f84080500c232000b808002093ea45080f20fd44400a00517d400aa080da3f00471880840289f000ee1f7f34002601a1b8000c08001613542b08030507a90000a0800fa100144c804808000a3069d5c805c083da5d00004c8174048464046808008530031fc8006,
  0x826fd5000084801a080263f036c88802ea8c78c0008452114001208002bd0800515009cb9003608021f500127c806008001eb0936d4803c0803d030100f4803401cfbc000608003ad0800623008761003e08039fb03a804801eb63d980022080159b0df3d481c808000df08001df0142bd05be080028744b5d8810292aa74001a08048550027208018084ac530000d08022083d4470000e4807a08000ad1523a8800a08000650383dc80080806b9f0010248024080083f017b8480720800e210078f880340800e27191ac0800e08002cf00655c80240803d6f000b1480640802851004a648014081abcf0005e480460806f1f0106208072090a7fd0000548072080b4e5001698805603209c001808da06500001c80c60854f6b000050803c697eb80004750f90002408003470091c881980851f35000048807e033a740026080103900e350801e08001d3072034802a72532000880800da3073410805008093f70106d08238080046908007db0036c10476080038b016c9c80041413e4001a,
  0x446c4002a0800a93002e38800c080748d0026d080ec080075501b2388058080055702563880f606f12c01aa080085f011c8880320f1e6400465637180008437638000c041f50000a05e3bc003608049e5008df080360ed5ac0056d7d1a8006a06785403aa0810bbf001e7081a8080065b00948080b00800397334f60805a088c2cd00009480240cd49b30000048006080007f076b38800407e150013e08000f135d4d4803208002770a2010801624f7140012080448f010ce0800c080a7b100cd68815eb9fad401fc09b18400980849801000464800408008330077ac80140818bd500263c804c1a481c000612165000781568a004dc08002510e0eb8805e60618c0036080702700324080a8080026947dc90805a08002655de88c80088215e4002a0826b2b0002f8801e065aa400162082f0009208bfce90000a480de8359f000823239940048,
  0x8003b9062988803e11e064001018e28c0036080007f069630801408014e3004a68803a08039830403a4803c08008f5006444801e08051890054c080320bcc7c700000480b20808ee70054d880500806ceb0002a880160800e1d07b0e4800872a0c4000a0800133018b2880020f15dc00a208000830cbbc08006080a7bf003afc811808006a152f1ac803cbc7f3c00aa0800481064d988054080bc5d000130825208006ad056cb480060800bc300e2608648080051b090ad0803008000590f0b908016080062353dc3c8014080f5350004f4806608003b904ecb080220800683063dd480364c6c20004201af640042080b98000601ae8c002c0decdc003611fc680024080d7cb0002008088127f5000124e4434005c080045d0c3adc800408006850070d4802426e13400d40801945011704816808019b10029d4810270bb380004080050956ea40807808088eb00405080061c7eec006c3009840048,
  0x196df400200441ec001c080031d0cb4b480721267200026080d82b005bcc8084bd6d4c004c3ebf8c01a4080029534ee4cc1283c7dbc01cc0473dc00260a6c28003004710800041b537000440800e2f00600880100454c80290043da800429240dc002208024f7000840801a337264001c0d43c40092a6f1f0016608005930167f4802a0800067a96650805a0a982400c21143f801f62ddf5c011a1fcde80002080028300d9dc800a0884d6100006080380800223025fd0800489f4d8008a07e954002a0808675001d408054039948005c0800a310019a0807608005810b9e2c805008cab4700001c80c00800101bbb3f4805408000b30623fc811e080007106b67082e4080f6dd006158800c3bb3d0002e080d4330001ec801a080307d07310081620801675038bdc82ac02a20c019008009d90041348062080034708004190073010034,
  0x8013df0013a480322d79f0003a082fb970001ec804e09510000681c9930001008016750020d0803c0a79b8000c08013eb026280801e185e2c00c63bc658004408015cd019df0805e01e9e400420849369000090805a64c1dc011a1345980008080a07500312880520807ef100963c80140817ff900035c8018082ca1d000afc804c0815d1b000474800e0abad41000008804008047990199f8800e024ac400be0800a6f004410806204699c060cc02d34009c0808e8d0003a4808209afddf000018818e0322dc00d0080044f08ae9480120802fe7016068801408013c3002650806a3d268400120827c9d0004c8805c9c1520001008003fb798240800ec3407c00600809829002ecc801cdb2e74000c79361400148432bc001829701c00220734e8006808012bf000c28801065cc88006e182c7400a008d0b40048059c040030,
  0x801db71a3f208018080560b0011b0802e08021b3091a04805402ad74000c14c10c009001c704007e08004270048a880020808cad005fd480160a105800560800ddb0636dc800c08005e701a1f480100801f49000ccc80b603f188000c042620004e080dcc7005a8c8004aca0c4002608b630004609c833700000c80a808074e70003fc82e48d40b4061008000e5144c3c804215d9f80002080002519b02cc01c10829400022113a800160af4f400920b08e8005208006490125ac800c025cd4001409066d5000034805a1be300001608002ab080068300540d0044080b4b5000164801c080058fa39d64800208190330001708010c9df5000860e15fc00280259440056080006108001250e7c0900b410ee8001802f3980010208c6e5f000014802223dac8003827689803ae08f4ac02b802a46400a60802b55017df080063478440018,
  0x8019c718cce48006198138002a0acf2c018608782800486364f802a808683a500003880420776b40016077c58002a08001010cecc480140801c2b01648c802208011c30020e8802404eb7000ae080051b0192b480de080147106ce588044113590004c08019990014888008123f380006083668900005c8072080232900b4f88016caa43c00bc08009550044ec80603e5b040010080022300cf2480bc0800f95002ffc83180aea3c004c08022db04043480860d6d680006058c64003c2f4ff400461bb778004a08001c100998c80040800a49732fcc8048aadb4c00303d5dbc0032061c78001608001b7080025106660d0068d100bc0040726aec031a0801445000b788016080136d00e8d480780858d41000144800e080783d000c20808808006b903d9b08036075e1c02ea0b1d90003a8cffc401640813451001a7480780800dd344b1fc8042,
  0x804fbb00035482300802e7901adac8310080028d03ccfc81e6081bae7000240803c08048ef00dff8801a08002d754b6548054186f440012021538000a0580a4000c080f8ff0035f48036065bb000029e04440072080f689000ab88058b223d8001e8673b4005c0801813002204806c080007f02881480ca08029bf0b5908817029a26800ba1050dc004808030910018748036182d0800180806d310041a8803ca603c000be05d81c007a0818d1f00023080ac080badd000cd8814c080015b05bee08046,
]

theorem S0 : RSFrame.seg 52999861000000 52999861997770 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014114410005505411144501141410004144100544101051044400505510040110141044415040140100145110414114040501110451100010504505001154410105015000144151504114045004101045011404114050041004404100500544015055514500501110544154401115501050514551154414514104111504114005010015144110554154111045514400540554055114044104440150514500114451115505554154554155514414515515545555555555514515555555154555555555555555555555555555555555555554554555555555555555555515555515555554555555555555555555555555555555555545515555555555555155155555555555555555554555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999860991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52999861000000 52999862000000 52999861997770 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014114410005505411144501141410004144100544101051044400505510040110141044415040140100145110414114040501110451100010504505001154410105015000144151504114045004101045011404114050041004404100500544015055514500501110544154401115501050514551154414514104111504114005010015144110554154111045514400540554055114044104440150514500114451115505554154554155514414515515545555555555514515555555154555555555555555555555555555555555555554554555555555555555555515555515555554555555555555555555555555555555555545515555555555555155155555555555555555554555555555555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999861 * 1000000 ≤ n → n < 52999862 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999861000000 52999860991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999861 <= b) (hhi : b < 52999862) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999861 52999862 RSData.cov b hb hlo hhi
