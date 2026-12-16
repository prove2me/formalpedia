-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999807
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:11.027685+00:00
-- url     : https://prove2.me/submissions/6c3171ab-78f3-4927-a559-9ea1da21014c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999807. Every even n in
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
  0xb2c5c001208000890304688026080044f01aedc805803dbfc00060800115035a00801808006837b2d3080741403680022a65ec4001e30b418009c088283100003080563ee7fc00400804577000f0c816e06c13801e00800251074748815608036cd0345fc805c575824004c37cb84003e316f3002e00805a29000810807a0809eb300382c803402e2e4000208017b9003ef0807c411318016801b9780014080018d0800305022fa1001e080b8d50003bc80227f96200044080005912dbf880a20800ae50204dc80420800053080008937c25100101baa100038084feef0002808018082be5900011080066f99ec004060186c0038085e1dd00010480123672b0000408002870253688014080023959cb00800c0802e970ab7b88006084a1c005e08053e9016c208038140c3000040e2038002c080529d002570802435d688008a080ab710006148058080002f08000bf20934d15e6,
  0x818f2f00137c80180805d0b021c04801c08008c3017a0c80120800557003d38805408058a900b0d0804e01e2940012023850007408012af064e6880cc0807e55008dd081180802ac5022620800c08004551531c880029afe8c001e0800ed130d71880b206d3bc001202bf80002015e3c002d01da560011a03d37c007e062450004c08d30ab000048802c34078000360e8f34007037deec0018080172300246c800c080e0270067d4801e080003d080010f10a311004808aab99000060803c0d6908001208002410380f48012080dc750002a080500800b7b00b8c0800404a1d80048080233502b2d880f03297a8007e06e7e4001e08000c53b14b0800c24cac8006011eb480060080002b08000b324e959013a08006d945067c80220815ea70006c082e4048598016e0d7af400b43e9f9c0024080312d000614804c08001df40f8e4803c027aec0014cb4ae40004,
  0x80006165070c804e1000011550530802c0525380024081ab550001f08016081125d000bf480180e82b400060218b8007838b0f8002c0802b69029d408054060758004608020ff00fffc807a09828800a808000b508000c7509e79008e2575740072b73d98003c0804eaf0041d08050196a50031c080004308001f321e6e901f826b36802d861cec8002807351800600804fbb00790880025f30fc001c82f14c001a316768002e04d01c00d408021e90167e48010084da0b0001d480323cf1300028080078b17b6808072392ba400200811bc300299c801e929ae0004e1015cc001e0800223033728c09c1d57f00046080603700ccfc805c0337fc001e08078d301397080040805fe700166880865f509c00040803d0d00db84809808002f500901c8012080018554ad60804606f09c00560b6a880084081f6ff0000a085aa0800101027f248044,
  0x80170f011a90806e36074c000a0a092000060811abf000864803008003c71dcd8480063c6048000e08051f7003064801e804bb0000c1047e80024080078d0133d0800a0fad34002008013df0042c4802a08019fd011ba880820800bf50133748470080bc40348082096900085c804875c4b4006c082ec2d00071c801e318ad000280801d39005be080e00ea8e0004c065298006208001a306739c802208004cd0035408002080160f00147480580800b0302559c80060801241002700802401b4f800423f878400902dcad40008086cb4004c08000710328bc800e097250001c0804adb00e088805a182874001208002ab009840804aa3e2b4054c404d4c01da0800d55016ea080880801945000c90800603309c00420802051003fc0800c09ca1e5000018803208000b5080013d032f85001c0853e4f00012c802a080af7f0006788006d59b7c00964d4d80002a,
  0x822dc5000578800c080510b000d108016474eac00086e88bc000a084642d00036080bc08154fd0002f8803c019e1000760805e21001e9c801a1a60500004080782b0001f88090080010d054018808a40fc2c007a1e3e20028c08a8ba70000188054080451300a4a081080801a9305c5b0801a0803821001f948004d6d934006c1f5f540018b86c2c006e0800f6700e7b0824c0856a9b0000e88196080008908002590501e500501f0ebc000c081c2a10001cc8064028d3400080803ee703457c8010080047f01b09c8012080033b004668816419f090008408002bd007a0880700801cf30018a8801abc9f0c003c082187d0003f48096327dd0000a0805c2f0004d4803e0f75800028080a65100465080fc0802cff01c48880a808013f90208c8803c287490018628e89400d4692f1400a80803dcf003c8c8070080d7a100020482fa300000353ec78c182080115f001fcc805e278b680144,
  0x137e30000c3d919800048bd4f000060803703005ebc803c9ead8c00180807c8b001f5c805605993000ae081918900076481b408218ed0002c480da08002e707a528803408034450506108006080adff000384801e080026b00700880147c222000480803aeb00ead080300803c970018b0804e08078fb000b74811e16567800ce8ed8fc00a00802bcd03b1b481760802d65000610810c080336706ee0881320273cc00740ca424000a04a1a80074080116902a0d080400800b3f05a2708056795f2c000a0804679000e10800e08078950045dc802e91e0d800086025a8001e081295b0006dc8004080132d00276c80d20800ac1006f0081e00801d7105e14081e8080814300073081c0498ff0000e0813ea100019c803418167400e60373a000ee01cf740062080018522330080a008000c5012fc0802c08007ed00c518803c1831d0001805ca4000340bac4800c8,
  0x8030c70134ec803605d77000060372ec006c094fc401740800c41002f2482b2080673100106083423f6c8c00ac08001c109b67c802a08001070eae10804e080137b05a03c80480801b2501545c80c86f10dc013e08000a301d21880160801ab108801480502c96cc00243434440064089ef0b000084800203a4f8004608021dd0160bc8054abee5c001a08003b300d9d0800c45e998001c08001a51e94208008081b181000530804601c0bc007208002090766e080660800335237d5c8042027ab001b01e981000920801073013c9c82be0801e070232d081900802f8103b3d0804a0805cf90020748004080fb1b0054fc802a080111505f2808014083f6a7000398805801d508000e080a03900f6148006b92b800016a2ee1400680cce8c004604ed380024080007f08002e7091f5100f80802bf300be40800a0834b2300033c821c080a12f00494483920d001000eeab0dec0002,
  0x80860f007878803e080642100565c801c08024b5000a148080080033d080095900554d0018022334004808052db006c448054d9e44c0010086dfc003008f3a6700002480240e5cec006e03b468004808004c739cf3880be148b2400840800e6b000fe4801a1262500004145968002408031c3002220801408005bf0c5c788004080187d00b37080120801241252024807208001370800139051469006e0e303c007208670b50001e881d8bfbff8014403dc5000743c5528001c12f8100018080031d04d9a0806e8819fc00608b553c002a3872f00264837388010e08008bf04315480c40809c9700b544801e080a5a70038588006083d92100006c801848c3fc005a0801c450c15d8c0060a84a4009255e08800348c01c000a808000a30289b0804406f9680006550edc001c2a0804000608100b7000288801e19454400841b8fdc002c,
  0x806719000a2880960802c8106e92484e40ddde40026091c2c90000288012197a4c00042c5e3c006208008a5002698800a03e3640012080d169008fa0803226cf74000a17a1f8004808000292adcf8803c08020a1002b20802a049dc401c8a7748c00020863e6300002880120f38fc00160ce8380026176d2c004608000bf02db708072ac1fc4001203bbc8000e08084110007848072ce03a800164fe804068061424c00240801e01005a8c8016844de80006080050b08006df00339d004801ff2c005c03290c007e74ab78003c9019a0002843c8f000784189e000660801cc9010eb4803e080128f003a8880300801b2f02f28880400672d8006c080062f04cce08050089fbf30000408012499f9400a80800fa1003e2c802e53f130004a124c940066180000b3700f0828e0860ed5000034848c02ee7c0052,
  0x816cbb002ebc80480802e6f0007ec804e0800fd3064c688038080119b0bed1880b40800cb514f17080520800469369a5c802a0800f0b0072788042264fb40006080011b0472388090032a48000ecb1ba400420800b5d0263a880280805fc50012788038080668b000e788018082c9090001d8804008005a701d3e8803008008f50061f880b408000a70816f08284080dc31003088800604af2406884661c4000c18426c0014d01d34000408012b30013bc800203e080003c032348001c034f50002abe6cd400180805c77005ea480380804a41030ee480160800ae70254108020080009d02435080100804de1000e10800e0800241008b1c801208000f1070db0804e06cc6400967bff98002808011ab21f4f880440800f595d5e7080de081f9b50006048076080336b02d108801408001a302b5a0801608008e10071ac801208008e926a2d0803c0802d710150a8801e080da5f000114805c0800095031f9c80e40805cdd008e4c820a,
  0x8324cb0000c880700801a17000a088006080043f01bb648018c3069c000c268aac001a13f330001608010bb004b0c809e080524b0214a880280381a800c603470400fc0800bb911d92480f20801ad506e1b08070080052f002bb084e60802b9700a6ec802c08017630035b4801035ad14007aa4c1f8005a5f1f04007202c2c000060800167080028d022985001603535800a208001bb01cfa4817001f8ac009c084c00700004c80165e8a80001e0817113000bf480da0942117000010800a08002930412a480240f7194000e08039bf0030c88006b0a76c0042080048b00557880d0080026b0087d8800601c4dc00601a4d5c005c0630dc002a0292d000580801b37034f20807479b09800a60de27c03260281e003c4080092300eb6880c89420880004080132d00684080240827431000df880ae0815f6700141c801e804ba0000e080025f0d501c8028,
  0x20fd000329fdf9402920800283011988810867c1e8005608020110f0274801e08009a3002b3080280808ddf003c60807a11a814004808000c70248a480103b24ac000c0b0d9c00623534e0015008120b3002fc080cc10bdb8023e08003d701586480b008003c71070a4802e08006d9c1e090819e039e1c00d21bd0b000560bc564003a080a4b90048908008080349d0083e0800a08000b3020bd480127bc0d8002008001fd08003fd01f1a9003a0801a2112eb44804a0e6ae00058040830002025f8d000580801b41008ac0803602d444004a0832b3f00034080ea14453c006a964548008408012df289dd0847c0833c4700008880b40344f000842d2cd8008214feec0008026b8400160800185085548808a657abc003ec57cb80004080143b063a5080140802e57004a18802e35fd54004429a58c003c178c64002a,
  0x800a6302c0d0800e08019450023fc80340802221002b5c80080800eef00d76c80cc080157f004f6c801c08154c00120800199018a98802409120000062b2bf4008a08000611ca3a0805a0808131002f64808608029e305542080d202566400961c6e50001c0800581225c18802a6d413c006c080b467004c2c80180800869006ce4802c1f7d4c0006300de80010154758001e0800b2d4d1da482b406f43403c006ca4c01c0080018d0177b4802a5a60c0003008000ef0d92608008080085304f990800c22332800581bff78003808047ed00a9a88046080091d00348c806c10bc84003eb9a0080178156828004a32971c0006080d88f000b188012080260f0029fc80040805f6500036c804202b0f8002408079b7000210805608002a113d31482620808f71000b408296080217d097c64802e0800b5100b1d88018164088000208227fb0002ec8036080585d01c4488034,
  0x80065b1c1ea4802408486cb00003c80840812f3100014481460802479001730800c03dc48001c0800133023f4080240800b157a43a8800802b618002e075c0c000e2ee310010c0800c611cddd880b458f4d0006e0800c2f0161fc8016047ef8007e0802b6d00defc811a0807e4100a4888474076c50009808004d5119f20808a0686b4001e0801ac91a6ad0801622341c00565e4c08003608001f331741c802e085908f000150800651eafc00c85a6c140024080035f065144801838a50c002e32514000321ed174007008000b3080033d0268ed0014083e315000164806a1f530001d008005031e1f608084478418004e923944004603c9f0000c080a1e3000e588044081cd9900011080d208009eb026aec8016337740005408000ad04db3881041c8670050e085a04d0000cc80d408069c500100c8012080132d206eb880820804a1d001404801e08013192402b8800c,
  0x2a05b0002a5d737c0028080422900f69c803608b0a830000608078bdac50000c01d71800320801c09013e5c80160804f2d0068e880020805e39020adc80ba0815fd90005f080be080068308007570042cd01761637480058080098506b68880560831d830007348106080026901e3c083d207e24c0018025b54002608001af0e57e0805408001610c28e88028026b6800300800139017a188038080110b006b488022987bc40056058498000c59a5b0001202659c00420801025007858815a0800827057e7c80b64ac6d80136080062b061e24801e1d2b60001a08016e50128bc800408007cd15f68480240804bb50003e48002080035b025aa88018078b98000a08004fd004d04829c08022bd001e0484c0080d4b10002f4803e08411d70000a08018531670003a080012517694c805c07378c002811aec40042080062f00951080860f173c00580800b9b08ebb48056080034705ac98802e,
  0x80015b0fe8448032080003d12180880367bd62400400800c95002304803e082f7df0000508012053e84001e080008b09455080541b30b8008ed7fc64002403465c0072028b60000e080055d075784804021320400c608001bb00bec88054080036d021270836c0800329006798833e01eb54003c080008b0ad41c801c158cc4005a08020ed0015d8802a2163e4001420f0e40012131d580010080464500a008804208008e901154481520e665000180804a45011fc0803a0800b2330959480620293f8004c01e27001b650f1840020af3544004608816ad0000a88038098198000c03f3d0004808007e1572260801e049c840054084e70900022c800c0800065080052f033eb5002a0875c85000070800c9a56b8025c36e10000c80815749000590806a07488c009e085fc1d0001a08060081dcd50000e080f408023f9015d68808403f6300080,
  0x202ec00209795440010080052900788480380a0204004608001754b8c70807428b3380016544bcc006608004cd00a770803221443c00728642a801f82831c80268118d58005a1933d401ee0805273023a3881600801ecb00aae88012080127106f8dc80b4080036d00492c806209c33800960800655002cec800408404c900005480a80802a97009c8480064c153800b0081f1f9000268800a0666cc000e08009a900afe8804808005cb00fc588054080068500367080400807bf1013ad080240c5a78003808002e3014708801e1655bc001208157c3000a88802808003fd0041b88002059d4400ac133efc00b60809c2300026082a60800d81039c4483f00909340040084ffc002437701c004e0237900072666834004401cebc01a20801c8b000de08096080030502cc64803e11f4b8002206b64c0024080022d00daac8078,
  0x7e7bc00980476ec05d608089ff007040816e08002777f850c8018030d84000aa1a420000c07f4b8001408005e707e4a08004037698007e13c554004808134bf003324800c356364001e08001910236288008d272b8000a080096b43f644802408002230090b4801a7623680058422718005c080026b063530804008279e50001b0800e08fb0a700005c801c0819d05000e4c80301abee400382a56b400dc2ab00400ba080006b080010703e761003e0deefc00104225ec003ea6bb4800460801ca5010554800e04df20006a085d9c50000b4804e0819dab00039083e00805597017b1082a0d56410000a2e0224002408015c50548dc803c08002b39c8eec800c97539c000c080316700ae3c80c6264120000c0830fd1000498800616374c003cc5cc3400a408016b50193cc802a3b0f08000408009ef02c160800e0b01ac001c,
  0x57e70006218d444011412ef9c00e208024cb0aa5e081980fd53001f20fda3400aa0804b0d03563883101246680060031f38000809c188003608000c108003cb037f9d0046c760b00002080b39300054480405d0a44002c0443ec000a031aa00008081eebd00109080280800c2f005dc080800395c001501770e0000408034bb01e6a8811004e0e8004e08004553f6e2c805e1c1ca0001a0234d400ca0b2bd8023008013f300200880120807fc9003c7c808808069bb0002c4801208006410658e08006273ad4034202529000020800fa31746bc80040803701000f2480542bca340060080279d041a84800e0800e274dd1008030080072701f9a080be080122905c5bc80867aa3f80004b8e6f000180849cf900006080061298ac005470f77c0062080006d067c28826a0cd561f000004805a09179df00002080062ae9fc001c,
  0x808acb0001bc8024027e340068080384100089c80060ee4080016093920b00000c800801eeec007608003d101e9c0800e080a4cb003bbc80340d7e4404160800b8d2104308004047cb8001a081a30f0003d480282f4cfc004e08001cd0800449029d7901740800013080011b1cb601001e08001b7b6187c800e022ac8004009ac5d5000018800e080e9690024d4814a030fb8006c081400b000460818a0800d3f028ecc818205d27800584f6608001a48f604000408004812d57fc801a08004bd0a8ab88046100f140026080bcf30016708006085279900002c8054080187f01567c80b21c0bd802be08b6eb500005480c60800dfd44f250804e081131700069c804208009c7009030800808036ad0032c0800c3bc128006a0800581006504803e047a38020e0801091003c6c816a080003b080038b113de940965cdd340018080046326fb6c803c08011d125490c8012080283f001010803a08260950008ac801208000670a77188024,
  0x80151f01370880b2080033d01ec848042024150007408960ef0000388208280f98009e08002f92c211482fe06e2e001c8080024b0800287049591002602098c000a2f30d0002601eadc004e09c558700000880400800dbd0287b8800c0802ed30021f080380800107721000801e0804a6b0003d4800a0e8350002606216400f6080011504bb38802e080594500030c80020800841024178800a0801b23003ce480960810b25000a388080086d927000118800c0803e8102e3c082623cf7d4012c3f7a4c000202ce60001c45cbb800060800a571bf03c806e1eb380002402f9c800780800b99350788807c08017951ffb9081d60807b350002d480de0209180246037d240030080136d08ddc480a80bcccc00040234b4000c08cea55000024800e081ca4700017080e2080051100708c8054080013d00bc04802a0fa9b001bc080655f0059b8803208006f100ad4480240808db500823c8040,
  0x5ad4400182ca084002c17740c0138080029302e3f48040111dd4003e17ced8007c08001390318c08072100007108000a302f46d00c0080096b23768480e008010730890ec847a0813fb7001d38803a05da14004aa640600058080001f08001850a8391006e086024013e08051070108e88082377f34001816f26c000c080023b080024101f08d0062653d88000c0800a61004db0808821f660001251935400066b1f900042033504006608391f10000608032343ffc006a08004a900538881d623dc9401b00661ac004608000134ba4108030a78710008602f1f402c445859400ee2208c0007e306744000e08187c300128880e208006ad56f67c806c7b5544000861c45c000a1abf080036080045502fe8c81ca080032b0280b8802aa9e62c001c1a5b3c001e0880d37000120800c17d678009c08000e9011490802c,
  0xbcdac002e080001308000711a2f21003c1270c8014a080068508f0348008081b7bb00025c809c0800761267cd4800a084b81700004880860c82f400181a63fc0552322d18027c1950a000840806d73000b38802805c928009806c8c800240800119014d70800408001df4ee838803c080493d012c9080300802065002010802abbef6c00240801bd707a544803c098bd400440802b6f0009ac800c08000290ec7d480ca08033d300de48806e0874f0f00007c8010080864d0001ec801847ad8c0008a5f49c00343de8040006069408003608e1f400ba080089b16e258810a08000b3135944843208000b316c820815008006d90034c0800605ce54003c0807c07005a148016025d10006c08086b700ddb8805c47f500004608044ab00054c802608024b500ed58813608002b309caa48012080220f015138802408032770042f0803008051b90094b0808a0fba54000c08008270172d4800c,
  0x800de70049208032080501d0016e4800c080097700826c8096049328001e0800a61010eec80586eba04006e432830001c08000e91df328c002080510b005104801e080013708002330187b90162082008d000824840001ba7401da08004a9003d8081e01de140000c0801697002298802c08029bf054770800607a084007e0800115080013d342e4900840800dfd016b40800607184c002a12f8e000162dd59c000c08016ed0109d4800698fc10001e2041bc003e0801625009dd88030325c58008211637c001408163330001548016080032b0876608020080bfe10005e0866c0845d800167bf0fc00e40a57a4007408000fb107b7c804e080059f003850800c0800ffd005068801e76eefc001e4800002aa8beec0120802e01007514806a080094d00bf88801e080f9400063ab3c0003208001eb0800ec8010040ca4001e67f20000323f3824007001f44c0020,
  0x22a49803dc358200000e0807759000f4c8016114b2800080d5e180052094ad6f0000248024023e740030047ed4000c054894007808002bd1efec4802008933a70000c4801208008db003070801620d35400020801aad0040c0803a080018d080b4480421468c80038080561500038880123fcfbc002a080a2c50002608040080014b0f4c2080240807663002ef880084bfd7800520f4fa400740801327001acc80640800dc906c3cc819a080005336c68082200801efd0018c0853c2d31e80010084a11d0000788090080024108003ad019729002408019a9060cc080142f6ae8006c080125f00c4c08010080023b0a8c6080260804a57002fcc80060801ebb0046b8802443868000c40805b87002aa8800201d564002414330c001e01d5900040026fd00006068b5c003208022390abe8080164c0d4c003008c9925000024806e4f185800de1ecae400be,
  0x802b6f078c308018080032949122080447f2098006402e9b0004408020ab00098880300800773b8be0880dc0800ad9015ab0808409ae48009e083cf4d00005c8082037db8000c028050002687fa04004c08037a90011348026095d495000020801009b58001400801073077800827a02f7b400420812689000138807a0805bf10053d4803608008515ce2b8801025c3f800aa0862e6100008c84ba0738c0000e0804483014944804008005db0fb7248072c1d4c0000808001fd0bb0d08012b50f0c00340803653000ce4808c75d7bc0012c19c28000408182e10011a0809c630f4800060801d7b063cb48036106fb0000609644400264276e800520f86ac001812c93c00b00803d33003af48018028acc003408a98fb0000b48096080881b00c8a0804e6988ec002c40d29400246d2244008408006c50072ec810c034af40566,
  0x8001e7019fec803208f3173000010804e02fe34002e08005ab0a1aa8807a7ca614009005b8440082080002b5c6e20801809597a5000030800ec67354000a0800841011c40805c080032b02cac8806a080003d0800053060b1d00262fff480024025d20005e08db0400680b5bec0120080214f05aadc855e8fdd18032a0577ac003a021bd0006080a6900020080043f0034d0802208072f5006ffc800e08001010168b08004080006d15a0c8802a080d06f00231c801a08005a72f35a0801c27c8b8001410000139c9e80802a080138700878c807c27aaf4001e0802a97004a5880a808009254f840880060cb58c004808023c50e658c8062020ac800720cf03401f6dd86680242425b8402140ea78c001a1880a8001c01f56000363664140056080d159006698804608019790a92b4827208087bb01383880ba08007db165b0c800402a0cc0006,
  0x800bdd02f74880020376240082080c3cb0001b080300808c6f0043508002080384b0053e4804608000c5080083f01404100445d4f2800841b1730000606a7d4001e0806053007828808e08b4f4010a08268eb0008188622174bdc01d012cd9c00e82976e4000e0cc56800a205f9240090080e7670007ac802e0801a3500b478803e1a9264000a0800a57008328801e0a04ac003e0801867001ba0800a08244e70000e4801a08035dd024dd8802234b5040026023068006a42369c0002235370007c08004630bb908801a068fec004608011c5003f4880da080043f98e10c8028080025105b3bc80a22aff3000480800e570167a080ce080159b032c7481ba0800f950b031084d68eab1c004008001f7080049d0095ad0026936e0800360801f4900462480120804ee9000c28800c06ec50003608016ed06a9e4807c080411101533c80140ce35c00a60d31b80042,
  0x800335571efc802c0817e45000c6480246de68c0184057cfc05f6080abf50006e8804c0fd05000120417cc00022199c8000a16b954001e1895b800186e9fb800c8cb07f800364e9dfc004808029050090648078197f3c0022166ab8003c23e53000ea080394100176480380801fd3064e04802e080396b002790805a2e6b9c004a0800ae5024f588018080074557f0c8801624567c0008334e14003a08000835cbf988066081ecbf00027c815c06eeec03181a24dc030208004a32b0790802e08000ef1cc4ac802a0801fff00cc6080c00800c9d2e182080024bdcf40022080004f1d857880200801e2f003278804e08173a70009ac80360809985004630801c0803c11016e18802c08000a7043340804c6518280014145a000054079e68000a030384001a182090000a0804ded0006cc801220e75800480800ffd006e288048,
  0x80518008e08097cd000b1c806037d9940050080999b007364800c080057700c784800608242b7000088800c0801f7b01bbc080120800c5b3f7fc4800a0803ec900c138801ab3c80400420804243001e50801e0c5ecc001e080050323ef8880180825c6700009880220809cf100a164800e08044c90019d8804e0810673000d8480300363d4002e92a150003c01c398004e08012c135ca8480060800a392e5570800e112bc400a20800259681f1080c6080461302d3c4836c08125150009f4836608760270000408060070700001c08020110cb7a8802010e928006011c12800700804e35019e48801e081b9e30000cc80260b1760003aa3de4400b001ce74001c08084ef00446480120800a1f0cf210803c9f85080048080253103640880060800923420084801a0c4948011e4c0eb4006e0f1090001c093c78000c0800061080006b1b6481000e085aeb100020c802e080074b006f188036,
  0x4207c0018080169f00272c8028085c50f0000fc8006080002b080004307e019003611ff6400260434b000060809e27003884806a080001d08003f1300631005a080159b15a9bc807408022ed0024048018080d6ed000d7c800608082fd0001b880400800da305716880d84df058047c44e0f004bc4a6fc8000a047964004803854400024b8f50004c206598001238d0e400020800827281db0806c0878c65000038800ca6414000225516ac001a0804c550006b8805e025fd4000808017ff0af2c48016041df0001abd255400464ea2f00054d1221800140b98400010978f60005a34f314000c080017506542480a802f01c00120801bbf1238a080063fdd1c0036587388000e04b34400340b4684001e080048b01324883065811fc00ea0805d190013f882c40801ec50029408348d67130004e034344000e,
  0x800ffd2a069c808408005b3002844800801bfa4004e08043ed007f30809a080020900dd34809608023f901053080560801ad7159d34801e080153701b5f8806c0800407b7b890805a0801a210049cc80229a5fa800320819f4000a0801675020d6080783bb77004520800a6700596c8156108ce000ee0801db711c78480fe909128006c08087f7000230809a080285b02b40480182378ac001e0856e450000908002a7eb1c0012038df8000c0800b510028f080e808085cd00a5c08002084aa8b0000ec804c080066502e4648018076e240006634ae800080801d21002098800a311904005696f35800c40800c5f10df10803e08095b70001fc804c0801e7102681483bc0805461007b7c8438080148d00264480a6084581d000348805a08016d90de6fc80500a6aa400284e1d9400c6042498002023787800120c029d9000004801011199c003601e3d8003c08004c71478d0803e,
  0x495228008c0816ec1000820819e0800c250013ac8342080011b080014b075b610024080033b028138800692de5c00220ba078003008030290004f880060803161002a0c8024044004000e08004bd7ed59880a22aae7c022e3a3cb8019207e98c00042f69dc0012080079f01555880246cd080006008000d31dbec0804403c51800160cdf2c009613e720005a07ebf4005008257a50000ec80280819229000594801e080ea2f00030080240350e8006665904c000616b7e0002a080b11d00990c8026080193103f14080040803ca7001a2880247b765000380321800234080652f0052288024115d90004c0800199021408808c0802969040f60805203ff54016e1b96600072080162500c36c8012080bfcf000e8880140800fbb1fb2b080162176740066080219700088880500802e37000688855619d91c0072087100300013880080800cf7001148800a,
  0x800527034b08802a080a397009efc801208079cd0006d0800c04ba78000a121434003008032b30029c4801a164ad000b4855e98015c08006836eecd080100805f5d00189080365e30ec00a8080061f0404ac802a080009d05aba080303a944000ae378e7c0060182d9c00541bf2f40050080179f0375ec80603e2e5c00dc080092303779481080803b39000f848044080151700e1748424080279500516c8008080009d08002bd0cc4ad003023c44c00660805ba30047688054070de0000a0227ac0018543aec0002181a78004008056d5000318803240d2840024080327b05512c8022079278001a947dac004e0c782800040f4c50004e12a584003ca814ac029683e930004e0800ed1038c84801608001150166c8803e09c07400ae080aa57000bb0800602a434001208008db00c40080107d682000600800029341ee08114,
  0x804a0f000548822e0802f4100febc80600a8664001608000c701db50806c085cbd3000048818c08000710b04608140080094f04fea08018080063d0bb63080460800cb50de294804881ed54007a0802753002aa082bc08001b701285880201fa908000a0801eef00587480240bd9fc00780456b4000e08009c701a0808004048498003e0296e400467c92f0000e080030100b3148024103cf400a008d2aed00003c8032092517d00002881c0037f6801260800f7f0128348096081412b002b50801a080e56d0001b48010081304500044480060366f000c21ef70c002408011c310f43c806608007c9146cd880d004d50800a408006bb00d15080040d0518007a08142b10038a480dc080172301037480441d4e8400523234300158049d00005808012af001110806008041930019b0805cc5a32800160d9bb401220803a270036b883c608005810629a4800a0800fef0016688050,
  0x85c994001c08005cb0676bc803e2c82a0001808018ad00cd70801e080022308002ef00fa4d000aaa24a00002081857b0013c4807c0809d9f007efc801e080605f00559880600800035087f78822e3bb2fc01289d1e54005e01b8400146080037307b9d4828e47d5980130080ee2100325880200805ced00a85880240239b0005a08005b304def4801c05a39c00143bd2840010c4a844004213b9d800b40800bb704353080d4c46858001c140550003e27401c00e40800185180934816c0801d3517c37c8072024990001e0223a4002c080269f007294803a8ce5d804fad2b3e4004c5c8b540002081cd230009288070056c28001a0800df36f0a5480ac0882943000054803c728ab400500f9fbc000c0800f6b00149c80404b41f4005c04694c0030bcc90c0004073bfc00b008b46c001e0c37c00114,
  0x5a7fa80034080010d121da08038567dd0001e080b50f0088fc802a080011b016120800ac4a0040012025ab80054080001d08000e51c2a810080080010101dd80804008008c3093000801e082751700006c803c06bf34060e08068d1000e50804008000a7021db08032080b95100106c802a0c3a780034080215909e3d0803008043370087f0800c28891800d41e6eb001a80804e5f0208208156081232300047480f20889700012080066500f1048022c48018000837af180010113838006042a6c8000ed8946c01620801369000b9881fe2aea74015c08003d7247624802208110830004208018080160f03d35080501e4910002a6f52ac001e080127310f900833c08e858000a080169300138c80189e0e5c00480897fb70000548050ad5e0400a0d5fdec000e03f87800402f48b8001e08022871167e4800c080031d10ce848006140d4800c2,
  0xab552000020886791000064805208455f90001f8803005e6c8005a62e92c006e5581880148080006702efc8801808009e310b67880660801df502bac4803c080083f0053dc81220801ae3003140801807f4f00016080094305141480b40801d3903348c80e0080269b024d84846608009c7067e3081561220c4001a08002c50b25d08048080001d08001c914c0810004080970f00dff880a4021970002e03d53c00260901a800603f76580006209294001c4974e4007421238c003c08000e3080013749327500640815bb90019748098080107300cbfc80460800f071fa220800c081e83f001098809e08000a3080017b152a5d005e0800b470173d0826a9d2bac010a0808ee70023a8814e5e7424008c08390770007648006020d58001808003d721ab68815a854484004208000c101488080540803ec5004908802008000250686c8805a080346903a214804e5e3d68003c08001a5d712f0804c01cb780038,
  0x80025f01e030802408002e300e718800c081692d0005d0801e0805e2701056c8012080006b0294f08018080062b00312080c813135000049c733800ba08005c900500480fe080037775f0c8812c080258d009c8082b8084d8df00007082d00696500058080a5d3001140806608009054dd2c4801e025e78004ec615840024086a8400540801127009234803008003a18bfd1c8026083a4d10000808046c0d89c002a080051b3ee0e0806c08046790006d8801e11bd4c000e90df1000641a39880032442f0c006c04d8b400660808c5d000620801208006df004d4480220804609028188803044afd8002a0801fe702a09c8018080024b2cfa6c812c08004ff7ecd7480c008517bd0001a4803e080052f003a008082d2e2d4044c09940401e608b057b00003881e608003d70a95a48030080036d010294804608006790061e08008080010f08002ef094071000a01ba44003603717000141e36280004,
  0x80be7f003888804a021e9c002e815fe80024080002b0dd04080320800283015a54801628a970001a08003cb011534807c4073f40008789bb4009608011270326188046060144002a080002905b2d88012869fac01ac03d04c01f6135d80036e02840c014e140ad8004208000c50252e4807e080f13d0007388030042b88002426fee0002008012b932866080180800ad901753080060800bfb0c790c800a080863f0011d080720c06e40036480c00003208788f300002c80880800c73001224806882214c00160802e3709beb08018810d2000c2080392906d0dc804208001250207e8821c6c78a0001c3be5d805640810f37003ba0805602fb1c0034081dacb00047480546fbbbc0024083d4b100003c80140802d4906a4b480480801093003de4801e0803a03056a3880100c8dd80018080575f0015788020080550d000c38803c04c1e00028,
  0x3f9140124080166923aec4805c0805633001de4806a0802e0700ece880fc0800dc959d990800e080023b10298c8076684df8004e08007130053ac80020800dd500b5d880120800097080017519e4fd000a080808f008bb0801208083b100483c8060076e3c001a080064106272880165a686400d4080027708fecc8054100008b03c8b483ac10008a500804c80483963540002086b8490000d0808829eda0000e55f3f4006c08000c1017c3c81800806e7500069480ee080556f0018908122080154301613c806a0da658008604cf3c004608007c9041ca080a808000a72cae70803c08002e7009df88014080023b023870800a08043bd015504809608016af003390804a0d3d0c002408001af05e5ec803a02c520002406abd80062082eb6d00020c801c43245c005a08066c501c548815808d620100006880dc0806727014d0081dc0802d430bee888036022fdc0042072c6800289320880002080ab4d0081648106,
  0x81813d000c24803857e05c000602e6d0001608031a902df54808a0800593017d90805c61f08800060804e0b004b2c804803cdfc000c025c340076a2fbe800c00802ddf008bc882e20805e2d00c6fc8002685cf000a20c3ca40018048e8c001e08004270343608078084dca50003b08144080df3d0010d88214080337f00054081fa2ec3040078080cd3f001b94801c0809f6d00afbc805aad0c70003c5fd37800140384b0000c08023830dbf88804008117ad001a58801e08001b702496c80060800fa324d290800e0b8c9c00401ef51c000e0807163000838805a0800e1d011e84802e16a718006eaa8e2c005404d054001c1893cc00c6080416b026a60802c080098907896880280800d3f011358805008008a500aaa8801c0800859056d608356080b93b00133c842c1a64ac00166dfe30001203633c000c3fa71c001e0800065080007f0817c9000e,
  0x800d4f055ff080045a364800a826a76800140818900016080025100ed0c800608058df000438802c05b520004c0807faf0007f8803e03a244002a59ab08003a48a1640032080374f0011e08120076660044e3a69bc01380a0254009294a890001c080245f129ac880920803653000f048022080c1490009f080d408001510800419022ad9002a373f6c00280804fff00699c805a0803c35000990804e494094000c119a0c0032049af800420810bb300362c8018042cdc003a0b7b10005c4f1f68003087af78001e05477c005822f9a4004a080366b0032f8803c7acd40000a081357f002afc8186080030502142080fc43441800ae080b3e1004ecc80a408001eb00a5ec801ec86318001069e6e800b008000a708001b71035c9002201ba8c0216551628007a080164f2b08ec8060080035b00517c800408000c70c9e4c8018,
  0x8025e10017dc839e0f632000240800a6300219880280800655005a788014aba7200048082b9ab0003d080300801247002ad080180804445020600800a0823c110003cc8012080009d08001df0238f9008a354c9c00b606dfe8001608004090132fc803003876c02182775ac037208009a337f208804e62576c0016612f60002a08000651dc8bc802675ae4001360806a910006cc80903d2e4c000808001a3159124803a0801b7f004dd0800c08008f500fdf8810a0bf20400ca080a2af0002d0813a0841aa900009480e218f4980018080017f00a548804e08020c5000d2c800c1b35340056081012300462880180eccf80030210f28004e08006d94536348052031cc806320d1e1c002a08003fb0056e0805408038dd0095a8801e08002cf005c0c80280808e01000b1c801e27d2f000781592400012080044904abec801208732a900007880b60c65a49000004803c0801ab9011e6c8012,
  0x8018c1009f74800c0800239015604800a0800935007548806c19479001bc2aa4e80038080661d00cff880161e75cc0264080263b00230480060800c7701402880bc1a63300010080b1f10059d08092080486b022c048066daabc000b2080035b0574a481021355580354107d9000721cb48c002c02390c00180800709002be480120808fb9000aa0800c09c17d300000880302c1a78002a08015c51a3f8480420800aa90f1b5081320802203001b14801c080120d002034804457bad4004e4a1ad000cc02ce1800420801a9314887480180801eef006d84801e179b88001c019f500008780d40002a022dbc0078022e5c001e08018550035c08028080042d2087d08108080014b1b6c6081980277500164080121f3403e8800658ac44002802fab40062080068500c578801202c434005a080013d43f4908018660d40007806c5b0009a,
  0x61f380008080a8d70031588078086cb630000f8806c080dd3900028081840837b230002e880145a3d7000ca035afc002085bea40046080055d4347f0804408089b3000c5880160b39dc009e0f5500013e0801da50d583c807c071a5400840800de5013dac804a0350500042080114504aa34801e0801369002090803a6a3e9c002002108c003a68b03800060a1ebc00cc080ce4d00672c80065cc568003c08010c1178f2080362188bc01287dc41c00640c2cac001808020b104484484e0080018d04b99c8020044594004e0217f0005e0808ddf000414801408049e5003c5c8046080010190ae60802c100009571a80883b20839e6900018c801a0827257000190805e1d7774003c0802881004b84803207a408004c080006b74b8008014080135d024ab8800c08002e30ced40801c0800283058638802602212c003c01b59c000c0801c45005d5c803c,
  0x4635c0072080125305e23081a408001cd080023900fc49066e2b756400d0086db65000024807a0801c55006388803603ffbc003a08000831b99d880020f778c0058187ee4001a080a44d0004308022082d5d500093c803008000650427d4800cd4c904000c021edc0086080078da3d7b080704cdf10004aa1578c004c08021af0595ec80360ccb5800ba080064d080074500245500020e0a20004e0800a6711411c80125d9c200084b202c8002a0802303019dcc805a07d21001c80808dad00e180807877f35000e80800463030fc080aa10ef1400360809445000200833a08019b5019cbc803c10000bf02b9bc8012080136d0049508042080753d00077480a8b0b0a4025a082f195000158800408000a708001bb021d210032080033d8ef1ec804649f230009608009250024248050080c3110055cc800a020070000c06ad8800020b8b8ef00000480100899ac007a0800989125f208004,
  0x803d9d015a2c806c06cdd4017423a47403ce1f13c0002e0805c2f00030c801e13ea9800c6080038b4d004c810e6049800068080abf1002b9081ea03117c002a1fa538011408000ef080050b01572100148c1dd8003408001850099908020080011906adf08006080143b00c5e4804e3abc28000c08008e1029d10800408c37d900001880a4083b5d9000080803608ea8c00665a7c480046092e65d000024805608019ed00b09080340800dc91bdb48808a080023905e074802c08008cb04cd5c807208017ff000a18861808005d5007c28800405c0a000069da1b4001805336400428ed2e0000208047bf00b84c8004024354001808008bf007914802c86e51c022e0805a2f000f50800c080316d00b0a880120812d6f00049c804608012710a6e78800c152b50004808015b5004e0080240c6408002c029a20001215f90400340905d57000024802466fd14003c,
  0x80f847000118805854d188002a355e6c005a080085f01bc60804e0800bf500438c80960804903000f1881ce03465c00c83b90fc002208cef800083cec78006a080e6ad001674832635364800900800bb901395880720800a618bf904801608047c300094883e608012530d1b04803a0803db500ddb880020a93240034b3346c001e080013d08003fd00c6610056334f64000a0800dab0023a080c808009f50066d0803451f408002008011e7002488805e08090df0003248014080f865000a1c8034d4cc7c00120808e8d000f48805c080247900b540800402da68006c15e16000a2bcd4d40038067a5c000a3bc47800185487a800740800c83021e8080301907600004233cb800b00260a8017494093000780827a550003208124205908004e080dd1500551480320800517080062f004b29004e08009710d6f84801e08008c3199ac0801608013eb002db4803c,
  0x11ebc00050051a60000c16467800540800d033197e08028080064700c69081a6032dac0064080503503bfc4800208007790021c880482cfbd800c408000890b45a0817a14bc7401763704000082080026b08007c900849d015e9a5d4000281f8ff0008008002bd00bdb0808e083f5f90001748038083892700019c80d20232c000ea5ccffc0012171f38001208000e909557c801608082f900f708802608006f103f364800c066b0c006408058a30004ec8018033fb4001e0800df300f8a08038080507700a91080229115bc01140803c6b00120c80b408006f709458480c6080028700c630802010cd9000be084160500003c806208017cb001990800c08018eb0f449880a2082a3470000f481e66133780330082bab9000248815c080a729000bf08060080017b08002cf0155b10004084c8d90000d8800634d0c4005c026f84000a46d430000206445c002808003a11859648062,
  0x355a400023b36200004043d58008a080118d002afc800208018df01c580800417a558000602eb3c0006080055d0800955002ee100b40801273001428800c156ba00098095c983000010803a30000037a65a4803e08020e70142c081f20bc8e4002e080007101ff8080967d9c9400180807b710017dc8020080029502a8a4808ab61230002e2d042c02820861f0003e0820ee70008b4800a080012500c960802008024d70257e08028080082300bb5082b8080002f10de2082ac0813a99000138801414146000400805ced0266a0806808077ad0036d080a28ec69400041f3dac0002080241700cbc0805208000c50800101032c6500329c89680024382010005a040e44003cda19a401d80804bcb0294b4802032e93c00481ee9a40028176f1c003608001bb05cc58803c72e55001865429ac007e080470f0055f8804a6edb14000c055ba4008e,
  0x800be101c7e4801608001c108001e701b5a100083334d000300803145023c30802808002d700c120800c080a4e1000d38801e086c4c00060800397126780801e12b55c005a08dbf910000308024ad2c6803b687b1ac006a080bb4b0057a8803e0e5e14002a1e7b6800465dcef4001408002dd029e34801208010f30059e0808a08039eb00dffc802208ac28f00001884ac08015cd006d10801c080015b0800329015289002c08011ef00892080a0080044516446080200b9fe0001e033a8400a603b44800020800089080010f0f5b1d0028080003b045954800c4d7c0c00cc0800083080012508fba5000c10f82400b40841d1d000474800208083b100c070801e08033ad0007ac808809ea24011408002090186e48170818294006c08045bb013114826a080074b0f905081500822acf00007081c2078fbc00280202d400360800af304dcd0808608764ff00007c807037b714001a0800ec30028f0805e0800d790021248018,
  0x8000e323d600801e082c3bf00006c8158080098f0057d48010031bcc000e0225e8001015c648001e46230c002402a59400a814550c00e0080f7e7001f64803408098e30027cc801e0800199031f80804e87b0340006b50878016ac4947400dc0802d1f029acc814a08000f172eef8839056c6580114080876b000750802008007f7005f508090095b300042080044901555480365296a0003601ca6c004ccabc6c0014080d4c5000c7c80060807c67000a7880340d21800014148558005208152a50001bc803209e456d0000108004047688004206fd8c018e080025701d69881b64bec2c00122a1d98000a110eec00540801093002394802008005db0155d480720b459800241eb7b000fa080036d006f8485000822717000cec802e0800b89035520802a080160f007914800c0996cc004e054648003808130d9000db880ae,
  0x104520001a08019b10a33f48034080022d05c43c82420800c9102198082560bb17c00420806b9f002f1080ae080e93300066c80381438340040080178d01f1ac80f208003e5027a608018080159714da9080f6251c8c001e0808b0700c8c8801c08a39310000308018086b4a7000120802a370b24004e59c5500024080ae9d000588800cadb0b0006208001a300c0c4801608008c3023820801e20c40c003e08000c508001eb02a9f900160800265080041b023c4d014408027af001fd480600800bdd0586a481160807e410001d8802e0622bc00ec023bdc00d80265ac0064080116902ab34803c1336d4002c084af030000ac802e080a9df0004b081d608363d300035c842c91c244002a0803335002cd8800a080008b08e404803e08009f500aa988010d50eb8009277c35c00b2162660006208005930537148004069174007e025e180002080076dddf984802a080d4950029c0804c0801aa700d9088054,
  0xf089c01aadb4100003a080006b026ed480120800b230017e8800208006ad00658c803008006df00dcdc8034218724003208030d700065880d008024f7002328828208038470010ec81680801a7b0ebe54808c080cfb50019f48046c907e00026080037709b654800a0802c87000b40801202778c0074081ad710004cc803caed714000aa9519801ca5a87340288080013d080051101133d0004080c03b000b64803c080d40f0009848042080001f080003d611e81000202b7e4006a080009d0b8068801a64df9c004208001af15d510803c457fb800a2193144031c080076d037af481a6085cb4b000050802212459c00140b4cac0022081e21b0009008078082aa9d000570801838baa00030650b80003c080018509bd48804a03638c0046083d1800322675d4000a08000c70197108032a62a640006048d00009608136790005b4801c38bee40006080094d0105f08078,
  0x8023b1005c808022080010105cfac808c08001a3017fe480ba0f70d00292bebb4c00d20ea9180098080169310d3a8804608046c7000564806e3c95b0004008065c5005c10801475a438005e023274002409d3bc005a084791b0004508050080006d188ed0803639bf3c000608007bb00297880360809e470003bc80480942dc019e269ce0003a4beab400de08006bb47037082e4ae4be8039427a380007808003f500447080123bf52c002c08002f500fa548024045be4001008089b90002f48030080064148e544801208f9580078080109d01fab8800ec30bb400100807f4b000654800808043e704598c80ac0802b27074c34801e08027ef01b6488008cea72800101718b8008cb0e430004008003df00783081f40804c99000368813c08003a10cdd10806e0c7fa4100000480040800251043ee480180800bb70016748008087f18d00015480900802ce904615c80cc,
  0x80fd990029b8822a37c7d4005a0e6a8000be0801d2103336c803c24b04c0096260e20003c08009e302b398801a325ec40030020d44007e05e77800580ee69800742ddcc000de019ec4001202a7a000100867e770000c08006080045d00a6a48048076c440032a8c1c0004c0bbdb8000e104914001622fc200036080f485000e7c802c0684a40028083ff4700009c804e0800b290a23f080440807d450001d88070082cdd1000168805a080155f0a698c80fe4e8498021c080015b0510a0844a080bab5002a0480d20a373dd00000881cc080078d0086d0806e4efa4c004c0801b4f0220d48014053b540070080135703a50c8012072a50001e045f6c000208453050000508022083b2c003c3a70ac0012286c50001208000f1018a7480c808004fd0552448012166f880070080031d0061f88018080025f080067f0071890074,
  0x8012b50033c0800608005d502162480021a8cd0000620c084002a6527f000160800c5f00129c806cd64994006208157990002d8801e0898bdb00004480165c74200002086373d0000f4801015aa4c0036069cf000660800419006bc4806e9b79c80004080044f008760814c9e5e0800ee08053f500510c802a080007108000e3a90c6903a2180b64003c064b5401ce080b2d3005ac080a208fa9c022e080015150dba0801e01c02c00023a86e00024080006b091438802208052b10091d480140822955000664801e08174970027d0801208070790014fc800c080327b0582ec807e080035f006ba880700fb5f8001a40619c00b424bd0400721708d8004252811c000608003cb01f538807808e2c9f00006880121b12c40046080003b06250880aa080183b007c0c800c08000c108005ab0212250010080016f142c74804e08025270027008092080172703fadc821c01ff9c020e,
  0x932ddb00001080240801459075c38800a0804fbb004344801e02974801701af67800065e17ec010025dc1c022478d1cc041a080532302425080de080089b02b7b480580d3884000c0804eaf0026ac801e1df1f0001828608000120800f4700c27c805a312138002a0806b11000b34813208008697046d080800801297004db08054285218003002bb8800167a106c0024089154000e7c4bb800664a2b04001e107690002408016af01c4a880344b1920005c055658003a0827a9300042c8012082ab8d0000f080780a6fe0048608033f10764dc82706ed0b4007e04a32800060808edb000c5480bc081c861000ea480061b30e8000a086fab1000054804a0837cab0002c0801e0c40f9f000004806608105730003c8809c0819937000a008120080037324ca408084224c7800160818df7000b4c800c08003fb080049d0039cd00500800f5b00112c800a,
  0x8102f5005da481326b6b0002400800aed02398081c603d83c007e087a6800500800aa9005eb88030030b180030080524300b4c8801c49b8a000603329a000188b1fd0002a0c79d400620801b2f00771881121fcdc400d4b3491400880b20d40002080033703d198808a17e2ec00400827b510000cc8054c1ac1c007e08001a5080026b035c41008a0802a1d00bf6480060577e000140801f0f00e828800c08018ad0415a0803408039af007e48805c01d5c000dc08677590000a88114080107b53f16081b220dfac00ee1b1c2002dc08003ad65c5c8804208148130005dc8008080033502decc80420d31f0009c08001eb080033d040ad9003c08003b308eb2080460db63c0014081df1d001aa4807c08002e700db6c80fe0801c99006118803c0ad80000de0464ec006608013870016d8800a080063d00429c800c08013d90066848006080019900e4c08054036d380014,
  0x8d2ac000e3c0b50006a20f88c002608054eb008090802e0872c7300006c803c4f809c001e3484e000ea0800b57001c44802c01e0ec00760808c5d006108813e0801d8700851480a4318994012c1ec0d400a00803a8704a064801ecec7300048080004306ace082401766a0034808005b3d23cf080b408005ad0f64c8807a08276df00088c801c08006bb01d7cc8014080443f000f1480188254e4003c0b5f24006008000a7016cc4801c080050300c09c801402defc000a08002a50107b8800208006171627548018062a2c001e5b464800041a82c0002a2772fc00a40549ec030a0800053080059904b1b1005a1458b4005c08008152a6c7c800403ebbc004a8fb738005a701b6c003a0800e4b005fa080360d67ac028a08069bb00056080a809015ed00001080100800ceb00135080240833637000468801a080eb850002e4804611e6080002,
  0x805bf1015b58800208005fb0d07bc803a0220b0003c08001391c95a88096080095510dc7c8030042d44000e49469000760319d40084080392f000a748050080094906ce7480705ab85c00aa0803605000fb8804204045c003a5a9930005608001df007f24829e0804b49000c788012dc0674002a02de7000ce08001a54bb284830418db6c0206080002f080005312ca0100a211216c008e0800ae5005520802408287c5000078800808598c7000038802e03291c0006080003b058f20804a08e052700001c8018817ad40096080023908002650238d100280800287080057700a7a1006017cee0004e080013703f744801e096081300001880140c5360007605724c004a08000d3954ce080ba37d32c025807ac9c066004e1e400340800313055c748008062594003a222270006e080645d00f9ec801809827c002e08014330044e8800e0801d3f00a54480040a566c000c,
  0x801ebb06946880cc5b443002000800329004f1081d4080031d005038805a0eef540082080fe030003f0800c179418002a48c78c00bc080006504912480280800b51183ef4802a0800061c1bbe88032950cd4003c5e927c002a080addb006d28810e0fcc1c000a02fdd8001e080c013000ef480360800e9b1c6200804a0801e3d00b794821422f5b4023a08001df2b53f0803808000e302c060801e14e934000a080022300807080440805d310236488034080062b0140a0807a0fb68c0046aabe60000808000fb0183d08322080586d019dc4801a031ca800240bc4b00018080acbd0059e0800a3bee0c009c080026b13754482e40814cd1000acc803a080003d0e7738803c0572a0003208936ad00002c80280809ea1001fbc802a08004cfce9f5880bc0807825001ee080780800b3f00aab080a208031730005bc810c1c5fcc013408000f1080010130451d00040805a0100072c80260714880058,
  0x85571d0002b4800a2c3280001e7c0f8c009208492070003a0823a08008a54857a4801023a1a4000c3731f40044080009d66560c800a080a94300c64880bc08000bf05ce60803c082c4d10006f8805a0824a73000f94802408030bf00aa9c80040800d8b0c978c8020080b17f004574803004c42c00be080080f885fd8828a2ed1f400c0080092f0077ec8004080067f0026f480961d3a000050084abdb0003e081cc154ba8019a08014cb000bb48010088b0570000b480440802a97009904808e0800eef002c1080e40800a4907390880240802d1f00444080500834a41000760813611b3ec00240a3df4003e029ad0003a080079fcdddcc8026044dd00040080153d057570800c08061ff00766880c6468114000c08000b5080032b01bcb5001a0801c810008c08076080636d000e04801a0801a930076a0806c08a58f500003880ee080163310458c8140221c6c002a72b3380006043dcc001808006173d3bbc82aa,
  0xe136c05c069a024001e0800d8b7e0d70804008004e10192f080380800ec3001420804c6fc6d800bc12c11000060815bdb00059c804615d7580026081f25b00021480301000089037a3c8046080007f77d6c0800c0823329000108800808000e90101a880540a08937000010802215902400fc080013708001f30e7edd003e17b388002408019510447b0806a082fd1700006c8056080019100cfd0806c080501b01e86881f008008710023e8815c08106af00498085b4058738000a055fd400300808a41000d5c80440800f6b0703fc800c08001af0c757480522f08e0001a198844000c6c94f4000408003a900bd54801808007e106ed3c805c70bc14001c09a497100000c8014083fbd500010c8010b57c4c00aa01dd50011408003c704f58881b60803d03001cc480ca0800cb31e92b8800c08001a5080043f01af11006e08316310004fc806054eb0c001006d23c0008080019900dc7c8066023b280072,
  0x80085301d118802408011591dfa6080300800b9b037680801e0cce4c015e08122d10047f881782e86180006080c14500030c80c60800a7f003300806008007ebcf6b4080143c0868003c55b820003c57d4080078081e359000158802e16f0bc003c08006f7034c7481ce0800a8548af9881ac08328bd00023080f467882800a4063640002a08003550a8c14806603ed20005a082eab90000f480103961d4001a0800e5906c8f8803c4b9ee0002e2ab124014a2f0a3001ee08032090056b4810204ead0001e4503c40006127448001803af78010008012d10012d8800c14fdc0000c08039fb040c388096080319900213c817a08047e10006188032080013900db74800a0800a97199bf08012080022d05bbfc806e0800b1b43621080100821bff00009080cc752e08002055e8a8005408022670a4bd080e40282b800dc681d50007e37d6940054,
  0x29564016e02330800e20801885012bf48038080116900706c8052c4b2a0001209a7f4002a0800257080052f007b7900420801445019cec80200800199033e1480300839ed70002d481b414f91c004a0800bb70013288040083ee190000d8802408000d30800281047281013a0806e17006b2c805208000c74e463880240b7de0003e1002bc003c85d80403a821d58c00780686bc023e8cd6f0004eb12e5c000e034e5800a60804a0300f4ec802c063554001e080079d0022e8803a0800445006dd4804201eae0002a027114003c02699401801c244400720800c613d6950801a085c3d100005c803a024a38001e08020e30069fc802a0388f8004a02167c009cbd5a2c0058080cab5005fac803e080047f01ca00802802919000260bf74c000a10e57002900817a1f0000d081ec6dc888013e6ad17401380213a40022,
  0xaba860003608006d910e5f480509c7ff400720816057001970801624cf0c00d47d6f9c0060080adc30001e480340800bcf1d4ffc80441a67a4000c27a2a400fa08002411e9ba0804442e818001608018d70028148008171a3c00a60801e4f0b8cb0803801dba000ae053cec016e03383800046310e000900800761005e8080e64b5b8402bc248ae401320809b9f00154880500801f510010d88072080244d001cf4802e036708000e08321830001948090142d9c00ac01f26c003863707c003608010bb0041488022080bd9d0003248024116c040036703ef000780805b87004020807a69094c0018a0a50c00a008003b37fa3c4803c0869c400305beedc00c60eba28006e0804d2901b2ec804e080194903ba20800489f658007a6cdc640030195914001008377e30000fc82b40dd89c0174,
  0x1c1d8800c60807f330001f4804808002d70092b48042083358d0003b88018386a28004205cbf4005e08001cd0ee308804e08000bf02709c801e0801381123540801e080a0f3000ec480186fdcec023a3800003827520810a1e42040118080007f080044f01ca3505a2080025f17684880785a789800280a3e78004437e79000ac08004a3003bb8800220295400186f3aac00242510ec004c086b9f500003c800c08002e7426d5c8026123a400028080023b267e10800e080019901361c8046020388002408006a136678080080805e310062f0801808c478700004080100802c81081d2080b496ae18002a4fca7c000e0805a850017a8801008101ab00133880320e74dc002231fc80015e4ca35400ee0800c77027258845e0800ed11999ac80a8051244001009679db00000c80683fea7c004c274464001e0d5978000607a6ac001237b4f80084,
  0x81ea390013a480240801f010050648030a9b89400060987bbf000018801e10f8b4003c2cd414004e080392500a3f880aa080094320ecc4801c080070923bdc4803e450340002e0800a1f01113c807e08000fb1061b880060fc9cc004408091c9002c848036058a780322127cd4004e5ba238011a0800cbb05facc80380803a8700323c801601b94800d8080403f016d58805c0805cbf004b50805a40e82c001603765000080805047001ea0800a080285b0d140c802c0f8b3c004c03429c00020803b1b000cc880d0080028705c9b88044080b983000a70816e0800f25140284804e08027a700446880f001d848005208000ad059a8481da08000c7014700823ad0326c014a08025f90412c882900b2ce8002e01be04002c082ead50003f4800a080031d0057f0800608000b308002511017250032080010742bc60800a080012503e01c802c080524b004bac807e0800dff002d2880460800e17007fbc8002,
  0x80279d02b510805e0802aeb00777c807208001b7578310800c081afed0001c8804e08e14c00c0980a3c001a08002a5c3345880de08001fd01ec34869c02239c00b2080033d192390803c041778005a06b2bc001e0808065008358803008040b702f14880bc04b6700034080031d15f79880020229c400120834235000320801e080f38b00399480360801af300666880400803aeb054228800610000d31562048072265d88003203a3fc0046082f76d000888802a08000b50635c48050080d199000794800408067ab00bf4c805608000b3033770802a08561c00120804de1000c58800a8284bc001e17ec38006c080022306d050800c0800397008958800c08001b103a620806608028d503a62c808a02e140032608000b508000e5102515045c14838401f21d15d800420801145024ac480280803fcd01554c800e749c78000a08001af00b4cc8026080094d022b28801e0ff3d4001e08003370478108022,
  0x7500c00ec080269f0009f4800a5370180006080529d005334806c20d33c001a094040006c2462a80042b0908400162452980048201078003e0800fd10024d48030080b91d000184806a080c317000228805008509f300003881142731d002103ccbb001000800ae5509fd0802a0803b5f000ce4803e3872c0003a12906c003204a7b8001664ee0400067a7c30000e0405a4004608006df00301880085f14780012c8467c00c00800a85037b048046080035901d9e8806808002e7012178854656272c006017cb54000a080076105c508800c080013704ed8080240477a8002a08017331519a4802608008bf88118881c6047bec002608005cf3e92c0801e20aa6c000a08003ad0368d0802008030590008308046bb23fc003008007730085d4801e11bea8009e08000d31edef48016080343702616080200276e00048,
  0x1a4da401220800151080035b00e181020e18036c016208077cf0004208036550674000e03300800b2080090500eed4802c08359dd00055c807e6baee000044d0f2800241a06d000144dd898001e45d594002a06ac78005808001c9081a38815608661850001448032114638022608ca9b50000548242080511700ad98807031b1980032666adc001c081f3810000b480360257a0001e472b54001a0800bb70061d080180808c6f0005c08004159a08000608003df08004b1008e2d001a08005770070a88018153bf80054080b8eb000c2080ea316dcc001691ad6000380800edb08ac508072080d9250008bc80880544d400547467cc001e08004490040f8806231300402f8080032b068a3c80485ffc04002408001cf080082700af8d00c8080acd9003ebc80400801e3d035c1c80080815cc0042080b57300077880400aa08804566f1a34009c,
  0x25ed40000cc80848002206fd2c0032080005908001cd13eb8100220801b91007fec81260a4d90000659e8e40006d22fb80050080014b09c87880540bcb300066080035b0f9b8c81ce029e480034080010108001070636c1007e080038f23eefc808c597e3c00eeac10d000664043f401160800d21353a5882ee081d61d0001c481120dce78001a04525c00ea04a6b0002808019c710c3808084470e68004e0800a7f04817480200471640028674ebc005a46546800360714b4000cccc6e4000e03f038003a021324007a080091d022d5081b6080f4750037f481140bbfc40006080402b03dff0814e081a34b00054c800c637eb4001e080468b00a500802c2b85f8000aa5e43c00300a847400060856f1b000228802c092a500046080143b0c6a8c802a0625b0007e080127d001f2c800c0806901000c3c800c,
  0x8029d7002cd0807808011c331f3e08006080707900030c801e08004932893f880900b0fe80008080aa350009588016080024112decc804e0801c8d007f20807808000bf459210800c0370680056080013d4c096480280802d49002364802a080099b009d98808008058ab00048884922148dc03b81d118c001441cfb4003455af94001806735c002001bd3c00a2073c1000460800751003c24803050454c000c02f8ec001aa509c80022adac0c008a080052f03e3a0800c080cf37000c78806c080044902d6908048afc3e00014476de8006c08001bb198ca08022753444004208000e308001a301ee89004e081573d000324800e0807b3b0007a080422e9f9400ae08003550056c080760e714401da3d85a00146080121f2dee348012042d90002e0800a5701f5b4801408005bf002dac8496cc15c0003608038650042b480560801cc9016b38807ca23ab00038,
  0x1cd83c00105c484c00a4d103fc009a0800161c65c7080e0080188f0b8cf080ee080059f0c37bc81e2082847b000b30806408032ad0006d880440822ad7000320805a04b26c001c0802653005a24817660ea8800780800373004e88800c080044908fa40807617f5bc020622e68800ee6249840192080001d08000fb105799000e0800883059d14801846333c001038553c00140807591005e6c8010081405300021c8008020494000c0812e690001cc807208020a10034b880dc080010f08001990630f1009e08000e503124c805801d31c00c67b7d2800c80800d3d01427880480805e8500561881740800737328eb0824c0825165000b68801c0b3e80003e03361c00640802b8d00b2d4803c08000ef832b9c801e0802fb30056b8802a189c9c003c08085eb00033c803208004cd04a5e883d20800ce3001e6480540878a3d00002c801c1bab54001e08056330004c8800208008c302b30c807802f17c000a,
  0x1fee0005404e3c800a0080113900bcb8825a037f64003a059d90000e080006b084e84800a26d7e0002a8f4e34001e080b40b000cf080080800a8b01d8008024049e38008420000056c3ad0805803ea00007e0631bc007e0800ae5006798815808064c100c42882886ad378006008001f7014e288028080085f0021a88006080243d0016d48008156dfc00880fb8a40032218e18008808011e70013f88308038e78000c5292b000d0082bc210004b0800c14c2c800062100b4000c08003770a5ce4803eb2f70800160811435000444801224c19801dc0800bb900e110808803870000c6080db2300306c8258362cdc00620fdc00000c08513b900021880842949e000065533cc00820800c2f61e630803c0800b5107159880e60857b40012258f98000408001af070c2080262a0364002208003711442708032,
  0x3fefc000a0208f80012081f86100120c80980cf484001e080327700168880303936b800784e0db8002a0800709002ac4808a20f6200090080a291007880807e080071f0088cc809408276bf00048c805a4139b8000c04899000a8080015d00d74080500f5020039c080015b8ce4a8806c0801bd7004510803c08064f70002f8804e0225bc00a60282f00032083abdf0001e480106c65c40036ad49c00012080074515cfb4800611709000680836a030002c080060800241cbc344801608095e9000bb8806808001e7080033d024129006a08034e1027f2480b6080075100431880162b48ec00060800d2b047f40807808005bf002c10806c083d4c90004f8820a080045d007a1c80b40804963020e2c80620800be1002c488046070194005a08238210001c8803208006470906ec804601f12800d8080c595000228801202a4ec0042080f5c90038d0804a08002f9d53e44806408001a3048054807a,
  0x80a6ab002ba88006117134005208000e58735e8806e08a854009a3830e800f008018e514815880121aedc40008565d74007217d02000e40b41051000008810c08002d70fd200800e0802a2f000b74805ea8733800ec080a52900c0108220456db00150081246d0027f080685614600042080156702aa9c802240f1e80078080c1ff0001f881880801c450084588012dc4b6c00060a1c59f000008802e080346903152480e6080202d009880801642f98400380800b1b1792fc802e051cd800e60800e7100d3ac800a08977800908affa8001808012af0389e88062081191b0001cc814a0800035b52700802805a2d0001e077de400722f4990004a6e3f6c00040800a850018b482f6b5da3802620801f0d00a884806c16acac00a2386c880068594838003a031a940084232e6c009e3663e0006c080102b02d8488066,
  0xd12b78002a080044300b9dc80269dde5800d609ff65b00000c803813ca14005403fa7c001606f9480240080093501a56880140804efb0091a080a008002bd041820803e048c64000a096a8250000308134117178014ad8cb9c041208048310003308030121a1000440ac9713000008801008438f10000d8801a08022750fe0748004080063d02279480141ca99c00a80801b470563a48016080089b12ebc8800e08012b900da6c8052080006702785880024070b4001e0810817000308800a08001f30117b4805a696600001484b4980024034930000c089250d00002880342c08b0009e08010bb00e8e4815417910c008408008cb14c6f480840809c7f00690c800e08054a9012100807e062e34016c0a0e6c01a00ecd140100051aa400980800bb98adf3c827434ac4c00ea0462000096d14024000808a220300001c803a029310005c,
  0xa2d944003802f41c000a0822cc900027080622a35d400f0080213503e524803c0802d8900448c80640800e09001b8480ec0248a4000a080010d015ba080060803623000e948056147e18005208005fb00879c800808042dd00cfbc803a09b34001f408055ed00de2880f408002ef0a0950806c049f980030a6afe801807fb7f8001e08013191f812c80740803d3700ea4480dc186aec03260927819000010801208003e500aad480124193f80018080493d004d48800a080826f004d648012503820000608011474953e48056080026b1ad518806a08016eb1b30b480aa080001f6aea00801c01ff38001e08004c10046a48002090c853000028800c01ba70000c08005fb09318880222b0d1c03020883d590000d0826e08008510092f480cc082ea51000234801208056ff000408803207d0bc002a5c68c0004609dd94100000c801a1c4300000c08002878d7bf8803008003f100cd288058,
  0x809f8f00286c800a0880c81000060800e0814513000704800a0806493022f50805c0803a79028708833c080181326b6c080061c9bbc003a080025f008c40803008000170800373216ba1000c3961c800ba08045f5002e44800e024ed8002808066970133688044080026546b9a0801c112a2800020584440016434f880012080099b017cdc804e08001b7b28378802488d250007e0813c7f0000b4806208134510000d083840cfb380052082bf150004ec8030080f6ad00027c80ae01c2a8005608016ed00262c802a081fbe5001298801e08000710917bc8058362f64000c183abc005a022650005c083d84100005880a20802327050524802416e25c014e0833d81000570824008000ad2d1d1080086ff820004607ab2c000c080494502bd7c80aa8bfcb8001cba24f0000c08013f3002e688008518af8004202965c00d60802f0b00c52882640800d1300249081f49b1ba8003a,
  0x464f8005a090329700005c804e0818b65000488807808069e30006b880340804de1020880808c1645580058080673f0036d885123abcec0168067414002a685e7000160800683002964806c02790c0072b0de28003201c4fc0022080c3ef0004e0801e0818ac700105c805c0800067035e6c80b411d4240084080285b0098748118bf361c002a0800ad90022f8803802b2c8000c027110003c080682d001b3880fa08034a501104c80c601bfa8009098db58004a0213ac000608005652811288040082cd1d0000a8801a026aa4001c0800c6d0208d48006414b4000361394dc004422f36c0004023f0400561cdd88005a52817c008e080061106433880807fef680550058458002602328400420805b87002888803c080122b132da080049ff34800020800e5d0014b480120b0a5000180801f75091d008066,
  0x7ff0800b40800259006900801208000250a8d5c80360802beb00207080420368c40048080a3f100747c80184841c4001401ce34003a13ff50000217c83c000608010f30039808016081762f0004bc80c0342b1c0050080019901238c801e08014b70023a880c60800b1b008e04815a082c6990001388138dbdff8004805a67800064a958c00a2080191b165918800e08098050070dc801c08167390005048002080269b003b308088063600005c4e9de8004e080137b367b4481da05763801ae06489c000809d0540016243a200090080033701a1c080560814a2b0000ec80a608018f5022f3881d6081d33b00044c80760836e8f000810806808008530e342080420901ca700003480a62de2b000ea1db6440164158c840058081b5c30017948030080179b05166c807a085ba9b0000d0806a08000e330966c80141a038c0004c48dec002a0800a3900f88880f8,
  0x8006230b44b0802a025c440032080019901c268804c2f9b20005a0800c2f109c5c801e08b5f0001808000a3055800803e08a274b0000448010080083f0e9cdc80141d64c4004e01ab60000a0800139080017f01bf3d0056081a0990009e0807c080028131948880980393c8004818e93801ec080009d0533b083e41da1780144080172712c700800a0800d011c3c748026827660005a08b9ebd00005c801e10999000120800a8b0a1be4800a080048148ae18805c0daa40012a1ed6ec000c08874c3000114806c3b372400a89e5a94002435c84400180a07f400480800e7569963c804808006fd061efc80200800dd300193480e4628bac010e0dd990004208045bb004ab480ac08005bf0c3fb4805408001150b8734805a0800c5f006be8801408133390003b0810e0c2c4400540800f4f01fbf48042023a3800120806f7d016dbc812c082ca53000c14843e2292b00034,
  0x80202d0016f48022080010f0157c8812c075c00008008000b5019f008072080051500b614801233af58011a549b8400100801c13002f9480c80800035064fdcc09a080035951c4e083a20820a0100051c8008081a0f300098c800c04e7e4002e080159100bbf880504e126800d208000e5076d2c80d61a9538003601b474003e07e7c002260804627000b7c810208003770499b0800e0f676c00be0801da5004cc8801e1d61fc0002080b17300072880a85271880024582680002a04741400540802b3102468c80721a24e0006008001a516a7a0802eca533c008a0b94f000a40801b2f00bbd8803408001cda0eb408140080548f0002c0801808006bb027ad080840800c410577d880281f7ef8006c0800125053d608050080011b1439c0832e0801c4f0df974800827fb1400eeb338080006080073702387482121ed8f800ee06051c00ba08003130096488084,
  0x806ae70098ec804202f8d8009405d630000825558000fa0801d69002814809801b254018604525001740815ad90000f8821a0a52a1300000c804e082c70d0001688086816ed4000402985c0078080e423000504800c08000e906d77c8008080db8f0056ec802208197590006d8803031d9b80012081b14f0013448036080080f00f858817a080041b006cfc8014080047f0c448c80400efd0c00380627140352067f98006811c4c800180819edf002438800a08019790017dc800ed62818009cdbce60008e0805d0501a7fc82844074bc0042080565d0136288012080cd57004c2480185418ec00520800d8b017880805a08021730006fc80260850dfb000080801605b8fc000808001cf00bce4803c3b41e4013602112000e4085b6d3000078802a120c0c00320a0c60004e08003590200e48040080a2470003b48024080006b0d4c4c814401b4d4002c,
  0xec24c00363a4f1800460328ec016e10c5f0034420bb3800a01859e800500800cb50013d8802834be58002c1103e0006a2541e40002080add5000808805a0d5f7c00240841b6f00016480100809f230008dc808a080090513de3880142121b0009c0804d27001588838e081e4f30001d48098047c5c000a0800e5d19570880020800b5d01d3fc809408001c934b69c8018080b32700117c816449fffc00ee2e21980090080aa4d000858807a08d5d93000034810c080006107cbfc81c202ed580008135ad80040477378000e0806c3500434c801e15580000060800c0b086e94809408b22fb00009c8032b4a5b8001e3d3264001e01edd0009c081228d000638804c08017950e86e08036093f2a700000c8048080019912b8bc8008a3ebec005a0228e0001e098512b00001c809008017ff16bd34804c08003df02f37c824e050710014a,
  0xbdc5400cc0805e39002a9c802c0800d2108b5d4800c0803f910173cc803c081212b00404c8054080085d01d6fc8042137d3800d2080032900b0cc856208001d3024750805a05fafc002424b4b4005008101ab00326c8072080393d005fb080100800089121350800801c040005a08082bd0043f480060800dc92eed008006080de3d00014c8010023514005405739c0018080095907a34c804a08352800d022d8c800a210001f3011e5c80d408020fb0c0eec80940a63f5700000c8066dab6f80038080f781002788805808000e909388883bc206530021a0800955003744803c320124009e12ca78000a02466c009808439b50001c4807e081a11f000dd8800c084b673000050800a01b9cc001411da6400040a5bdc00540b0c4c01040cb66c0042033688002408009d9033d10810618d14c014608001c1ad943880ac046320000c24e8380002,
  0x71c0400c60deeb8027606fdec002c080031d00725c81300800a1310124480740800da3001c4c80ee0807af9005e50804e0bd45c00d408186950022fc80703631ec004a045f08003c2d1e4000180bde30003c0b5a3801d4243970001c0804a81010cf88006081746b00014480620dc1d80106080019108002090333fd00180a2219700000c805c08094c3001ff48078061684002a08023b100403080be08194e300045c8074080028103b51c844e0800d8d03453082960e42fc003a080079d0757b0805401b4f800728f240400142a980c00060f6eb0001e081354d000134803a98f160000242f50c0022021c48002a07353c00026f1a00000c10bb3800420ceedc00906ab6dc002408006c524791c804808079cf000b6c806a080cf5f000498803ca59de0003607d40c0096080422f003828802a0806f2f01b1a480d8,
  0x1f06800300899280056080b165000dc48024255db40004080010d3def6c80540767f400421edd70000603762c005401f74c008a76cb780008080357b00174880700807cdb0001c88030080009708005bf023c59005c036220011888341000020800355007354803008507770000ac803a38b878007ad1a27400120800a1315248080d00cab60007a0800151034e04846e7eb750001c08012970dbb888042080fb8f0004a480204101f400460809635005f28805a0800c2f042b94800c0a278c00420801a51205e78807a08001cdbfa61c81540511bc001408beeb30000148018469a0c004203afc0004e03667c008808a8c8f000084806e080020b02fac880e40c34f0016e08553b500002c809a0800eb111c5e080140452980016080cd250007d480600800223023ba4805401e144002402f904000c0805a6701fb24809608087c7001728805a,
  0x9f22980030081357d0000d8801e01ef0c000203b8a8000c08008ad051430801008007c90be8f080561a74b40042080008908000f1120e8100d208000e50ed97c80040400d400188da32c0014080004f032af480dc08004eb967c2c8248062b34003a08001f70648c0800201f0ac002a02ec5800280beba800060808411000bf4801ea53b10002a0899817000024806208001e700aca883243bd7d000d6b2109401d608060730249b880482c17a80082084fe5f00030c800c06087c00120801475128ce880080800b1b0028888048141a1800d0080191509dcc880868b8a0c002e8acf60004292dc2400e001b08c000a4fe88800c008068bd009b28803c0801fe7001b3080780801237001860803e01c0f400f609944805c462005000040801ad5018e28801a0c04d230000048076080076d085c388024080002f0b8e008018478170006c,
  0x80582702aedc8014079abc000c08001d300a904800a9d48500032080dfb500065c80c40313bc0090082b9c04104906b4002e0800191009ee880080887725000098804608038210014c4802c08004c1080065b0061ad00a006fc3c00c808042190426f4801e08046df00b758804619122c009c01b9fc003c08021c700692481883e9cfc004008aff2b0000cc819a08338690002c880be269dcc00d27cb4c800740801e13008c00803c08173f30002a880ea0a798c0054061e94007008256310001a4822802004c001a043208005e082a47f000444806008073bd0071c4800e774230004c077a78003205d00401cc3681240150080041b0dabbc801e080085d01a0a0801a08115630002448030082b20100019c80de01dab00004080ce21001db8805008003df188f1880b206a9740062080179b000c8080040804efb03046880ae08153c50014f482900616c4033a,
  0x80026b045d448134080020913a7948018020c0c00240825ec0112080245f0063f080b608006a169e3a4811e080008908000fb0305e901b001dd780024080052f015a208176079b64006a6517e000d802a750000e0821aff00011c800c080c2a700026c801ebe7800000408010bb00262880080737d8002408002770072208028095007f000030803208003cb00a664805e02ed70008a08008a5057954805a08000d379ebb8804401b5e00018084a1d3000170811880fb800104094268012c0837a950005e0822e048b5c0048080ea3500020c80060f974800c001b23800b41426c002ca12ecb4007c08010f13fac748096084cf79000198805a080fc410001ec8060080d0ff00215480121aee90006c372af8003e08785d5000044800a080064900541880240800683037d40800c025698002616873c002808efd400060819213000180802408d2c43000078802a,
  0xbe249000548245e8002408000e5084ee0805808002f9044550800208003e5a21da480341726d40024899bec007e081d3c3001380805a08001f7b8f0bc80440805975000484800a0acb300024972288000c0828bc50000f0804a02a58c013e08005510090408058080095513c9508012080129707c44c80180874afb0001bc80620869ec30000288004239250001a0812a4f0000dc8148054d8c00b0082084000a080fa070001f88042197904005001ba94003608012bf0048e88420082c8450002f882fa081402f0001c480583c909c003e0802fd100b648800c0807bf1008a50800608140f30006f48052b8d100000c08003f5019338800608024b50009248078021a5c00360818c0700018080420824e51000c6c802608010b14e5a50803608004e1004edc803408004070ca1c4804208010512deda8800c6b30400044051ba800c0082f5150007d880a00800b031cea388060a5de180282,
  0x536f6800100295f800780a7688002c03604000461e014400600800a8b1283348048080015b104604805c08015c503aed4800a4a7dc800780800f433b78b8802008005cf0291c8805a1920f400300c246400a8041adc004808030cb0008a48042098a88900001088342c0098014a0800ceb00187c80460800a9f00871880600800f0d0018788018080041910fb7880381e5ff8000401fb0000181caaf00012143bec0002080201d006488802a0f9e140028a1c724001808050b7012a8c802a0800337008e80803205882c000a080c7750084a8800808007cf50d6c8802a08004b113c5a4801e232fa80142080044f08004c7009145001208002815a4ec0807201d7b400380800a5700538480640800ce300459c802a0201f0000c08023b1002cb8801a08001b7047cd480526e772000440800dc9017f98802203786c001a08199450000a080c6080038b04f34c8282,
  0x800b992b08c8800a0354fc001208004a3010c2080440ae5131000008807e3a2df400b2080006d04ea08c0302a6e58004e03927c0054080121f000d74800c15cc9c000e303ee0000606a114006c02642c0076080050301b990814c0805dc1008fa881cc08080230123608230080153d136f40834e446dc401562685b80004080be270090f08018189b400038080a26b0006b080280800053080024b110881003c080065b00d158803002c748005c0800c894bf1308022084471f00041480060800ceb02d6608006093bc1100003c800c084a521000084800208001af018478802208003fd0447cc804a0f8720008e445104006e42a0280090028f8801080803ad500d2b8815c0800043054c408424a4bcf8003c100001d096f0080840bb8a80020371c18018a51167400ae0801b73002a488008348b180016080017f065b7480080874f4100008c801c08001f30574d4800e,
  0x89dec002408008ad03bfcc800a0442b0006e080d32b000164800608045ad0273588048052da80028898ae8000c08000c72cf6108042180000d3d6a948020083f7430005d481b608017231e8200844e0800a9315837c841c0806fbb000fc4804208003b900bd38802203d10400305f0724004e0362b8005c080029508007b5006431002a080229f003bd480040803e3302a12c800c856d9400080808425003374800a0802e0d0b767880203182d8000401c230008a02f70c000c090367900002480540dcf44000e499d20002406a6b8000608001d3019cb48046866100004eac113c0174095034000e080065371bee0834008000c7015ae0800e13b1e400060805707000b1880f408008db042f30808640565c024408081bb0072e482540d2bfc004c08002e300639c802a1dc0580002080970f00077c805a080fc4f002410803a08001a57817948014080020901de3c801e,
  0x7325c4001e562248003c080045d40fb90801808011590159c08020214c00002e080565f000bf480180814b5b00168c801809cb96700000c8032080046322ab608064b8fd280024080179f002c7080787955a0005059adc000d60825e40014065a94001603cb4000120800b470920ac801e08004c7014760800e0370f4008478d3c400a6080157d004dd08078080010d08001b703f481004406e9f8000a080e3fb0001ec8036d3f6c800480800d790085f880320834b9100007481bc76eee400d61b6ba0001403ae88060c0803eff00172080760805cc301dbec801a080115f076a00806a0a620c000808000a306b804801617223000440802fed000638800a08839e9000054801a0800097183a608076081a9f90002c48006080259f0ec0e8803c827c70001e0f9684001a0388c000120cdfbe7000004802a509c08005a01a9e400422212d00012,
  0x80057700f10880022ef874001e08006410f309880ac08005930833a08084081c5c7000d6880560802225001cac800c1c24f400100800a31005634815ea390d800102a6738008608026f5000f3480900800aab026a6481ea0800b2d0862388048080513501b43881769b4454006acaa388002c08305b900011080224adda400260801e2f01a86080040803103016f688030080029514ff88808008046b101eed8801208030a9002a7c828e09255801cc039720015664d4fc000810000890307e4804e08146a100345880720623fc00220800f2913eba08072c4bce400840800d3d01cb3c813a0802881001ac08084080d3fd0002a880180802be7001d1880420d64fc002a11f110000a9b20d400420803bf5000d38800c08001f3016f80804808cfd97000030800c08006f1038a4880500801591007dd8812c0311e0003a08004635f568c812e0254f0061e0801aff00157c803002d5fc0028,
  0x1dd090001a0800199011c7480180c1b34004208126530010188018080015100f78880280805ebb00f46880b0080069d4c6918819208009a90046c480a8080149900c56c807202f93000c60804f8100603480f6072fb800040800655003f30801a0801727000bb4800408005e7004d4c802ac87ae000060804c7300459c802c0801fb50078d4802e0800161079fe081042abea803720800097080016704d02d01fc080b567004d1c800c08004c14c314c8044080002b3cb11c800a0800fd110aa18806c080132d06c9f080244d4b880074cfea4000300800443047f608022080015b051c54803008247af00012c80481648a4017a080064744d6a8819e081706300063c802c0801d7108e2bc800c083f77f00008c8072080011b019ce8803608005b3005d4c800620b3d000043568c800320df45c000c080751f0006f480e803296403f2bcdb18004808479030002d8800a114744005a14e6e0003808024cb011030801c,
  0x82884900006c80441aa464004002946c00e60802345057dd083fc08003370de51880360b9ae11000004800408011633defe48060080bdb3006804800208001df00a820808e08043a900345c8042080116f1a5500800e0800f43040bac803ac201f0001e092eec100003c8032080052903f4308094080457f00f1c8800c08002b30b1d50808a06d6ec006e08a6a0000a0801db7088884802a080006d078d9880aa0345bc001e0801edd08d29881440800c7716cd6081ea080774b0011f48060081e0070001a4805008009f70039bc82100591bc006605e60000be09f6b4018030000037a7004c03808002652a4bbc80220405f000420806f3d000f3c804e1ac3d00060080089f0aad90804e157b3c01e01d30dc00020266f00030d02a70000608431b700010c80040803023001c74801401fa6c001e0801a8921212880820606fc00c0080191b00f08480d8380d2403f0080221b00104481aa,
  0x80038f08004cd00f961005408030c70849a8800e08a005d00001c803c0800b2903bbac8042303b200010080acaf007080804450ca98003c08002c5405b80809a0808eff007e3c80a80847ec002c0555bc004008000970abd5c802a080001f08003a1367951003c362fb800182fef38001224347400aa080146b03f490801c06c8b800cc0800139013da081e0c5a2a0055408084ef002b28816c07d160007aa67f1400040215f400140800a6102732c80280806fe900024c801e02f2500042b35584001404e614002290ff000038080029500787080720806b7501168c800608001fd9af46080600809d270006e0803a080ca93008d9c80840e57f4007206168000b007d96000ae01a42c0024060dc4027008018eb006ecc8010080003504662c801e01dc40002a0801b3b000b4c80b408032a7095a3c802608020770222b880ac04f020001a01b28c0004,
  0x30144004a080263f028dd8800a08004191186d4800836fd6c001c08006f1c4f86c802c0802c57001604809610214802860256ec00720806aa3013de880121012ec00301c5c0c00a202e68003747831e8023e03e25c00140854acf0001ac807038a414006c08006d901d634800e08003fd01076080960821b750003a4803008023a700076c800a08003556ae780800c05c808002008008270e933880641a4de0001a08000a3038c5c80120801c810008788022080015b08006230164c50020a159cc00b4088a0d700002c800605767000300289d000045108b800122c633400a80801ae3001b848638080001d080001f0c22cd01b00804a8f00073c8046092ddc30000188024080062b05841081b80800469003a6080280540900014945e18000402b9e0001417fb580066326d640018094a54002a08008e900e8a880400805b9701bac8801a05c8dc000a,
  0x5b61ac0030080013d00b67c800c08008f50048e4800e0a2f28006c02f9b0000c2696d8003008002b30134c8803406ed3000ae0801a870009b48096080038f01db6880321df15c005a0801d4b02fb9080525399f4001e022bf0003608001d30690fc808a08000670f67b08030084cfed0000f0802602714c001e716968002a12e4a401da1bda6006f008003d7023780801c32daf8000608002230151748014086685900007c801e08008bf009e68801008000470e5e48801208407b1000084800614fe98003c0807d750185d080a808008bd0270c0800c08072070008b8804403eaa0007e080073700401c8024080491f021f94805e0802bfd0007e0802008060d90003208028995610000c776f58002a1b3864005408026ad00e6ac80420486a80006080083f037bcc802a13a4780066792fcc00125041f8002641837c000a080035b276258804e,
  0x8003fb0049dc801c08000ef080020902e915005a08005c94f3f808072081495d00171c804a08017330714b8813cae9c9000720811a3d0002048056080002b080006d2c1401005a028db40030090fd400c6087e60001e080039719588480fa080671f00069080540800d5532503881b8080e003000b0882f408082430049708018031300002e4cb3b400300805e310023ac800608009ad01642880060805c0f01485c8002080041bc83348802e1ad384007a0800107080014b123299027a29847c00c601dce8007e08310a300054c806808005e7ba63ac806437dae4009c080028135598c80020804d6b033158800c0b0d50003a190974005008025bd000d34801c082f1eb0008c4807208072c7000fc080384de3f0010609e30400c808007cd4a87ec802271ec50008c0800ac101a038808a0804aef00541480c6080bcb7003ef8822808002dd08004a300c1890076080030172da1c83f6092aa2700003080a8080f8270006c08006172944000c,
  0x8131ed00013880020800f59000fdc80540800cb300a73c80580672840084024f6c016806c0540024080155f00ea9c83c8081039f00055480349c7df4004a05903000180804c73005620802a0d339c002a0868dfb00009880100800061088368800c08000c50c990083900800067118b6080f80a2850003c080025167e6e88034065190000201d02c0022080724301a718803e0878f0b00010480121b314800660f3a84003613c7f0004642bfac004ac843700018091d5b3000020800c080109127b908803a0803c6b04155c803c08007cd09957c80b69da2d0001c9e5ff8045e52844c0016083cb3f00063080480801ac905c88080620800dfd015c94801c080003b080009527f89500180934bb100000c8026081692b0018f88028051ac8005c098500003008004eb1ea72082080800755002e5081ce6055440030d2084c00020800305031930800a119dcc0008,
  0x8000e3080023912559900322e2a84000c08003df008914806a1769b8002008002bd053a9880642b90800032dd8934001c7d96c400140800a7b01c42c802252aec80026080047f003ee4808a034108011808021e5003eb8861208134290008f4806e0381c800120872e4001e1c49180034081cafb0013208002082a5b900032c801203c8a8005210000833509f4801a0cd5a0000449d1d8006ec4c6e4001e27e900000645de2c001208011d10057108006086c8ad00005c80600804b0d0292ac80160800c6108a9d88008080bc8f001ec8803008047830236d8801e080099b01b52c8006036f200022080085368e0a4801a96f088006a100004308000b5076675002a3f4c80006e34daa4004608001250c5b3880660212ac010a08000ad2d8db8815410fb30021e0800449075e6c802a080046300580080123c1f1c001c0866d0300003c80960801f510bc9588030,
  0x8000a30d90a8802a080044f02887c805808350e700029480080809f2f00d9f4802a080006508003e505fa51003a99c18c009c0ab174010e14cf8801ac080101f002fb0800a0803d2d01a244802008004c102d34c80283bf6f4003808016db000b2c81d41626a4007e080107901ffd882b80ed69801da02a4dc00d253dd30005808579df000060801e0764ac00084accfc003c3136fc001208006df01ca38800408000650adeb0802424eec800020a7684002271d2a00054babd480024081331f0033f081027c4184000601e36002ae6d465c0022080534501efc0803808023c5000e90814808006495c25c084100800503019ea0801208edb400f427c87c009608006ad0274c8800e81c3dc003608f978d0000208010080002908000e92e0bc100020803d91002a1c8018080812f000e6c807208000ad08000bf017d09002a0580ac00120801003024e90805e67da9c004e,
  0x80023910b61881340800a6100eb6080e401c1d801860800e9b164b6c8028080004f044cdc80b608017f319b710820a08046df000764804208005b3008458805e080ab19002fdc807808015c501a6ac80320800083080010f1fed5901fe0a95d4008a080ade7000218801616352400aed3755000180802405083820804808003fb104490800e04b5a400100803be102d9fc801a08013ff12c8208030080fc01002b4080520801e2510a61c802608062db006430802808031f701b480804a0c64040028027d8c0042484d5800f601b0840600080281b025d6480c8080b213000974801808008bd12ccd4805808053870093b48050066c0400fa45f4c8001e2ef38c003808043e10046fc80180e14b4002e0257d000185ec8c000780801bbf00297080ce0800d4f00c0d4800608013811494f88054082211b000080802a036c7c000c080058f005eac80100d9b3c0032020590007c1f33680080,
  0xc3035c000408057d300fb6480960802abb017898815c080027708006d3005ac106902f65e000080c5170004808029690d6280801c080fe8002a619a64001a080022d00c7c08036080133702a164802e081052f0001f8802c32392000121d0f740046080092f064d708008080020b255e608034783b8800b67c7804000a08a6a80060032cb80002080aef50005b48028080004704da6c803e080066508ca68801e3413fc00ba0507e80078080004f08002dd199a09002e3447e4018c08003fb0102fc80c2205f1001f208017d500446c858002ef2c004e080442900081080de08018c7000a8c803208002f90372d0801608042cb00096c80020f2600004603bdcc001a6cd540003608001a3009c4480400801ec500393c8002080055100e330807c081610b00109880720c708c0042080022d0ac3b08044888b98001e080033b00515c801c34f38c00120631b00024,
  0x8082070020d08170080eac700101081600b469001da06cdec00fe0c092000965d23b4000a0800d8b031da08024080015d04dd188030102c180014080a4d5001390804c08002e705a5588048080187d054fd880540435000006080002b0ef4848068080172700160c80042e2d5c001a077d6801a408003f10103a0801208009ef0148cc80341751040014046ef4002208007bb0025c880a466b7200142767c4c00382004a40036081d37d001700833a1e3084006e0872785000050807c7c10880212080d9a5004b4482e832cefc002a08025f9000af0803008015c1004df08040064290002a08006bb0546e4801e875100004208004c77cccd48012377868004a32e34c00304e5df4005a109ff0001c0803659000948806eb33b3c0066b2d450001c15b7a8007eaeb9640006080156b04c95080087d5d80002a,
  0x66f93000cc649f6800080807a7d000c588078080056503617880165902ec0066161be0007e080a9a300297c80500806943002fe48018a0e3640004080201100141c80681415b401180805855016194801208002a5255198806e08000b32b2dfc800a9c1c38002c08053ef005020801e2a6ecc0012101ec0000c080121f03e668807cb5e63001be06cf040244047c9400ae0817041000270808c2f90a801427b0b4c00501775b4006c083b6e90005e4800a07b6180002af894400180c053c00780806863000374827c080cce90094fc802251bec800180800455940d28802c08377e70001c0800a08007371a268c80ba080013d08001fd048799000c16ba20002c287a680018045098001e08003fd0060348004110ebc00326025f0001c6b1b88004a08007d302546c8028081bc8500077480e009d80400666f5f1801cc,
  0x82eb790000b4800e0bbe58001c03ca80002406b2980020a05988005801e4080084080062319dac0800e080095f008bf480040800a133af2cc800618000115fe590808c0802eb10009e881bc0800dbd00728082f408098cf00f65881980a713802a08378d800101897c8002a081fc970006fc803e532f48000408010f103825080de0800edb00120c801e0800083040128800e0815601001ec4804608024d90a1bb08012080058f00669c80c008001df045744801e0227d00018094f80005a0490a400181dd6b400080818e2100010480048ee7a4001413201c001806608c003c086d4c001808866cf000094800a33387000060a97aaf00000c801e55dad8005c0800c915e46b0806609a1cc007608057d100052880720b28b4045e03cdd8025008001850b9058809ea9b36400300920155000014803a080906d0004088020026098001c,
  0xb09c0400140800cf716dc5c802408006ad003dcc801eaef4700036032be40046083556f0000a880182042b8003c0800199b276d0800cc474a800660800acf00186c8012041e38003c080003b041af0803e0805eb700e5ac82e00811e870022bc800608042910071288090365478002a08021b303717c802669fcb80016054dbc007808024cb000a1482707fcaac005614d980007003ae600012082899d000b048026080006d080009729fa5100060bb57830000048058024eac00020204d0003a17a4ec005673a83000520811ca70001a480a4080b5790007348222080019908001e70e38a104c208194a7000a1c80161f0d1000300804fb7000570807a82e07400547fb7fc00040818b65001a4c802c080feb300091c80106ec04c005a08012c1065dc0801a080319f01cc1c811802c28c00fe08012710996a0802a21e1d40046080024b179d008066080149902a81c8030,
  0xd684401560800239022df083fc10c978009c021e6000223ca2cc002a08002c51807c8801408052e5000fe080580808e8d000510803e6a06ac007c118f4401e6cbb8f000320802e7903ba1480123471f800701932d800060800133352b54804e08533bf000120800208121cd00107c805e3f0ba0006c08008055c48e8818e09d3a6b000014819808013450202e481000aa61bb00000c804e0804fbb03b76080020800935055fc4801c09eb2c009608003c700451882d8086018b00002881200232180004080014b0d3500803c08036b9004d28805c11b1300022081b4190003248002021c28001c080013d0369f0807e024d8c0006414588004e081e8590002ac8018176d0c000808ddbd900001480581cdb14002c0a85bc0064080033b05a7ec802a08001af83569880606cdd8800860803ba50124fc842c42904c00420819871001660812618c76400ac,
  0x9d1c600682080fe270030fc801e0800515012a2080bc02a8a800780b085370000088066080004905747c803aa06cf800660805f9501c764800208147c70001d880107d6ad8001808178e70000d880500802047000a18805a02516c00284553c40098be4e94001808001df08001eb05e9cd002e041568004408603230000d080168d7794006241d740008a47a284000c545b7c0010080013901d364805a081ebed000840801e055d4c005608007f7001d18802e08036bb06e94c807808e12b100003c804807bedc0684081ade300038480f00fc0e4018e0803275000e488004080085d04eab0806e0800397003f7c800c2f5aa40024081d563000514804e01c5c800042a903000200d8370006081e750001c080650b00037880060adff400c80887edb00001c8022980a7800060630e400081c79e400120820755000938801c08177350001808002,
  0x1bd7d8001e5943dc005437fe8c0006048b080028080222100277880180805461014148800c12462000782bf4d0002617383400220d662000500be600002a08000c10800199063605003632714000ae08011fb14e094806c0d447c02b605496000860800c5b00b7ec802a51d9c0001c080541901df58810a1bc184007c16826400ea6e0658003e118d9c004201c5e80066080661d003164800a080224b02086881ce1189bc000e080011501d2d0801e0800ed106cd6c80422676b0008a0801d95004874811853153400240361bc00069a1ef8002c83902000d80a370cd000010801808001c10cd300802e08cb14300006c8014080005305270c8022201ca8002c0861bb3000220801e08e64c007608006df00a578800e08414950000bc80120f4348001602724c0032019e580088039378011c,
  0x5cd840012a57e90004e080416b0078fc807e07fe4800062d7c74002608015830067a080040800419007fc880a808319cd000078814c085381f0000b081fc538428000c080006b03f7e0806608001b700e34c805008008f9007fdc800a03b5e0005a03f6b40056082b2a7000640805408010e7033f38846e091514b000044801808384a700016c804844a25c00820921d800a8362ef8001208000df08004090569dd001e2d2aa800022093bc000c1356f400122d55a800600800e1d028588800c08020c500f550804008002dd02343080061f458c004805f0340012080052908005db003ed1000e265a9c005e08020e71644d880060800b9b003b1c807e08006fb01f590800cc665b8001e33000c000c0417fc00a80800e5d0135cc816a080df730013008280ad8200026a1b55ec0066036d2003420803775004c5c800208004550421a880041914300014,
  0x43900006a0822df9000084803e083222d00019080465d537c002c0805f570008148072351cc80004080be79005220801e943a4c004408206e10002e4809a08040f70004c8812c0800e350116108104080e90b000cc8809408002690077a081040800f5b03bcd881b4080030500723080022c12e40048054d4c0006109e7000b82f2b60002428810800240faef00090ccc4b00084080024b3838f881043f47600076081956b0009fc802439d3bc00aa1dd3b8005802a79800120800fd10025bc800e136bf8000608e5d0b0000148066a4a6b0004ea000dc01081ed40c02940801fd301376c827c0415b401d4a3969400100816781001df4801808023950010148014080055101c114800c080164506f4b4801c21f36c005a5d64e00018088062f000090803008052ff000a508078038d60008c080501d0043a88078080008b0676d88052,
  0xddf194002a087ebb3000038805a0397040078081c5dd0000c48082087d30b000030800c0604f80012080d559001ecc80260c03c800c00800c110d385882820805c0b000374800a08024b5048bd080120ef28c00920af1fd70000088004029d0001f408068d700d1688246126df400121a5d180256080565d000474801808059bd00eea480069cf18000129c3ffc001805c76c00da08003b301394880580b8ab8003e567214000a08039fb0034f880080801aa7004e28800a107d84000208117ef003a70801c080368f009c78805a0800e2f4130dc801809ed5a300000c808a080006b087960803208002d72059cc827605b130001c08017e900bb6880726adacc00de0800aed0ddb98800e086dde30000ec80b8080079d0062c48212080129700281881560801f91002d4480b4080058100842c8040081a65f000aec800208003730659f0805808004251d9dc0801808017d500525080a2080971500036c8026,
  0x80089fc604688014384d30016e2ba35401a40800185039454801e624e90022e0810237000fac80960800edb38217880180809bbd002f18801e0801813004004801c082d78700021c801e080009708005cf02adc900300801181000fa88014188c00002e080030505a57c804e082e10500064880241bffc000780830d43000510807812daa003b0083fb57000080801603486c004e0803acd001c3880ba2704bc005408c4b61000084823c08007271ee3cc8004080005908000fb105ead00780800d0f4f7574800e08001af08001b100e691003020edb0005e266bbc0134b0d7dc00340270cc005608273af000c088148080f2ef0012d8806e0e8fac00220800683004c3880623d695400484c021c0006080483d000dd88054080ef2f00094080520218c4010802a2f4032a125b08003204fa5c000c04d68400180e9a8c00a0080016f4aabc480186f882c002c0c797c006c,
  0x82283b000f9c80180801ad5070644804a080b903000440802e080101f5c5df4801e31564800600adf88004208012df0033cc803e0f78980030045f880186080222b0a8afc80480802b4f001214861e044530000c0284380012137a44007008002d70ad214801e02398800541566f000ce0300d4000a84dc80000808015b5002db0806008007510050b0805e0ec79c006e105ad800b4b28190000407c278001a0801a6b000e14804c080014b0ad60480308588dc001216ee28002a86528400a80800665c13dc4803c0801b2505364c80487516440006078360002004ef20000a0802f7501863c808c0803e77032794804010826400600841b3d00012c80d41ac95c00120db2680094080021d008100811a08005770995ac82f00841a6d00004480d203af88008e08023290033b4801808009a300e16c802a15b3280018,
  0x801b5900cf30820c11efe802ee2941e400600800259182374803c080428500071c801e46e4e8000c08254e90004d0803005c3f00012081f6a5000814803c0800b7bb2289c802240f53000c00818d1500021080425355fc0084082df400b408026c3061ca4804e3ff660005c242c68000a0226ec00d2039ff000064c044c005c0310c4008e6f123000328a59cc001608000fb07a400806c08099fb004f6880060800161061a7c80fc08001eb5aa53c803c080345500c06c872608002a101e9608066082036b000354809e08005ad2b9558809a08727510000fc801a08024fb001bd0800c080038b05358880240981b00048765200002a0b79dc00a208000710800119051719003a080358d014b8c804405ec7c001c38be6c001e08089cf00eb08800e08011a52e295c80420871a8000c30a0c0003cce498800180801da5001d68800608008f9a25bac8004,
  0x8001671752fc8018088d6d100002481a4074304001e06f6d8001e08002a504883480380c812e30000048060080444500079c80222c4cd8000e1cb89c007802134c0024082594900037c801608006070207d8806c0800b930256b0803c0815dd90003188098ad40f80022abe9f40038080cf89000e9c803c0795f400760fd1d0001408028c1071ac880be08ae13d00002485b4149aac00048a114c002a080a0330026b880500801fff009778810e08000c708000df07bff50096080220f00598080248f70280052620a54003208053990048b08046080ab0d00048c803020a51c002a08014cb001c5080b40802ff90008888114080085d0593a080fc0835503000168801e0805701000b0480082496bc00244bab14001209fa003000010803a063a74037208051070217088014080028303e8d080f60804ec100034c80340803b53000d5c802a08015250db2288020080103d001208800437efc00048,
  0x801e17004b08839c08005db008d50810e08d1fc00340800745007fa48014083c40300004c8004080118d001ca48006080024100987080181332c0006e040ae4001008008ad99dd6480120800335080055700d621002608001e700ad0c80900c8864035273ac100032069f440004080754d000714802a08000490800295075f31006c08071ad000d3880ae4a98d4005c081bd1b0003f480540a67ec005a0810957004f188016847ac4008a58a3580072082b0cd0000e4806c69102c0090080c2050001bc809e02dd9000f6049054005a0800db72aeff0806605161c0052080017b08005cb01d161003e23b4bc0024080637700024480f0080028d03ec9c82020af878013e06d50c023a0804ea10027a88024080e56d00024080840802b13008ef8800c08006fb0095a0807e161934002c0a3c5400103416dc002c022c34002a0803e1d00b7808082094504500000c80127050480006,
  0x8035bf000fa48046080038f006a508020080122304e230801e080134f07afcc804208001cd3edaf0803a0964f8d00000c80860514d0002e0702fc001a0804eaf009a008370081273900042080721e0aec00a40812ab70012c4801e080193301815880a03ead68001a081bd3f0000a480780811731000164801617ffe800020803d1900ab5c802808b29c00240641ac003608b5df50000608042bdcf24007a7d732800d6080139d3024e4821c08008594a790c82c6c14de80018080022d01a5a8804205f41c00a805d44c00420803c89005830808e4ce29400540f3dbc004208003b32bc488801208005ad01c524803e08046e50003e880521265040060080c5fb000684806608da9bd0000788212080636d025184804e080006502b6b8805a83878c00880800757005c34803603db48000208013df02e96480340801931001494804e5a6ae0002a0804b6d0006fc808020bbec01f2,
  0x81da8001c080007f2002e0801e072c6c002a0803bf503bd308104080486d012ae8800c08a64db0000b080b20803e4104ccd4801e0284100012080144d0e76cc80a208000df13f4e8800c0800acf0165f0805c08003050198f8801229a134003008011ab176f74801c1f7ba40066085e8110000f080d203924c002a080163d004758804e08018ad00189c80360800607004e30815e08155d500027481d2668af000861353ec0004059a3c000e080013d15ea80804c08007450067c880840628e000f00df200000c081a8570006a8803208023450006c48030080109d0af85c801e25a73800660449b4001e0802e0300bd20800602992c0078298eec00f62618180352777c6c009602359800380802c9f007cd8800c23006000161b7b9c003c03b9f4012668b650028e0800347030b7c81320803565001dd08006080e2af00345c801a0800dbd017ed0802a,
  0x82e8f70000ec8004152e74008c0800da3004bbc800608002cf0297d080482a206000a008002696671a0808608006fb1d2f4c800a08307f7000600802408020b90007f880a47530b0006c080141b00bfc880a06b89f8006c08012b501608080fe080064903a85c81140800e3b1c9184803c19e39400ae040b8804a408000ef0800469025041010c080008b055b18801408007db017c0080363cdf0400220253b00050094a0ad00001080160803f0d04284c80180c4a340018558f3c00200806dcf0005b4804e0809a0f0005d88004080010701fd4080c004d040005608185d1000514808e086ad890001f8808008065ad0198e8802a081977500023c800a080092f0066f08030080337906261080360811645001a1c80180801b7f00327c802a0c9540001447d178008e08034690005f481c4829e1c0240149e0c00040808c6f00036c80320a8839700000884680840e0b0000e880160803ab700e1e4800608001c9080032900e8810014,
  0x803e1d001b84800808005ad11141c807c08970cf0000cc80146aa564003c08001b101738c80767caee000140dcdd800de08001f308008dd00991500940808d5b002e1480b408003e501080c81e008101ab002a9c80260811a0004802735000340800097023ce8802c2f24900046a4cae4007234476000f0438fc0000c20d2b8006e02d13c004e080075546a630804208008a502f68c8448080005908000d35db88d004a08148990029c8800c080788300131080527165a4000803dd24000a30df68008c0803c0d0050f08004080003d080021d1809790008080819d0005a8800c080023305aa60805408001a30121a8801608000bf080028d037f1500260801231002140800c0220d8024c08deb0020e08059b10006fc80243ce6dc00180802e970018e4804e08037c90006608026080081500b734800c5a3cf40048080175d027b5c802241fef801e20856b8b000064800c07c234008208024fb0fb8c88056,
  0x1b190002e06c7d4002c06689c007008000c1080010d0d7b1500960929839000030804a0800ddb01f69c8004044b2c0020080334100104c80300800a81001d0c80242a827c00ca1f7fe801b07519c8006c08021c10c5b20805403ab18000608f994007a2bd3a80046080eac700096c8056089da110000408042089e78500001c803caf8ecc003008b1f3100002c800a08003a106b5508062080119b0034e4834c07fa3403741202cc000c0813f03002864800a080be7f004560807a08000a31eec0c8070080103d0a30a4804edb42300020080047fc52bb080ee080102b001c8c810a30cd40000604ec94002208006f78af090801ab59264004608a6067000030800652290c007808000fb01638c803e343b28036604334c00dc082fd830000548012099b1000f008012cd0101d08032080026502f56c807608510e90001208296991de401540a7724000c,
  0x803b39005a18801e082cc4d000054804211f59800020805dfd0020e48028639a5c0018dc2e34004202b5c0007a05263c00120b4488000a0800239159564803208008e100feb0800a08004cd01485c807808005e7cb7744802a08004d50800517003e29001e1cae8c000845b1a4007608130990004e080360800373009324801e08a06c100001880925c6e0c03120800b57001c30807e1e86ec00180806b59000f04802408ff883000014801e0801085003980807c0800a396985c8803008006d909dc088062099df400161005d80056b81b0c01f80807d5301018c804e0b0e0000342ba7d80012081cd4100030c80260a5548002808012b9146da8807e041cf4004208b1055000078802c0847b8d000100806008004cf04cf4080b806b730005a08000df75f5dc803808029d70092a4808e95145002ae0800b1b1d5dcc82460804be90035988052095909700000c801e080023b17b1b8808c,
  0x3b55d8000c08026150103e0801a080059596c614800408016cf11859c801e791268000608209cf00008480187f2384007e080e85100051080b402b1e8002c08003b36f1250804c04ba9800360806ebf0021b480260824055000aa080580801de11337d0801eaecf9c005cbd20a400781251740054032da40004161814000253e418001c08001853de420802a02171400324b5ed8000c0868700580081be110000f0806e9d169c000a08041e701482080261a97dc00180800d8b008954805208684a10000c0804208001cf080020b042c0d000c06f4a40008081d3e700049c807808014a1043d8c8136080081504a9e880260803c2900088c830608008bd01376080520800101013764801e2b9b0000120800c0703345c806c08272fb00030c801801bcfc001446b88c00420f7aa8014406332002c408011ab004a6881e60f308c000c0860b3b0000648016,
  0x4a651c00dc0800a3d2664cc820a97873804b03dc78800080802f81002438804649455c0014c535f4002ad8b9b00024441a880012a5712c00220276c0003cc373380002080028103029c80cc042ab4000c608ca4000a080244d020d00806ecfb00c0012080434f0184008004080044301ff988110080007f08000fb02a449009c01d420006678559c00a0098934004e080244301b198805c5237c00076080031d0261248122080000d08000e519d931014e0803cd1049fa480623892f0021c05c10801b606c23c00cc79bb9c001e01cdd8004c027060000c0806b89002fb8802a7d9bbc000608007133315a8802608017d50147ac802e1a8f80001e0800aed057ce4801808003df009e7c805405ae9400c008033d30397a4800606d920000e08b01c022e08003590230a883c6080570501f93482160802f4b04acb0801c,
  0x27633403d80804e170016c4800ac5275800142010e0004e032a4c000630cc3800040800cc70224108056080c0d3001d448016103998001e080030500d3a48050080b6470058fc80168705d00008080047f70fd008012b09eac003c080c5a1002a748066080a715001478801e08076690081c4801c52f1c4003c08000f108005570192b500181c73f4000c0864b400680f2b4c000a08026dd000d808020080006703e6c080be7bb664002a071af00006080038fa00cec80240800f9500c39c803c7451ac05cc473a0401ae08016091919d0804a0800757caf80480c406f60c000202a17000660392d4007e0e74a8005e0804bdf000504800c14fe5c005a90a5c0009e080044500ab1c801248b7a000523a82c40012065388004a08020e3019994801208000fb027320800605b094002e080259f0091988032082705f000c5c8030,
  0x800fd9044250802a080443f00180c800812b0ec00345a3e7c002a06273000182cf3a0006e912a04005a0802905003eb0804613ee4c00180972dcb00000c808a080002f080003d113a01000c080006507baf8805a08000b51886f4803003a7640294583eb4004a08072110004e880120805e9f000f7c80c4020b44007808072f5000a2c805408000e908001fd01bd4502e409859c003a0800959002aa880020e2594002402cf6c000a08000d305fb9882b20800bcf004b0c800e08089d100596880a808959030000288022207ce400b06ee45c00121c5860006001ad200004080472303aba8801e1635cc00860801549025e708028080b98900624080140821ee1000178806a080026907e27c803846a984000a84fcc0004a08069bb0021dc8042082fb63000aa8802442df60005472d1a800107776a8019203eb8c00140507f404cc255b340014,
  0x134fd80030099958001e01c1240084035bdc001e0803533001f78801208055f300ab04803c08023ef03b2f4800a04d6e8004e02fa840068047b4c001208052a50138f880a888ee68002a337ffc0030080015d02446c802a08024cd000aa080460801f6700353480020801147001d50803c155138000c080048100a1c08064082fa4100010880e00815b41002848806a135fcc008005551c000649844800520800b4701fd4c8008044a4400cc01c4fc001208000ad01b0f8803c1000137085d90803a086429100006c800e8ff8a00034080268f01e8b880322f999c001c0800355c50b7480440800d87002e0480f02f8fb40078233cb4024c0804efb000f348114db493c042013def4004002bd4c0080080c91100011c803c09256c00340816d53000b948008174f14001608000891433e8806008064c9000bb8801e4abb54001e,
  0x800e9b00aacc803c080044f736fb480a6349878001a1442a400b2058770004a0c07659000004803c261284003001ef64003c047824002a080037102d0e8802a0804337000784803a080064d4437f0812008019b5009510804a0ec714000601ab30000c0eb1d8005a040d3c006c73792c0096b802e00390080033d0dd0c081fc074568006c0801db70011108006080015b24c89480300803d2100c3fc809c01e93c0128082fcc00ee59da200026080021d0bded4802256dff0000e0858c9d0000ec80b424db44001e2e1b300006077e64008204a7c0004a024c14007e0818b530009d0800a080e2c90054fc8042080002f07f0088032080e83d0001f480b406b2240012321c080082080002508002e307710d0306080097107a2f882d61079ac039013d274000e67e7900010b8af10002a08000590b88fc8032,
  0x88960300002c802a37a6c80060080044f005708800c5bd23000b26cf00c0012084492f000048805006f20801262068b40052080146b012528808c080b0b1001d2081fcd30b18003008054530012488014554420002801d79001222fe4b4044a0817e8b00017880540804e19000890800607e88400100299f4000630f6d8003e0c0de40064080036d427a1c802a0802b3f00264080380a64f0000c08005bf32c2e8802a08003d7009e14806c27bdf4003a0800f9506b9b8810e080179f027bdc800c08a847f000024804208003713487e0803c0811851001878802a0800b1b917724805008010b10bacac80280800a931623e481b22a0140006a081bbb700021c81680802665000924824c08019ab0078e482be27db4800023980fc005208013eb3aaa608008b614f0000c08009efbcad58801c05f58000140800fe9001e0880280800025086e688050080f0d3000158807e,
  0x800a8b010cf4801ed72b58001e0800f9500808c802aa368280054022d500028080044f05b1a08032b5487c002e3f7b6000740924c6300002880182373b80028080035b0090788008093608000c112ed0000a080250700116480300801fd3001bfc802408024cd0d0bfc803c02c2bc001a120938001c0801a2f01dcd0800201ab4c0006040060001c0808fef010b488050080490d018c888004080017b060e408032bfbf84003a080010f0560b880201208d80016080218500a8e480c60800cbb00add080bc080013901e668808209aca40090035a6c026c0802f8300167c803c08041bd000674809a408db0000eaa1d8400f00807beb003484822e083c73700057881f606d41c003e080017b01f1f0800a08011a700599480623a99a8001c080002b08001198a6d81008a03dd3400cc1e1d340012210930001e080623b011c4c800e080085d02db98804e,
  0xb31b8001603e7240018b8c68c001408180130000a480048815ec0054080371b04cf8c8062081c71b0000a081f208107ef004814801e080386f000d408132119b0402ac02db5c02fa0421d0000a080ef2f0053ac8014080089b03299c801c08004e10176dc8036081afdd000330801ebe6254006c0816ba100012c801e08088ed014be0804e1d6ea4004a080128f00be70815a0801f9100144c805a086058000e49937c000a0801e9512a248801208005f3018204801e1c4aa8007a08003010101548016080095f001d2880d808004630141188020334328004208580670000f4800a080035909ba9080782f5020003804c610002e0802309001a048032138df000b25772fc001a266428004c08003a9051cc0800c080061100f468801e025f7400487e20dc003608055b7001410875c08018670118988066076dac002c64f7b4001009f8ac0008,
  0x4e9460001c213558004e08000e5080074b00fb7d0020132d6c00160800427017be080424a9c6402d807686402aa21b9e800fe07de34002809a15c300000c803620fca0007201bf54020a022c98004e080391d000a2c800c6be3bc00b403b634007408025d9000fdc803c080094902f83c8078b79bd400360830b0001004a790002c14eb3800220800dbd1c557c804a0801c4f014cc080c008d4c0002e93d9ec02e837158c01da083057d0000608014141448002a1c620400e4a07fcc00a20813b8b00011880840dcf900042080077302ef0c8016037320002c02d3b8024479ddc0019809f3f00008080000b217f00803429f118005008033a1003968802a052114000608006cd008818800c5d23800016084f0d9000174800820714c001e3826b800582019a80080,
  0x8006a306c3e8802202685c0032055c90002407c4a8009a080013301973481160807b770010b88036267a04019608366490000f0808408061130005b8823c0802ae30465b080ba3c2d8c000c080864006c0795040028080a3790008ac802c701434009403a73400140815be1000f04804808010c109ebcc802808118610043d4803205fef0003003db10002404a93800825c8524000e08bd480010080041b003be8809008000c7080016101ec7900506865b8012c0800a6f001550808e08025b100adf48230426a4c03961b1078000a080556f006b34801e085fc29000198807e080261500836480240806427018ad4807408019931d7dc481d4082fe6900031c802808001a50141e48018037c14001408254f500025480705a8544000812fe24003aa681c80140055e88004e1a8c6c000a080031d2cac78800c0804253000ff0800e0800de7035adc805a,
  0x819b3d001fec802408018a702c64c80060801297013f0880321116a400540f22cc009608007ebcb669080c4088f80d00004881020800a9f3b1714823c0fbdd401e4082c5fd0002ac8050080681100df3c807008000a7080026505742d00020815d49001b40802a0807e41000374820409e7dc002a0805633000cb0802a08004e14366ac800a18fbe800422e5b9400180c8d6c00180804643010ee4803e09deb8002a080e56d00034480b420155400e818851400180a1dd9f00000c818c2deff4009e08006a1028c188006080042d0057c480223193c800240800b1104386083cc050a7801f216cdc400de080018d00a2a8800ed6277c001008018fd014f64800808003350c03bc802a08000ad080019112f099003c0811ccf0007d0804e0803c7100c2d4800c36e2b400a0080059f0220ec80260800a67002c50802208015410013d4808c784b3400b4030344007e03cc10003608038ff001cc48006,
  0x949a00030080006532384080180803f590010308004080bd61001698802408723a90000c080c60515ac00f8080019108006a1014015003c347024000c1a5ea4001c081a1c500021c8306a7bef000c20460fc00a608000e9028b6080301d94c0008a08004d502e284822e01afd001880808e51003d4080300807d75000e20800c080063d004538800c0801741001cf080283b712000e60817e250011a48078d12ec4000662f7f8004c0802db502f28080240550c8003e029a14007e081911700034080540354680016081410d00035480385dadcc005e08006a10c93c0806c08001af080028700ba79001e47c9f403540802531003aec80eca1e8ac00ee200a9000020842a8500017c80ee080179f01dbb080b074e5b000cc0ceb4800480800065028d98802a0806e93019ef480282418fc009c03287400ea080006103172880b40812a6300345080301be130002a,
  0x3175c800744490f0003c0245980024080526d014690800408009fd202158848e0801d9506078480583c1e840068022514001c080187100099c807842570c000208021e5000d008058080093500f870800c08001070111a880020837c4300012480b808002ab008b8c8348080715d0026f4814c0800977125a34801e080addb000320800a1df6dc002c75050c00180825b010005a4801009549c0024093695700003c803e0291e00024081f1ff000548802a74f98c00580800097080017f11463d0032025f70004209a7c3b00001c80c40c69e402f04c62bc0030080617900538480180808c3b00095c80d608380210003188048195438000c08020c3001da080b408014b10e68c8802a21e934001840926c04ca082f6db0006a0803a06f3fc000c0307ec001877e28400060800871001fc88008080059506f3f8803c082ae210004908024d561a800480800293102e08800c,
  0x833115000090800c080e84b0021488008307318003610ea4c001008007610193bc80420800d3d007ab88044081645d000110803a080092b004344805a080089f0a01b88062c901f4008208005d191ab20828e032d54004e08000f102311880aa1cdfa4008e0718c800381305b80078232ec80048082191300011880d608008ad0098048042080e7d7001068802c30e9800018080949f0105508022186ad4005c080051500e2948072095a70011808004090c534080061ebba4010e080063d0b854880260801db300087482aa0800e1700628882400803a15000e888072021bdc000e0811261000128803c080188f00e480800a5c44d4001a0800223a31f18801823c978001e08ded4006608001cf416900801c6c2a4800a40800035080029327d18100f6080223900076481a808004c10304148002dca0c0002403072800167bd104003e08011272854f08130084b059000030803c,
  0x80127d064950805403fe28009608027af02217c804a0853ef90002788034080044f05cf40802408000c1698d1880300800815005598805c0804a5700046080460eb1f40036351c4800e69d1b340324085b39d00003480f62b4768007e04ce8c012cd8d31c002a082745d0004c0801239766400b2080218506bef880060800a7500fa2c80120c22f800203e2238001e0808af500038c8022346a88003638e7dc001207ca8800ae065fac002408059b3000bf480660831511000198803c0803191020bb08012080302302d65480540d3efc002608b8ad1000038801c14b68000480355b000b4085cd2f0000a88002080fe6300265485820859177000080803056c0e0000a483d74003c227f3400267ca3f8000c0a77d0000c48daf804e60802d6100e1d4800a080059f191418801e02c79c000e08004e1aa3c20803408006530ce1d88054,
  0x8000d309ee08816808003f10702d880e608003d1016db480ccacf8940046080889300088880301ac23800307856b80012084ef5500006c802c3dd9ec002881f5dc009808a912100001c80b40853f150000448006080620900273882ac451180021c0b32ca700000880f03e40580012023e94005808006c500218480620976b6700001080406a029000840804c7900b0e880a4080011b867b00806a0801b25019a34800806ebdc0070110214007e08002a1272f40800808071950017f0802208059f300bed4801e08024cd0008d080140f5d8800465669ac001208006bb2ec9f88012088a9b90000cc800c32b37400a8080147138c904805608013ed038920808a080b17f006664806a4bcf180032cc7a9c0270084246700032c83de080b9e70008a8804608d4bc000608cb45500006080980da1100070081240900015080560800be10058dc8004080048b026e14805c0818f95000284800a,
  0x80015102c10083600802a650024c080f00800b571a226081a0080016f060220801c0801d63000d68807408564ad000200803a0800e17013b84802a03a8a8001a08033a300346c80360800a3d06ae6880ea0800265025984809608129c70002c880426e32840004152e8c001ac3dc48003a0800067040cd480060800de7011b68801a083dbd10000748022082c42300006080200361a000b2246e940050080062f1aa8448126046d5001241e490800da5ddc64007007b5c4008c0472f4008a08021970029788010080019908001cf02bc99002c0801021000f70802e0800125017b44856608006d911a328809a01c95c000eadc7e8002208004430f900c8020880a5c003a08010390068a0805a08013af0c3a74801e091ec91000030801e8fabdc0002080833f001e10804e080469d0036a48010080132708c4e4802c8c530400420803085003008802a08006fb00d8a4803448d86c002a7a41980060,
  0x100002f4d190c801802b65c0038311efc0046021180008c08013f3015e48802e0535d400800800d8104fcc4802e08003df004c5081624ae0ec02dc08001b13c3264800e611fc80006024e3c001208292b7000088801662244c006e080008308000951bf76100540306c800cc0800bb7006320804c080fb8f0010c8809c080046312d590802c3e9bb8000aa8c2dc0018080341300630c802cc519a4000c0411c40054027f64020808493010000548374080064d003904806a08000c53a48b080d808006d351b8e0808004dc2001cc25e37800f20800dd312bcd4804608007cf039f18801a070e040028080025f7115c4800806f614002e08029c30240d8801e040794001a42501800360801843002a4c80cc0801b3b14a3148006d53de8001c46ea50001e17817c00b60875889000038804cc97e30003c4666f800aa044ad40172,
  0x903d3300005880481bb3f80078081012f000b0881c808029e3017db880222cba7c00b002a7c4041a080002906f04080ae4e66440006080cd3d0046288016080033d2d1fec8006080201d072c6080de512994003c08005cbbef8fc8012088a78b00004880780804bbf0006a8800e070c6c000c028e94005e0802cef00346880182bef48005c05f3800004d476a800061f169400cc04074c000e03452800c00802a130005f8801004558800780f7788009e2769dc008825fc1403483fe8d4022a0849a3b000268800a22229400900800bcb11370c80022782400012bff1ac004208001d300af18800c08000135cf80080040ac21800265d1684001e3512b0002404ee7800a00800a390d33f8801e0237b4001ea527f00018035040003260cb8c01aed2948003d2080044f00ce048018,
  0x7a912400248f547c0032080013705e09080360801885003be48016080047f16c9988030462e580024059eb0004211826c00500f233c00d6080240b0066c083420fbc1c0020080008306e80c80120872311000058802a78d034000a080235300069080201f8f70007003f330000816fdc0002409beacb00000880189f36c80028080037300a9f880064759740038080017502c9448046080630d0191d08030911fd0003e05cffc01ae34501801e60800ed501109480960803173000b408026080521502f5cc8034027dbc00a80845479000084806e1367e00042ce50ac0024083e4ad00008c801202e930003630694400160803cc7000a0880067340c400486f3c0c0038080028d080035b00e1ad002a06ee88001e067bec000a08040df01768880449e38a0002a080134300a7e48030025c04006a18000079661c880f8,
  0x2a196401140ced7402d402f4e4003608001cf6d9170800c08039ef01876880440d2290004808004a918b00080360830ffb0000ec81140829b9300053c827a08c1dcf000018802c08dd7d700002080662ef004004601dda8009601d0c40036086506f00009080064774bc001e08005150e49a880a4080060d0048a0801008011e700f780800e080775d00145c805825ae14004e04e228000e051b24002e29856000480822951000810804e080067f00b2d48014080821f001964803c080327b024b4480220803fdd04c9b0812208097eb00068c803a0800e8f428ce880260934f403520802753009b28804a080899500064c80a813f57c003c020ce400300800493020ecc816608029ed0007e0804205028c007208005f30a3a28842e578174002a080283f04814880160800b6f033eac80745bcd6c0066080028d047f188034080002f482400800c08003fd007d5880120802d65000cfc8024,
  0xd7bba0003a08001b101bc24805c21a66c008e08acc3f0000a8801208001fd03539480560806727001d68804208195a30003bc81d2080004f077e20803c082fa3b000078802c2da03000240803517076f48805401f7e0007cc720a800f008041bf011a48818c744d5001d40801e7102a168832a0667a4001210ae50000e0bc92c001e0800ddb01d608807c544bc00060269280001a025e7c000c08065ff009ebc801e080332b03c088804208095e300130c80240803bad00286c8006c9bda0007204e88400242d26d400782a7de4000a0e3c1000140802af10013d880fc0801709036c1080d032e290019808000c508003a901710100fe04e11c000a080015b018090801a080521300131c8028080061705d7748038080018d25fafc800a080a243001878807444890000be1ae17c0086068608006408016e500237080180813e1f000180802c080673100083880de,
  0x20d4c02bcc8c8ec0056118550005804ef60001e080139d278a3c802c0a6264001208002ab02fd28802a08146b70029bc805a,
]

theorem S0 : RSFrame.seg 52999807000000 52999807998110 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004141440000011054411504511410010145455415541115555504051555514551454555510151555554555555515555554515555514555514515155554514555555555515555515555555551555555455555515555555555555555554555555551551555555455555555555555555515514515555555555555555555555555555555555555555555555555555555555555555555555515555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999806991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52999807000000 52999808000000 52999807998110 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004141440000011054411504511410010145455415541115555504051555514551454555510151555554555555515555554515555514555514515155554514555555555515555515555555551555555455555515555555555555555554555555551551555555455555555555555555515514515555555555555555555555555555555555555555555555555555555555555555555555515555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999807 * 1000000 ≤ n → n < 52999808 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999807000000 52999806991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999807 <= b) (hhi : b < 52999808) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999807 52999808 RSData.cov b hb hlo hhi
