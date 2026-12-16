-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999970
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:13.426689+00:00
-- url     : https://prove2.me/submissions/98d74a31-1969-4b0a-9ed4-294dd2462be6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999970. Every even n in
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
  0x80389900146c80042ceb84002a08001fd07234880361c90ec002a080160700a0c8802a931404003c9a1214001a42b948000a11c43c0060052f2c00801f7894008408007090053cc805a1c93880324451a20003c080042502bd98823403820003ca081a101000ccc8006824ee000245f78b80090080e0f90009a8800c0583e000480800e7d02bb30800608015110073ec807e2a2e380068080eeab002228800c0800373080048b0064a10004416958000624822c000813a9e4006a0803c6b0224588006080146f000bf4800215ae98001616785c001a08003a10728a8805208024430c996c8048080492b000f24800e62d9680028080e71700196880ce74320c0028088584002c48106c002e0801c550b4a688026087cc4004c265ac40086214388002a080f8b70022cc805a0806ff701dd40804e0e7e9c1616,
  0x368b0006c083be090004b88052180000d6c687c801a08017f30f7d00800c6a29280024c6986000524d59a4005008008ef0f9a24804e66824000420801c1917d7c4806016e4dc000ac4cae800148e2c40004008135af0015c0827010000292ffca0844c081c85b000ba8801608110150003fc80903b313c00140806c6700313c802e08035c3049728800e08026cb00175480960800cb9349f70803c08d843f000058801223653c00c608008e1070a08804e308aec00540812739002cb480461f12c80032039014004c0e42040014090c98b00002c8004080055702d33c800c083391300005480920800d0f0163f0807c08005090104e880c20803f79004acc801608006070156a8806c1c3c5000360806d27001f8c839e07ddf801ba1f449c00f00802b5501091480a4500a1c0240a321040126080c461000c4080042f79d8001402113000066ac5440018,
  0x805d13001290800650837401f2080568900048083844bed78009e080e4f500157c817a08007cf5c80a8804044c6e8003008001c9075dc8802c08004cf1525f080d208105730041e480820800cb3005ef8802408005578bd7608084080170f050c888002169a5c003c8c2da400a6081ad4f00069080263fd6f4010e8ad80800229e1bc400082c44e4005e0eb36800620802285001fe4809408199450003fc81ca424ad801f6080043f0e829c80e4266d0c03420801b651a26e080060800b1b0026c4802007dc44001608010e700a8a880980460b8000608085d500170c8022081091b0023b88008080015138f828800a080147500285c80a808bc2c007207ae50001a03695c000cd339f4000c08006a104a9e48058080003b85c8b4817c080028300e92480c008aabed000034802408002f9069c1c804608029a1007e908018841ec0009c1bebf8001e7a637c000e,
  0x8e8e3d00001c81180fcb7c00e602dd6000900800edb514600829808007370021f0806645de8400182766fc0002081db090005f08018080009508001bb2214a1008211b794010294cc980012277f2c000217fcb001900840b9d00021080141c05580010132738000e3d75dc000a08610e70001f880300806b750043f8815e080004f03c85c80a80801a7b0db7c481fe2df17002f4571b68015c184e7000120801807000dac800409fd88700000c80cc7089cc0002080014b080027703b8a9001c1f281000063478d400cc790344004a42ad6800646fb130000c08010bb26f1a8800e080ff070011248018080bbb1000214808401f6ac002e15df38003c689d9000120a5415b00000c800608003fd2f4c6080260838a4700031c8034092b7bb0000248018058164002402732400540814a29002a9c803c080eea300027c80aa08c66bb0000408028,
  0x313c50002069fcd0014e093f50500000c806206d7f00318083fdc9000200816692067c00f8081548b00088480160800c5b09bf888006080939700159c802084c9ac00120800b1116dba88016080003b0800445075c9d005c080059f13232c81de0800337080055d00f6190186080061100b87480122bf938001e080042d005bec806e082d5e9000ac080789a2910001808005bf084be0806601a38c009a12ace003180357f0002c03a5f801200803cbf052d68802a0801a6900086c8006085f35d00002880120800a57001754802a080016730c50080340800335004c3880ba042b4c003e2d174800520804d8100a50c8006221058000e0a8e740046360ed000120815c400120837c450000a8803e081d0810009c48036243b6000064200a40396081076900077880641f81e000148ff1980028085c935000048807e28eb4c0032071f68005e0b9bd40038,
  0xbe9c40090080079f003d24801805ad94000a271200006608012711e6c8480201b36dc003408018f50008f4802408001b10122dc800c04c5840032082d0c50006288064080062f0a1100801e4bd824001208000b508002bd0203a100d4080568f00d0b8802e08407c500042c801408014b7021284810809f79c061e08003b31db088804808004a300fed8807008040b1000c78808a2d48e400300801d9503a794801e43c09800240efdc0017a08062d50109748042cc0ca800420800061031c148008080b2630005cc801217c0f000700800b990023d08038080011903e240800a080013903f1a4800e080015104bd3080100809829010110802408001a52da3688056080136707d4ec80126ba9c8008808006c500e3e8802c080e6e90004d0805a06f1fc00d80d338400820802e6f00418880800802a01045508803408001e7025e6081020802803008ea480c0080066500daf480540800bdd00ce3480500827ec0082,
  0x80b8a500303c8018080030501308c8074088553700001c83ee035f40024e52829c000461e564002a080003d080004706286900180edee8001e28328400780804f09000a748014080dbc7000634805408078970004648046080103d105b10801aaabe4c002e080023b0366008018080019900bbb0801aa6151c003a0b419800020801e4d0034e480700820aa900008480440800047080026507be6d014e730920007e0800185d31814803e0292d8002808003f505a588808008001cfcb969880362cff2c001c0807685001b9c80240aa22a300000c800e06fcb00006179fb400421e68c002ca080067f01a08484c810718c00a048c87c0026082e3b1000050804608022030da55c805a08009c7034ad080020802f4d0009f4802e153f30000c0f84a8006604d424002649bc400016aad5f40006316338000e0477dc006608041ab001c6081120801dd7006d44814c,
  0x8006ad70185c806c06a20c011608136c90001a082e80804bdf035f3081ea08109990002f48134080049d5c380c801c104a24006641ca3000720801ab112344480ec08001c923f8fc80700418a400242d0f9c005c08001fd0141f4800c08030fd000be48070097f8390000248060080028708002f500a71d007a0800f590323c8801e3e2c24006008079b100064c804c08035b700ff6c806e0801f9d01dba8803641ef840088036fe402520801f390013f8811408000e501d430824029dc90010e1f65e4000e080c8dd001cd8802498ef90008a0800139050c5480b8080219500494480ba0800599014598800c080001108000131d8801000e080006d0376b4801e0800a75001f28802408002b30316a0805a0a445c01a20800251548bc8801a080043f06259c802e1ffd88004a080577d00087480067f8b18001e080327b084db4800c0681bc00a2088866f000020818008021a1002ce0800c0818b930020f8804608027b9005fdc80e4,
  0xcfd1e000ac2c96e8027e0800617c641d4801e048c10006608005e706d0048012080059f07e4a08072af513400ae2b4b6000340801a9302ef68800e080015d0532fc80361005d0002808011fb01b1e0800664e69c003803668c001809cb8c00120893fdd0000d0800a8385540002be24e8000a08052ff0063cc801408b57c0064d1d57c00320800959002830805a08b04e300005c851408072c70002ac804a080321d0017e0802e0b3bbc003008009c700213c801e439a28006c080003d0726f080bc03c998007e869c6c0154084354000e081f00d000808802408ec57f000010801c080443b003ee880422d710400720803335080550802a0955c9b000024801808018430033fc80c2097508006a080221b000bac80b60b95780046087830b0000b4800c028e3c001a267b30001e0800fa10052048066080277700165880180d41b8003a,
  0x8000ef08000f1042471001008002ef00fe1080440801d35050c488004084bc0100018080780800257630ed08066084993300041480ae4f372800fc0803c43002850811c292dc80006080007f07321c80840800a75040bc48138080468104212484de58c1b8017a0210cc00200597040016080109d0022c88020087261d0000b8801c0806c35012ea08014d4c0a8000637af5c006008001b105e384800a15e83800c604d22c0048080006707ddb4801e08005290033c0806e0800abd277ef4800414d32400ce6239c000060814467000334804e091be29000038800c02af80001c03967800200800dfd3e4608801c08ad5002b2080006b0668c4830c080096bc701f4800e10f5c80016058cd4002c0b5cc4003c0800e6b7687f4801808160a90002a4801e087772900007080886f744000020804f25000eec80526fe388004e080014b2f1714802c0977bc00360820e97000178800c,
  0x8001cf00ab6c85d24a5fb8004e080035f09aff480940815f6700012c803e0816ba10022a8804c08002b36bcd60801408001af011e7880340559b0005a2b76f4000c0806bbf009f3c803208c6b6b00002080162eaed400320801877002bf080ea83d064002e1e65a000ce081f5d90001548036080191b0a7c48809a080c3a7001c8c801a3d823000280388e0005608007d3349c0c804e08799310001a8803c08003cb011e60801608037d502556c80500807b770179e4802203d530006008000a75acd508084083febf0004f88032080868700052c81ba080850001a02114c001c4b36540014062a140106a3e3f002a6080fa0700084c81680800f2900732c826601bed800a008000a301cfc8805a6f99cc009e0830af3000118800c02faa000120622b40012097e0800540810e71000df08042cfd2a40016080097768f1008008080009508000c5081071002478a1a8003c,
  0x80003b08000df052a41411c083eb6900006882680802a89007e7880bc080448f002d40803a01b1d4005003140c002829e2e4001e0800eed3fa0208002888e6c001208c4f3f0000288034180e10001208016e5002b5c804a080abdd002ac88004080006b04ed5080545e7778001a082888b00052c80a0080a24700036c80240433d400300800295b9f3c480da0800d7952fc8880ae08048f7001724833c080a6ab00b09c8288080813b0111d480660800dcd01d5a8808203d884003ea506c8000401db2000140800af310cc58806ad925f400606f4f8c017c08062950033f4800ca3b21400e408046d3000adc800a0417a8001e02817c000c080134f00183c800807e00400220c0ab00012080015108005cf01251d006c08059e90141cc80cc08003d700b8a480060803d7b00b310801208044a10008c48024081761d0002c48080080179b0027648016080150508107880321e880c010e08024cb01421880be,
  0xcfe0c0058080d0130001d480b61ce430005806186002180ab7d001e60ff494023a0807cf70013f0807c2a7818000c20ac60000c080403f005b9880480cd698001a0c8b04001c035a24005413fbe400120800c9d065b80804408001c976493880220d308c0060080041b0327cc80020888e8300005080be528dd400361acc880102080040f0997ec80444733e4001849dabc009007ef34004c95472c0096080232908d588808a080008303daac806c08030010792fc803c02f10c003008005090bd9cc802a08010a5001ef0802a0830b630009e4800634b0f00020080012508004b1014411000c0803a1f000818800c160e8000360800a85004a8480d608b34530000a880440801c8b005960808e0800af300aaf48116d3b96800c60801a170027448060ae32e400a6080000b19c800c05402a7c8000808006fd004b6880d0080023b0aaf288234,
  0x8589bd00005c83060727780060025a38005208000611b5cc4801e05a7080014096d700094080001f08000b30b0689003c0800f1700f09080560800853001ae4810003f87c02be08001d30371e8807e0a40f4002008007610049fc801612d080007a087e3c000a127b7800360800985297684800608002950060008074080092500f48880480803db5002a288016063c3c000808002e3234cac8034108264001808030a9020e8c802a538fe0010808011390024f081161838bc02f40800c950021f4805202a0a8000e08059210268c4800a080009d080031d04402900560465dc003c01a054019803011c012c0525140262150318008c08230950001a0809a02700c00060800dbd0073e0802a08018df192c9c800208017c9024598803a0800cfb0b7da4801208001a3213b70803625d724001e080088324cbb880622f392400a0a05e4c0020080c455002ac4800c,
  0x5ae40003c08005bf00be98800c0865b0006246db040042843628005a39bc8400300805077000574801e03fc98002a07fa840046080012519bcd880080a66fed00000880c4520e6000e6b0ff740078761c8c0016080001f08000531be0b900b40845d00020080023b0af3d080160868bcf000144804a0804a8903a8b0802a080da5d0002bc802a093d6e1000038803a080353b00c86482ee01a83800ae081485d00093c84a40804a2300b37c802008002810148c4801c081c4890004bc802608015650f109080280800a31400ce080141a321800169cecf400444fdbac00180270040012030cd0009408006f7010d88800e193384009608007cf4fcd808054080006b023498802e0801051334b6c803208077a70006288120264e78000608127df0008ec801005e8fc00260806449000560804e080062b01714c800a08013ed014eb08018080263f057d8080bc3f68480042,
  0x8000efc25cb08014080024101134881de087ffa900006c804e08006070044708366b8fca401e808092c50009d4801008005db2fce148006290ce800120954cc002003b3bc0054025e44007e080472300532080820a710c003e03c5e00010611a00001a04cb8c000608008c3008840802a08003294be8048048080285d0024ac827408006cd08298c83c008437210001ec807445b0ec00060804705005d8080246540c80012092344002834f8cc001e080044901efd8801a01e99400400800269cad9dc801e080051b643a588084080269b001950807208b1c4000803bffc003008069d30042f4802808048b90199748032022588012008024d9024b788042080e7470010ac80a80201dc00122c4d9000220d068c002c04903c0052c7ffb0000c33b8f8001269120c02782b277c053e08298070000a880300893880024,
  0x80085100c09c8042080010700e490802c484fa8005a080808d0016c4802a0921d0003608042550004ac807833bbc4006a06c84000260806139024164802e0826add0009a8801837a298001a05996c003c0a2fa4007e0800b894603c0800c08004250068c8806c0802bf900c0d0807207940c004e06fdf000dc0337c8001a080019900c1b480820806d2b0037e0805a0801763004ddc80320800b8d0019d884a230c42c000e0802ce10013e8801e99e9740042081f1ff000458803a0812ca300174c801e08001eb0193c8807a05158400a009ea6c00860823383000c3880f008008f5005908802a022b14009608000671ddc88801808088cf013168801232061401aa233cb0007253563c000a922d580006082575d000cfc805414cc9400602277b4001408487450003448034619be400a211b950005a0857dab0000e480060800c833498908060,
  0x80666100169880aa08066310021dc80f00804819006b848006081a96b0001d881ba0801ebb03537c808c3044a4000a0822ced0008e8803e080bd1700022481d808002ef04b4bc8276080006708000830277210132080004908001e70a51a5002a09182e5000018803e08004ff0073948024072a4c002a02fe300024725a680036087cc85000044803c08054d10101a48172145680002008002590800355006d41002e08004c7064bcc802a08079b10021f081880842a8500008081147342b8007c08001f30800449007b6100181aa6900054080040f019458803209656c00b4080296f001ed48160080037302e26c81200738cc0396080016f04245080e409e1fd5000018803208000fb01a98480540800c619f591480420806965006548801007f1580036080609d00f3cc801a541e28001208021c10009dc80660800ae5008a58831c081a1cd0002d080180800059080006104d9a100360801607015a74803e08004452ec408803048db98003c843ce0000a0ddf94003c,
  0x38694001472bce400340803f3d06003c80600800b472fc1fc84ca1d76c802940800f290012d0801c0fd1b8001a26414c001608528dd0000788078104a78005a0800b2300d41c800c080e83700192c801e09e820006e184c0400a0336f0c00143cf374001208024f7002fa8809008005c907629880100800c2f022128800c080006b0c29a0808408059b30002e8803c0805053009a2080320cab14003612ef5000f60807fed003d6c81f0080075704eb4c800c080155f00db0c800208054df029818802227e09400720538800060080050901e9c0854c0bc02801a4080468d0188a0802608021e50a35c480308ced6c0034080de4f00231c801e3d42b00050080007f08001510924d1004e08023e301133c805208000890256b0800c01c788000e187a8c0016031830002c082d529000a188072093284002a054c4000180803c8504657080120800f43184e04800a,
  0xa1e304003a07582805f404b1b00044029458002a0808d230029d4803008010af0753f4814a08001a301b32080120823da1000dac800a081f2f500007880320cdec4009408001b1033a5c80ae08c100001e07bf6c007a0801d891c2e3081320689fc002a185f68004808005d107a63880406108a80020080214f00264880705d9ee800060805fa10050f48042080085fd699c8801a08014d5019dfc810804c7e40036082f480004080065b004c20800295e7ec002e04fec00026a10bcc00e298ec5001ca0801fb50187ac812c0848fc003408057ef000b6482e408142c90037ac806c525d5401f20d202800a0052968001408029d700127080160801e3d0017c480bc4831f400340871ec000c0800067022f448074d1446c0022d2efa0005403415800240804729001b90804408032e9045d888066afdf6c0010,
  0x8163db002c5880cc08007d303b7c080ba0c5ff400bc10ecdc002a172c00015c180000752571883b8080134501b9a8809603899403560dc600005e234e4c0030755bd400080808293000374804608000df4e7ae8801801c8d800020841c1d0000a4801c01f2b4000608005d50da4f080863ce7dc00480801ac9007b94801c08030d10007ec802a08060cd00b17880861c7984001804093c00700805fd501473c801208016d3003528800c02a9f000385fc620003c0814167003098816634aab403bc096919300001c819804e044002808001332db154805008145f30000d4800a080017b0800623014b510120141270015c4bf738003c1f548000200800ec3212140806c741ce8001e08000b3025c1c8006080198106fda0800a0803c35008ba480384dac4c0120347b4c00100ef0040056080020b8d24d0802884c2400008020ff00072,
  0x36b04005c02b97c004cd37304010e0801a2f001e7880140d48f00040080030502a0f0806c09284a700001881f408003f100b5f08526082b54002c0254fc0004080e1f700699c80068d4c38003212eeb400a0080444b0041ac80f01dba040092080040f00d9d0801c2f41680032323c84001e022f1800523f0c3c000e0803a03000908805a17462c0012080011b0284e0801012dbc0002008009c770a300807808000892dbdb08090094085500001080220802e970053f4817608012530064c08174218fd8001cc661e0002a0801e25007bb480ba0800259518538813e0844d41000054803c0800c730017648180095d3c034a08004a95bbc70809002c170006008008a5113290800608000c1080045d0172dd001628cae800660800ae5031464805408005db14f8ec801408617c00160806511001d108002080782b00aa6c80ba09c3f8000408002f537e0f0800c,
  0x841ac0005e08004a9d6d37c80080c148a1000004807608012c106b7d8804a08000170ef0bc802ec1c488001e6c9c9c002a2375b800380ad48910000088016080215b008ebc8030080336b0008f4800e0a4f3000304e8bd000ca0511a4001a080ad4500023880ac01fef00228080009d0a626080b008562a300004080420506fc004e080010d0800445022ea10064080648d00058881e80b19b8037c081683d000630801208001b7a6c7dc803030536400a438648c001e0851673000038805a156a54008408008f5005a448004b038a4000c844eb400441e94e400461203480056056bdc00281eb4fc002c101614007208000df01a2a081240c8478015e080012508001af00c8ed0042080079f03dfb8801c08003b900be20802c070258000c023350004e08002f54bb074802a6004c000f40800c89102168802c1ffe80009c0466580022,
  0x2f9dc003e08002c500c19080280806ee3000420802c0851fc5000058802a02b034001e3a2b68016c0800347020fa0810a2a9824000c080011900f9ac800c08001c90319e4806a08000df056388801e08008cb015f54800c04d694001a0801ca5193300801608043f900119480ae080433701cd2880240822ef50011d0801e29c99400fe0219e80324022df002dc08068630111e8804e04b2fc0018080e46d0015c4806c27ac7c0034082ec6f00075c800c0801feb06a29c80243a8f5400ae08073ab00033080180800757003f00803c0804819033c188096083ddb900005480483803c400180803ca70226d480140868e3f00010c80b808017a502ac54808c0801a21001fb48090080012501c5c4801608e78d70000608018da00d00020080024b166610809408002dd06bec880b006c7a8003008001071820c880820806e0300036c8594dcdd5400443d15ac0004080099b0fcbc48014dcf1b40012,
  0x802f1104ca7c808c3715f40016080a9df000330801e132dbc00060801ebb00b988801a49d71400102a87e4010404d24c01b00846d230000ac80100804d6b00078c801e0800a57001cb0806e0c196400460800e8f0dd9b880146dcfc00004080051b077a18808c08964ed000020802e08006d300a11c800608003fb0dcba8800e12e08c0046080024b00ab3080ea0802581084a14806008000d31b891c8042080080f008d4881c8206d18008c04c81000220802c17004a04816e083ab850002d0800e5c19f4007e0800b294f8058801e0800dd500422c80ac08008f903822c80020801a030010008006077eac004e0a0b8fd000008805208022850d68e481080812d5100315c80da022750002423a63800cc032fb0036cb90db801f0466c380012080b579004584801e0800419008388802a0802f8300a23c806cc52b24003c07364400385ff9d401ea01ffb00072,
  0x80002f1070c0803c930008004808165010008a8803408004196b787080380825caf0000a080900448c00040080b56f000540803e080025100e54c8022859c8000320800f4f0018a481fc082a331000a448050348b740174081be2d00040c80f402462405f40803497000624803e0800e0903977080100d77300044080509f0078b880460800e9b00534c802a080569b00052880020803d9100352c8010060f0c00020819dff0000a08028080818900fff08020259fd00096080007f07c25c80480801297040094800a13bcc00008133750001608aefcb00005480c208001cd05d38080e2581d9c000e080051519a360802a08fb9c00ae080007f03181080300286d00132084143500059c800a082128009008001b704f9f880320800a9301880c801c0802bbd0063248014081ba010005b4804008002510182c4804208001a30096f082481341e0037803a4f0015c08006f746e038804601c32c003c,
  0x67278003608145df0008f48086080ace70001608040692220021823bc10045a0875a930001bc800808013eb002f6c801608032ad055a4080605e2d80002c296948010c0801ab106045080ded890fc004408002a11d810c802a0802f410027e88046080019900984c80060807e010053a0802a08054130008ac800c99f45c0008729124006c0805f35001ba48042033148001808a78bd0000988064080064d1ce150801401db48000c080094d017930800a08002410af71c803602c250006802f6800034081034500034880622a6874047808097390035648008080040f010cfc84c209d9d17000010801603a41c001210de8000360ae21c007402e9e400160800a130e88008072080157f0eacb480260800cfb03247080580824097000d20800e08001a300bd1c80220802443000840805c01fec80022080603701722c8014080232900aafc80cc160b940046080c595000978805c,
  0x27fd8003c080139303363080c00823f63000bd080260803db503073c80a263fdc0022c08017c902caa8801808015370017888008080008904328880360476d400cc13120c00ca607110000c080833f000dc88048020778003c081e9670007b0803003ced0000608011d700a764800203e800000c080184d0043b88006bb9ffc008806c41400140492d4004c080078b118e24803e08005ad00349080340814ea5000108801808070f9009a68801e1a301c0038080a6c1000b84836008001cdb1bef4850ecf741000080802d4d01ee608004080395b0260b880361b28d4021c0f1614000208000611802908048080016f0d92a08006054a3c000434ba2c00120e4408000c094605f0000308080d66af00012062fbc007206ec48003c08266770003b0803440c548002408aa20006c58f578004a0853ba500016c80120acd5000dc,
  0xf6180008a086888100009c803e08561e500019080340803a2b0401b880b408015c5005220803e08051e30002d480280ab5e5100000c80aa0809c2300ad0080060800053038af4805e080ca2500046881080cc16800600987a8001a08003fb040a248072081b227001b70801820b0a000fc29de9801560801a7b011744858c0801cb702436c8038032d6400160c0be800681e80f8001c022d40001e0800eb90085bc80320d02e0002e08000e5bbae7480740800685abcbcc802e30b880008a0d7964006e08017bf18f770818609494c003601a2d80006080041909319480a208012410ee6d8800a080428902529c8018046494007408007131d818480346e8bb4002460126c002008070cf0003d4801c080049d10419c803608002691288988060041058011008062fb000f2881f20801475001424802a174670000a243f9c00ae08001f72149808072080048b13e57c802a,
  0x80018d4031648032080b25b0002d884740803b2101a29080a808001df066740804213930c001008002930059f4801e4926600030157f8000560c34f4004608002830647288006046404004e425520000c0803259002298804e5092d40006080006d033c608060080c4b7000c60803208252770002a4834608001a530681080323ddfbc00348b367400088c5994003a081cc510014a080542edb6800080803e1d0058d8801008018c1047c28802a2648dc0048080f60d0002f480140808a5b00023c80162c0bb0009e514e7c00521fdd90001a08001e700a7e48030107744005403ef5401b008003590800623005c5501aa08000e9080017f030701025608007e1201cfc81b2080091d0110f0802808018eb0454e0807848a890001408001611787d88028103f080012080078d1eb7fc8054080a7290002c4803201f0580004040800005c0802c3507e9c8801e0800373005c6c8046,
  0x6ba44005e081049900010881080800f25003498802a06ab6c00320daf20008a08003a91b472c824a20fd4801080804c07000558800cc33ed0006608016972f387480265cbd18003c080002ba2b200800a08054d101773c804e41c7300072124f740026124ee000780c4090006c0860afd00005880044401f0003e0800373060dcc80a8244bdc0096080623b00d65882820803659000e3c805a9663e0003a080068500435c804412e314007cc8df6c000ec3931001a8080019109c3c081327cbcfc028e08005c91641c0803008030ef0010e0806e370514001608224090009a880ba046674000c08014a10013748036081397b0007208024091c080002080089f055ed480240812f5b003b2c8006080277f0022408004080024b02f7a88048080031300610883aa0802a5f01fc3c80480addf4000c084c60700004c800608035d502d3e080721069fc0070,
  0x804483010a0480302a44f4001e0447480038080042d005048803c08000ef08003cb029a81046608000b50210fc80840800d810d7f0480ce0801b470087708006081016b0026e480280802f2908fa3c80447fa95c0006116060002a080063d05b8ec80224e2fe80054080c97d000120800e081122700356c8010080944b00063c810e080405d007b1883900800b3f02cad880cc081456f0009308014080ca55000688802408072e3000460808412a8e8000608018d90aca148040086c49f00002480ba080e869000138812608000e5080060702a11503440807d3300b7ec807c0832999000414806208001b70e1578802213c29c0038534ddc00120800641ba0490801808008bf5e7140800a081e3d7000354805c080014b0e5e64805406128c0072257fc800f0080055103258881d808040df00b3288062080035bc5842c801008004fd2b04ac800c0815d570004ec806808080ad00f484809004e7c400160c2c4000140c5288002216d70c0038,
  0x800125013e48801803d0c800140800e714ea4f0801003813000300801d35013b308006086ce9f0000248008d0ee44001603cb88001413ee60002e08000c703465c80a8080033b005ed480480f99fc0008bb65a4010608000ad08000e9014f2901800808b0700082884aab30f3401ce42790800a2080993d003d7480f0af2f84001e33127800aa0800b3f001844801e12ba08000c08012b300809080180a916000100805123014ac080743f40a800300800aa9b1ede8800a082663f0004d480740802f110125bc8012080074504a398802e0612cc009608003d104f7d080205aa870005a080259d0b7aac80180802fc3002ad480182d20d400540ef87c001e81624800fc08193a50007a0806c7887580012080152b0017fc80cc4e466c003a08005ad1f7cb881508d86e802780909f75000028803c08041ef031ab0800c029038001c08000e5027240801e,
  0xa3bbd8005e080026b080035b024ad50056a7c1e000ba082f63500014c803a081cbc70001c88008106288001c029430001e08077d50008948066080235300133880443bc66000420802ecd07f9b4802ec4d100001e08068990003fc80b404ba8c00c208042890013a88028082b4950000a88018192f48001808005db01039880260817b5d0001cc80400fd2e4000e080018d00e140801808003a900c3b080283549c0002608006fd002e7c802208ed70006c08009ad07e8b88056031fac028e080c4370090d0862e59483400180801d870795b4806608000e3097f6880260810b61000cc4809a0800dcd0d8bb8804e0801567023064800c080f5c9000c9c809802a3d400183e900c00220803f5f00342080500808021003740800cc68bb80018080085100230880060800dc90aa464802e08002d7049890803c1867f800121872cc0002972070003c0203c8000a08019db0e3db4801e,
  0x801675166f0880fc08004639dcdd0848204153401c857259c003a0c394800780aca2800140844c53000350800a032574001a08009a3084b688004022da0002cacc3d800280800edb004c38805008092d5000188808e093cb40060034314005a0800053080006723d6d90030080006b06a4888002dddefc003a08d81ab0000308056080018501daf48028092f0e900000c80e0080109d0022648060080305500086c802e080006503829880a289eb240060083d3390001ec80240800b2300dd9481320808911003b888066a29f0c00ce0824cef000400801e556384001006d97400966f68e8000e083d4b700004c80de1f64e000540800dc70023388004021e70002a080628300a71c805407ac94009257a030008208009f50f594c85960802cad031e20805408005930043d8808a2fba9c006c406ba400a2648f08000a0802359049074804808000e301fd34800e,
  0x5ac4e0004a0967e5100001c803c080022d998d5c8018080011514d3ec8048890fe400127af8100040082470900093080c6383b8c00180800f6700306c80060835555000438807208008270323c480121c752000920800c77002c0c802e080089b00f660808608008a501532c8004d197cc007e896190010a6385f407fe0cb480001203745c0034083d8af00021c801449e97c00220800d2d0243a8803808003130b8cb8802208045f7005e5c807e08010bb0015188032080026502bc648030080019101ddf4800a08000df03cc0080320852ba30000c4801e3280a0000a082421d0002648066080052f027d8080182c805000360c6d5c007e082f8630004c88074046000001808002e7395c508024080103d0085e880461b6a5c000e0aca20000abe674c003c080026b5bff1480240801db3000b04801e9a3170003c08004a30138a8804408011d70c74b080104565700054,
  0x80026b01f7a0807a08f6fc000a08008ef7107a8801a08000df1233c480220846b6500012080740800c07090f88810608006a301ad54804e023190060e08176f500184c80160800529069dc8800237870400120494e0002e080078d1cb93c8002080ce8f000280803c0802e0305a9888046080a4ef00c8dc8066026df0008c53f038001c041fa0001208020330035c480d2089778000e08074b700102480582729dc006c0800047046f44803c0805e0d024c5480500803ea100073c80340800b9b08c064800e08017f3001f58801829112800040803cc7000ea0804e0800133026a84806c1fd1cc02546c38fc01aab3e75004800b7b90005202505c000608001250708008036021b04000e0803445004aa880040807b550005108012087930f0000b4800808483970004048016080083314f5508030080028344dc9080f0069090003c08003d70ee8d8800601cddc00a41735dc0052,
  0x80003b08006d303fded011a080553d000f9081aa91ca1c040408000590c42a4802a0802ce1000c8080700409e0001a08033a10086cc80420adf215000008809402484000f6080223102ae1c806836f47c005a0805c510011b0803a080006b1479cc81700cbebb5000004802a026318000a080cc8b0001a4800c088385500006c8008080003b0441c480164296c0001e08000c50292bc802608435c70002a8805408007b5d66f30802e08003f1007a1c803208007db54d99080ea080364d0008ec804608aa50001208634910001bc803805560c004609bbb000ae07fc4400c80803f0b050e8483b208098a7000a80833e106e140010ac323c0018083fd0d00006c801e05848800022e177400b20802b4b0010b080c216b7240012971a58001630bd5400120800527004e48800808081430003288004038700003e05a37c006c0800d21015a4c803c080b4b5000a4c81ba080006b0530408030,
  0x800dd56f6f60803020ed400006101bbc0002080067f025f30808409a0b8002a0833ceb0007b483ee081d75f000bb8807a02fbf40198080bf89000c94805408004c10068e4817a0802e0701271880521fdbd40012b86470000808014a1037460800a01ad9c000c2df15c000608018850094c88002075b840040026acc004a0804a6b01c0f0801801fca00118085dbdb000030801a086609b00002c807008002ab0564b48158080095f01621486226314b8001208008f50a605c802a0805c1d0015f0806c081a7470011b88006082347f000084807808004ff00f32481320807d1b001a28815e080147519cdcc800491d88c00200800fa10055b4800a0848a00026088d70300007c80040a3148d00000c80080800a3d050bf48012087a7610000388054080085902e4b0806c081a5e7000208801c0800fad25d760803208fabb9000034808e080009703426080140808b93001bf8803a0255840042226e00004e,
  0x801a8700161480a2080026507e1f880840801c190cf42084b813439000cc08321070000588006278b0c000a06d038004a081874003c080202d0644a48030830d7c003408047710055bc801208018070009c080263e6764005e0801a8906b98880ba08040db050c1c801e668a7800984379780016021a440072133d8800060808dd300975c80a80b65ec01dc08012c100460c801608002f5012d68802c080e4d30005b0802e08028ed0e34cc816a05680000663661e40306c4f9b80192080229f0014b4800473b9fc001e08180af0000c0803608009597cba5c8050080244d000b24802808ea02300006c80a24c6620003c58351800080a3d9bb00000880221ab0ec008c08017770197b4803cb1be340028081832f0002ac8032476fb0004608001675a546c81b8080b2c300130c814208000b5080049301911100300802d3b00d8f0801208001b700a8fc800c080215b1363bc802a,
  0x80013d00ce4080680803ff1000e90801c3d2348002a051e1c00e408004690c98f480240925d4000658c4e8002416f800004823de7000020800593b3420c8022080164500211880380850923000128800432e7d000061aa9840008070214001c0804fbb0004ec80a408018df0028048040080050b0800527002c35000e169898008e06abfc014a0800a750298c886260801073001424802403cfbc01080800ae51af1dc807c08024a1000e04802023d79400100878eff00012c804a0807f39000e68801c080024b080028101200100420615cc000e08010a303a0a0801c080b2f9008e08804a08cd11b0000448030080349101b42480a2080253d018a908004534048002c022f70008e3fd83c00300802e0303dd04803008005c902ed4c805a08015bb2a1200800c0801241413208806c1394d00048adf280000608010a50036e4801816a85c005c0818af70000ac81147477b4001c,
  0xbc9fc800f6080e44900280c811e0f1b30006c8cba28003e04897c001c080341901025480248f139c002c0803cb5000bfc80542ceef4004e44f020001608029230005ac806e36a22800240805ed9002e3080b80803761000c6080983861b0022c100000da89828815e03406c00960836d430007d080900813c2100071081f208003350f24948006960a6000ac0800e091ed908803033db18009c04be70002608017c900442480100800fd90158648072080075135dc608152080d1410041b480e808000970ff234800208007793daa588024080658f0003208070035f4000120801d9f0025bc80544649640012ae72900014080085139a0d8803c6c4790005808000ad0ecb80802a021d5c04340804de1025dcc8270080511701790c804e149948001c1bfff0002c04a6f80030026cc80022a8e22c00f608033cb01b378800e080049301972480a6,
  0x800abd1e175080460ac814500000c80120832f2f0001e0800e081cf5d0005fc8024082d8d700008c800402631c002c0800a610c64cc80040870e490000e4802a81e640003853ca50001c08063f500f048802a6453840018080a691001104810a0f5f000022049efc00720238f8000e0800fef52e73c80460801d210038708042035364009015969c005a0851b9f0002e880f2c7810400ea08dd30f000020803c033c58004608000ef67c6748006080048109e37080e40212b8000801f1a8001c08029ed00fc00814c28b60801180800035080006d14f209003c0800c95029040802087c9800006048c64000a080529d000a2080320801aff000efc804608019a3001e30809c17c1d8004e0b05d4025e080ddcf0002a080604201e0002c39bfc8009a080485901e2048020080009504696c8024080303b005a148046080491f000780815c6a7538023a080033501c3ec806e,
  0x1b72b000300800d7925c1508028080085d0ba540806208164a70000ac800a080008908001c9035c59000204aac4000404101c002408001f707254c800c0801a2d1beeec801e08000ad093fc0808a1282d4003c104dfc00620800727087bf0804215862c00609a6ec4002a081d8610008c8802e08061910286bc802a0800d3f009a38808a080050301056c82fac062a000f879ebb0002808f28bb0000608002042e3c002207f2780060080015b016b48826a21df140164080009708002a50298fd00ee080a97f0020a0800632400c00860805a5b01b2088024080599900ad8080180800445206210804e3871c40016158778001e080189d0759e4802a0800581005c288008d0ec980066080448300394c8006080044902c0b08030024a1000180800137158080806a080205116e29481502c1abc0024080000d08000831362e50014045a4c00180802f5700055481c208db4802580801c4f002a688594,
  0xd13f44005a0a98f80054097b549000010801c21ffa8000c02f2e0010a08017b307caec832e083f797000090801408001af080023306af890004081815100150080420800e953f55ec8012995ec80050033a58000a0807d3b000804802a319ad0001808011a7051d2080660800281009c5480442e69c400f601cf600100080037304b9608054080c623003df880a8101e3800080806a2b020cd880340813115000b10806008065f30024f0802c080602f01d6a880060ab394002208004a93e5068801e08005933518ac80500797bc00102807dc0018024e4c003e04c0a00012124aa400640801e49000ef4806e1b5ea800465aea84007a0801bef005878828e0803cf100103c8028026544003c080346300a374802a08062db00c8a0804e080becf0002ac803212c520002203f6fc002a080163d26e1b880ae0cc42c001e3f63f0008c08084770018e88414,
  0x81534d00062c8012080a0df00c46080420bd58c007c068a0c00060811f0b0004c8802608058d300045480a0082b7ab0001d480447921c4001e2402480022080692f003bdc802c05363c000c08c44c000a0800a75028140808c0800251461608808208000a714e344806810387c00fa93a560004a718bdc018608388db00004084c6092574f00003c803c03f5ac008604007001300f45f0002a080052948eff480120800cf706eaa8803e0b97bc001e088aa490000a08054080039700fd5880280ead98001808033830292088014096e93d00001080460ab1740036cdfd5800260802d4300a0dc81300800fb5278e5c80720802f51001128800604ded4006808001cf03af9c800405b494003e0800cfb017e48809cbc8270015c153bf8029a3588a4012a0800a57002790803e06929c000408001f302cacc803e267cd000409f78900092,
  0x7563a8000208cf8c000c08abb6300001c802e081981900012080ec08b14800420806e930046b480041562f400b0080009710bc4c8034080311909f1a4806e28e9b801420aceffd00000c82ae045f880084080e6570001f0805a080e23d001804805208008050075788198080475100e8c880200801145095ed880ee7435440020080bcb7000bd4805a1814780010080019108003c70217c9001ebdb3ac013853256c009e08007f70adc508126080107b048584806408027d1001254800e073ee00028086380f000150802a08000e503d37480020801085003c38800a69e5a4002a08bb87f0000908062078cd4003a32c508003e112f1c016801a4a403ee0800101080025109acb100c008014e702a210802a080042703e6948006085fcfb000270801a085471900016c80600b3ca4002208032cf06d00880140950d310000108046bf1dd400e436471c011432a4a402520861d290001b08026,
  0x773dc0032080d71500061080fa08000a704b5ac804e021660005c6fe0380046021d8c000608083e90015308042080015b02b014801e08077ef0061b0809605ad14004444770c003c09d698100001c801208011c50175c08022099a99900002480d26f07c8012ca85a00001e08001f326313c80b0080058fce9f8c810808002cf00592c80544438cc00040801039034af480660804253038a7880083d55c800be30000038f80bc80a808052c702691c81100802a5501240480845d29e400060e544800045646c0006008000fb0186008138073a1000085cfa8001440eb1f800a0080172700286884140b93100194127918001c080023303ac50802001a7100012083afc100067c8016088de7500006080564d4ab4003408043f10092f480ea080017f08002650809e9010404e730005808002b3161a00804e080070900bc348002080238f0772a080b40efb480010,
  0x1bf060010a01e10c0010a111440300c3c53403200802b6900893c801e01d570002e0826db900009c800620248800746ce12000580240f0001e080fceb0003cc8006020ce8003c3af1700026cb9e4c0006842078008e08039fb01ece4809e080063d81f64080dc05f7780074155120003008026ad000ec080580800751028f5080980850b3d0001a0808adb1a8c00ea0818eb70004b880221024d40006080d7a10002288038080042ddd6e1880ca08007c902eddc8042086129d00006080481d187000ae0c1e9c0038080011908006df0111ad007608001a300a54883fe0800d851122f4819828ee74001008000470845ac806c24ea24001e0800d2d001308803c0805e73009480804208001cd28c9ec80180f0cb40012da99b800e6080a2d100260c800a6b758800080ac6f45000008809c080028709d880803658a7f40034080a4d1000dd4800c,
  0x450e8002808005c9006fa882d20803571001bbc84ec08000971cc3fc80280800443708f3c80301f8924000e0802831002fe0801e08c34eb00002c801032dbac0006400de80024100000d180001729667140481a7ba0001208004e108005150093e5000c08003b300422480240da40c005a115fc8005610e70c00180801ad5001d0c802a076ef8001c08002a50ca680809608098e301014c805670fca80010242fe800620820fdb0007ac800408003770479f4803c0a2744003e081c6df0006e8803608016db01cfdc8748080010103cf0c81160819cb1000460801e8e4374001c17d1ec002c0805341001754807008058c7000864801804cf7400480857e870000b4801808020ff00105c80080852c4003c01b4e4002e05fa600096080240500354c81140821de7000c9c800e0792100046080702700153c80380db604008a02d76000160801dd70237b4802c0800b3f01460c805e,
  0x80158301875c82c4084416100003c806e080049324c2f080360800407098b5480061f51580012081b0a10006c4801882e8140006080d20d0001288082aa6034018808001bb0080d4819e03e0d8012c02c4b0019808005575981e0802808002bd08005bf00fb710048d999800006080d559003f0c804e080067f002fb8802c336c80001601c71c000e2a56d8001008093c70057788026081caf9000d6480a60850531000180805008000a3022fa0804616f824000608035ef0008b8804a04eac4000a02dba000d808000e50800239014851031e03b70c022408010391b3ab48040080e29d0008dc80500adcfc004008bfebd000024800608002410afd4080140820c63000518800408012df391fb08024080030119a088808a1ee004001a19e800002e080076104de8c8038080ab010003d4807608012bf001878800c8ecbf00014080f7eb000208801808096350003388018080116927731880540803fd30047008204,
  0x245fc0330080025905adc48016080009d08005650204910008746d80002e08022bd0028448012080049d0cf60080381ee4b0020a12992c00e8081693f002e14801a0817177000e7880700800c2558ac28801485589000480803bad004820804245e6bc006437a55c001eb157780056bc60b400a03d6e3c001a080082926c8e8801c0804e9100a200802a080151f0035348096613c800018080103901a0d08038081bbb7000fa08220080356f001ce08240080215f00852080540800b510022088044249bb0002a0808c6f00d9c4801005cdb40026080413b00b710802a0805fd5003a0c817201c36801fe08000f1080013907e8c5007a08004eb044b4880969be4cc001e08002575317608010817f80002a4b164400840803aa5043c2c812c0801c8b0140f4802608013eb033680800c082b4a70000f8804602502c0002044cf800466b0034004208009050322088008080023301d4f88022,
  0x4d2c40012080144d2d4b9881180825fe50006a8802a08000e54de3ec8014080044f0202c4802a0226d8000a2d1f14000c080485b0004bc803c3b7564001e08018a7001398801a0dbac400120802fcf0190d080100801c811ae8f0806e033ea4003a2d8fa0003e080307d024d3c80640800b99132684808c08002e70745e4808a377ab000780801511004180801208081b300035c801e08000df08004a9028d21003008bcc0005e6afa4c03d2080280700ee2081c408003cb006cc8810c080089b0585c081680800097070cb0804a033de400360403900028080269b04cf2080b608029ab00759480ac0800829016cd4800c13d9c4000808349930003c4802e06c678006e08121eb0001fc80608642ec0012080039740ba1880060810499001fdc813808021f1001f04803408242e90002ac800c080057745cf84800e0808095004b80804203289c00821ddf18005405c1300092080686b00cb6c8288,
  0x80363b009b44803c0802b3d0a306c80cc413bfc003008001010104b480760c0318000208002090feefc807679f008001e0919795000024800cc2b17c0086080397900087880426b0d8c00460800907095178803008005934853e88234080037700c36083e645dd8c02aa08000651f0f8080080800d8b001310801e129b5c000c080179f1ba3f4802a08aaa9d0000688018085f88001e0c7e9400cc81bda40016080393d001ff8807808cd31f0000188006133e54002a0800bfb096588802408018b900480080200801c4503cdc0809a0800d2b70d0f480260804d0f0005c0802808000c508005150199510078081ea0d000300804461efb80046082d3410007bc800802465c006a081de21000978801407f220002203083400a41df33c0052080446502103080500801bd7002b908222080088305a2bc8508277a1c00960801a3f04ca10803c0802c0f001c68801808188c5002478800c59d6f00092,
  0x2c2cc00721cfaf80054a7f6900360080038b015d908454052b48000c9a6b30001a0800f6b11b1cc802a080195b0020f8801601b63c0014080041b004384802a08000a7080010701e5e1001c7b24a8006001db08000208009e3353914802208810ef000120803608a47400b6ac9c4800940801a11020820814c1875680012025eac0022080a80b007560802008000fb01eee080583468f0001e0819d2900069c802a229c20006804715000540822481000778801c080047f009c9080080393200046081a0830000cc8036080417703703880bc08001cf027fb0813e27a64c037071b5b400a40805d050010fc8060080028d080033d01fe45000c0805713029af480ac87d77c002a4c04b800120820b91000114801e080129700aae88012080cce90021848032296620003c12a868005e080156700e54480380892c4001c094dc2500000c80140800779002444803c,
  0x1aac3c0012080062b21eee080120800d4f001d348006080625f0041d08014080006706a0488010282eb8003e080279501d414811408002870333f4805e0d77d800a80e82d8008c0802cef0091a080a8141d300010080042d102f9080803ead100250081435d000ed0803808021b5018ce08186080038b26b72c80781c6934002209f960003208022630027a48274b4a11c005a4cbea00002359e1c001028aeec006c047f340032428c800010080d32b001e6080360eb46400500825807000cdc80188af01c003a95aab0036e0800ef9000f3482f2080206500e6d08078072f0000b6083a43900005c80420801f6700e0b0802a13cd14003c0800fb3001f1c802a33659000fa031ee40008567664005208007d3002cb880147490600004081d1430001c8804206f35400420384f0000c0827b51000b58818c06e1600002,
  0x800a6f00546c824e080058f12221082ac08004630d1c388016080017b6b2614800c6438b4000205b610007cacbcd80074096130006c08051a10028b8800a08066cd0003248174111c540026093c9ed0000108010272970007e08047b100327c80424a4390007208004a90048b48032080ea6d0007d8806c08057d30002b080dc0803bb7003eb8802436c3300042080015103222c80120b5ff8002408003a1962100805c790ce801da07729c01200800e2f0206b483f0082edff00006480220800a1f0029108024c800280008080009712b64880289ad118003c08005cb131e508018084c23b000060801408011c50bc918801608968bf000084803c0818dcf0000fc803c0aaeaa100000c803602c070003c08dd9ef000018811008009ef00f93880b41964f000040800e5960d87880380800823014708808e08001f70baeac801e083844700006081641de35804d40807f79007930803a028d64003c,
  0x80045d019d4880400802309082638802608173b100236c800a248748000c0804b65000c0080320808a0b002b2480780258340058080229101cc44801e043d40008c080066503e098801650d93c0042080510d00f9d8802c845ba0001094638000ae0804dfb000e04801208025e1019200808a08002510e3f1c800208b95800b40800b7b4cf580800a2b73f400ce0c0e30000409518130000188030c9817800360a1604019404931c03300800e6b001d8c814e08001cf0104888006080262900143480363e3ca000680804c67021c10805a958b44003c08005091008ac80dc08018e51d1174815208018eb014ca8804e081f9510014bc80a2080468b017188815c431590000a0800241080040f01e3550018644334001408007e1006a9480e808225b900023480180801915009e94800ca44174009601f2c0000c21a1280032080121f147bec80280801b4f0049a4803e3619180046,
  0x80007f04b30c803e043570013608357a10002dc8032c7eb8000600869c6b000040818a08222c1000c0c805a08000c7080033b01a8c9034e080bb5b0022d4801e55f92003bc0b1758000608100fd00490c801e965960001e080050b05f4c4800a0802b8d0bed708072c06ccc001e17e290000e087e5690000ec8006080052700fb08802406ba800094029f58000e08235610000c4803a080013908002a508f2c900180c922800e408032f30660f08026080b0ed000ba4804e2f8448002e08639cb00002480749845cc002208008efcc396080080808ab30010308012095776b0000148030162d24001018c08400360800fd102e5c080b0041420004c08008e113828880180801aad0f1a28807808004630059e88050080009508000e50f8c09003c08023330e43d0800a0800773233c4c80182a2e74002403d95c0080bb1ac400f00328cc06f0500ccc000a0831a4b0004508032080a3490005fc802a,
  0x804291002cd8805809c4969000018806008036f70072a88038080844f000a78800a08008dd0a4574808a0800119014250807408003c700c208805e080006106263481b208073bd009598803a080047f039e04800c10000a308cf0480262ff030000c080be8b0005f8800a14d65401b0080037103dd9481ee08004b111cde88048080040725a8788406080024108009ad00693d00ae1efdb0000808003fd0738a080760800827002a6c8048080eb0700081c80420802d65015ba08042081548b002e5c8008080035f0ad41480060802a4f00068080a008003291ead40802c59d3b800061ccdcc006a080177b172998801a0800b5d00247c8018080273500254c800608402c50003e8802808002ef08006070075a90002b79b9c00460805a110044b8804402891000cc0aaf313000008807801a1b800d00801f1b038e08805a0b28e4007a0800419013220802208069650006fc80540894ca300002480920809815000dd08052dcbdec00120800d79846fa880b41120e0002a,
  0x1be5bc00360805beb0004088042080138103498c803c0800cf7001f44803c020dcc00840890a0300003c80200cf2e4003c080319f0014cc8030173dec002a0801a7b000890801c0800329cc67f8800c0800191011400805ab38f7400420805585015b88805a0801e71087dbc80ae08029c3003498802a080076d002b4480e488767c0222826ea801dc0801237000ee081a23bb2b400140dd744000a3322e0008483881800180802851000648810e0800c2500789c812e080551b0050f081480884fd300006080140954b8001e0800c0b01f49c800c57e7d4002a53b850001e239b6c0070080ad3f0002f4808c1bd5740012080aa39001d488094080023b080024b03a2f10084019ea8006e0800d4f01c96480ee01e4b000260807d8d0050ec80161b37f801b808014330275d880a202e4840292b0ec8000361488fc00a408000f108738c80100aa52c001a,
  0x804067000fd4802a0a4d98700001080580cd4400024027558000e04934c0052a229580006086cb5700003c80ae087895f00009082e2087242100014483f0080021d026034803208000c708001670d90a9002a08006ad007604808208011a700a35080a29bf3c40072433638002a080015b06f0cc806604ba680050020a2800484afbb800100900d8000e18690400064f0ab00040080430f037770800e08024790b54ec806a1e96c00060080045dae3a8080e60803fcd0137cc801e08004c70084f8805401db30003608afa3b00005c8090080062b056f9c80160800d8100bef88054080033508004fd00abf10002080bfe3007d8c80b404e5fc044a245bf00372047e3c002a08206fb0005a880160802e6f0a18a4801a080051b003638802a8ca78400121e8020003a0802581000abc802c08020fb00703480d0080015d00d2b4807a0800b89014900801c0803bd1003e58800c0845ddb0003308006,
  0x15f5ac002c9d33cc000c57ddfc002208033eb0903d8809e08002510800517008865016808010fd0142cc843e1c58f002b80b21e000900d568000220800577134274800608018b30ac65080200812f8300131080d60c9ce400240f9eac006e08045410006e0800a08390d300012c805405ecd4001a081402f000d708016a5420c006045d17c001a139b700058466620002a08086750002ac80785576c40006078c300026080594d002894801813f2ac00be080224f03d78880440804d2900b950800408026c3024f788086080854f00190c87bc080a693001b8c80242878c4002208ea88004a080041900d184801e080135d000c88801e18d5a400480801e890020d4805408046e5000464809a08016b5055800801e9aa2d4000208ae1d30000408004080083f47e548804a055e14001c031bb4000e080163d0e627080220298d400841ba6d40020,
  0xc96e3c003a7f5b28008c0800305029ba080280ee05000a20801229005d54807485663c0030043b640042063e00003a08004e12b8abc800608000c7030180802008021e9001f4080040800043080059f0529090018080349701fa28804802bcc800480807105004638803068cdd8005c08000e990217082e60801ac90029ac81e60800b930014288480080650b01438880140800e4b003730802e05f48400185fc5ec00300800a7f049b24803c08016ed0041dc800e093dd5900001080cc190ec8001e3261340024080078d0410bc8058080084101238480bc0459ac0016080030108003a900a2610008080bd17002cb08034080009508001f302b309002608069c10071d48012151bc8009002682800244cde1000540800607002a988012080022d016274801c02139c006e8d4f90000a08000b508003290cdbe500540801c8d0c4d34804e080154109715880080804c55003c08804808003d705633880820f8e440054,
  0x84c6ab000108803008004cd01c5488002364cfc00ca080358d006e10806e5f63b4001c08001eb745f5c80560857c7d0002908010080124743875080a4086c8cf00006880340d6ce0007837a370004e03b9dc003e11e478001c0aa5e0004a080023908002d700aa9d0012082be6d00011880341c3440001208098bf00d3a4803e0e08600052080e76b00536480f8073ffc017a117cb802880804fff00051880d8082413d000158836c0c80000048080067f01a990801c080095900bdd88036080063d3de53480a8080ae8f008424801429f16400100bf01c0054a660a400240802ccf01c074804a3cddf00048081d71f0016608022082672b0002ac80060800cf7013e9080080800ae500b6c0802408364800040800409003f90801e080080501374c804e0f2aa80078080003d08001010b7319000c0b0fd001b80db3a000e408004a903a4f8800c0800469007ac08010085620001a,
  0x2b8204005a2d2e38000c0801381004ec0805a05f94c004a1f4d58002e34eaa40030080399b000fcc80142c366c002a08003a9058fc080280800493b08fb0801460f1a800400643c8000802e448004e080f13d004b148102080169707cb98821c08002ef81442081e009133d70000208126addfdc000c0fc7fc001c08000535a795c801408acbc0046d57530005a115d04002402828400066cfd08001e080009712c2c48006158100003601adcc008a080360501ea8080423a413c00241d0784003c0800e0900b9c480240808405000a8c80300d511400020789b000040842fb90000d8801e083397700015c8168080072701d63480300f11f4000c0800dab0058bc80c632bf380006019e84005c0801f390bfc5c80280203dc0002080cd49000ce0803c082c68f0000f880fc3b995004f0080281f008f108234,
  0x2337c00d419b784017208064c9000960806686e37400200800c3179da64801c080010f02e044801a0a574800b4082a7630002c0807c081d1770008888026316654001e0800fb50035c082b004d9a002b80801a03040ad080780cf00000080810e2b004b1080300805ddd000910800c2714c8002808004bd00ee3880140800a6f02230080e4048008012a08ed949000054802a0808eff000690825a93724c002821ec1c00020213c8003c08041b700293080180804451014120800c080033b00b1588052080371b044a9c803c08005cb078f9c80020802969007628806a0863d5100012c805c764bcc00c40f545400360692e80044080c4bb001ea08018087c7930000d084ae080c1e700017480480ac566700000c81dcb6b1740234080067f0d1d5c804c01aff4001205bb18003208003b903cd54802e080003b08001b107fb19004e08009e3014b748008080241900a0b480180805a670092bc8040,
  0x8eb79300006c8090089d5310000fc807a0802f090064b8809a02e2e40002080327b089cb080a8395680009a0223ec024c08717830000b48224081c4930000c4801814ce8400d20872b9f00005880160800eef0ac0ec801a84c358005408108ad0008f0805e08052e50005348036202e1800b012555800420800095065ee480360802753000c688022087aa4300011480b00807baf000dc480220800095040cb0807a080024127c91c80424e4198001c08011a10b7a808002d2a67c00a028ab2c003e08012b5000d4080d20801bf7043384807608004e1063c9081400800949029b3081b0080358f005dd0802830ab00002a589ca4016208001f708003fb00d939000c0644100350037030004c08bbed70000188038164d880022080092b01323c801808004090d2f6c82520804505035af0803208000830800287054a6500280800c0704a58c80200805315001934801e092786d0000208006ca7e84005e03faf80036,
  0x6f700001003a56000900813b8b00084080020744c4002419ee5c005a08029a10ac940801c092c580006080010f03e934807e034f8000f018e52000080800101080040f02de9100360800d210508b480480920c1300001c82080802a65000cfc824c08023d500699c802608002770ce0e0800c088228004e67cf3c0018080013908004d50251cd00220ecaa8005a25fc2c001403800c000a380a48000e0814ccf000134801e15a0f0010e0826f870004cc80be080004908003c703196901a60800d3f01cfc4805408321fb00004c813c080a6490042b482400809deb000c6c8012031ae8002c138d10006a93ff0c00b6b6ca1000cc08007cd112d9880280800679016428803843311800b2025e0c00b6d11b68003a08004c700f1bc800c080082900290480020800067080011564b17900660b473c005e4295d0007a08092150094fc804e0b35a000401c1b200042,
  0x46d18003c0a5bf0003a493b9c00d408012bf002584815a081e0a90001e0833c18709800d8206dd8004e20d4d4004e04bf000062087f69900003480a206f38800d208029d700701c80841f838c003c04d344002ed5bc28000c021660000208003fb376184802a4a975800220801e0100f414803e08090070001b8802a05982400127954f000364e746c001208059750002c0803002846000120800ddb044a7480dc02d2640002d67900003c1e4448000a19f26c004e65d0a800a40802b4f00af30800c0801e6d0027988006948acc007c080c613001aac8060916e3c006e08049d301a2e880b802431800f80db1a8003008009430039088040025ea80164339370007203e1c4012a59f058027e08005d54ebf9c80dc08007f701019480720800097037800806c78eb680014,
  0x80026b038298802c080146f058130803a4b11c400de08003a104fbc080e60806a6900356c801208009ef502cf0801c08003970057a8805c3059600024080619d004e5880240812931000130801c8853780038080017f0174c88016080003d080047f06f415010824fc2400fe1f8f5001aa0801e07086c6c80040a5bc40096080127d3fe958802a08009e3007cec80aeaa7978003208005170165f4818c082a8b30002e48030ab41ec04800800f5b001144804008085630038c480743071a400180800a750618048010080edf7000654804405f9d400220800e5900226880421c3494000c0800425080042700362500489d3dc4002a08008db3890e88038097a68000a0801a5100b4b48030080244300f504805a0803f7d057fc08054065868002608000bf02191c803488835401280819f6d0000f4816e0800ec3017b58805e083cc4012e07d6e0005808001bb00c0f080fc15b9b8001402c3300054,
  0x802d3b003da480300800191037494802a08c3e8000c0807f33000db08012082c99f0001a4800c08116dd00033c800608002cf078af8803e0802881000794803a08b75ef000048803855fb9800720833b230000c483c41950fc00660800503445e9080fe1ca6a4001e083d60100005880d69da43c005a080fd85000a988044080155f0d039081f608009250d52048060088ef4b0000e4811c082085d00013480e20a3c9800420801981000cb48014080a079000a348072081bdc10005f88034080648d00f0f0804a069c7c00405cc94c000e082e9a900062080642cd1f8004418a6f00004517008001e11a264000e32b0f0003c1e06f8001808318800820453fc003208066eb0007a0813c08356d10001c88162a703c400da14a5f001e008003fd15fc70807008001b7ac28708320044ab000a2085840900003480040809c5f000e1c8050087dca500011c8040093c3c100000c804e,
  0x8031ed027d04801808000e3080018501508d0022080061750e860801ad95a2400183ab6a4005208083650100088062080373f00079c802e031ed8001e0800eed005874800208013070010b8803c080010f00de80804e080dc610001e4810608030bf090fd88294080002f0800119060db102a804f2e000ee080085303ce6480660800709017958800c08d69f9000060807408003010076788018080396b038a08803c10f490002812d8c00038119650000a08006074bc9fc816e0809e5300f4e080360807f13003324807409d1c5500001c80d81215c4011208003351405f880422d4434000e080078b03d98880100802cdb050898803c2a3000001e08003f508005ad0062ad003e0815e5100023880060800c9d01454c800c080bb6d000c94802a0806713000310806c02dfc8006c3944e00142080018d1293b48554843efc0004081ce61000084802c080259f01358c805a080038b010c6080060800971001c6c801808001af01c5bc803c8ffb6c0058,
  0x8001e7016d58805608023590d5b9c803008013bb16354c802471c674004208007799e2000819008573ef0001e0806c0821d010000a8802a2840c400027f8710003c283268001208001b1181bf4819808013f333a3dc81620810ae900556084ce083c0670002848042041b00002e0441b40012080020902a780800cce311800180e2ea8002c080158f0883a0800c5f4e1800100801ad5006c488002080bae30064548058bd9ad4006ca7fcac001a08007f71ef5f881d40801af3009dc080280800737109950805a08058ff004b0c801203b4480014080f877002030803c1a6288001608060d9000a5c80d2087d74f00004880480805243003be8802408002cf0089d0801219fe3c000e097850001684d0bc00720800295026b8080181580d000da08000fb03562480960804c3300299081c60801633001704821c081a75b0004448162080020b01b43880980b033800340cc630003e,
  0x8107d1000ad4803e1319380036080622700298c813208051c10086d881ae0800a9302d12c803606c420005608121d900116c809ac93a80004eaaa7d400a20801d530056a08252080aa83006dd4829a080883d0001f8804a0293440016242a480002080ac450002148006042e1800240800af1027050801205e78c0010080243d00264c80365fb5000006021b94007e0bee18000e02951c00ae0b2880003c080100f014cc8800c08007e1040e1080643b596800da083a19900040c802a080480100c6a084480d9e90019e79a514003070adfc003e08011f5139d08805409568c90000108024048d88005a028cf4005ed024980036200ff401021514b8000e08045c702349480061f6580000c0860ab100003880460800043062e8c81a00812a850018948088080213500261c801a0802fed000668803402ae7000060801003001b548006,
  0x877080002023984003c3cf7c4001c40e78c003237f0a0006610819c00ac08001cd00a4f48510080da71000ec480a80ac1f4002c5f78cc00120800be90153b0801c0329e8000e68f7ec0076055050000809e8c000060c656c001e082790b000ea88082128c640008085d3350002d480120800e1d001cc0804008066c5010ec080ea08068450014948006080562300daa08006080b0fb001e3c81200f80940068d288e400160807e430003a8803808005773fa1d88078080002f11979880820804ac300740481b60803e410094f8879a021b8c0010080006708002950bc73d000808086c3002284804008162ef00051c80140809c2f004a84802a08019490021888024028fa0004608007cd04d2ec801e5eef480012080259d01605c802c05b064001c99e5bc000c08001256d34ac807e0319b0004a1c2c4c00060800377006370807e284ecc0040,
  0x80501d0018b4801a1523e0003008516470002c08016080002908000bfc4e4ed005402ff7c001a180ad800280801ca300b1a8808603de94000a0449e80074054e2000180873ceb000070800681e8f40012080492b0017808066036ed4003602e82800060800abd01c3f4801c080cfb500045c806808f92c000a0800dc70040e08008813df00058080014b61a16080420805e49003d5c800e0812faf0001c08060080b8c7002c00805a06272c0010080004705337c8044080074b0154c480346b259c01ee08121570003a0846e0802c590006d48180081afbf000ac4801608db9490000488024044070000e049ae400b8ddb61401dc16b44c00543d5164000606c1b800280806f1700d248806c080c9410001508050081fc9700043080160262d4004e1001280024147540000608035e702778c803255a2f0002808001b705fe80801e222b340006,
  0x8d747300001483900d450c001c2cfd6c00b4200ea40008901304012403a3a400620913e930000108004092e69b000018800c023010002c08003df3b75c8807008415cf0001688018091ea39000018801e01b384005679978000b4bf31c8000a080089f25e84c8002438e000028084010b000150804803e6a000120800709011cdc84a68ad430015c32ef880016347454002412cf540066080cd250034088018024ac800e6ba37ac00120801e250261b8802804b19800020802615003e2c803c03080c0012080a0f100035880660800b7b009ba48012a4f638006a085bd5900008480fc54c84c001e3800003d08130801208e872100002480180801b590581f480d40801d411b2b84800a8501a0007408000350bce58800408009ef01cfb080180871c390001808128085a3000c44421b806601c951801c80210780042,
  0x80132d007a6480ba0802da9000798803274d854006a080067f01230080ae0a0cb1500000c803ebd7ec800780800ceb00dd18801e589abc008212c8e8000c1100a0001a080028d080033701c605001899d474000a0820dc50006488074b1ef80003c0801b7f00b4e880845800002d38fe2c2ce901b0c01b8029bb401360804e0b00b4d8800242b224002865cfac007a080eee10016c0800a08016c31c599c80080803835026944804e0802b33039380800c084bee1000398802a082519f00007c80ac08220810000fc820608000710800119020c91002a2f168c006c08018550124c481ce081fff70000f880041ecae0000607a5740018044e740060080142f00381c80a8080da1500024c8042392df000144780e8007808528800240802a97000fb083be08006850032c4801e01ae68006214cd6400220802c170014d0801a0eaf4c0012080fef300017880229081b40044,
  0x6300b40054050fc400a824db3c001206981001440c7908006c3070500018081b3890004e0801a08018d903bbb4800a92fbf80054185eb0001a0ab61c00ca0603a8009208002d76665e481ba10851001d60532dc003008013ed006ba4803c080283f00556c80524d7df8018e0b9b31b00000481740800d3d365d1c805a054790004817f2600082080047f004ee4807e083d543000120812208023dd05ce248090328634007e4960c0000a08ae81500009c804a3f90c8000a0815f910001148006096ea57000018800c976da000120803f5f0005948002afeb78002808000c70adb38806652fb5400c608826ed0000f0821e05091400100800b7b007824800608001df08002f902f5c90024083493f0001e0802a022ddc005a3877f80026082b79300026c806608cbaef000040810c2d45d8001260935400a43120340208,
  0x80a0b500310c8012080321702906880a8033f580034080102131f560804408000df0299f880e80801051002d788002080035502da4c804c5dbc4c00240801777000984808c080089b007de4804219ea8800c0152af8029e08001152d53f4805c83bda400f40aa6c4031a0802e7f00590881240f4950002c080394d0006c8801e308e1c0016159e1000180800095078fc0800608000a31615d48014096c94001e073190004e08045f7015a64805a08000c508001b7020c010006080089f02f8c4803a3a5d800038d687d0005202fa6c00de0800b23001fb0802a0ca6bc0014080fadf0003f4802e24583800bc0801d350058a0806a080244d0009fc806802c08c051008006bb00790c8114080a27900268480044bcdbc0024080032900b2d4808c2f7c7c000a022c68002a12354c0020080080f0078348126080010717c09880100627d800260805a7f01915c8010,
  0x80628300ef34800202c66000ee081f97b00008481a00270d407540e92d4002c05d82400183a1554001640c1e8001808002a5007038800e025d2c0028080195100717c802408005fb0bf424800c394af4000e0964900076083c09500018c803208009850025008052080280704c9a4800e071b40004601c02c000e08008511b13d880c6080e8bd0009ec8022082a58001821b23800a208000c501674c8014081491700015480160800c0700a800800c143088000653cd840002080aee50005f8802e08014e7028dc4800201da3800300802a5f006ea88034080050928e330802a0801e4f16b0cc80d209e478002602739400ac080009d01d8d480aa08107950037c08208043dd000780800683b33f408390080010708002f5026e21001a150a7c0022025938005608bf4c0094080612d000d7480ba1097a000500802f750ae04080b407f1a8004e,
  0x80028dd9ddcc800c08009ad001e3c8096083482f00007880621eb63c000401a37c00080224d4000401fc4400bc28d52400c00800517039ee4809c08001cf00f6f4808e7070e8000c0f5fd0006808012d1002b60801608029f304e17480cc0c54fc00ba0805e2700ac08809608003e52675dc8066080496d0008d0800c1f83480012080015b284a0c8510a0704c03660952c8000c080c9cb000a5080320801e3d0029a4800c13e1ac000c0bff9f7000004812099fde400247e6af400480764e400ae21911800400815e9f000228800c223170001808017bf01d5e080540806ff10033d880201020980016080158f0c41ac80380e964400360bb190001208001c1080057701c78d000a08e4b8001e081a11f001914801493623c0048080008b026fcc80ee389b680014080413500050080280c5850000e0611b4003002b9c40028,
  0x80f1b70033cc8104080044f036254804e081069300047880c0081618f0001188252029ffc063608639e9000268804c02535000122290bc009608000171d35e0804a0874e4003a0800ae7008ef880020802ccb000914801233f3b00028083703f0001e080320800727003d7c8076385830002c080baa30003388046039c6c001a460838008e080067f03f1ec8014b13244000a900ba0000c089cfd7000048803e08000b305716480c424dc2c004e0ff1980036760a64004408005bf65d1b4806608075b5000368805a0d2ee401f0080275300066c806008000d301284c8302080fb00010081cc130000f0800208b7ca300005c801c048c240026080e76b000ff88046223c8c003e081bd310000a080540974d803640804e3d00045080f2128b0c005a0800c25095af8809c85af2000762df0cc001e05a558001e0ad06400200ab07c01c0,
  0x44a94002a080002908002cf108801006408004a9004e188038192b4800a802739800340c7a10002a0800551002bbc80aa1e2d08001008000a318a728804205eb84005020f3e4000408057af0004bc80385dfbb400b20819dc9000a388092084b50900031c808e0800071264fa8802c0801b4700fe5080ee0800a39029ebc80b4c6d854006608000432b5c6080e008004e17fcc608024080035f01866881005333880036080031312513c8026080528101a42080a801d8d0000408015490e07a885900843ecb00008880428a6b54002405a1040072808b880004072d5000500a426ed00001080b808007555ba460803e080385700464c81000804eaf01d394800c3b8bcc004e08000b55d27308090080487900dd10803c401838001401c91000127e100c001c080022301c854800e080312d00611880040805d4f00d0b0801e069aa4002a098ee000b40831a770009d8801e,
  0xb16b940006ca41600002080553d008c14801808018f500e75c80583377040008082a05f00008c8054080052928bfdc802eabc4f8000208001a50874ac807e08742d300009880280800713066ac8801e0801a1100b64c80146e8ef4002208d0f00080080309502f530807875080002d4080179f0082f881c811faa8000808137e10005f88004080565d0009f080560b09bc00180820c1b00016c826a08026cb009b00815c0800e7500114880ea080135d3912f480349b18f4003216e2c8000408004fdd00320800e08082df000254803a080653f000c3080a208001b7a2ee44806208006f10047188046080007f1031dc8020081d6f30009448016080059906b6d08012080039700f96c81dc0839605000044800a0800c5f34ede080e00800745003a608012081d7eb0005b4804e08011390696a0802e080f35b0002f4803008005bf0027e481320ac380003604a514026c9f274c022c4dc424022a170870001e,
  0x8009e3029f10800e23f7740012c8c530006679f84400a6080042502f26880fc0801d7103174080200801ab100128082920fb0f4004a080018d01b5988028532f08001e0805f7700060c80920805315004d088036080548f002af4802407d7bc00de080298700123881b008004b102ebe880a8080240500fc388100208278000c08002cf0493e0803c082cd1d00043880a4081857b000d608060bdae20003a09daa4f00000c802c52c3c4001630e26800241519e0007a080dfc7002f148034080067f00bf1c8072080041b007b608098080159b0048d0807c45c2b8005a1e8a6c007201ce6000180770700014863948002a0c795b700000480a008005e70f572480e608006074e567880180224d800fa031104014408000b5bb31ac82a6081000700177084e60804c070006e480600876cc00140806bff0003348076080011b017f10800e0223f400127ded300052,
  0x1b75c001401c7d4006a971b50005a5c1984008c873f8c000402825400020802ba3001ce88048081972f000ea883648d324001160838cfb0003ec801008036b900078c800e202838009c0801feb0007a080880801f01001d10804e0803b11052c1480545ec2b400e420018401ca67a030003c08048a1013bf880040800a6794e6f0803e7c272400064ea958001e0800a3d00f8d4802258bb8800a808074e100907880ba08052c7010f44805c023564004e08110c3000250800c01ec58004e08017410107548006025570001e08e8d400100801c1301505480fe0818c65000388805808000ef04f96881b85bb188000c020000003aae7b3c002005958400b808029bf003b1c801a080a2d100131880400800101102e288228180c1800020803ff100149c802808010a30c2034805c080137b3e6834801e262f30001e08000b501d89c8022,
  0x8001f71eac80802a0810a4b0039248006371760000208095b100026c80181db2c4000a0800c2f009c788068081bda90005188040038178002a082cec300035480140c24bc010ed11a70002e4cd04c041c0802ba900a354820405d784005e080b03f005bc880a8b6a378003c66c150006208157a90006d480be0800581044cd0807a08000258b52a480728d0fc8004609080400321ca58800e40a3a000010038820007808008e1001cb0802a1365b4004a04fbf8005e1a96dc002008001bb02b7148022082fc0900040880e46e4900002602cc54006c0fe0a40040b4a9d404fe0800191463020808c05a93800228ed3dc0030080350907224c8002552fa000180805bd50008f0800408000a7080017b05cbc900380866211000038800c236720000c080d6d90002c8801208006490461a480040226a400060889e870000f08012,
  0x927dc3000024801a080188521cfb08130031a70068a0860eab000084803001b774003c2b28ac00260803e1d0007488048080015113f2b8803608008230541c4809008029d700b5fc80340801a23000e4c801e08001afdbc108800c2af9c0001a86140c006a0801f0d011f28801808001f31226e8803e124b5c002297fb780006083cec500021c805c080074f35b43c805851ab6c000222f990003003a7f00018080081500274080360db814000c0a5d0c0028080033d0053ac80140806f7d0088548040647a0c0014080143b00874480b430b02c007208006fd04e59087e6080028300add480160800b9900490880500dcfe8004206f77c00f608719b30001788004b889c0005a0800337d0577480540800dbd0096848024082473d000edc80cc1407cc00260312680022107f9400060801b23009ee8803021fbb8002a08043eb01da9c800e1b2548004c,
  0x80085104d2b08044a0c528002e0800955049b3c8024899f04006e080bd410059388012080acbd0001dc800c27b21c005a0800a85426aa8805e06ff3c000e080004f08000b55be381004c0808bff001548801a0c349c001c080074f06c20480140d9204005e03af680012c28a94007847fff4006c08002690340748018080344500bc7c80020803e05042f9880040802527008af080b49f2f2801c20800de720222483365fd4f8042619c074000208024dd01bb18803009c7fd1000008800606602c005e0314a0001a06066400060802fc30165a080060805617006af4803c080555100080c81840207e400205e2c340028080150b01d664800e0815c7d00051880107e65580012020a9c008c0c2b7c00041a5e84003008002cf29ecbc80140801c4b000c1c80542ee724005a0806fbf000220801e0803c1f00218c8022203b2000e008011a7005f20811e,
  0x80244d0020bc803607379000d00869c6100003080140800335009f28803408001fd3b49c08006c7f77c006828690c0010083851b0001a4801208f92ad000060804208000e30672cc803c02d93c0044359b2400fc080009d2fdacc80cc080a6ab00748c8306081eb6b00188081d80f81300152080266500217c8064080003b080006d06b9ad0030080098527333c803c0800f0b0023dc8068106fb4002408015650a0834805a08155570001408040188ac000540800529004608801e0811e87003ef481325617f800240800b5d00ed3080500800ec30157708018080195b0089e080040816cc1001458803c080092500ac20801808000a3048ed08044114518001e167204003c908e04000a4b1c20004a0800dbd00179c801e0800f17002e7080541d06a80022080253d03c95480bc089ec4d0000dc801819bca4010008001bb080028302c40d01587b76640636080c5750001a08006080c317001e8c80480800d69009824803a,
  0x8007eb055f2081887b9650051a1f0e3c00020a6088018c081516d000b80800c0e670800ac042930000608010210556ec802a0837ca90002d0803e08001512e9cac80162e1298010e2cae1c005608023a705e240800c99f15800665be6d4001e580120004008039af0007e08006082fdcb00009c8036081848d000198801e0800161051da4800c080058f0df7dc801e08006cd023b6880080800cb30d2268800c080111500361080300d3b1000402c967000080800971020f808058080033500a4d08020028550000408003b92e2558809608004c101356c81b824e284023e0362100018158ac0001e3bf3dc008a0801d7d06ba3080260802b2700057480d20800f2500490080661c77bc01e0083324500062c828002d924000208180ef0003b0800a0801e3d000a2c801208044590013388048080011b00f0a8800c34e0300008080009d08003370374810006088114000c,
  0x59b6bc001a150ef0000a02835c00660272d0002411d1380014053800001e4e81ec00460800b11288bb8802408002d7008850805602236c003a0801d41006330800c1243c8003e173744002808019150020dc801a091af8009c86cd800022080621d000aa480d8084736b0000cc82c00814b010000ac84740800fb500103c80d806455c00060806dcf002fa8800a08002dd09699c80d208038e1032550801808016f909a6808024080481902b5488072075c0c001e08000c5024ca88054081133b00015080740a5dea900000880180644180004080090700c810801e080161b010614800808c1e0700008c80300808af500316c800a4813b0001e26a1d4000208006b9012610800c1b2cc80070080a279000df880c60669b4000803ae4400340825e2300080480200314b400885ed2ec00300467ac003c0e994c00ae080032900c4508078,
  0x800c6d05a444800e0810f790006d08010080c4f1000570800ed59cf4002e0807b5f0003d88002080022d01381c809684c44800300800c25001d0882500801b6500f7f88002084b7e70000948010080091d0f59f48068d8952c00060801813008338802a0800fa726564c86340821a63000ef48192080064702a0a8804a080394d046994801e022028001c08013070a638080260803191000974803a0800593024e40800c08000c7041a78801212dbcc002008b2ebf000014800a0bc610000808003018e24a08022062bbc000c092bf1b00000c800e09e678001808004550079d880067f8784009a119fe80020087b6a90000e88046080017b29ced48074084861f00008c806c080059f016b44867e01c570034208020ab004ff4803adc7fe8000c08d420000e0818365000364801e5407d800160804ce70043bc801e0800aed74cca080020801e2b009b6c802e08000f103be80800c1ad0d8006e0e39a40004,
  0x7396000040aaa18003c08005033d59608014bfa2a80046080271700183c80ce7560700064080028d080038f01330902642c274000140800b2d2cb8f886420802681000f7c803c0800a75059b9c807803c64c00cc28c604000a1443000018080e4190019b0803208000530800095377d05006c4aad1c0004080871700036c80140800c8300dcf4801c081e0970006b48006080078b001f20800c175db800180800fef000f48801e1befac004e08003d100660080080322d00048080259707cea080fa08002e701284c80120252d80002ce89b40066ab71680162088f03300001c84420802b550075908212689e7c010003060c003008007ed02a69c8012080075500fd9880ae080cd930002ac808a0802e0d000b28801a135c64002a08004191b9ef08094080e1ad000c4880420800b2d01a814804e0672d800120801271251304802c025ffc0024080062305c7748018049bf40004,
  0xec478010e0800ae71296848018083a47500006c840e08252e50001508038080008b02c84080ae081c70b00043c806024904c001e0e3ee800600859a73000058801e04e1fc007c080152503edfc80488c97540036080026b1f4ef8800815a118001c0211b000800801a1101283080ae0801e0b046c64802e08001070141488200808f180030039f88000608007db004a8c80100815a0f0000b4801e0804325007170805c420d28010608004b1027b048012134508003e080a04f0022b4807c0254c405f008119e70002cc8072842bd0003008000c50800305041231000a0210fc000c08989a7000054803e0859e80046323874000608086b7005730802a023bd400120800e35012138800e6a62dc0012083215f000418803c0485c0001c02c8f800120858c1f0000fc806604972800d47428100052080afab000414800e08023f90115f0801e195eb4002a,
  0x8112ed001f20800c0804955001f388038081a9a1000898801c08000ef08003730146a1003e08016eb003944803a09204f10000308002082ee07000064804019112400140806efb002d5c80600823c570000dc80360801b230194a8801e98843c018408139690030e4806c173acc01d6080050900d75080720800df311b45c80a601a220012208003ad5a90c4808e080151f004d40800c0805293003528800e0800827008e84800c0206d4009a0800e9501614081b811e3f000b446b2c8002802fb38000644f3f400f208003e514f068808201ee7c00ba05d8d00294080010f095f288104080e8e5000380802818c0f0003e0806713000884804e08071510074f880be08000a704bdec802408002d7080044300a50d004408342550000948048080017f937fdc802e07b660004e389cc40060ca79c40014053434002e080038b02b200805c0d9498013603408c020608001df01a810800c10166800d0,
  0x10baa0000c0802ae3000c2880062f5454003c14bc8402140809c65001c8c826403dac400742e38bc001e080383300edd0800a0800151259dc480140d4d1401024240100024062b4800102ccec8001225851c002008052970010f48030049aa40016080001d080049d162949003c080007102a8a080a40801087249248803608010e70023a4805a0800f1700522880160808edb00218480a864518c02ae7574e0002e0823aad0008ac806eb0f3d8003c08cd5e900005080b803f6c000600800ffb27ee808026080df2b00028480ae0801d4100942880421cd3cc0046080dd390002b8801802080800620806f85002fbc81900813feb0006cc81aca85b5401001022ac0044bf1f4c0012080399b00041080780800a9737f3c0802a081b26b001e4c80280fdcbc004462b36c000a08001a52203808116080ad0500018480f4030e4c018c01cfa401da,
  0xb99e6c0030080022d084454801e7eb990004e2230640010080001d1e55bc801a081179100028080b819e81000140a236800a61402440122080375d003598807008348e900073880a80802b4b004b7881760805e3900263c80b20802159162d68804408592af0000508016080006d0800463024685000614572800024a1dac002808003b312c30c805c080fd55001814805a086553f00009880d008007130056b8802a023f0400b40800b57795bdc81b8c4b59c0114323b04002825cf5c004208038210024308032d6556c012608001d3584ae0805a080701900166480460801145065a60800208022f7000b54824c08003d7015574808e02ef68002a2350d4016a0801051422e4080b402d8780136080002b1df6f48036080048102cb8080060b2f2c0044080010f4ca5fc8076545100000c08001c9080022303f3d901740e7c0002a6080d8a1000cfc8062074270002208014b101515c8026,
  0x80035b03c5cc8006297b2000123c7e8c000602755000100800301008730801a0800013107e1c801c08011a506006c808c080565f00290c8060080413f00a634809c08007793308ec80660800a3101287880164bccb4005a2f7be803f201edc403960cf59800ba086ad050000d4802855c914006008096a900177c80300803bd7005ebc809608018c71f7a18808008002233482a88052058d1c00120801d0908c280803e08097b10022b480a8080069d002954801c0802395001bfc80025e8e6800040801ad7091590806cd88c88002411bb90003e08002e7764d8c80b4039f44001c26f70c005cd7be14003a082df25000228801ade143c006408093b500296480e4841fec014a0808b07001470804e080042702cb14800c081a0e100081c814c176a3401f00800a31009eac81020835a9500048080500807e7d001960800c15c818003a0803347062754807401e8440030,
  0x248b0039605329c002209138000aa092a00f00001c80060800ce5036fa0802208e68c0006080031d0081908098080017fb649a080de08005f300369480a81cbc04000a080003b080017b0859810050d17220003408023f9013158803c0800ceb00270080a2080595700135c80144b5f0c004c12daf4001e0800a8b001a40803e01aa1400060a5a2b100000880520800871018a74805026e4540034102e04001a094e7ed000038800a45f3cc001e0849ebb00031880140804ecd02d5e0800a0dd81400aa8a53f8008808063c5000df880f0080029303bec8866608037a30094a481e0080135d02946c804208006f12d0468800e080194500613c80120800dd303a7c8801e080023900bbe4800a0732a8002c08031db01aff08018369be000040814f21000108805c08053ff0005e0802408000df080015d011c39003659aaac007c24db9c0032080187d2513308018035ce000763258fc0044,
  0x8004270364c4800c33d6f40004080094f578b8c802442b0dc003008026590e52b480da0964c69000028802a22a6fc001008001e753ba3480660800517019de8804e0803ec903e49c800208003370b010880a809ed1b70000088244be3bc0014a08004c71b0414805aafab0800140800eb7460270801e080fda90006ec802a0db740007c1558f802d8185728001202cf24004645823800a4124d60009608016f9000db4805a07dd40004eacd15c001c03a05c00b41d4714002c082b14d00082c8028080275300071480a408004e1004d54801e080043f0432e8802e062ed40222080042d005028807809ad58002a0280d40014027df40046c06b40008c4169d8000c080580f0006d080ea01cd74000401ff14002a08003290f9d20800ecb498c001608002871549388002031bec005808004090099fc80860809041001e8882f4,
  0x8448f10004f88072080033547919c8002081d077000f508030177710000a150564007250f718015c0800029080003514370101bc080013300c0d8868a1a26a4000e821ca800d008025b10c14588044037a90006604531c00181c29a4003602e5c800040801a7b00a440803236890c0006026630004008053830083708002033ba4008808033cb028cbc800810627c0018080006d08003b902f2cd00066e1530000408039ef05bf0880200800a7b007888804c08007bb753e10801829bc20000808f099b00001080120e1c1c00340f663c001406c96400520800161021978812808006cd005078804059dc48027c08002a50d4670825a041bc40024117d540598185f4c000e079e980006080018504f18c803c12122c0012080cfa90036408052080410b00407480303f5874002c0821d0f0002d4801208008db0233c08012bbcc1c0054,
  0x80015b0ac398804408002ef0160c08016080fd67005a54805a15786000ec1800880270085b283000068836c080109300271080be50f7e402666a8bf80030573c38007001dd78002c8ef1900052080026900855c801e08000b502ab70801e080138b0f9aec802c0800281008914800a0a81c8001e044ed40012046998001a2f04ac0016080092b00cbe88008080158f130a98801e0804eb50003f4802e09d68000248bc7e800845177d0004205d92400e6080119b16582080220ad399d00000c807e0802f83008e2080541cfb1800147e0bf0007008c0cd100003080e008270710008b0848408001af0724688152092bb40262082512900054080500801e3d031ea080307d6cc0000a08057ef0137048044080d06f003f0480420800cc700a2a0806c0a3c85d000008802e08415310002c480320c5b58000406570000300801a6904fce080020529b40052,
  0x80164f0c55a480980806401000a1c801008022db0862a480b604d1e0003a0818b29001554800c0808ff900180c803e02fdb800280801d390090a88012053c7c0030080059f0167c4801203b9a0001a0cb2f400fa0803571011808805404617000560a3b34004c080314500e2a480363ff5a000060801ad5000f3c801802efec0054222ffc023608092d5000df080360803a67000c64818a9a98f000020801cc90198f4801008356210007bc800208001eb88239880160809fb300117c802c080118101911482f808003d7080067f007d9500062ccef8006c03dad0001232c79c00bc0817e7f0002a480102a0ce400441c252c002a080013901166880e40800bcb00647081aa518cfc026e08022e501dc40801808025cd0081f080060808f99004a4c805077d9a4001c0801d3f0861fc800282aed8002a080166f0b9d0480641434240006080002908000610ae4810020083408d000140807c,
  0x80058f027d5080aa080080f0056bc8148340c7402c454525c000e04895801f0080dc9d000108801810e4f8002608015c100e25480780800c0b0012ac801601d9d0025a08001e74b7234803a470148002a6ab38400240f362400d208000b3037ed88066080089f075144800208034550045688004081ff01000b7080384acce00076abad1c003e080169f11940880240ef51000840870d1d0001588042080044301b484803c08a4d7d0000a48096412900025c5d4f9800505d94a80060142928008408024cd020620817a02599c00ac604f8c00360800647907728806e88670c004203d658002a55fa2400700825877000684804e0de858008a70272c002a0802ba90041d0804e0810a7100279c808c0801b25020c24817a08087170002c8809a08001b7049d34801e080006b0800097380509003c08009490042008134274f480354381b30000a,
  0x800da30047d8801608000b32dd92c809c080170f002db4834208000c76aa550847408005b30078488024080004908000a7056f4100c008008e936cb408050db0d60000682a5f40060080017f6b04bc801268b450002a08092a1001b04801008006fb0f657c80480a6a91300000c8002048718001202b6f400120803edb0087a080520806607002b448032081b4070000b880880ba6d8001e08160970003b4801a02a3f8009c04fe200034084c98b0000a8804404d7b001740800443a8113880fabff4cc0656022a980054125380000425c0f800621eeb3c003c08014710e531c801c081314d000534808408ce2a900003c80780801505199f7480120348a8001e0a0143300000c800c062f340012652770001e449fdc006e0804133005018802a0800f5b0064648018080020b01c7fc80540291040004089a57d0000848044149d1c005e0800427077220803c1e38e8006c,
  0x2d20800300aa88990000088040b5915802d208009c7003b2c805428b134000a08296b9000138801e080032991f74c801a080737f000ae880542440d000100800059087bd080364c7ba40014480a9c00660800685bb6930804008015d70018f0808c080025f3dfbe88028080134f005fb8800647133c004e0801f7b01bfc0804a0801e4d001fac8060082250500104c807208004c10036b8829a0ca9dc02fa080003510000431d2d6101da08259e7000f34804c061d64001408003d108003df003cdd0016080025f0caec08030246c600008372910000c080162500a5c8814e028b24001238fe080030080273703c8e88054080015b0364b0800608012d1087d5c8044080271705d0c4802a0803f79019e3880460b3844003201e848000a1ac37c00080800905014b4c8082088a70002a021da4000e08682f10000808040bf820000cc08cccc5000048803002785800900bcbf80008,
  0x80279501338080260810ad700059c80060826087000878801c0840c190002108014080047f004f28801e1a35e4006a0800065080011b02bed9006002542800240444300018020b8002e42a26480012037a5c001c12878400080802203002f74808e08011ab007cb0803c9fbf28001e0805f63001af480540a653eb00000c8060080073700e57480a2085d97300003080440800a7f002738839c0e6a10019608db27100003c80020800de7001760802808000c701e3f080080801c99002080802a682b2c006c08003a1016ef481022a7390007008000ef0eb5f0804a08004bd1019fc809c04333c001e0800727010e28805208000350b9cf480a808012df0137f48030080187f1b609c80185bfc8c00d213df40000c04bb280024100001f569be0801408405050002a8803c6a25c000280ccab0003c081b0770008e880440829b390001f080100804b3100a2f0831e05955c02f441e56c0002,
  0xe6fe80002080d84d001e148070078324002603a0e8008e0a8201d00000c80206310f4000a14ee78005402acc0003e082baf5000bcc836408701d7000024807a25ce98003408003fd1506608026082f4eb0005b480162e12c8000c1a3af00008211c000058080562f004bf080665e2da4008401f47c0042081241b0046c8800c080010d29d8a0800205c6bc0046313470001816e96001940f2758003a0bc3f400de027ca80020080166f001148800408051d3002b80800208006f105b0f480520d0f080008080062b0f0b68805806d57800a408004a308004eb0056f100480801fbb074b4083fc63de8803d20844c7700014c801e10bd4800061e5614000a1066080042c0c51c0006080bf93000258800c080503f0017a0802a0800b8d02600480680804b0700aa2c80fa072d68001808002ab09d8a8800c01ecc00060,
  0x8007db007818803c08000250a7e20806270a2b40052080c8cf00379880380803c3500084880648a840001340803ea10090e88084731810001608001390bf6dc80320800083030800802409ca2801f60a4f4c014c0b89e4002e0800679003ca881f40988d001d2080015d0b6b2c80ec03fc1400043476c400623319a8001608000fb997d4c81260808231000e708006137f4c0008d1320c00120801279017cf0807608168cb0000e480209c872c002ac22d300028080139d02c16080325fb8d4002a0b4bfb900000880d0080a6e70006a8808c0800a570029f0804c08020fb0010c882704c327801b8080652f001ef8801e080443f000c7c804e0800aed0185b080e40388b800240506600064080010d0994c88036080058f00423c801e095b16d000030803c0800115010e4880240816d770025b080620b4a2402140800be9011f4c811602813800463c63840042,
  0x2334ac001201e2680094061f8000301e5b200090080017b09450080a80801ec50020d0803e0800e1d048d4c80ba0804d510004c0800408a198001a321b8c002e0800c770701b88026894ee400c408074dd018f6c807e0803d3701dfe88014080293f007f10802208099f10002c4813a01c3a803300801a2300251880ea118b7401c22e79c0007e08de0a900005c801046704c00140838e99000044801e2179c0001002d5a0016a080022d0087bc808804844400062b12b0006c3c3a6800380402e8006a6a44e40036358ea8000c080071f6e2cb0800e080224b02059c8060035c3c003408000df08001d3033e95002a0820363000a68824e5d39ac00460800ed51693508126cc6234014601b36800a611457c00de0807967000c90811608011c512280c801e7361f800580800d0100e8c88002080465d000f14804608a1ddf0000788018,
  0x9d8b3c00760800083080032901b8a10014080033d03bc1880be0803ba70068c4803ed1188001cc08007c900b3b880c80346580070937cc8004408062e900ce30824608381d10000ec80c6198178000aa84c8c001e67d7a8001e8c9c4c00d45c1f2c0042080222109bd2080460803b45000474804e05cef8000676a94c008a5dd398003e080015d01a0bc80c437ba2c00a2080019101713080d805952000a227a1dc003c0805ba3003cb4805a0ec8b0004a081da3b001bd481d4080089f020c448096059c4800c603c76c001208008510027e880347433d0003607d40c005404e384002a610c38002ab78e5c008c3934b400a8540614001608012bf0443a08038bd20b001ce25114c028c0800dd3064c148042328c38027c08029d700570080f60326f4002c08016cf0036d4800608003df5d29b08072,
  0x53e1000060b81bc005e020b08004408000ad0e9d40819001da6001f40810499000208806608ba0c00a03938dc009c0c750c000e08003d7003de8807e080cf55008554802a04d738000a0806fd7003bc480a42f8d74004008e824001e08007e19da310801a115edc009a27451801e6770b7401aa080d643002328800c3d5030007e080bd1d00063c8056bea338001c04a25000080804f1901f22080180a21a2f000010804e08001f703cdc481ae080085302db88825e08006c501934480aa08216ef00014880c008010870313a88028077178003e1d02dc006c0891d4003c88a504007c08018ad00338480069bf4d8000e080bd9d0015bc80061846600064080146b00c19880127307ac000c023b2c00200801ff300507480123c9d58001c0cda40003e246b0c012017aab4008406e5640138,
  0x800175090f108070080245f004d10804e9743ac002c37a854002808169ff0000fc80b407839c0012080c6eb007980800c08001f3041418803603459c000e3362200028080d0a300351080025d02840046401400000e229cac00040800cb3166af48002080fd0f002f48809c070c60005e0a82c400e457a98c03b408000970c06fc82ac08001cf045f3c801a0808bd5000de8803604279c0012080007103ee78804c23b2000068091f69f000010803008001fd080026b05f2d100167977cc00800801e4f000fdc801208c910100008080242ff61800300800d79005998803a08611b900012c812606af980024afee70005a0800283339654800c08017f30a806c80261e269800340433b000020342f4001c08000b501b57c8014082b1a700011c804e08129d3001db0804e03754c017408001c930f91c8022d7e908000808019c7001f488012071c1400a2,
  0x1d1b10017008d6f2500005080400802e6f0012f080140801f9711ca0880181dc578001e0801b31015e4481f8080145906afb480125a6518005408014bd12c5c083fc0285e800361a3884003404b474002a03a32000920801d09003f7480a6080187d002e50801e0336fc005ab7e34000540804b5902ad6880bad5d4c40012080003508002bd1203010080080015b078a00800a08038b702646c808a080040700892881bc04fc20000288ae6c0012084be050002c8802e080091d19f2fc801808012cd0042fc80b425737c009e0585e8005a08025f9012d7c80946eed7c002a0b2188000204834c00a0080023908006230074c500561ad338000c080199301121080d00801e07002d30820c08063410026a8850808000fb08001e7085bd9002c01a4100006bbb19c003a08e3b00006080033d02039480180801c270d31648042080164502d7b0801808037f30006c0800e080c09b0011b4817a,
  0x4383c00ea080727700208883c01fd89801da0800fd905429481561d6e38000201d6bc001c080033501bd14800e90a610001c0800c414780688020080992900474880420804045003c8c80660817f830000e8800ad08ef4007a0800f6b004d60803a08005e7080076100315d000c080aaab0057fc80320807e710139d0805e3eaeac00140427cc009c0800d0f09ccf4807e08002570088b880480801ddb09363880283bed28008408041330015f0801a084daef000104802a32b178022e05b8c400cc080283100903480dc08000a30c68c480240802395001be48020019e2c00940938cbb00003c8044081621700106480966dfb98047808036d100109880fc0801f99064cb080120800b0303135c803c76a1fc0024080e2bb00015c802c60c7fc0042083ac4f00029080480d5f2000a00800fb5006ea0806c2034180020159fc800121c135c00102be57c00864578c80004,
  0x8018c10095f48042080107b086b0880ae080121d01d34c8060080fe6300044483140802cdb0005bc82800910d401b62ff8c801747f07a0001208015bb086664800802cb84000a06a2a8002a08022bd004704806293d1c00036d06d8400fc080044917977c801e01f5a0004209a31c0048b41ec400064df4800024119ea8005a18e0a4005e080025100b148803c6803700078097260005c4898d800041240e0000e0e1aac0064080c39d000fe484e8123e6c01b68d2080004c0962e800560806c77000d64800605e510001624786c00441dd13400040809373001ddc8012a58970001a2ef1ec00240802b31002e9c801208000e52485d080760803229000e4c804408041bf02fbb4818a08008bd195138801a0800aab00faac809a1bb040002a084e7330002c48026218de00064147e58004e,
  0x3a250003a080820900174c80ba05c7a800cc28ad30007e081242d00093c806208300050002b0804c814f680038081774f000358801c399390000608012b9008f4c80200227cc000c8529140012cdebc80016080040f04eec480300fc42c009e1df8400066052e0400182a4c94006a080002b2773b0806c08004c7080050b003889019a0d86ec058852bfec021608037f7002c08805e33a7c4000cb3a39c001423bdbc001c0da094006c0804327005a3c801208027ef000fd880320810dff00095c80280676d40018080025951281480da08007cf4d54e0800428a9b800140807439000790801c126d680084d9b150000808007b5009020803008059b300410080460803a1501cd7c8012080277f011010803203cea40010a1dc6c004e080b43d003ab0803c0800e2f001c38802a080001f0800083403fed001e0878e2f00013880260b0c3c0010,
  0x50f41004e40802419015708814c080735700a2b08120081556f0026f0802808007f7009a80801e4051a4000c678864002c0800241016ebc800405f21400060803f37001bc08068182b100016081972f00081c805a0824995000d50806008001e71caf70804808004690165c0801e023934001a361bd0006420890800244b5ac000240801fe7054ee880201679f800ac0801d7d0046e0801e0800ddb01a5148054446fdc002006c37c001608198bf00165080a808028f70120c08018026910000e0913c4001e081a3d1000448820a0fe4ac00d008000df068a6c84b602a6180080080089b2bdb28804608496bd00006c80b408001cd022374801a0809883010ed0802a08009772a047c800a0800f7f05d8b88014080003b18aba08018080ede5002a1080307c9730001c08005ad49e918800c020880001a06b744008e08002812bb150800c0691f8004203da640002,
  0x8014bd229bc480360800d790ca4308154046098004e08002b34aef1480060803b5903f42080420480b4000e109ac00006080195b0972f4801c04cdac003c31026c00120826e0006e0af49c000c01aa34016606d920001442d7180022080039700b21480500f2f8c000409d2fc007a7c72e800760800ac103ed8480500b495c02b20a4e9d700000886880589080012080063dae96e480420804b1300063080080800f255202a0801c0801c130082c8804406e62000040800d55006a088062080d50d0034e48028080004f08002bd17b9d50018287e74001a0800bb9227c20804e08118cf0003f4802a9f623000900837d00012cefb7c002808000a308001d303222d000c080359b0024b48024361dac002a080163300dcf8804298328c00060806403003738810201acf4005c0b5214005a14bb680030080061f40dd3881860cd2d9b00000480c6,
  0x2b4c0008409f58b9000008804c054060001e08035650013ec803c080ce1500173480cc99338400909118bc002a08009230041a08030028680004a020324018408005db00fdd4845e086ce590000e88064507060008608002dd004ff4804208078d9015c10802208009ef001794800806377c009610a3b00106a53e6400a8080048b18ff9c804a0800c7302fde0807e08001cd8033ec80580812b6b000bc48002174e9000120820fcf00022480284b00e4003e0323c0003c22da080018080035903ab0880040668d000900803be1003330800608015b5002bec80060806697014658802c083f653000380802e0803eef000cb480260f1918001008000e308002f50756190054085462f000030801e0f88bc00bc0c2f2400d608001c90331b08062080094f02d074807608011e7001e0083fe8ddd8c02c2178c800074080013d6671088004081a57f0001b0803e05eb14003c,
  0xb86104011a08015bb19dc40802a85cbfc013a08011ef00e438824a14d09c003804e28c01ea01bc6003de08014710204cc800c0360540032525728000c06b83000640800cf100feb88008086117700003880601d1bd800483f360800360806b930028fc80640801bc5000ad480560800a7b00a078802a35c2dc000a080141b10c6e0801e3993b400b602ee8800220800d2116827c802a0800a1300cc608068099900f00001080e2080062f05fab480de08007ed16da30800c16f938007e080031d02e02c80501e0c940174080a6df00016c82a40f43ec007e0804577005310801a0800949015d9c804eae8c20001e0800617004a8c80ae08133d9003938824c01e41000366766240060080004908003f50d717d006408010fd263004800e0fcaa000ee08010f3158c64800c4d85fc00060cd3200044080a29b0026c88040060378000663705c0086,
  0x806d4f0007208018080d62d000270801e0588b4007a08003b30d0e80805808073e50009908014080c1190027688006a70d94001c75afa40060081171d00044480600b48f400560246f8002208001b10182ac80120396f0004e080029500cc248050083a6fd0002bc81488ede44006009b2d40036080018508003fb0103c900480800ab50145c8800c081b4f700039080c00308d0002c30e6d800220803d9100d014804e808518002c080006d08000711c32a1006008016070015e080343a4d4800da0800655007e048396126a7800d80aa030700000883be063ce4000235790800a808043e7002848800c1f17800004048b88002aa387d4009057624c00440806f1f0005548052080074f04cbd88006080006116443c80125d19f80056081a8c30003ec803606e6b0000408079070001f880261045b4001e041f000004dd8c98003c4078800006,
  0xbb5f400004081108002413fd70002c055d68007c354f60000c03ba78001a084d335000064805e080047f07f03880540838381000750801808000530444c0804e0807991007a1c801e0803ca7029b08800212e20c00702bc86c00960213d8011c0c446002bc0800943004e1881b008d9291000078812e5b3cfc00b40800cf700325c81fe08007d3015b1880420800d8144ff54800602a33800a6080416500648c800813154c000a21f01800184fb2e8004e03233400a80357fc002a080021d031f3880440fd970005e083f7b10005f4804e72c3d800080802e0308c498802e08018710274448006080015b011940803e081c94f00016480240880f2300003483c60800c9100155082b80800bc313e200810210b71c0028080161b0068f480840801b2f01ebf4803c080004f767244800c1ab6a400068d69a8003208732c500002c807843f304006a,
  0x81aef30000ac806016bcf400c036e8f4001c2b9c1401e608008e1a0e1f88108080768b001ed883ba082ba7700009c802401e8c4007408016db175f9480c408039cd032c1c808001c8c401420800cc72545688020080044f0332f880286651a8001a08b3147000074805e0803e1102911880bc2ea0900016022e9c001401e7c4000c0c0e84000a38ccd000aa88d41c004208006fd1029f880840215f000f0080773500b410839608275d50000dc81440b074c001c72ec040084080102b00cec4800e08027af00f040805201a70c002a0800185248b388024080007f080041b033781000c026b3800120800e75002afc81b2080064d06bae0815c08032cb01cd18803a08013af01ab8c8020029c0c00301b2b04002a7d4ec0005808000350fbc1080960802eb701469480140b317400045db7b400260830725000848803408c40000060800b9b0425dc801a,
  0xcdb60003e097083d000014802a0e35f000960b456c00c00800a9902fc44800a0805e27007c5080540800c9d6b6bf8802a08000df02ecd4803608000532f40d8802c13a7500016037794001403e8b4034608fc70014c080f535000118801808001eb593db88046027e4c004e0800f6b057b4080260800265012e6c801c48729c005a08001b10507d8802a0800f0b00201c803c0801d7d04842c80328e5f58000c0800dbd02cfc080ba08008e10078ec80e808023f9001be48044023d7c031c080c7e1007c44807401bdb400dc0804b31004704804a081070f00321880100801e95098238808602fd2c01c20a1dc0f00000883a80805c470006688004036780000e57847c000a080136d0ffd508006228a74007208004455d8ee0800208000e3045074801613db5000260842fe30000dc80541352d40040db717c0018027b94000608005b3032e80806615e42400d4,
  0x80a4f300069080c2061f54002e0802051000c3080f20861871000124802a160b58002e0804bb50357b4803c021534006c01d0ac0042080cd63000288814a02ba94009208005f318ad3080120810dd10009ac805a08004bd13fb3880e8080391d0513d880180805aa1009ac8818c08054550050a080c8037a500034081c549001db883c00c508801204c5f180014220d80001e02bafc000c1b27ac00c00803ba500040c80b41b5a7c00223d35000050065aa0008804c6500006cf894c0008080c1db00833c807883c4ec007805be04004cd51adc004201a748002008025010031588010080b23f001788814a3dd5bc02e40804031021b8480720800ab500eea8803a08001af01386c80080459a4002e08001510deac8806295d934000c087da4f00005c8064080037700525c80e609d49f7000008803608000f10243dc80480800359b48d7c8076,
  0x80801d002c64806033030c01381b9c84000c0c5034000802d3d40022562cb000180807c00006d067ac006808050e3010ae4800608013c32aa258803ada10540050062134021a09a650004e0800db703561c8020154dd4000c0800ae500496c8028085494900005480262654800040080280700a20080ae0803ebd0017dc802a3d5630012c9adaa8000e08087bb000ff4803608035dd00937082520800f4f016b8c812c816bd4001608007bb6ca3c880740a74e0001205336c002a0801d1b00e4988028038a18000e08161050001c4801c03f234007e024468007802b248005c0802fe7028be0850808002c5033ed08002080517100607c80040800cb90983f480124474e00066080089b0a64c4807e059358003c0800469011b20800c08549b30000488032080028d01abdc807e08002ef004f28801e0faaa400240a574c006a,
  0x1c871806042033a000120867c25000054801eb45b800008179170001614d4a4000806d4d400120800b9b0039b080040800f5b0310c880623e88d4000a17e170001203423c001408018070011fc80280872a3900002480ba0804fb70080a0802c0800e6b182b48802a0a193c006c080158335378c807c08004cf02d41480088c59c400be052e18000803c7b80016082884002a080006104ca8880420800a850a1a6c806808004e101021481fc05f9c4009e0800269014600800408238fd0000a880060c6ccc003e080018503eb7080400c6f3000180809539000cc0805c08b26802a608004a9008644836c082a94700005c80249fa9ac003608add00004024ee8003c0800c2f007950801e0800053034c2c802a0203a0005a08073570051cc804e0c89d0004a07c624002a08028bb0053f8808a0800d0300820c802808a27c003c,
  0x2df880232080d9450003b480120805e21000f608012087ff7500003c804a0825c4b000f38800a94c29c01460800f432556e883f408001eb0567608080080035f01ebe080fa02b2b4002c117fa4002e0802c9300a398802008004c1428a9880242a40300078080010108003d705204100163e1f0c00849f4af4000c080016108005ab01209d00ae126fa8007e0589a4006008000891c938c803e03bf20000c0431a8001c08035710093f080380e79e002e8dc9610003c0800b5103794882bc080025f1ee0a08062039094022801f604000cb8c1cc001c08001bb0800623015f6d002a2f3cb800720800407008c4c809c0803b1b000684801e0800fd3005df080248e771800500800fef08e8c880b823ce980092082ec4b0000dc80400802c1700a404802c01b7cc000417bb240038030a6400180801c4b03a54c803008019a308d3c4803401fe0c00d205a1080200,
  0x80e68100683482f40800e5d0332dc8360024bac000c08001cf079c74801e080044300c2408050353ce0002408e7f0d000028809428f8f0000e0800185010d84804e072a880004080112d028dd0802c080032b256eb8805a20d68c0034a14ce400621ac37800480803dab00fcf880400807225000e28808c0a6a803000010801008000350766b080e60d891400fa08000674bc5d081d6570314001610e9a8000208029ab0659fc80360801faf00a1f8800601a7bc00220ae82800a40800761006d90805808000fb3c6ae082c02598a0004008009fd07302080d405ce18004008976cf000018826a08341d50004148128068f3c005a08003f101d3e0800a080044532ff7c802a0803991027df8803c080022d0495c0804e1381bc003608020e30024488014088a50008e15bb44011c080033d0073fc8016b12d3000a40820ed9000818801e08153b9000aac819834b0ec005a,
  0x8018f5017f248060094234007208001a3048568800a08013bb010efc80120800ad9183990804a080079d06fba480300b7d3c004c0faeb40002080078b138b208036080597501424c804001e1d400c00800a756db6cc8140080a5e9000b2c81442c00540090083221b00098c802a0b2b38000a08019b100891c822a62fd500352080038b1ea82480264950e0004c854f88004a07c46c00162fc7a8000e06e91400042ad254009809d48c001c088e0870000848060080835300060c805a080005313f848800e080577d002f0c80fa080044f0cf6a8801e080dded00051c80a80801607032ba4800c600774003c0809f230007a4805a080079dd60d288014082bba7000080807e0257fc013210ff600036080025f05263c801e080008304bb3880282647f80002080e6f3000dac80041f75bc003608011c3004770802a0803701017a84807a0a3c8b5000008815676c78401c0,
  0x80e80100292480240809ac70033a4801c2fd9b40056080b9cb004c58806408006d313671080500eaa90002208019a3010104802c080d8fb00829c802e9583f8007a322bd400041b890400e60800377136c108040080399b0039f0801408103c3002518800a05cfc40048081799b0001a4812208000250800095181f010624080009d0267588048080232701b75880d608006fb0044c4800e0317600058080017515ab3080320b6c74000a455448000c0800853016f20801e0dce3c000c04026c002c093f34005a080012508002a500c341000a0943ef70000248056080f3c1002f008028080de3d0001b08018080b8c100378080780801367009bd0811008005db45a5108064080624b012a98804a0809fa300ae1c80f41effcc000608714a1000060807e08085630043bc802c08043f100802c810c08075f500177c80300dc10402c40c8ed40282bd7d8801bc7fd9d0002c11b92800240911f290000108012,
  0xcd28e800060650f400140803feb00718481da051f8000ba028e4c007608091f3009720804a0498440016080a85f009360804e09e57c700000c805a080f0bb000330802a08096d30002dc8056080d4ab0032f08016080509f03510c80080806d5d000c94808e080128f0043c8804e0800e590578dc807a081a0f30008a8802e082f6dd00071480563658a00180443420007e08001670800529016e6500cc0809b93007384808402687c006406453c003c08005030062ac801e080036d79a568801e080050b1e1d4c802022313c00280801369004374800c08010032e35e4803c089033700009c80060801cc90032a08048080003b3803d0800c08d5cfd000018801e4c8864001e0800133015a80805602b2640598080018508001bb012c9d0236080020b9c5fa8803c036dc0002816ad30002a0a8ad40012044c58002a03aee40002080050b00512080a80800133052f3080045dc31800180801475349f98801a,
  0x43f094010208004cf05f62080040280f80014dd7550007608005ab05dad482be081714d000468841a08006d300239480d8024d140066083022700061880620d32740064083334001a08171950000e8800a023ea400440800823049acc80ac08000e302d57c80140448ac004608402250001b0800889e0a00034081d527000138805a080110b008b2c801a104ff0001e0800fa30d6dbc807208387b30000d080607fa1700036080154100938c801c01cc5c00380800bcb002c14800a025c08006801bcc8004e057ecc004887c3d40012d02c580090c4322800540343600342157b44036608000b301cd3081a20803b5900675c801e080002508000a707c831002acec904000c1fb96c000e08006df015268804808fcc31000028801e54dc240016082d4c30002108012080006708000b5029ff5001226a94800789cad580072080096b03edcc8066,
  0x8001150f0afc80ee054f18008c276a1005ce3374ac00ea1f5ba000747642b8001e043d240024080170f00239c80c40802a9d0024548030080269f0594cc8002147968001c0800f0d0027f0802a080062b015cfc8050071f0c001e08035a1003160801e08000df038d4c801c05b9d4000608005fb823fe0801a08004eb91ac6c801c089264d000024803e0801ec50052a880662c2e34001652ba80001e08252110001d4802c4033f4003608297bf000080804608003df024dbc836c08082cf0120b481fe63612002cc53d418007808006ad063f288012080bd67001e04800a031aa00014055c8800422229bc00360899d8001c080017b08001eb023731003e08515b10001b480300a7a1c012c32a58c003662be50000401b978004208008bd0137648056080009708003d701c6d9001208009c701edcc801673c0f8003c1c02f0008408033b90298088062,
  0x4c0b38001e08121e1000b848010080146b02c844802c0905cfd0000448040083b7470000fc804a2170c0004875137000900682f001ba02bee400c229c99801c2080062b0c19dc800a0800003080000760000140300809283000ba080123b88b40008081c7e3001afc8010085c2d5000144810a0804fcf00ef38801890b0a8038e089a22b00009c804e08016e50cd350804e13266c00020804ffd00223080a208075b9000d04817a08058a900711880fa047c0400080800c0700c724805251ec10000c0800493d24428803620a6540006087462f0000c0805a1ba5b4000e080d099000130809acc0aa400b00802c09000c7c802208020ab0d3788800808002951b20d88022bb338c004408006fd05818c801608412c9000210801e50844c000e038f48011e08000170d3704803c0807a5f015204801a0800e1754e930801c08043cf014238802a06606c0014081bec30000dc8018080a17d00b7c480b4,
  0x93e155000010827c01bc680010080041b0049388006080074f01368c801ec0c510004a0801b6b001c0480120835fa500018880c608086c30001cc804004d28c0014081e31300078480b808009a900627c80720800e7d05427080f8080002946244080b408001011d6ca8849008176a7000228802408074b700b3d0801208011a129889c8038c17a44004606d4100122797aec003408001eb03a05c803c080016f01395c800c080c27b00108c803c08000650d3cbc801221a368006803c59800104afe98000c379b30003c1817e80002162ddc0018080e683000de4812c080120d07bba4800c0807fb500a604801e08012b900363881ea85a124004a098110f0000108094080254f000d0884e816f52800fc080370700dac08124416da800aa0f4414003a080013302d2d08054af6128001e08006112ed0948024080570b00182480720804be502c22080380387700028031920002c,
  0x803d790342f0802c080040f0111b8804e59e534022009b833300000c83ba08033cb0020b8812c0800de7002c708014080467b00a4f880281d4a08004a5ce18c0034080553d00c3fc801a0801f4b001b5880700c0d08001a01efa400640867e3d0000fc801416910c0004080788b0003b480140803cdd00a25c800c0841e430001dc8004c9663c00142631040066080004f053200803631fd1400723da350002e66d7f400145bd1a4001e0800b15002930805808002e723994080f604c65c008c080d0ff00065c8066080052702a850805a01e0dc003c04f27c00ac133c2c032a05d348039e3830e4002208014bd015f48803208001d3c8e8648006080708007e0801f75006a0c800a3e6448001e080944500f15c80a80804dcf000c5480320800a930017c8800c1b7bd0001008000e5011670802c102388005e08020e30092dc804a773bb8003c,
  0x1e9780014080132d010e808018bc47d0002a5cc1dc0046254c70000e08052ff00bce48010028dac000e080d867005fd8807ca7f2e0000219ddf4000408018a70046ec800e3fc778000c89c1a0007608037f700573c8032087bc0700013080701bf3f0000e037124010c52fc4401161515d0005e036534017c0809cd9004084819004037400f00820c950000e4826c080729500028c827a080244d0f8b5080181fb420000c08001a300c0488044227600002a0807e7300077c80720437f8000408285bf000240801e172eb400080800295080085d006645001e021ae800120800a970026ec80060804adb01e8d881120708e4001408646eb0001c480f0dc6ae4002e06b88000c6019ecc007803b9dc00980ee09c004c031d1c00440800c110268ac8154093aaa900000c8054080015100fc24801a0406d000a0,
  0x26604c004a080011b5b1380816c08003290627d88018080720700b4a88008c4e118001c0800a85004d70806608002a10bfe8c803e049508004e0802e3902bf8480547b87a40342036ca00084a61c38002a01ad2c000a0800dc717cb50801a8099e400160803b890004b0804e08025ab01bdec80365dc73800f208004a3b14354801c080091d0359ac802a0803b2d00b8f8808017ed1802460f15d401fc3832ec01b60801db31bea188054082e2370006c0801408f97800cc0804bd901c180801808e669300001080669d5c1c006a080010f1ff770800205dc2c000a0800c83017ec8803808213800482d2a08005a082521d0002e4802808001b713d01c810207bd500032080018500b7ec80521c897801f4080003b049a208012300ba400280800067080007f03ae0d0050d1c87c004608003590c0900804808101f90000f0823c081ab4b000218849c96e040000c,
  0x8174d30004f8801a0bcaf400100800067084cfc803608000e5405528802c08008150379308034070bd800120804423001f74801408012370014d48048080067f0167148036027b2000463d9c8c000e042f28003c08242ef000680801c0800013080041b0e49a940722ad9d4004208005db09ff6080120806a93007e6c802c0995440012242d400082080013d141dec80aa16d258021602c3b401da3b09f802a45e2e40005408029ed000e2880a4080bde30001f081a2226884000c080ba25001674802a08002f90c29a08062712aa4003008073bd01859c800c6613ac002a0801181019610804208000f108001010276dd0028080aa57009aec802601d1b0002831d22000489b1810003008008a5148830801e08000c753733c800c0803d75001734803008011a500741c80560804a450085d0806a080081503393c803008a36cf000024802a02131802d001d80801160806f7d00d90c8034,
  0x32163c00380801ab10108ec80280767640018081f2bf000414803c08001e7080044f01f77d001208000ad058b9080660607a4003201b160000a08002d702841c802c1cfd3c003408026ad003b4c801e08001df094110802ad4fcdc0012080330702b6388026080026902c354808e21237000200262d0041a0c7009b000004817e08008ef5cf8808012080004308000bf73a31d006001d5bc00020801a7d02a50880040313500008084d23f000080804c0ea4f8005a17c9dc002a0800f17002b20802a4d3db4033c08004a908004cf005c1d003202b93000de080013705e6f48024174c140006772f60000a08005cb0045e48080080877f0015648064050a0c00260267c8000408005d5080092b002eb10044085de6f000098801c08063c1000a50801808346f3000180800e414a64005a03fd100190081c39d0002108024c875e8008a0da3c40254080103902386480544b7d2c00be,
  0x8110c5001e0c804e081071500034880020823ea300057480160812e8002c080018d015d3080ac083514300016880aa0800d85003bec801c03a35c0014080e95f0002fc806462553c012e0800779002c60822e080521b0019948034219d1400122492e800060802f29006f24801e08bc67100003080060803d0d021a5c80ae08ed083000018808008005ab0514b881ce8e6db4025208064ab003578807e0807633000484812c0c02d7b000004800408019db017514801e08005650126f08036047a240042080019119518080381eb9b00018080dca9002ea0800c2afb980034080a0b5001ce08092039934000408002ab0068648006080028108006bb005da9004208f8ec00a808043f1002e8c801e0800c25576438803c08001b701dbe0818266e33c002816bfcc002408039ef01050c804e95dac800a21b6834021808048ef00150482be2aea9801f2080060d00274c805a080abc5000320800c4d2fa80016,
  0x800a610e6c10805401fde8000cc42e100072081963d001a9480ecc4cdfc018a08001a36edd80807e0e7444004a0800277009b9085c408009074bda0880542c30c00042ba416c004608027b3020d90800e2e420c002208025bd00105080300a0b900018239f4000360802ce90213fc80540fc1bc0002080041b050d0880720804e1d00d6f4803608028310356a8802a08627a3000214804c080802100549c8008832c34008e01e3c0001808001614aad5080cc0802f8003808033eb007228803614080400180801837009afc808aac9a18001e08038ff008a5c8028080037705de1c803e0924f2500001082280800b7b05bc0080e2080010f091d3481940cf70c001008002d7324f9c804e0b926800200800251012bd880ca080127d1395b48362080036d006ac0806608016cf00ffdc80a812ed9400460809cd700dd58801808017630a690880020800b11024c148004082b5ef00009c8054,
  0x810cd30001d882640800f5b005530800408018a700c88880840802159153ba08048077a90006c1abff8001408004b1003d90819e0802fc3003fc48010080050b003534802a076aa0003c2c0c280174080009508000e93855c1001264c8fc005a136128000201fad4000408006170d9fec80320819ce50001488006055534005e08005c91150b080240800c2f004a5880260478ac00520800017116358802c080022d02d22080280486f001ee080018514fb348334a68abc003228fb58021c25951001e6313d740054098dd400120439b8001e3ad20c0036038a10008270193400380801387003034801608009f59acd70801e12d674005001f4a4004c0207fc00427d88a8004404ea3000163351fc001808000bf0936e4800c3fb6dc000c087c5d100002480260800cc72d29688054080492b001970800a01cfbc0036,
  0x20eb400220800503472bf0809cd038480018085dd2b000048802a0806193003414801808001610839c4807201f800001208003b9097374800c0801223004fa4800223b4c0005a423e2c000608007eb14410080b208a42c000e58ac800048080025f348cb080043ca278000215fd4c003c08170ff001cac801801df3c002e0801d7b11d96080e40250980048550cf8007a080a1ab004e0483cc081cd4d000df4804c08005d539aa1c80ea14d2d0040a199c34001e52c0c00004a08ca8007e080002f08000490aec3d005a0808ec7003ca880328b387c00240802029005e0480289c15840018080026b0592d480200805f770006a48064081059d0034bc8048059ebc007411d91c00c43eb9a4001e080031d00823880320799cc003002927c002408070c30002cc800c080096b148ebc80280803c0d00477c80c20800d3f00dd60822e07b02c0186,
  0x8050ed00bec080880309f00006183aec001e6fc198005008dfe61000038801c0517500048081180006008030d1001a4080d449d3f8000a080521300123c800208009eb475000802808000a703e9d080140814435000868801808005b32b86e8811429a4100018152b000088082934d000db080b40800097080016101dfb900900800b651367e886d80d333801561a1c0c00060809793003300800c13d0580020081a5a50004e88084549820003008003131e56c0800a080109d029d0c803e070ff0006c08333fd000338802424433000160f4d1c003e082407f0007d880060801a21059c2480340430bc001e080228503b44880262016dc003445243c005c1e30c4001208006d304733880300801091002948805e0805ddd007df4803c01bce40020080063d00740c8154080006b0412a482241361ec013208235bd00008081b00801741013ba080cc080188500236883ba,
  0x43bbd8002aab3f1c00fc02bab4002e080d8a1004ec0800208012bf000cec802e0266a000741b6b6800240809a1b0037f0801eb677f4007827bfb400488daef4006a0da3a000b6080059f004a9c835e0801f4b0022f8800208034f100871c800608ee4f5000028801c1015b0009c080015b06da2880440804e3500449081ba409a9400da0806fb5015f88803085e1e80028447ca8000c0800779034e00801a0825ab30000c480360797e0002ab4a26400cc8a54dc000a080008b0209a0809c080059331b288805613135c0040084f5e50000548006122370002a2cd54c0078080a8370006e4826c59bbbc01607d77bc00a41eeb9c009035905404025447680004080107300bfa0807edbda4c0006b87d48000608316c004a17070800960c3d9c006aa651f8003205cddc002a,
  0x502e000c2088858f0000448060080e92d000214802e08002e701b48080420812671000b7c800c5d79440048080a9930021cc803041c52c00440898b4004e0815b230002f0804004bcf0000608003736a8d74801e08a4380020102b38004e08bb55500005c801038b3ec00064a8800003208006fd02e964807008122f90016a480448d980c0046208de8002a176d3c008a8433c001040802f510093f88502028ddc012017aa5c003e0801ab100e5588010080ebab000738800228164400120801e17001330805a14ec2400b8080002f1e011481b026697c002c1be2240018080068500307c8048080099bcbb42c80223e421000aa143c4400340369fc0020173e9400060804be500032880060b582c002808008150d64c4806e07fab000060801607004eac80462cafd8006c244920003c0215580020,
  0x8026350892b08054806bf800445c0540006618b51c0012081b4d30001f081aa0800859011f5c80ac15c2dc00b60804f19001198802e0bc4fc003e085eecd0000a0800a08036cd00198c800c0d0c5c004208008f505fdf0803e0269440022081d07b0016b0805ab0d57c04c2080119b0df03881c807b648001a08075250045648036a7d32800280816ed90029e88074080031307fb10801e088d14001063bb2c00623b2190003408006b90143e8809696e5ec00020cc1b80066c615bc004202a968002a080055d00be3480121cddb0003a080679100105c80920800949014e2880060891f01000064801e080092f00cad0801c049b18002a03852c00841254cc002a084d08004a08068110011fc801e08003df044038802808003d13a4628800c039d50005a01b4a4003008196f700159c82900910ab500004c84560af93001a8,
  0x815799000bb08016080b3c5000294806608066eb01a058809e0802ce907d564809608003a9039a30805e559014004e0805ae50205c8800c366600001a29098c0064085c99300003c804e0800a931bc378801a0801807001804801c0800061080030109138d001404091c0030081cbcd00184c800c0803fcd006c2c803c0800fb5001f4c806a14c0100182071a1400d2080188f0009f8807c080071f0bacf0815008004633c9990831a0818fb900086c80101246a40026081fe85000170803a22a6dc003cc17fdc00500826ec700008c80342d4dac019808889c00126dc758001a06bdd4002e01cbd8000803a768005a65030c005a0800cc700aea0813008109f700018081fe0811a130006b480020837800060d6a9c0000c0843e0d00005880306c194800c65f293c00100801ef70989348032080034700b7f880460802cb302a83480c208046a900ba58807e187394011e,
  0x44bf3c003408032d1001aac802408008f5417d1480c02284440008440624003c629404001603c378001209165e500003c809005f73c001a37e10002f20a3c5c022e08006cda3e0c0830008002416a98c080840802a8b0080b88014080309100c8b0802e080032b080044300a7ad000e08002f905ae0880424f93fc002a5e20400082417a44000e1d5ee0006c43c378001cd2ef10005c6385d8004c0813ab7000240809008000250b1ae0800204615c0036080260500c7f0804601e354001808002b30277ec802615cdb80046086ea6100003c8008080004708000e909260d000608004254ff180809608006d3003cd480b40915a400180a10d4002a5e116800480800259005ff880a8080032b00719881260846cf900020c860c08004e100f79c800a080279b004a70800808000a70b4a00806c08001e702d358800ab0c70c000c08002e704c98c80963c22b00080,
  0x165238003008e348001878f188006007ea58000a080002f080018507464d003204d7e0002283a594042205b888014e0804a4102b9a4800840857400286db0cc00260800125017ed0805a03ab4c00540800c83238b44800a0848025000120803608009eb02b20c801a08abaf70000808028026af000867fa27c001e0808c53003a88805408481130002c080660d15b4009c080b1bf00026c81020801bbf199f78800a0807385001014802a1574d0006c08004073755b8805a08008cb0034748002082003900014080340a9ae800ce92efc4073e51c8c00028038070002a080033d2962d4806020dc6c000819714c002a08018d10d35b8800a0803aa90014dc801e080042500f168805441e2000018454fb0001e080080f005364802c04933c001e080096b053f0080520c3f6c004e2c2ec0000208025b1011c44801051057c0020,
  0x8000530800251075065002a02e018030c1a97d00288532c40004805c710003410fde800481687c800149bffb000180802db5001a20802e0a8652f00000c801a080227f08b790803a080061108ba7c8006053cd0000e0801c8b00140c80280810e8f0000e4801808006df0b5d1c80241dd7bc000c080609d0013ec801e01a0b8022416db3001360801cc901f794802a02e1d0001447d8f8001e2ccd4c00220800da334f7e8806c6d08f0000c94819800ae098ce2f00000c81be664fa0033a08026d5003084802a0809e3300cca8801a0801241090b248028080139f03cef48066080089b004128800c320b5000b408b0d4f00001880560827793000f34805410ed1c003c04ba6c001e140680004608009f7046a94800c9f4b3c022e0800d01457f80803c080059f0044b880440800a13020f80800c0805c2900038880460804a0f00a344809c0801d7b109d64803e,
  0x391940180085c92900007c8060,
]

theorem S0 : RSFrame.seg 52999970000000 52999970997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510004110500114410514514400414510514514114514514504514514114514514514514404114504510014504504514514104114510114414514514510114110514514514510514414514514514514514514414504514410504514514414514514110414110514414410504510514114514514414414514514504014514514510514514514514514514514414514514504114514514514514114114514514514514504514514414114514514504514514514514510510504514414514114514514114514504514514114514514514514415555500514555514555555554514555555554555555554515555554555454555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999969991808 0x0 D0 7696 = true := by decide +kernel

theorem F : RSFrame.finOK 52999970000000 52999971000000 52999970997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404410510004110500114410514514400414510514514114514514504514514114514514514514404114504510014504504514514104114510114414514514510114110514514514510514414514514514514514514414504514410504514514414514514110414110514414410504510514114514514414414514514504014514514510514514514514514514514414514514504114514514514514114114514514514514504514514414114514514504514514514514510510504514414514114514514114514504514514114514514514514415555500514555514555555554514555555554555555554515555554555454555555514555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999970 * 1000000 ≤ n → n < 52999971 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999970000000 52999969991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999970 <= b) (hhi : b < 52999971) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999970 52999971 RSData.cov b hb hlo hhi
