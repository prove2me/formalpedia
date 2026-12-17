-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065423
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:32.736848+00:00
-- url     : https://prove2.me/submissions/56eeca90-a8c6-4975-9bc1-9becb71a6528

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065423. Every even n in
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
  0x5b918014a27d38401c8080aefd00277482a00d330c00166b5728005617708c000a080560f0045d8800e08018a7119d64803a08000e5077ce880aa01efd40012080280d0190008036399d0c0042082cf590002308034024bb80048071718001e080011b0518f48006080045d08007eb0042910054080006d08000971f79e90036084043b0000cc806e0804a5700ff2082f2032ebc029c090b3c0180c04e7c000471b80c003c059db4001e0800233024ee880561ff984016c080134f00342c80aa08004bd007e508048cecb60000c080da7d000688802a0826c47000d64800a1c8f60004e11a444005a080194501cbf08044101cd80018080b4b500090880060880d7d000064802208039e500ea1880360833541000114800c080051749aafc803e080264b024718806c0800bb9025f308046085800d00003c802a080d117001dd0800808008151ca2008058080006b19f53080c01b5850162c,
  0x3d9a58006208008dd69cbfc806421834c000e184ea00064084075f0004c8800822059800120800593054574804008018350337a48042080014b08003010450610008080002b06a49080e20800acf043584803c06e07c000801cc94002a2b523000280845b17000120806e01d5f400060835b800b40800cf109c8b080a00805abb000c30818608002e728869c805004039406ac205a34000c0841605000384804a08101f500056080040800223040a58801a32b544003608173d70005988034080005302f0d0802c0800e6b0d51a880361df17c00fa034428001e08017770020ac803e0801ad700226080c60592640016080486d002418802c0800a9300197080b203e424001a066778000a080033705db048068080044f00cc2c804602b8780084080035b00ba00801a1188d4007c0800301012a4480140824b3900052c80a80800fd100275c81fc022e84006c08002b3008484801a,
  0x2c48b800d267c6a4000e080141b076468804c030a2000a208970330000548026080015100d9308048082f2df0007c080060815ad90000ac800608025ab000f5880040805147003c6080566d463c0024032b7c005a034198003c598300005a080218509cc3480480267ac00062c9f50006608000650800101a41c4501a808005b3009e7c806c08012730e0454806237be78012c01bda001da08005db1754a4812604b6a000705049c0002c82e7e80004080276b0006608024080040f003bb8809e08457d900004c801e485720002e01dab400680801c091db05480240800b89003c74801808027530ca3cc801c04a31c009008034af00d80c805a0800869009b708158680bc0034c0d46b8001406f0800016126d74009e0305380064080cd5b002130802a0815faf000bc4822e05b02001fa0832c4004008070ed0008dc8020095ddc00b2,
  0x1c3f7402d606aae8002c0884d810000208004796cc80092080011901166c80060a4f90100000880360b425400042a813c00320411b000300800115046190803023d910001e1f687c000404a0ac00b60807bfd00e3e0803008098bf001e80839007cea00094080135d005bf880420802063001b9c8018272484003e100010116ac6880241ad740002ac3a10c004635b7a0005c0549880022080532300105c80361529e8004e01bbac0080ce470c00460800da300cf90805c08012b30a4678801811bc88003a0d5c9c00320809ac700185080340800139017298806c0229b0001e0800dd500771c80021dff3000280804751037740801a20608400580801a8900086480961a547005fa084392b0001d481ec0883bf700012c800c080017b08001d300e0050044183044000a5266b000080800cb5001460801e081f13b0000a48016,
  0x5636b802ea1ce3ac000c8221fc004608000ef08001df035bb1005a0803a310004748138080023b080036d01a0c5032c0801f1b00076480a8088bf4f00004c801608027ef000918804e149e2c002408008dd0037bc80500800233080033b00ab4500640800d8504730480780844d5b00036c800e22b0e0002a080fc650045448030080e4d3003d6c804e0802b7b000550804e0800d3f002554807008028df00aadc801208005cb015210802a080204d013254809008189dd00044480bc214ab400a80801ee3006964821c09e7dc040810296400e413dd64000408049df02901c8014080b573006a94801e1ce63800580249d8002602c95c00b80800cfb0b4a74809c08000b5026034802cbab6cc004608024f50500108030b3937000303282f0002009edd0002e7cf2b400ea080080521ef40803eb8fbac0040131f94027c08006fb003fcc809c03672c0122080014b04db70803c270538003a,
  0x82344d000b188046080064900f03c8080087b0470000bc800c0802047001e8c801e612e48003608010f1003224803c62b1bc00281f08b403240808f6500e1fc807a081c045001b5882ac0b8b8001fc08de66d00004881220d19b400240d9e940016313170001e08035bd013074804a08005950fac0080220800d8715aca4803e0805e2b020e40806c1f3798000c29d5b000543e4c8800ee080abb9000c3c8030377274007a080bd71000ce8800a8ea04c0336080274d006b8880680801159002b58802e080094f552aa4803827509c002a080a577006d7881d809bec801f8088b18016e0800c8303d17c801a080023350c0a88022082271100051c8024080033b00e7cc800204d888000a08383d10003cc805c08006f107b31480420802e37004fd8801801dde8005a091e85900002c80243fc67c005a01cd68001806875800220a16e0900000c808601ed280118,
  0x8008270494488010021408000c0804e190052b0815cc93d08001e0800257018eac808a21af38001442cb00004c4a7648000e439f84000a2b7148000e080038f0800427003f15002a08002090d92e8805497bce0000c08000c10c14f880fa08015490094d480080804bdf024bfc809c136994001e08024df0010308036083f5c001608002651b76c88008080222b000d588060080124100348880b80accc80018080311901a868807e08000c703c36c8066080069d01be40801e078bf4000808000fb00fe0c8078799abc01ea048b100240080004323c5b0828e08dfca900006c800e5bad68000c080701900a3a08018080040700d490809a0801a690d2804802606eff000340715680132080c911002d9c809810d2540046080232f0262c8800e08010a502f39c802e08005290078f0800201addc001e72dcf00012086614002a080ae6b00b4888058080431f027fd88050,
  0x2acd74006c2f4324006c083d19b0000cc803808000e5013514806008046790005148078043d140016080033501a700801a081ae0300009480225af288002a05d684004405122c0046080157f0239a0800608008cb54813c80148d580c002a08009fd217e3880ac080089bc426c0810e080022d00a67480660f13f80006606fe403e6080050900a58080a008002bd08003010057c102fc3762c8002408001d3012d00801008004812d53a080420829dd90007bc80080801a7b003f748006a10b40003008b401d000020806408002f9172128800608006f11e7b9c80245354dc00ae08230290004c880248d5e200018080341b033cf0805c478c18003c08000fb06cd40806c02d1580040080398300436880ce0299540018c4ca24007008063e9013ee480c608005a70437d08032033fbc05f20807e730060a880380801c8b097ec88004080096bca97108060080010d03ac5080620813b49003adc8042,
  0x80045d00b5b080240804f3f00070880140323c0000403eb68005035b138000408001c9042330805408006d325f128808c0cba1000520c1d34005a084072f00004880bc0858f21000100851c160af801ba0801b3102c43c80420805ea5022d10803608024c50025ec802408086a500162c8006080065b009f90804208002e70291e4802a036eb80062c6c5140070080110500270c8020c71dc40078626b9c00120814b33000440801652faac0006d1e9f80008083fb95000068802a1aeec4005a08033a1032f50801c0b7708000c1b6de0002011bd60010214e31c0066085bc9f00007080066ce4940006084e32f000088804c081410d0005a0803608002ef0267cc804429ca1400100f491400c8080b14100268c8090080a9070002d48624076e5c015c16bae4008a094c28002a18e15c001c08018490a995c80186037d400a8,
  0x83565d0004d4827c0806fcb0020c4861217a2e8002a64494c0038082338f000f64800c10ec34002808000a70175bc8038081f8c0006038ce0004c0c70380020081ac1d0006e8801c0801727001590802008015bb05d7108030083e7ad000050800401f6380062100d2c0012080010f0107c0801203df9c0004080157d00381c80500808095015fc4801e081244b00134880160457d400367f6c20002c0b56041000008804cc9141000360801e2f0030cc8104151ba4011a4e3418013208043e70003ac85a40ed6cc0008080b2bd000214805a0b5bd890000088030089d0c90000c8801208770400a60652f800d2d4eb2400060800095bb1688804e0800dc90cd4dc801408002f903abbc8042096b3000040802653017da8801a01be0c0028787be400720802d07000ea080362fbc2c007808201670002c4801201e5a0000e083a0c3000364800a,
  0x80062b05a9d8804e2128a400420800089080055d0283c9001a083175f000244800c11e8f4000608007510f734080522ae4b4004804c94400266395c000841f7de800786a2148001208028d50164cc80f00808477002bac800a080051b046230800208089b30090a4802a134018001868874800480805f33001fb880667d266c001c024c84006e080004903c4d8810c080349707806086c6088134d00009c801e09232800300803f6500b0b880540406b0006808001190800241025b810024080149f000ad8805a02bf4c003c0800a7f0028f480060803bd7005000804610f3ec000e08002510203a8800408003b33b89b08032080038f08004a900ee3d002e080261500f81080d82d6ae000c008016d31bd620801a080299b0acdfc80880a3ca4000e06aa00008e08007eb281c34800c08087a90002ac8062080d8f50006b8805a0802b69021c64801e080f9e900584880480801a23000aa88006807434016c,
  0x2a71000d0028cb0002408001150181f88032080008b1b736480100803121003da4800c37d85c0002039db8005a046ebc00d20800dc70020f080460806f2f00a3ec801a0805c2f002cb080540f03b80004080014b54eee0803c0811d3b0007c8801e36806406180807fcd0009cc808410000174e195c8048080043f1336a4802408218ab0010bc80c85460bc017808009895892cc806c08045a3002cdc80320801e6d0954a0801240197400186bb3b40006080002b062480803a0815b41000a2c80720372d8008c080d4270018d0804808023e305158080940802063013ab880126479040008021014001e0802ac5000e78805a08058a3031034800a08000ef08001910860a10002337d2c0018578864003c0864cbb0000ac8058080405d0248ac81fe08016f90093d8809808005cb012aa884903dba98002a09cb3ef00000c807208058c10017408032388d140010b13f6c001a55d1380028,
  0x8006fb055d0c801843c1e40004080877f001f14801ac2ba2000880800251472e3080ae444c84001e09210c7000018804406db7000940e55d8003e081b6a9000124801e04a690002e0dbe040056088186b000068803008065fb0008d882f408036b9025340814e02e4f40276080010f0d2eb881203063a80090080b4e30048d8801427f8f0000a04a25c005408147790018fc80360e2db8004208018c105f5a4801e08080f500085880020800ae5c8639c80180340840012080066501817080120800709024c5c80300800c5f001a9c807802ff7400060801e2b0ce8d0805808032350039c08026307ec4005a0801343001f40809a095f64001a67d108003619e25c003071a35c003009ffac500001483f40800115025cbc808c01e31c03f0080af5d0006048030080042d1863a48004080276b00060c80260858ba70000288046080094d01631480443d68c4002a,
  0x805071004770812c097ae1b00001882e47bab7000a8173ae0000a0800b2905229c80080806809000434800c199a9c001614ba5800080d0778004e6f74fc00106a8b0400180802c59017d8480b463687c000208001c90460f0801ea5d78c00040a77e4002c080085f008914804008004a30c1dc481fa0804357001700805e0800b3f1b9fb4801a08016e507a77080346ef6b800621c73b4002e080778100a6f88032080edbb0002748022080035f0964e080b604bfdc00900937fc00180847d53000194802a523870000408002f50bdf18808c08000ef0da650802808006831ee0a0814008000df236a20827c080006d080031d0c8939025c614790000e0818757000af480700801e4f01253480300800b5d00162c802a0801cc9017e8080080800fb50473f0807cb45058001a0730e4000608023ef079b2880b20801c55000c3c806e080219707328881500800b2d321c28803409c2700032,
  0x4dfdc002a028518000e3af33c001e0ffc500072083ba8500043480280800709048b4c8038080e15900010c804008787c001e0941d0003e0ea4f40022080132d000ed080060375e4003c08085b7004e9c80140800cfb777304802208002a101320080980803d6f0032f0803408003b92311988060080af270003d880964f5414000c080020900e7cc803e0803ba5001b68801e03b8b4069c080019941f2fc8382080006508002cf05d151005a08052ab0010ec801a08d7c09000058800a0803a5b001a1c80240802dc507806c8006c23760000c0801d21043278800208014750018948030a7d38c002408003370ca084800c08038e300224c8012a4bc60003c04aa08000c02cc90001217f114002804a28c000e11d20000241a567800160800d1f0022ec801808149c50015b4801a415d48000419c920003003f6c000840f45780086717ee4032e,
  0x6ee3bc02849d7954049608008bf05d1e080660800dc9001374802a023d0000800804ed70226008018080017506c1708004080122b0202c880a208005cf4002cc806e107228003a0a55c2b00000c809808024df02bbc480124dca2000360801297002cb480100801c99021e64802c03931c002a080312d01d108803a11a8ac0030080169300ae24803c08001251c5bc48054080043f96bdcc802cad79d400160800107080015d039b71000823e1e000d2074ecc014208005512c17088672080035908003c700837d000e0b1da80010080a3fd0008e8802a0800cf10013d480380800c07012724805416175c001e6d5d1000280bd660004208026ef008244800c1f21ec00320802fdd0128e0805a03abec00840800dc7001c4c800a0813a8f000150801a080490d003e2c80060ee9f0004c17e4b801a60800f310035148060080175d001b4c820a0800de700408885e008015c5000b88801a4593f40034,
  0x8004e10039048042080021d1bb75080280804645000d20800c0800815255e58804e08197c900201c803c0800be908b7048156080335b00100880380803f8b001b3884000818df700187880020740bc004633409800420515f4000e4b43d800420802383004a748054092ab9100003480e40d9b9404921151b0000a08a7b790000248030025e54000208e2b8900003880466742bc002a32e728004208025f7051cfc8018080248503d44c80060910c8003c4d2380000808005d1a4f4b0803c08001e72e4f98805208073c100594c816240fc500036080016108c6ac803c0363cc001a0801b730163d8801c39aa40000c0800469ade60880f003b7780090154278008c09af311000010800c08000c50800445014ac900520956340048080038b0044c48054022d3400b408009a3003564800201d290008a7bc704003cd8e594004643f578005c716ce00046,
  0x8000590800199074301001e0805dc1003f64800caa92f4000a08000a7219648803c132ea0000c08007cd031c08806e080033d0601dc803008009eb95d224800a080013d00e268800e0271f4003608001390181108024d47aa800365e3444019c85751400960807b8b000f78802009c14d100000880420eb1b4000c0b0fa4001c84927c002408008dda2f78c801e0c048000384a209000b408004c71db8e880301a6b78002452a500002e0f4ca4000c02802c001448015404560800823017cf881b608000b5d25e9c801c08c16c00540800b8914e3748006086820012c08013450021d882a2d450b4002a057790002e08002ab149a24801801dcc4007e0beed80012085e2cd00008480183515f4000c0811a730022d4803c07e864000e0800251080049300c9c900100801115003a08802c0395500046058e8400320800d692bb5808006,
  0x480ec00340a2ccc00260818f55000cb8802808ecf800240800191b0f670814008000efcbdcd0802a3cad0c010209051800b808000f1041ef880aa080036d0f0304804e08009f70ef768800a47b92c005a080bb5b0011d0807ab4374c002a02364801da60e144035ebdf498008008034c9000748803608d38c00280801a7d04c62c801208024cd007788804e0802a9d000e1c80600801e07002004815e08fb0210000208100080a0b700636080a2180001d0ab30c800814c40400700b496c0024080092b034a3480ae02b578002a8ca0fc002643f5680010080051b903a38805608009550f6334804c080146b000bf4802c080089f25054c803a08000893f7ea88050035d58004e08010850abf0483dc0812077001b8481a402025c00f24af678002a08007793a121c810c080e0f300300c800ea3b6b0005e08391ff000054802009166210000148046080083f0588188044,
  0x809841006c0880100803eff029fb88068080259d00f00880120810e890000ec801208009c7011ad080780800ec317426080460807aa5012c3c801838b98c0042080012508001e7022ce100266f7b640034083b97b0000b480020572f802fa1d7d0c04aab16260017408009ad03a8b880160de0240006b5c8c0001e25f5cc0078080290508586c800e18c718001c080001f07e540803c0800fbb0047b88108d1a40800aa02ae840006080959b000668800a0802527010914800c0806b5700036c802a1d494800080834b23000058801c053d90001e08054410008348026120268000a080fd2b0000e4801a0800bdd001e408088195a5000b60800b7b00abd480100a694df00000c80cc1a63ac02220802fdb00dde883a4080004706ba808034080001d6d9b488012025b0c0044368a6400340800101940d7c800c0456cc004208fb839000018802408008bd09a620802c7b6d880036,
  0xc5d444003808000a72ce804800a080230b0097688036a5da940024072dbc00aa080082901ea008058087e82f00009080180325e0004402cf38003a1d1c0c004a0803199000610802808009850309c0800c50ee7800300289f80024080023b040f808002192cc40082db52680014080553902f53080301abd3000100800871200e50801a0800a9901363c802a080128f3b19288034080023300eee0806e08007edaa92ac80d009abbb900000c8014080327704aa948016259f50009609151e900002480740801a890012ac802208097330004f880566fad240054080017b097c6c801c08002870587948024081a4401da0802eb10444908164087f2d10000f8810008051f5008e38844a096931900000c80560807e55000818824a08004fd01d6f480380324c400160800e6b09d03880203ab9f800104ed248002c08000e505b1c08010b8f9200020a36660000a4170540002,
  0x8a523b00006c80b008075a7000f34800a0803259000a3880020807bb300de44801208001f70071b08036383e040010093e53f00000c812608000c7016818807808036b9033af880b02bf8280022081af8d0002ac80d40cd33c001c080298f058dac804808002413582e480300803e810036fc80060817063000408800615987c000e1481e00024080614b006e1881000bae2800080802fa5040f788244080008308000fb05700102dc17d2e8015e08180550000dc80541404f4001c34659c00140805ffb014194801208996070000a0802808079a300627080180359a0002c2eb6c8003608303c000a081c1450002e8800c02b7d000ae0802cb305519480380800509045f8c801c6daa6c013808045ad00414c813437160c02b8081f1f9000df48024117d4c00420812180106080013900f624810a0ae36800ae0801ad716624c80160892a7f000030806c1000455015f788006080041901209c8060,
  0x8041e70037bc802613e6e8004832dcf8006408024dd00063080ae0d7a54002002bda40084043d84002e1aab7000b60802aeb0c10848018ba5abc0060080277f0006a480540457dc01fe0800ffb00461081b4026fe802d80801c8d001e388004046fb000a20802033000804805a020d180018044058001a29cc6c005a0800f6b016e80804004c50000540800257d4059880080966207000028802a08021dd00803c804e0803ee7001dd880160806a2b00b5bc807a13f0a8000a08001eb5351f4818e03fe78002a2575340054081e9bb000a84802a080adf90061a8801c0800d2d0b778080060331740072080741b0003308014080e1fd0019188016080521902baac803208003590232a880d0080013708001c914701900146c5cb0004608035c30291fc81dc08019c7000cec804008a4987000024816a0c1138042408000672d51908062080074b08cabc80240802ac5009f34801c,
  0x8002b301cfc8804a09ce5c00f6080085f00fad881da0367e4025eba7e28017e22b99c00e05c981c006408f0f400ae921ac800b633b33c01c6080017b08005b3009f31001201d58c007e0800565290d30803e0f7e040004080425501b8f48012452b98003c085cc5f0001b08048085ce00050aa86000072080a6bb0025c48016080060d587370809e6bcb0c00247f69c4001c92b5cc00020239f0003a101a3c001a0be2c8004c0802e330029708086085291b0000748022039d20008a080059f1de5fc802c0268240006080136d2ed3f8803408000a70de540822e04833c05f40800287019e84801235b0c800600803d19001758803812a0a8004c08569e70000f080120800257327c8480360800665013800803e3de61c00060809f770001b8801209de74002809d494008c08001c90319e4802a08002a11226688022,
  0x80bb4300052c80fc0800e4b00510480400816c610005ac82c40809bc50004d480b6db9fb001ae08000b3032d2480740817ad30008d4803608085eb000d40815a05c2ec004808e4ac00c60800f4d001590800c15f0480038084b035000238800c080402b054a1080281a0400004408062ad000d8880340803a510011d0804a080da29006f8c8150092bd4d0000148082080013700dbd8806e08000ad0e980480160801feb00beb0800679c5b4006822e40c007e0801ca502c3488442bd4d640036080006b08005ab046ea9002608004e10632cc80e8051684007a08003b301c0a8813608002f901869c80fe08f6b57000010805208026d5057fe4800c08001e708003290079150002093820f00001080180808df70018e080602efa6000460804fbb0354b480421356f0003c1191a8003ecd214c0070080d0130015248072307308000c0800ac1009600801e080103f204aa4805c56dd34003a080817d004b78801e086099d0000b48012,
  0x8008f500ddd080140801aab002408803005f3c8002a0800a99063214807e0b0c98001608031b100293480060832f770000c08038029f30004e3ce50c002ea9492800785ecb18000e028e8c004c080033b028044807e0801807000af8801e79cb54005a0802333000c48804208009a3024cfc802c08000f140f034801002286c0122080223109d288802a108df400760430080110022738077e14d714000208017b3004c5880123d16d4004008011050064d4806e3b744800101678f800120805d0500096c80023f70a00028ceb350000c1c7a48000c1e1e60003c08005c93403388008031988001208002e72ebae4803008048e50111a480160800a390a85e880d2080052900b61c8044080059f00322c80700c993c000808088f300e69c802e0808cab0001b0803c658ea8006e1db06c002e36948000440806ac1000818810e,
  0x8004bd0056e885a2081c93100080c8004a5d1ac0086c5ec3000900800a390040f0803a0800223044f34801460e0b4007808db85900006482340800101011614801e7dd74000102c3ee00026080130d00235c80100802c350102cc801e080004708003011c39f9004a08020ef002cb4800a08000e9027210800201b9f4001c0807a11000aa4805408013eb215a3c802a4857a80018080055d005fe88014080ce8f0011c0800a080009508001750657e50042080085f006438804e0b9814005c02f6a4030a5fd3c0027eb111ec001c0800c31004fbc800caf1c3400f23e0750004e01aedc005e413808015c08000530cb10080de25008c001808071150061d480fe0800eb10328b8802e080518f000684802a271fc80008082be0500005880060813e7700082c803a0807f4b0006a88008d646d8003a08064670101ac802a08004a33ac500802c0804b1f0045e8807209f82c01a40f14540556,
  0x80221b0066d08282081cbc500009480480856e4004608000a30a42508012080014b1231ec8030080083f002ea4800207e088002e0dac7c001a08001010633e8800407683000560a41f4006c125d140058025f4400660800f7f01bdb0803e03f66400724d7a900202080112712fe7c804203e8380096565dac008c0800eb90306bc804232d40001cc1175b8015e0802afb00262c82a66a79e0008a493acc000a30b80800200b39685000008801608015970258e48032632f9800a606a0a4000808009550102ec80280a590c00720803e09001098804808001c908d22880181927980018985de800628d852401ae3c6b58004408026d5001dc081328ed524004005a15c00180809d2d0002048050080036d8d4a24800c2a02d40006a89d7800040800469005e20803657c2dc002a0802063001860815c,
  0x1b8b003706a52d0004a0802dc5027e6c801008014a101137c80e008083ed0002fc804608044bd013e30806e08002c5080055100dd0d005e0801de1007fc8804e08002e32d3bc4800e08000d30b9ec0801c03271800260233d4001801e16c0004080d2c70006e4800208003290bef00805206308400ce08000b504154080340c0378006c0804541000d80805c08023e300c87880fc0ef71001ae0dc2cc01ce3204480164080023b080085d0093d1001e08030370030ac808e080005308000bf1db6f9003807fd0801007bae7801f49b1b600024080031d1526d880840800f2500a610800c63087800040801843000f90801a087ffbd0000748064ca8714003601a0280056080044f04c29480060800757073730803008b5d000520a28640054185b5c00ba06ecd0021c0804d2900f9d8802c0800c0b003e20803a0811f33002d5480660801ea10022e0800e784cfc022c087cb401be,
  0x33e18400601711d400720800337080040f006af9003c058dd0001e0800779014b8c800808003d7003dcc8028227e8c00200a262c001c08154090003fc806e21232000120800cf138c704800a0967c800140806a87010700805a03011c00040807a93006ad480440cb44401020800c07003c08801608005cf032f6480ae9edb70001808006cdd4640080200d034000840800bcf07629880764019c404da01a8980198080004722be88802c08002690800869005e310006080010d08006650200e5009408141d90004a4801408124b500061480060805e5700149880249bc8a000160825fc006208024c5078230807808009a3084d00803009ff2000e808000c104335080720806c8f01857c80900800b2304e30c80f6077b20009208029a7018de480160eedd00002493e44002208070ed001a8880600802d71002838801e08003d101b204800e080637d00ac9080180800b2d08080082320802d4902445c81d6,
  0x80026b00cdf8808c08002f50800611005351000a0801d3500213c801e0802b3d003240801e080bfe3008f048042080043f01d70080123381cc00240802e85000984802cd7404401980d4fe40274094374000e08029a1002c0880340802605003d20800e0802e250007b4802806a47c0138bb937401a4080170f053fac834a57f75800480a12ad1000008802880f4d80054437d6000381e12500036031444002808015b50358d4801435bdec00220800acf0731e8803e08517d30001248046080017b0f35408056080058f016e048180082491f0004e480b226db100044080fc9b001bf8801612fb64002a01ab98001a04a7f40004081d5c00ec0978c4031e0b10e803d8ca99e8000a79311c00063d0ed80018080eabb001c38802008001c9133808804c48a080007a080008b080015d03527d001c0800ae5001e3c808c66c70400a00834b40048,
  0x800dfd01377c80440800511901bc48048080269f011c2480400295440072080475d00bfa0805608005d100283481b4c7464c003e08003df574690800601f904006a080031d080062b008a31016208000352d09fc81f8080098f09026480260826a17000b9080401ab3b00036080b76d0009e4800e0803c65026128801c0800bcf72afb0800233853c00309c3f74001e083a88900055080904cc6300402084a7c500024480820e3aa8000e08068ed000d4c80540265cc002a4170d0005e080afb700591c8012581f7000660746c4006008173210006cc809005c52c011c035e64024608000bf08001370d43010018080161b000e908010081641100087080f2706844001608033fd04b7e0800606a644000c0801e49006024807a080cf790005a880044cbd80002a047acc001e0800b9b28bdb0804e37284c00540805cbf009fb48012080029333b148800c60ed3000121ae53c0012,
  0x801a7b003d34811e67752000d40800cc700507882ce8e875c000e080041909ea40801c0480a800720ae1a40006080207700d908802c0833eab0004c08058d69b300002080866300bb0c8022093301b000018802a3f1fec000e0808aa3000308803c08000b5080059303da21001e5cf024003a080074b05bdd080d80800bcb6de600806608007cfd18ecc802a080015d05c0a08014080044501c4d8801608008ad1c40dc81b2083bedf0003b884261ece54008a080013d080035f02b679000a0800f670022d48024d30a1c0036bac30000680823b3f0003d08076036ccc015608006c515724880f86c29d8008a0801da500860c800a971e8000140800dbd01ab1880401eb2380026291634000c52a05c000a03b46000300800139063600834a080009d080017f2c8f65010635bda003242739d800140802f2900509080601087300010080313900de30800801a600002a080183b009e848028,
  0x80092f003e0480481404cc008a06bbf800120801b4f0ab504800c0800d81390834801a01f678000408694000240f505801aa0805a670049bc8026059cf8003a1ca91c000e080202d0007e8800ac462e4002c087fa8300001c8052352a2800320852055000064804e083aa4b000268804242800c06224d8d10002c0809d150002d8804809f5d80004080006b080022d046081002408001e70f43f8c03e1016ec00121cad68007608043250077ac80480800a6f16dab4807a195388007608171f5000fb4805c081d18f00190c813208025d90135a0802e08002bd02388c804e069a68000601af6400200a3304000c1de0c4004e195c5800940800c73037800803c085b93f0000d880480819a3f0020588086080215f07096c802e080080f133cb080cc0801ba7061ea8818202329403420917319000010801208267ef00019c801035eefc001e0f9750004a,
  0x3571d8000a2f445c0084565ddc02ba08005db002ba8801c08011fb0e8530841401efa8002c05a2f000100f7d1000308a2130003c0800a39002c2880060807d090029dc804808ba90b00003c800c0800617007c2c806c08009430b5fa4804e080063d021c30804a28415c001008394f700008481460fb8d000240802e850afb68808208001f70759cc801410d614004608ba10002a03bd3c009208001330d1b5880240809b930001d080180843c99000100802448cd8800b20810ccd0004bc80500802581008d8c80a8075b0c01b017b8d400e473ec7c0070346bb4002a0800ffd0433f88140080036d0048b880601b8938000a023a3c001202c8b00006081b4f70007ec806806a6cc01f8080c3d1001534821c0205f4001c06435c000e0809d270003688004224730007e2ae37c00aa0e91a00306096ea4007c,
  0x80cc1d00061880800802905043118806a5708940030023b5c00140801c55004f64807808030550006ec801e08946b1000110803c11aa78001008007c90038e880020588f4001208026650d89b0807c08021dd0013c880387dec5800f063ec1800060806fa30078ec8024034e7c000a0800049080009d393781000c17857800600805c09000798801408008a5003580802a0800b9305d3a4804e0815e450020f08042080130d0cb74c802408007eb2c44e4813e27aa780142080017501550481b8080086903b9d482b608034c9003ac8804a77326c0022081dff500117080448308d801d422a8a0007208058150134cc805208065e3000d0880240800abd0031b0800e080486b0006148040080e311001df4800c080416500326480020801ef700425880460800ae502b80c80021f1b2800460906e5b00005480600825dc90000b4803008002090a1094801e2129a0000e0802813000d94802a0820e2b0003d0800408030fb000cd88068,
  0x3f660c00062f7408005007059800281bca6800122c53ec0078b2c854001a0800fd91266e080100802e0d04bd80804e08073030013448042080025700af208050a7914001080341f0008227c1740506019f6000a2348d0c0102d3d5e8007e080243d0025dc82160801645000cb08046652d34000608007ed0874088042085dbf300003c801e0801b6b1eebc880180831d810000a88006d61e74002608004a3005ed0800a081794d00009c80860f083000126677a4005e08001c1040950803008008e1001d708024080056502074880325de99c002a080973700a8708046081912d0001a48048598a34000c080042705424c8012080031d00bfe8800825b9080016084b1430001d4805a24e268003008003710162d880480800a13b76a9880060800de703f21c800e0801c0901d450806a080135d09bd5480cc8ad2e4013808001df080023b0180fd03d208010fd000d50824c,
  0x8005c9090ce88024d652500010020490005c0800aa903795880580807eeb0118c880200811ccb000ff88142080810d001a94835c041404002e080017f08001fd058a7100020800fef0f194c804811f4ec002208018d1000cd88038123538002e1d739c009e0802e2d002ed0801e081a9a100070c800a080062b0e0b8080f60801f0100200480f6080684d00034881d4026a000060052a4000300841b7f000060806223ebdc0012082fa410008f88052081249100099c805a08056f300d3e080de3f405c0048080026b01d1cc8024081598f00111c800202739800300800acf001658803c08926330000508022452db4001a1f05b800ae02b8c400ae080102b00d00083fc0ae41f100000881aa7ba13c008a081ffab0000e0802808000b5026970801203ae6c0002d9e088003a08006fd008bec828a084a2d30000a0811a0809f61007bec801c08599450001a4800e096ec8001c0801e4d002220807e,
  0x802287005cac8032080076d0100288006088131d00002c803c080191501a9fc80cc1000137091234835e03d4a0040a0800e2f002be4805e080059900b1f0800c100338006201b064000c0800ae506c0348096335770007808030b9000a00802a01ccac00880800a132a58a4807408016e1000c2c8042b2f1b00058080025904f080803cae0a98001e91799400023c1568006c02ab5000040dbf7800300804dfb0136c8802647c7ec005e570d800048080875900165080360800a6f04a67c800c12cce4012e080008b080015b0b1e31018426b21803b0036c08000ad955f4000e08001a5023f98803408055d900087080d4084b763000188807007c66800c205b26402a402b8fc005602945000360801723000a048004325f5c0036daf97000320806c9b00027480160426600038151b70000408010212b4d1880120800b47004f148056,
  0x9c2d00032020fec001006402c002c1180fc0084a488640036058f0000a608007f70a655480206fb504001c2b81bc000808a84f100001c805a083a98000ca7ada0000c063cc80034080082706c7e0809c080017b85d3888026029f8c001e08001073ea4a0809c08344cb00018880067280bc00181a251c006c08011a7007334801e1a07c8004c029d000018024870002a0821fc100090c80260800c0b199a9080ca96942c000608000710800097060811001408001a30e1fc881a208000d3038d3c80ec1c058c00d8349e8c058e08b7faf000080801601c3ec0024d2dd7c002a08001eb00ee38800613ef3c003603324000060800a99256cd48066080002f07a058806208238210000c4802804656c002c10845400c608003b9010a9080460800425004e84807208005030468008036243d8c001810f53c0024,
  0x80038f007200800808000a7080041b04279100b21da4d40032080524b02b0e880400800fb541c838800e080043f006a84801008054130002f480e4080065b017f1c806ea76a680060019ef802fa67d55401f8082788100007c8270084887700028480ea086cf55000130804e9c4c6c000a1539c00048080017b32421080020beb8c00220800cbb0cf9d8803804d228004e080a1c30048a4807608160f70024908026080014b00b23c8004043644005a08c0f8300001880445b23e0002208018a703b4cc803008587bf0002dc801e08001d30a21808066299c3400181253dc000c0814c8100021c801e08004fd006f90804808f2e00012063d44000c1652640014226c64001e5ab500006608129b50002cc86820881d000e420f0b80150080015d08005f300ae49001808044f9002cb8800e0802d3b0ab244800a080319f05c02880d208049df0215f48002267ac0000626758c00b2,
  0x804f49000a2c809019ad2400320800a9300b410806a09de63f00000c800c04ecb4003e0875d2500014882320804717001f8c81be0801d09002eb8801e5ad78c00763a33e0012ebee7f400662dca180094082cfb10000f0813e08186250001448018080df85001524806e0816ab10002688046080079d00843c8056081aa1100095080cc0c80380096080871f00f6ec812444b22400420800c910396c0802a0808f99003c0c80920802beb031e8880400816a51001ae88002cd36cc0046085cc4b0001c8810a080f30500193c80b4080061fc2a8e481f8050eac00120807b3700c15880060d66e40214080016f1374b4802c14ec1c00040904143000024807208010af1ab950802a080098500611480b409f6fc015e08003a1007e2880e2080ac6300030c81580ecc24001008006fb1ae26c80300800b1b5a897c8006083a64b0003d8809c0800313006900801408002f5138f5880a20f3e9c0082024c900048,
  0x4cc26c012c643e3c007a0800a311890588114080007f08002230992f100360fda8c01c0046a7c010e297198001408d7400034089167b0000d88018bcc238002a080011b019e9c80360483d8004e080441700737482fadabde80018080260f000858800e0800b2d011adc804e0802d1f06b53081180800a21132cc081fe1308e40086511a38003c08177dd0002c080100587a00014221bb80022080055106495c806802771c003c7aa70c00360664000012081224700337c80360801e130024508148022da00066082aedd00015c809e15c0b8002a16fa14005a06d8b000180801087001ca08016080024b17c154803e080006708001374d61f901ba076074009e080078d0132e881fc0a18b0000208bd6b5000074800c0d102c00420809815001810800426d9a8001a0411a4005402762c001c21ff5400120800ad9024f90804e,
  0xcbe904034208003710758d881bc0800ef90ea640825e2f9134000601dfd800300a1048004601d73c0036080001d612d20806c6e43a8006808022850359d8806a08018d1000a1480120800551032880800e080006d08000891eac25001e0804adb006098805812112800b40800af1007e908026099641500001c8034086bef10000b4803c080025101c32c802a081870006c08000591a3f88807a080139d01024c804c0803ba7001494809009f9a8100000c80c60801645026e80800e3e254400a80834b710005d4822c4c04c406a448f31c0018080060d04c754800a0842d7b000090801a458d04001008001a501a97c8038080037101aa7c80823b2158001808003cb01abc8803008512ad00019880483706c8001a0803161016724801e2d6b08000408204bf00009080080d9340012c0800e6b00fdb880240800d0175e12080106a6b0000260cc1fc001c30698400080ab91c0004,
  0x81bd3f000458803008000a7791f088046080179b04e78c801e081b6350004b080bc080122b3fe43882d008005e7a64eb8800c02878000820800aab00f03c800e08099cd00022080100805a0101914080264faa4400160801931000d98806c06d1d00038af388000040800e2100a248807808013ed009f1881d00810b61001fa880a60800ad903e93480480802ae303df2c80bcb9917400d603172802be08065a1001f5c80aa0805a3b0059188006080076d01480c807cd5a3d4005ab63d60006c049ed800441fbd00004008000c70538808008191170009c0800905015c08802248840c006e0cf0b80030080259300c788803c0802a2502b34080f008005d50029e0801808041bd02a290801cca48c8004433365000ee0809ab7002cac81621b1dd000487e774000321b1cc4002227aea800200805e07000fc880a00801fff016e18800e19511c002e08000d30144608032,
  0x829c450001b48010080df1300102c8014ca1f5c00280800e5d00a17c802602b6a80024552c20001008000b50800943014281000e0b43c4003a080398b023970801e083701300014480785318ac00260e8c8800480804aed0080f8801e080374f0013cc808a0800757002c38819808008db41954881180801e8f00a8a8800e08003df0066ec85289d5d24000a0800c770011b8807e080042d03576c81b8080434f0011b480460803469016d40800c0801af30a87c8801e5bd6dc005c0805d550005cc801208005510149b08016080001f1292f4806608014330dc6f88050080e449004e688010c4fd88006c100000b26400080d441c5a8003c11a3a0000a80f82c001e080010708003f501df110012080051500438c802a2887c80032080214f009344804e0882b8015a08041f9001854836e0801181000fe8803c0816d750003b081360800b890194ac805609e547700000880280802831090f188042080009d017cf4801203ba000014,
  0x807d75000f98801214536c00061f248800640355b000140803e110008d8808808007db005958862a0800841013d64806e080307d002b18801c08002cf0ccab0803c0800907011238801481b9b00072157dbc005a080028308002e3040899003a083dde9000174800808001c10e342c80129bed90000cca0cd80012081d12b0008bc80ba08010af000e20802e08000c108001b10c321d00180d43ac000808010a30050fc802a08324a7000290809407fa28006e0825895000f0480240804f750007cc8006080018d221a388010080161500cdc8805a813fe400483e462401e81f5f0401721917c0044608077f3000644805a081d13d000200805e0800cb91054a4807e08009590025688030080078b4bedd8805a0dcecc005a4393800024080d5130055688084281c7000961227e4002059611c00060d01c80022064e6c0032079910005a7073b4002808000a3118efc8020,
  0x801c730daba48254972f7c02aa0804e8b030d68804e4139f4007e08036b90532e0802c0808225000b3880360782ec008a080030501d3a88064d00d4001e20803f7d00586481840800c2516f29c80aa0800b03009e20801e30569c00189f54ec0060633e2c001c080dee300024c8006176eb000080f4820004803619000b2cbf67c001e08002a1010a708006dac88c00140cbd1400660800061085cf0805208013373afa048066450c00007e0a7904003686ec9800380801357001748814a04478c0082080076d0020d0823a08018c7006b1c82d802389c013c0e0c640072080594b003990808c0800107195568802405431000225a3b64000e080ca930088d0803004a5100030873c10005a0259c40022703158010e081c06d0000e4804460a34c00700806e9300e184814a080f605000180801408062d70003f88048,
  0x4b50e0000408a2407000018801a14f83c00f00c3b3c0142080008b02b200817c081910b00219880a00800a81384528813407a2a000d820b81001a29465540048083556f00017480321935b800304de08801e00800175009758810208507b9000104801654b358004e08014a10132cc80180803497053274802608154d90028d0806a56bc8c008c080089b01f81c800a08003e5006f30801e0804879002f64800201a630001808007d30967a0802e08005db8a375c8252481c20022e081be1700014481740801625002874803808005cf05164480303d7aec00460800eb705760083ba0824a3d00009c801a0836e71000068801808000890d1bd8807608299ad00012c80780824b6f000b7c801408076850005b48016082a7490000a880020cd48c00360801b7f01fad8803608161270005ec80120890a4f00002880120801fbb0f98ec80040ad66400d40293140006080f60b001108803608068e10081ac801c,
  0x1905ec007095c64c004e6d9c980044045fb000e8083a717000060809808002b30fcc7088503767d000080845d79000140800c0b6680300000880101ac178001a0813bdf000614800a5433c00036080f8ef0001bc807e09ad37900001880083c75b8001e2c3444003c2571040016080e71f0008288072080052f76187480420800cb3404880801204691400426f16f8003e064c1c002a0801c8d00143880a2141184008208000df1062c080260b069c004c08038c9002304807209b1abf0000188096080102100101483020800d2d1b3d88800c0803581000b3080580806695001b0081ac22bc58019e0801b73001ab480880859c050001a480120800cc70014b8816a080143b01025c806408012411500cc801e080e77f0001e08062030cc4001803c7540012027d58007c080e01d005f708024080021d06ec58804808176a7000f1880428188ec0092080658f003c108018,
  0x80036d7c82c4800801a1a4009c09717400420804229000e60802a523e34001011814c00243df6140030797eec00500807b4f015364802a080d42f001d50809001c5d000b408008dd001ac880600822cc90002d88006080017b009fec806c5b4a34010e0800fb5008c4880de6e9efc00280807ead000b04804e08903b3000120801808021e9004e90803e0802dc50047ec802808002ef138e1c803c5e290c00360800dab006240806608004bd0de3b480867f05b800d6a771ec000e089aa690000e080a808002e31b2a10825217a38c0252080caed00068881c207a8fc000a0841e9d0001b0802a50661c00fc0818e2100267c801208044530034808030633720006e080ba2b000d24807c08e99e700006c805c0807f390003c480223a1c70002432c95800380806da5000208802a0861261000094803a10a6d000780acda0007a5fde24001c0817f3500012c8020,
  0x80061f01cecc804208012b94364a0801e0d89540054080f7d30000fc8062080016f03f3b8803a08006b9061fa4807e068b080024080103d00f000801e071e440084080048b048fb480240432b400140f827c0060080b7950002cc806a0803a15034ff880bc080085301624081bc080b66f0036b8819c6c6810008a1837d400125f6a18000e081330f002284800a08042890013f8801a0800067080015b3ca655006603425800640804fdb00cd208098170bf00198089377f00010080342ead1801d6092b3c0096c2194000300ad4a0004c08000e505a8b8802a110ea40014080fff100017c8030080230b0032fc800cc0d294003a0805e73000c60804808000290800359269df1002c08134b7000338810039b958019808001a505725880fc18c8100008081411f0007c08042080079d0a589c80fa081228d0004988366080279d071ff48162028308000e0814add0013ac804e080028d005780800a,
  0x800e5709cd3480360801d7509c5f881140800aa901bac08004083cb8005608003a904c39481d20803d9d0004f8814a0800f29502a7c81445289cc0020195c1c003c32666c00042933dc00424aafd800448beb80000603996401a40eca4c00f4d4b2cc014608ed4800060802db5003ebc80460807bf1005460802608029d500409481da307a200058515130000c0a807803185e4c88002403fa200062080035f0072ac800625e530002e503e44002a08004a30253e080d80286b000ec0801949079c18804e1780dc001e9fda00000a08000d3080014b099865005001ff340028080181d01e084801e4b2ac0000c080016f02623881141800007080006d27c18100140800c2500fe388012035a74025e0626c8011408011a7004f10817e080101f0055a4822408002cf021d5481b6046760003608003f108007cd00590d00161472580012,
  0x8034bb0045e0807e06112400ba92fef00004030678018e8fd73c050808001e708002dd009b6500021939b8002a055d6c001c083a8790002f4802a080357b000498806e248fb4002408000ef347dbc803408174bb000e04801e08011c506ed9080c658b90c00ae032b3801b6080029318d104803c70d9ac0008735884003c5c83ac001803506c0042080015d9b0cf8801208003fd020aec809c0815079001f24801c023f1c000c0800acf6c48fc800674cf700014080018569cb48804e5f94bc004c080033701a37c8350082155d000ebc804e83f6a8001e080133713f2a480dc08317e900099c803601ef18007e08008f503a14c824e0291800022080794b00057c8014027c4c000a0800e350198008014080b713004c4880280805707002718800609b1cc003c08045e300461480440800b6514e85c8088080046904cb8480740c6f3400a00800d8100ec7c80f8,
  0x8018eb041a74818026802400660e3288000ad8408c0012080013d53eb008036075dec00600a7d29100000c801e08fc58000c08052ff00078080200803167000c40802e0800061029cf481b208000c101c880808a080017f080033d012765001e09dc100018b4080000ba0d91d400482d9b0c00940800455016404803e01b4e8001c08009890bb9e08020081c987000760803408000c1055f9880604c141800683d05f800040801feb06a26083980800ce5002a50804c080148d06ebf88012080780701142480a208019cf0d8a508044081246d001468815c04e610029201d49c003e08311cf000050800a08008bd00288c8138080025f080080f00678d00126fc6d8004a0c92eb3000004801e080032906f5f8805a0870a5f00007c801c0800d8d61a3f4817c083306500016480160805d41002e98803c080004f08000e905e3b1005a30da1c00140800bcb08486c8004080043f151aac80980807c310074cc8034077b44001a,
  0x800269011f4081a00808c2700af0081b008a00db000020809c03a258003408005a76a4a00801870791000060803413065e8c805a0da25000841ac358027c0801ec104239080a4083f080016056dcc00240800b891f6f44801406da9c0054d99364003c08002d703173c800a778e48002608003d114e0fc801611a180003207c52c004c808f2c003208032f9012b60802805541000b608279ad0000a48016082af59000a38813a0198ec02ac0800407004b5c800c08033cb0005fc80220801c4500ee50804208003290c7c4481700800c070030ec824608043cf00116080ee166a7c003208016db001de080660804ec1000a0c80183c7874001642b6e800260a493c0004080009708000ad113c4d005a08005c900327080080801ecb018e20800a01e654004a02bfb8002e08000c1565f2c800c08d6fc000c080059f004c74805a1c5ee800ea0408cc0470,
  0x8001f3063264804208023950126a8805408003350f18008006080a3e1000c9c8060267fb40002034af000b208007ed00a3d480b40435e401ec0804d65001b0c819208000d308001610110e9004e0800b6501d3dc80ec080607300115c80e20801615007050809061149002be121efc004a081a000082080010709a02c80240800089080037103e725002c0ca04010000048064019914002c0800ce35eadec800c080376101192c800c080a4ad00806c8066080033b004f40800a4068b400382b2dac000a0800773006e2880200800e57040318802408061c900542080660800f0d0d50ac801e0376b8000408372250000908038080092f023320802aa7a64c020e080142f11fd9081a642d81c0018080060701f834802e06b238000e0800359072e8c80b8c7f1ac0032034768009a1fc8e400d408008152118f4802e138d50000c0800ceb00832880aa08024fb00154c803a080006708001610c6cf10050080a387001a9080b8,
  0x800dff005634800e0801183045aa880060808b07000ae4801610a400000808000e39e2fd08004080016f05bbd8806c080123100a5f080087ce10000100c16200018d34c70003c08006415b7ec8802417ca3000620c2644004e08001cd01667080762529cc007e080c181000138801e01c6a400540800175012dbc802c0800ce500ea64801e53f170004208045bb0055fc8022063348008a08020e700daac802608097430003f88072022d0c004803dfdc002e080962f000708832c6a71a0049e0807361000814801e08de979000038802e080042d00d50c800c080c6cd0009cc806c3b4264002c01dbe4005408007c30fbfe48082040b48001a08000d30b369c809c08038b704b94c800c4377ac000a053b80000c0802d89007f68806c080025f019a10800c2dfc1800380800b5173fac8809a080121f00365480060800dab125688802c4557b0001c080045dc182288006,
  0x18aaf0005e080115f3dd3c480480805945018bdc8026070dd80046080e4cd0002ac80020800f170da8b88052d9a4fc00560800265028eb8804203b8f40018080a00d000e5c800c08000433eacec8048080352d0052ac80060802b8d018fd08054c052e8002e08847c00740228f4033a080006b05703083980800617031240801c5b8168008608021e5004354806a0814c2d00094880500800463093118801e08049b5027c1c80100802f830022bc800808063170002748016091e16500003080bc0800665003c08805a0800c91001b3480c408022910b08bc802408006b903885c802c08027c1000a9c80181d239400160805117001440804404b8080028143bc8003c01af10004808015bb02f5e080140b555800240532f0000c080058f0054688034146910002c0b5418000a82fddc007e0809c7f00ba78805408006ad02fa60801a3a9c1c0078080eb85000194815c080357b01e98c8718,
  0x8f599300002c80cc082187b00011c82682968440152080beb50003808348080062f06f35081ce15293c005a04d3e000280809cc100d65080064057a40008080a4f300cc8c8006931ac8002e08002d7688ecc800c080035f0c90b4801e080038f009f7880060801c8b014a2480900801393000cb48008080ce470029cc801c042bf400600802f41082d948008a27a0c000608000a305a9e880103940f80006086642d00003c809e08001dfdb1cc080420800a3d0723ac80100800c079c0c0c801e0800565145aa08408498b7005520800287008d6c800e080009702ec90807254049c0046022260001213589400080802cb7001d6c8018aeca0c001e080244304ac00801c24fb5800123ed6b40020080326301ab94806691b3f800060802803000cec80360ea3a000520801915015a1480540801c2b004c44800e0a4fb63000008800608180170004cc8036372f40002e6d7b2c001a,
  0x8001332b125080b606141400726728800024045c2800185a6898000c080079f006e50803a72e9ac006e08018df0a59e08046c87b64000c0d058400324cc3b8003c080721900302080ee080220f000e1c8042661a40000e110374002408058c101973c807c080716900441c805005431400280811ccb003bf4803201b9d0001e2349f400a204c6d000222006c400360804445001da08002157bc40004059f04004e071a1802a8080017b72317881560801af305719c84de0802cef00078080480800bb900db90802008005ad0029308006080028d0303f480940955d2b00000c814608591c50000708018080189b0061c0802a059e0c001e5827300046b3a54c003c5c466c000203f2f8001e17c9a4002813a8a4002608001af066670801c0800053080031d126f19003c08006b9d166a080360809463004014800c43a61c00c8,
  0x34d204007e88e3980066031d8400669ff44000102cb6e0003608001cf022644803808006d912ba748004022fbc003803003400c0082a03d0000c4827608e2200042080ec4d001f4c801e08003f501d3e08052080018503c834803c368814003001e8f4004208027c10010208038080013301dc9085a008077710043d080120c32dc900000480160221a0003c0800e6b004f3880202566b8006a0812b6b001c8c800c080114505fb2c800e77a520006408052c3000dc88012095004001e08001bb0f99d88032082f09b00055c800ccc592c005808033c1000e7c8060b3eb3c00c007aea400f0080011b0a72ec808421e0dc00380802681000dc480ae08000a709ec4880b29ade2c00260841837000098805e093f0c005a275b98003005a25800840804859002430818608001f708007ed00a7ad03660801ca50014e880260e5484007c0800e7500dbfc8012,
  0x80fa510001d081a20729fc002aad64d80074080444b023950800c14c648000a08005a700468c800e227f98001c080028301dc708044080380b0033b8809a09786bd00000c81400801247055abc8130080041b04629c809005f9dc010e08022250d7748822e08013f322ae5c80440802ac502d46c800a08032cb00f600800c033c4800080a636cf00000880221555440026024fb800342d82200038a32170002e7e47dc00c80f130402fe035ef801880802263023ab88046080580f02b35c80c60695a0000e027adc006008004450e5844807c080c2bd0002c48008080ef6b001e44802a02e91800cc08001a301ed1080340801b590045d8802a0ed7bc007a01bbe000d20915f5700004c807c023cc401682f6c4c002002bb4c004e06e0d8002a08016c301ff0480e8080394d00159c80964a4d0800a2080abc5000354838a08053b9002fd0800e,
  0x8006a3055908802602051c0040082d8fb0008c480421b2178002a080cf89000714802a31adc00012171f84002408000b502fc34804202af90003808099bf000fa0805a22fc0400e80591fc00260801e1707855082880823099000980800473d9e8002accbf04015e0802f57000b98810c398f1001380804945000420807e0800137100e3c8030119514001a2443300040080011b0205b0810401e908002e081e25700051c801808151750006b480022f3d98002a081efdf000134802e080a8c70015d8807295177401b808adac012c025d2400160831a9b0005d08104083b09f000608802e080581500326480720ecbc800300806f1f000228802608003cb021aac801e0802c2f011080806c747c08000c0800223162650800a085e80b00003c80b40804b0d02d5dc80440c284c03700b02440006085db59000060806e080018d84396480dcb3d1a4009e,
  0x80325d0018f8801608005110067d4803c080518f028e9c801808009ad003a748062772970001e0b4554007608008bd03013880082756f80022080427300066c80780802fdd01d8a480204cfae4001e08153e50034d8808808000b3016c3886b00803b1b00069880960d4f5c001e027d90008808000df080063d012d21001abfa6640058b4de0c003e56f80000420800be9010b448028112e8400360801181142ec080720800cc7007fa4805608005e7002830806a2e0194007802a954008c08005090ae4ac803a080575f0073e0803c080006d1d73188056080077900614c80720802ba501aac880720800a3d03e654800a080546d00606080320821721000274800a080025908002770298f9002001ffe8037e03257c01da08086c30021f883820803c7100765c8018029b14000608016eb00a488800c08015cd24b160801a08080f500046c800a8c0778000608ea63500006c80440835af10001b48024d01a040022,
  0x800269012f84808a08a11010000d8803c08000c108000d303b76100740802ec105cf1880f6080ab8900350c800c080006d136984801e080008922f9a880a00804d33004ab884ac078fe000f4080183528d8f88024080085d18ba90800208017cb110fe48058d7465401c20824e750004088020080042700a618801c08000e9033e4080660800b990056f480d20c2d300012080015d08fb44801e08001371ada50807e6db804003803b6b4002a0801bd100e59080060318d400726fdb4000d0632220001e4be5ec00260806db70126b8802a18b2e4001e24b55800300d0538003608104bf00283483f4c8dcfc01820802c35008110801e07cc54001208011c5003710802a18052400300253cc004008c3f4000c080006108001a307f6bd003608017e903a398832a0800d03027d8c80d20800f0d0dcd40809809f9700012080c23f007b4c805203fc78003c1eb130002c0803b390015e88018,
  0x811d1100082883e40802aeb081300850082f900001e0800bc3022ef480160827deb000258807808000e5080024b023119001e080303700c60c800c0800043065bd480600800067156ffc800e027988001e080b9030009bc801e08000e9045e00800c407cd8000a089268100002480243096fc0078080021d010cd48008080422900526480662f7ec000220801a5118fdec8056080155f009d30803408009250482588114080285d001740800e087354700019c808203cde000140aff435000008801608000a715194480900800239750ccc8096282780007408028bb00da08813c0803c53014fa080e00839e210001a0800608055fd009ed4800c0e062c003403a8e40194027a0404f008b8a1700005480020804b070062188060080bdcd006158800c0800c6d001ed0803a0387fc0072080142f009048802401d5b0004e082060b0010ec80720801a2d002730802008010a50010708024093a3f500002880b8080335b0025388062080a74d002dac8094,
  0xfbfcc00540561f4001c0809e270006848012082f36b00052880c0b6ef38004e0805fe300047481020802c8700118880020801c2b000d84805ad94ef0001608011a5003c9c8030507e040014169fcc0034080623b000f84804e0800761047ce88248080014b00e0088198080b2c3000418805a08005290451cc803a73929000360814c7500333c80540806e29000d14806606207000620801835002e0c807c08001190111cc834a2b4200009c0560680058b56488003c763620009060828000124202ac00080800397014ef4807c080160f0194dc80660831c850000a8805008077cf004f2880220325a4001801ab2c00240800c0b012eac80180802db5007df4800c080075705910c806e03a2b800060800eef00620c80840807beb016dcc8010037d640090060b04006e08014e7014a88800c2b1840003097e16000300800125080013300e601004008000bf01de80815c,
  0x8000b508000df0a08d900aa081fd210002fc80a8080615700c47c807808478eb00008c807008002d701aa3c817008005775c920c81a24c17c0000c08018b9004b7880120801bef002acc807208046030004e08006080024102f19c801e0805c87000b28800e08007f70455d4807e0807597007c40804c08b0e070000188498080c5c3000438800e0802507001f6c807608003c7039bd0803e083227300037c805e07e5e8001a08002510721e4801e3cf5d8001c08018df014c10804206f264007413054400361b06c8003c0800b03009a40800c08f9f800724facbc003c2e5c74004c08001c925f7c4819e080028d019b48812213b7240036024ed80054080006b833f20804608001990399b4805a33906000443987f8001e08022b7002bac803408033fd0018fc80440238340058086760f00009c832004d43402c2978378004e081eeef000114801a46cad8001e1fbcac0016080001f080058f0f960100aa,
  0x8008210021ac8052080040904494083de080016f00adc483203ddabc000c0803445001a1480783e52ac00067f823000301074100004ce2c6800440801e6d09574080546054b8006c08000590a9340801e03890c001c0800e8707e9b48012020fe8003808001fd0a96d880be0802a8300de2480b408048ef0005f4801208009d9008130804e1275b40032083cfb30005f082a6a64d940022080062fd127a0806008000719fd3e08060043b60001456d7a802e8157d980004081d4a3000720801e0cd14c002414ee54002a08099c70018d8804e1f1e8c0036723b40001266b124007808023f900e394805c4d4e0c0016080c51d001fc88030a22a48008408142e1001320809e0800b2d00254c80280800acf0026f48024083066b00006c80060803457043b00803c02a67800c608004a302b5e4802445086400069883f80032086129500022c8076,
  0x8005a70686948024080062f00f45c8026083d5410001488012025364017208000c502c880806e8442ac001e4e7c580126212c8402e82698e4005a08000f19d8ad880180802f4d0006888016080605f006fe4800e9e8760004c1590d80012080109d007d1c803c022adc00669869a000300629400030080d21f001860801260b664002408000e92aa50c800e1db1c8004608022ed04704c80aa080022d01082880520800c5b578fdc80a80801871003d5c855e32371800080817b0f0018888046d77c240032046bb80046224d5401920809bcf006318800657857400b00801ca3046c24808808001c100a3d4807208002f915b448802c0800617003aa080a6081fe59000534803208004c1020db080360802975001ad480360800d21002038801e082fc9b000164800c0586040036080072700a4488096097d5c001e080a4570003b08022083a6c0006080020b511860803e,
  0x6a9560002a08013bb02288480500bc59c001e01e3b00010080059500e3d080140800d130052a880581d0bf80036080024b015474801e08001b708002870105310030a41e10001208001670800185014cc50050084be2d0000ac8046a6ba2000b6080035b25f4cc828806e98404200800ae704fe8c801c04500c004e08004b1027510802a5336c400a20800bf5063fa88044082b6850005908034080038b099b588006080728f00cbac80cc0800641109aac801208000670abd80804ea49d54003c22725c001281757800240800c895e8c0080066ff57c002a50112000140800209489718800a8b254c001208002812d7bc0800e0800139c812148024038cfc0096080079d056d108030525f500040119f10008c100002b6cae288010442c680038099c380010b444e8003608008bd01c4ac8012024ee80078080298f008a7880aa08002c504686483c00821ca100010c804c,
  0xd0489c0016073f38005a08140e900248480320842dff0000e080180800dab003190801e3a9a84005401981c001c01f6440014080629b0006f4805408001f304053480100800509051234800e080183b0488d8801208007db026d348024062884002a03b6c8001c0801a87015b10804808005b3007080805a0568740030080003d08001fd05f3dd002408016070011f4805601d308003c08000673bfb00804632c5bc002608009eb0110c8802a874f9c000c026bb4000c0801951001f2480900802fe70035b480d6080312702ab88800208030cb0689248078ae9a64001008000ad080034708e83d00020b23c0001c296aa800269f1e34005a08696800340800713022920801e080294707d42480080beb1c016208023f900071080c0023890020408158410003e880900834df9000268820423d52002a00801f9d06f760801c08001250407b8801e08000e34f89cc801212a7580054,
  0x83ad2f0001a4800e468ce00054080025f090a28812c331fa004080800b1503a7f0803624fbd4002e0805053026d18801852759800180802263000948803c9a8ab0000e6bfbc4002a080011501f9c0803a084ccc002603f200001624180c003c08009ef00afbc80c8081215d000914801c08001259d53b4805a080125f1d28608012080076109555c809c01d49c018e05ef180034061200001208001b109666c80500812e7700047c80a603621000fc04c9c8004e36cf3c000e487cc0004e084557700008c800a0806c0500f0f080bc01a378000a080040942ab9c8014080564b004b7c805e037f20004811aa50009e08004930566a48024181c24005e3e2ef000140801cc9001418802a0baa6c0090080429d002ec48112081a07d0001508696861d2c0014080dae70008bc80100ddab4006e080110501774080360201c40018,
  0x80109d0039c0809608312400741bea04001e080274d09eb10801c84b5f800ba057bdc01e80800a3101002481f20800089027bf0859a080032b005cec8024080058100805c802a024bc0002e098314900000c803201cd80002e034ee4002c01c3b400180801669000f4480ac0a380c003ca270bc001208030ef01f2788026080211307f544800a08259df000168802008010a5034f78802808049e70004c88024080011b0215d0803c3055c8004828b9780084087a2f700006081c2a1b97400de08021c1000ea08096080018500d194844a0901e000060819a4700036c805a716760005a0810c3d000864800e0800cfb0797f081f21673bc009008005cb01961c809a080122919cbd8800e04ee840006080010f00f77080161103dc000e080187f011de880060801981000bcc804e0831b6b00038080365a082c0052514770000802d5e000301009000082,
  0x80009708000bf402299004e0801b55045b5c802a080b01b0024b88034100007f64d4f080560801db300082480a2080002908000496b9e0140b808009ef001c5082f608c2cc900001c80300802bcd00c97c831e8179d8012c080038b0461f0817e08050ed00666c804e08003b94fb19880420461640050080141b0f8eb4801008236410000b4802c0e7c1c0004bbb03c00320800d55004fd0805e08017c900318c803c145b24003e0845649000220804008003770093608036080078d00fa748008084ac5300006480dc08049df000e4c803608071c901a1c080063747cc0018086650f00009c8032080135707bc2081a20f90b4052a08005d50299988028081a353000a68800e080ee21000464801e1393a000100573c0003c037ae800921aea3c000a080006d08000fb0285f1006649272c00320801df500a2a0812a08001b18e202480360811543004860804408007d319d55880100800a131912f8802008012fd0fc148806c08000672043e0800408063ef000798800c,
  0x80024100d8cc803c2243040002080f931000ac080520a5891100000c80380800edb003afc80d6796b000030108de0003208015f717bd5c80240814ed500112c80460800a21003fa88068080146f02f01880963e944c002808039830008dc800608023f302e410800c1dddc8000c080183b06df208032b25c1c001e090cc0700004080fa08000c502cacc809e080127d0677f0803c080b45b001888801610f134000c08017f500bb74801e080006d2f8bd8804402a9d000243cf3f8001e06572c00e819ef9c04fe0800067080008b13584101b0080378d006ae0803c01bcd8002a080021d38c904801a080011b027320807e353cbc0010374d6c004401dc140046978a50001a2a0a2400280988ec0014081de790006d4801208b4b8300002080c67e340c00220e9f100038782c60002a08dbcc00780394640028080e16d001f8c80147c31bc004e,
  0x822f5c001608123fb000b4080120800f4300a65c801a1cad580030354958001c04ecf000020800ed1190a6c80a805567c007c080e37d00258c8096345a98003018be9803c208011f50f54148036085bf910001888036080c70d00211c801e08437710000e0801e08005a701ef34800a06c8d00006152c7c0050080049305700480103bf82c000e27a0a8002808005770fa278805486f4f0001e0800cf1020acc804401bb8403f4088ca40332a0d3e000041b862800141fd7d0000408018370022f8800608007b5b2af0480260800c730bc2d0801c080f2410002588020080422f014b4880700825079000228800e8f3a4c00be08044fb002d608014086e8800700800cbb02d70880263bdd9c001e382450009a08003290315cc808a08192a70001688066080060d008ab480f208025cd012ed8805a080391d0004cc83ac08054350034d4839e1199f0000a,
  0x800ec3001158840e08006490caf5c801a080024b65e8f88040bcbed8005c777a9000460f61bc003e18f458002a081624900038c80120801fd301f790801201d2cc00360834ecd0003a08178080026b00d89083c2080007f02b1a480b29456d8002a099da5300000c800808010a3012d54805e07c638002c1f3730000c08019ed014258801202f95c000608012313aeab880061f6b5c006496927c00502b7e240016080429d00382880b4080229f0009c0803c10000293715f880621174ac00120800c6d05d9e08078193fd0000c0839dc10004888054377ab0007c905f580048084226900016881341c81c0025e080411101dcec836a086e3ab000030820a4918bc000c08006b912e43c80d8092a9930000248020031d6c003a0824a0000e03ba1c0064080018d0197dc8084082d76300008480120815f9b0021f08008080013740e9808016100125f003ec48074,
  0x8003fd00d65c80e00805b79003bcc82b80800b7b228f7c808804437c0066af944000080801b41050410805851ed0000240800dd50239b881fa08021b501516c81541db35c00da0a70d8005408005270551c0801203e31400d2080eb39003958809a8f0cf4001e080386f04a05880260800e2f006254801c5702c4008a080433901da9080a2089033100003c813408002ab0056e48046551b3800de08005150cc54c808c05d2b400760f9978006609324c014008003b93e713c806630482001420781ec001809e77db00000c802c080136900124480107797fc00388bf784007c905d0c01dc7b8584010808077e1007aec80640807dad0165fc81860804e8500ecd08006080247f016efc80082823a4000c0832cef00019c8054bf0e9c002e08a588002609b83c003ca4f39c0076086ad8006c05caf00024098e23300001880d8,
  0x19b84002401a874009e0738280042081f963000434801c024a74003c8213340014080033b2b66848034080901700132c80a808000df08003a903a4c500080ccde4000a08003b901bc6081b60800d5500176480b008005ad090ea48102a32670006a080e22d004734802a080669b005f288026d89b2400180885ab900002c801254f7b8000a08005570086c4803006e37c00aa8333c0009061bee00114080039704ccb8818a196df40132080018d080035901b901039208039a70014a4816605a6900008dab70000043d8bb8005608005e703448c800637f34000060800f4350b5048034081fc19000204800808c834001e08004fd031d80809a0824be700008480367397a000b60800c73222b44805e0801537038238805008006fd0031b8805402b3300022080042784f2dc8014576ac4000c0819937000a0480d008008290465248026a3e80000342af0180066,
  0x9477000207663d000b20827ac300009c8002174878006408002e757918080e624127400523e3c1003540800b657d8998807808021c7010a288008080425500acd8802404f1e0006408019b10014588002080015d08001b103979d003c08014a100b0cc800c108f9400b404b61c00425ed098000c080033b03e6c080cc03902800a608002dd006b1c80780804f670014dc803c65b65c0026056138008e233214015808967c90000d4802e0803ba5001e0080200800f6b00de40800c7d6fc8000605431c0046080097100a050807202b794008a0603480078058d880002080130d001864806c0804e790154c48034082d5db00036c802408000970800115030b4d00aa7f54b8030a03f0e40002101e90001c0803b590004c880f610fd7c003c068244042208239c50006d08024207278004008012fd090e2880ce05f48c005e1319d0002a,
  0x811d77000a20806e080285d0cff4c816803e3fc01c80bad17d00000481e408039bb01e9fc803e10001a304d26081303e778000380dd590000a080033500990c8002ba4178001698ba7c006e027610007c2d92e801a60801cb70540ec80340800c2501eb34802a087ed000f00469500026080004f080014b0d2645001c1ef30c001208006f10221888048154578001801f4b8028e0816da1000f54805c09b5225000014802a0800e1700248080300805f2700032080a80816e2b00079083d608000130e75f4803c161c64000e1a75f0003a080048102964c803e02d2200012091362f00001c802a082d40f000818800608030550029a4805208030fb00db1880480802875001fc88008080018d08001eb00e2d9001c03d860002a6cf1a400020903e80058080033b012b5880120800bb70037148008189c9401188eee4c012e08000ef08004cd0212c901ea0800b9301e21c803611b5a80054,
  0x75214008405dc44008a05470000b45cc0f802bc82b420015c080269b0711d8817c108bf0023808007f72dc000802402f358000e64995400060328d0001c08026f5037f988026082661b0004c4800c044e6400c0080c3e300988c800a08012cd03d260801219920c0032088379700006880a8080178d002a08802808010791b8a78810e08006cd07487480180801e2501effc80080808d7900eeb4803a0800623b99cb8802008032ad000d1880700802a010011e880120836e030003b4816a080014b080016700e5f101260813b61001c2480720252a000dc096f4800ba0cfb6400320800ceb005c5080523f591c002c084426700028480b40af5c4022e23c83000b20801915000dd482000417ec002a0802add001bc880100860d0300007880c0080509f00a6c880140800bb70fce308070295470005a32a42c00120333a8003c080007f15dda0801a0800e8f0089748046,
  0x807a11012f0c84927af418001234ab4400200801d5d0216ec800c080061100e1ec801652d160002cd49318000408058d3007b00803802c210000608009490265dc801e0536f8004c08032750015908008185da0007e0800fb541113480a0081058300080480c20801f010094a080902f9fc00006080af2700109c80400257ac006208018df0b9e108004080b3770019f8807208004ff16d5d4803e0800b3f9c7a4880523cc1bc003801b2d403e40323e401bc08e591f00001c820a08080210071208016420b7c002a035e20006254155c00fa08001b7c50f2880240800199009720807208e825500006c80060801a21000f9080600800a81010ad080141393a800820af044000608003ad07e3d8802c08045ef022d6080d619da24000c08002e309b06480720559c8000641f154002c0800a3d0262cc8004ac17e4007a3856a8000c0800b1500434080d2,
  0x80011908003ad0606f1014a077d540006056f7000140804ce7011888800a093b10700000c8008d5ccac00480800f7f00130c80126d0910000c0ae583f00000880360802db3002af48054521a1400600800bb700b65480100348240018080597502eb84809008003cb01d88c801a080002f05bfc08060081d86f000080803c02ed08001c5094f001320800ef901428c803608000a7080044f02a601081e0814c3900026c802a164830008a0803ae10050b480160ae210001408003ad12d588801008007731daf18801a79bbbc001208025e10076d0802a08310b1000394802408001eb080026b00e2f5002208004e12e7eb0801408001370800449023b49002806fac80038023668000408005d1048840802c080016108002d70140a9007808259c9000698800442e970000c080202d0039d880240928b00030076950000c08002ef056b08802ca28fc000a82584f0005201bf5400cc04f0bc0114080021d3327cc8330,
  0x66cf30002a0801c8b006c84803ca288d4006cadb5fc0042548e980014080ea4d003580800a17af6c00500a9c6c0054080044501718c805a080179f005a70806668bf3c015404941c00c071295c01e01bc174009c0266f40002080004908001e724d8810030080481301b9a0800c337fe8010208502550002a4828e08018ad009748812c0944859000010803a08000d301a25c80d238d1c8008408005db01b750805c0821107000188804208bb2ad000064801807a8cc0036080062f0aaf688022080e6ef000264806c0806811006e64806c2db85c0174080008905634c8216080ca69000330800e93beb40040066d4400380802b27000d54802208206630000c0800208010a527b534807c0843cfd00036c80d40275740012403e28001608eb81d00003c800e08032d10025f080c64e49c400429b85e000be0803605001d04819208000957e1f80823008498f70004608058,
  0x9567af000010805808005955ac2a0802601b2ec000c080dfd50002748148051f54002021f58c00060359e0007e11ae6c002205b7a001dc08025d90077f8848c09581000400529b0000c01e3180006091d85300003c800c49a67c0012080195b0033908032080cfa90002bc807c93ee740038091760d000014802808077c5000c6c803c056d9c00140800d1f4df7c481c0080033b332f1c803c0366e4000298edd800a20b30bc000a0816ab900066080420800e590018fc803201b56800401fbe58000c0356a00024cf9f18003008022e1001a2880061ee12400300c74f4000208d13d7000058802408019b510b9408022080689f0002ac806e08179e30008608312080417b00fdfc805a03d56800ee0800fd100474c824829ea74007e025220002808005d536a410804806f90000360aead4001229ea100150,
  0xb2a79c00560806f61018188809c0800c734d4ee0800a080f7e70013d4815008000e30148d483720637380032080c97900665c804e0398c8001e063934006c3f7d1400c06f4f3c00300e4f2c018a080045d00e400800608005bf00327c8002020ad000040800d0f371808800e1225fc001e08ea50011e0800185063234806e0800859080094d001aa901b4080005308000831eb4f1005a61da3c000e1ffac00018226750005a132c44003c08116db0004dc80828e5ae0008c087051f00018880060800167018f94807608c87af0000308002080d12d0039a4801c0802a5f020cac80480800199062a3c837a08da10004c080161901e348800c0814c8d0002a083e60852ec1000064802a080107b000ec0806a080eb0700018c8006080050b0040e08092583d74002a0800b7b037288804c05c5b0003c01a5c8004a08284ef000ac4801032502c000c080010f0a125c808c861e9c0072,
  0x80524500038480080423440010080019115dbcc804402fb04001e0803c17006218801c080755f00c030801e0249b4003e188df800160815a43001fd48012056c28001e05a27c006c0800371033504801808034ff00b31c80060800ce503fb88806c080020b015a80802008006075576c080d2081da0d00044c81920803095020fd88028085dd4b000048800802fff800d008011ab00364880060800d1f00392480120802e3300073880120304440002080ebc10005e0802e08000590335648056024bd800e40241700550044df000424912bc00684021b40030080411500346c803c037fb4005e08005ab002a488072683f64000608001cd010fc88024080010f022dd0803c0800ef904c2488008081d42b0006e8800c10c390004e0811ea30041748118080044333eb44825203ee8000080bbf3000de08029030e3164802808000e90692f4809808047710006948046080049dd91aa88012,
  0x4c120000a362e7400260910b55000040801c04f4e8003c31641000300371d000200867cf700005080820803139005334807a4bd16800885336e800ea07503c0024034e84006e0904abf000010803411e7e80002b1f2e400b20457e0000e0dcb8c00581f574400388a64f40286080059509937881f80808c6f0033a881e6080142f0944ac8072063138003c08003fd185f40806e0a0de400244dee2c008202d9780032020c44000608bdf8000c60a970006c080058f50be2880040800469038850806008183a10000f080440804dc9008fa88024080023974c1a0805408013f900704880b8049f6800265040ec02b0186ef400501af45c000c35ac1400163cb98800f808000bf038018829401ebe001f82c6510012c0800aab001a38806a028794005c17e3ac0058,
  0x1cb7cc001e0809c2f0001b88018042e68001e896cd400420800167014708807208032a7008b6c815008053db02e0cc80648e27a400080a75c400cc08002efa824448148d7de1c00869805e8002e080052f4438ec80300376d403ba0241c8005a3aca0400025455a0005408020e306da488052b7a3a401e00800935199d948020513a1c00b4145b3400120800c9106de98801c59efb0005408adc2f0000188254080059502c3008048080011908002b304ebb1000a0814dbf00030c804859c39400260805419011f80800a0800527027f248050080022308003ad01a505006608008f5008800800608014a10194b48084080121d0e4b74804608000f126a2a0802a0800119080012502391d012829591c008208102790006a8819a04c3dc033a080008b029eb0801206158400140801877032c74802a0ae23000b80809b8d009900809008178cd00012080da155cfc02be080059f003a908048,
  0x72000019a080292102a3a48456211c6001380804a6b004b5080300801ca506a5108018080476f00dd20802e0944640048087426f00012c801808015b50f09e4806008009ad168e4c803c080132d0193d4801e087c5910000f0800e93cdcc003a08004fd004e00800c19cb7800240806d730005a0803609738e5000024803808933c002aad5450001208000c10800119014add009a081fe3b0015a8807ead979c00a8804cfc000608000fb08004bd02c3410006080006d080013703305500de08028bb00682880300800293c63b5880120800d8b0bd96c805c0803029049dcc816c10554c00bc2e002401a20412080354104e80001e06f1140038350e3c00180800c958f06b480300801e3d03bccc800a08005cf002c1080cc020b680120081824d00094881a00800ad90410988088027048000608000bf0350ac80500850beb0000dc8054081e29b00007c80060801541000d48805e080014b08001cf045c9d00060800737016da0806e,
  0x8006d3005bc8811a4d09f4050008002650663648004083f3970003b4800e080e46d002720800408000a30800115063b59000608005150c6c0c807a080ebb10033b8801c080044f0115e081d60815ddb000254801e8a3c880006033b2c000608001610cf760805a0800ce32101248016082c4370009c08008025fd0002808078830001e080323c5dd4001c08029e9002694801808007ebb4a85480ba426ae000e6081add70001c4801808023a7000734801e080019100eab880300805297023cf8805e14e0bc01d0bf61bc0022080392f00ca68805c08001df08001fd040a5104142285380016080013d010914806ece9f00001e08001250b24bc80160800d87007428802608002ef007c4c806c0853c9900005c8082109170000205c8dc00649f49bc001e0803f5f0011588036059d840014169cc400240424640028d602cc002a0a27c80080081b1c9000578803a031b5401be0447b8007c,
  0x9d4b8000c31ea5000440800c730f1a188034a30b0000440800cf1001a188028080013d080045d02cad90002080049365675c8052109680001a557e7c003408f09400240801f490a1ed480326288f80024087c4290000b08078352100007212d97c003c0829c0f00089c802408008bf04265c805a0dbc08009008466850000b88112543fcc00b4091c49700002481e801ecbc003c08006d938fb1c800cb73c04006605aad002f4080b27b0034a8808a2767840040080223903027c800208007370c29b0802e089975100003c80260804e1902c798804c4a0cd000240801e2b0009d8801208061cd000fe4801a2438f0006c080007f052e38806608001c12e77348234080435701f09c8034081a663001914800c0800a8b06a404802008004c705aa9480d08bee7c003224eea000c40f0b28000e0ba09a50000048010080077300a044801e1b92a00042c093e40072,
  0x80817d0001dc81e6468278000a080c23f001a7c8068083128f0000948012336c700178150a80001a08006b9498c4c802808008ef049f2c803012b874004e080001f0800059cd9b0101fe021e1c00620867fab000040803602eab4000c0800883043a8c801008011e71021748020080bc77008e6480a2082306b00060881d403715001901857f00228a26f000036108fcc00aa08021c1003c408018080045d008b908088080150b0048008056081391900038c80ae09cc5800d80802329000998800415e1c0004206d05c007e080004f0800115148d410032080016103d9b481063d7cd00096282f24004e0805623025ff88002080ecbf000314804208000ad08001df09ee010070080028101b4e080264ff33400a6080a0b7007b188170466cb8011a34753400fa41fe800440080011b0800517018401007e080b2bd0022f4804c080470500066c801a01f3d8001208906dd000094808e08000c52025d88078,
  0x80017f0094f8808008050e3000488808e080139f000c548042081857b0000a88066ad60c4006207f5c80070080022d0313f8801e673e3c005a080c383003d68804408ccd8b0000208090080239500fa40837808008bf1a95f080ae08008291a32b481fe0805b2b004f1880c4c3fff000020800d2d07a8848046084b3fb00006080300421800020080f02b0041c0800c08017a50c3778802e080136700756c804e92a1b00048021a200018178290004e0802a55009774806c0800db70bb56c8080053a8c00480800aa90df9e480c00800419100ea4807008004eb00b034805a0800083080078b032c8900783028f800ae0800ad9003bf4806008005cf012564802631bd000082080050b08006cd00462d00480804f91002a0c803202af88002e114c8400f041141401700808baf001844805e0801b7f000ed0836c08004b100ee38802c068800001eb0911c000c08131e30000d4802808000250868d4804a08006490052188042,
  0x8c65804340800e950099a0800608012bf06db8c800c08001cd023a1c8082037d88000c080098f002160801e12c53400780800d015305a4801a080402500d8408036080028120fa2c803008f065b0000348070d1373c001a08008830087a080580a89f000320800c73452d5c80480811f75001acc801c766dc4034e08000e50195d880b408004ff4d7c00806203655400940808951001c5c8032080150501031080342d1a880002080e1f7002c6c803a1b0f9000200960700006035804002a0549b0003c0800ec3001588804c2215e0057e38a0d4001c08039e500042c801e080014b134eb080200807baf00ad9080240802f0b092ba8805a0800641004ed48012080f6350005b0800408013af0389e88008080463d000f28803c0801f4901fcc0803408009fd19024880060800101ac73648002080031300642880660895fb1000034803c08004ff00a5ec820882038c004eaf00c800080259d80130,
  0x80187f02c8a48006b2c2780006080043f00657c80c80802a1d05b39c800a0800cf723c6e8803c08000ef411cc08014066508003c0822a750000a0801256de740052086416f000078800ca3e3c000d85df2d002a23324340466080033d00e580811c08000bf1bb6488034082027f0016e0802608017f31557a480060832d97000598801008187ed0001f8801405ef40004c090498001208003f103de848096140b08013a0bd10c009601dd88000a08023c500b934801ea42a2800060800fbb10a28c802a13dc88000808034370027f8801e71838400c008001cf2e1224800a0b920800660800b93043e8480260800c5f0938f0800a0800133456a14810808005b350f6ac808c080017b034694801c08003551b4c1480560803c43008f908052080c7bb0025bc803608008154316a080240800f250019c8816808009f70215e8814a0932d0700003c804a082de0010201e7cc002a3e1b480040,
  0x3912c014c081ad490017d482f80a0e240044080775f0034fc80101053fc00600814ced00092480080847f8f0000ac802e063480000e0802ec302456c807e1ca1b8011e0800823018114836608001b714b860807209bd18f00000c804408003d703e00c8042080163d002a70800c080026b033068801e080146b0af604801808070630103cc805e08005f312be50807808008bf038c40802a08702850001a4804407a4c4002e06bfb80024080112d14f64080cc9b46d8008a080012519dc34c01a0801a1100dba0803409490800083283a8001808001af017a3881962cc66401460886d4f000080804e0803ad5011494800c895c0405ee0800a990164b0801c0800a8103e9b8802a08002f500f5f4801201a04000625d31b4002e2a11a0000e0804045004a14801803233c001256743000040803bb90175688014081980002e08010b1000d5c80320355c0015cd57b08000a,
  0xb0fe1400080800ce50d3da4802a080018532f1e080b80801ff303af5080440809caf0023a881aa080259d001c3c8100508644001423a96400b80805aa901700480481067c400620800827001c58800c08250f7000370801c0811ce900169880b42542b0002c061ec8007e0801c13008b348036b1a8b00304136188001408001c1080062b008381002408005036ffbf88118080064d034878801808048790011b880260834ed70000748016080a0ab0011a080bc244fb80024080007102d76080540800943006e188078083c8bd00027880c4c29b80003c0536b8000c0800aed046230800e64df8c0042080132d005d7080b233dfd4000e0800a570485f083d0cc9c3000360348540080080279b01886c8096270f8800220803cf10149ac8014080077941b9fc80400807321004f8c80502e1744003c0821d0f0012648016080095f05d228803004f6f800020801393002ef48058080014b01848c803c,
  0x946b9c004e086eaa900015080020800ac10086b4805e0b96d00002080560b0103c4800408003590493d480620803091003e6080d02cc7c0015c080006103e4d8831a338834000a08001670126c080500de2e0000c080056525f4a8800a082ac4007411a04400c6329f0000460898ea50000248054126234001a080007108000c190d7a9002e080016103d70480380800463a2a60c80167bc7e000d408004fd0080d880420802eb7000f8c81600800151031ee482fa76eb400018081246d00093080380800bb900ae20808a098384003a0800c2f291468821e0823ab30000ac80e8080bdeb0002dc803808011590077748036080186700337080900801e4906f550803c0858080034060810002608006d900c69480643a9a64001808016db07a5ec802a3fcd6800140800cf7148c908036137474000c349694004e081e14900013080880800e8702ff40800e080015128c924806009673c900002c8010,
  0x28ec84002408434f300050480ae08001b7019b0080200801f3901c840807808169970002308154159618031a0801c1905658480460800c251019e880267285f4001662d5d00030033510002608001cf01d25480520254a000980def100042081e44b0003348004080015108004e1014ebd00540efd0c00420802cdb082608805608003a1005c6c8106c5910002247975e8022e080085d00d48c808e08001390c51c0c020968f000034031e18001e0800061261c2480180807b9b011f64800e1fd4b0001c080004711050881d614f12c0102074438004804c1f80022080664d002b7480607ed7f4006608001372b5af88006081b1c300015c800c080023b272e1480668fcb08003e4b6b2c00a8081437b0014448250080023300d7f480f648af8002c6adce4c006c05923400040801e3d0e835c801a6fbce000040d9e48004408007eb4a6f508022,
  0x6f797800880800971c9d6c880a20804bdf002d848006080025f5656388066080405d046a64806208091450003b8802208b80c007e01dd7800320800779088624800408000d3075f3cc06c04329c00b6088d4250000388198080046904f498800c02e2100010088b90007a0802ff9003d048016136890002a08123cb0000e4803c0bc1fc001208001e70174c08062081a1a900008c8058029bd4000c08f26f300003c80082a095c001612a4580054366930001a064d5c0046080008b01a6d08044181b98037cc7eed000540801093000fa88008230d68006a90a47c020a08016750011d0800c0398b800300801fa500421880120809ebf00060c808c0c631a700000482f4080380b0024ac80ea0809521005c008054140e2800300803a1300048880360365fc002e08000c7027c9080120800b5700831c80720802b6d040bd880200800175028138801e0818af9001ccc8004,
  0x80548f0089dc807202257800fc0801acf000f00803203767c0052081f480012080006d049df4804a8d7c40008a75a64c00520805fbd0186d8801a080010d071fd4807c093162f00000c80c2035078005a2bc10c02b6019ff80008080132701b5a8805a42ea14005e02c05800364ac6ac0278092455f00001480b408036b901bddc80180803b89003074800631f08800160801615124fec807e78f5d0001a06b68c000408004cd0abce48024081948f000f8481fa26de780054021650003a0801d6900414c802ab986c800060820cc3000a8c804a1995f800100800449b6b818805c04d1d00076080279501368c808a03099000d80807c810066008032080c7cf00758c809c0978447000014804e080023b01c3a881e40800043080017b48d801006c03121800860ec97401d404034c031808dc08500002c8042080003b0ae740802a4e04dc002a,
  0x80089f001d6480021a3ac8012c080016f00f89080a801e880017e0800c5b67fbb481e8080042d077a64802e080074b00472882e40801d41006230806008105230004d081b40dedc8006695124c0066080006d08002f902bd71009c08002a500e358800c1bfd8000320800eb70012bc801e0801b41008d2080122a0044001808d8d1b0000748022080021d32f148800603126c005a384f18009c080dfd5002fd080da0803379085ea48262080a8370048d88068123a48001602e53c0060080007104194c821608001df011790801408003c70238d8807e09c52c00900800755280b94807e080009703d270801208016b500ac0c80d69e42a0002a45db3c0024d0a19c008c0d339c02282858e4007604d670002a0800a3d0071f4802608dd1000760ba47400060962cd300001880bc099080d000020805a03a67c002e4161f000660305ac0374be402c00a0,
  0xc9dfb9000004801e0bf1e0000a0802029082734802c0819f51000ddc80be08098510003788002103eac000c1e6c1c0010028d1c00d80e148c001a11799800040805363021150806c083bea9000048808c089ed5f00002080a6100001f080009717c07d000cc8d9e400a8082641300069c80064eb220042008000110800101268fe104320808f3f00093c80180803401003f6c800213a67800180800233124c1880281d2d580080080997d0003b8804c08065ad00105080860805d410004b4806c084e85300026c803a080015d08001a50d0b79000c080263f001e0080121cd09400500296fc0018080676f0002ec80b40800419003f74801008010f100b85c803808011ef240c2c80121d18b0002401f3e800420801d1b001da480040800fd93f330c800608005170202508038080052f01bb2080120a997c000608000ad0302b0801c33d8d8007a080210d0032bc80be08000e5080010d0127390008081c8800240807a4b0029508022,
  0x56aa400945dadac009c0803853003ce480421dc220003c0800805013c68800c0802bf9000930801e0801da5003894846804e87c0008050a34003608009a331c4f880700820dc5000108803208039a70016b4800414e764000e27b860000c7f97080028ab8688009e09b744100001c8034080065b27231c804a08002e7ceffc08066080051507d6a4805e03ab1800188a889800200800925001b588022080f77300060c803c6883d4001202cd48002a35357400d8b6cc0400b63b03d800300802db50011f880aed89c8c029e0802273010380804208025f70457a4803e1a948000780804bad00c950800c08014e71ad2388600080083304a8588046032eec005abceff8004e080e66f000324803608064f900bd30802608080cb013b8c800409c3ef700000c802412fe94003016a7540098080045d009b8c8016080179b0d2918803008002cf898668800e,
  0x1e3ac8043e023d9c00620800abd1d5828808a08022030028b480044cd61c00301c6044001a137f780046080148d0022d480363893a000020809d610002cc800a05602800265201b400240800053080015b05440500dea7fc380018080011912867880a60312cc00020800407014b58806651739c00ba08000ef022ad88388316008001a080446f00ba0480126ea710001608007790dfd04800247476000580801b4701bf3081340815df70000b88264036ec000484be870005887ca800078215bb000c823b900005809657430000308060080285100075080443a1af800886bdb88002a0809161011a6c80120868f95000180801e03d3a4008c0309ec00de0802f4b000730802a080246b001384802408004bd00448c800a04f5c0000c08001df028848802a08003971124f4810435108c010e9e7b500198cb3e00001e,
  0x2fc6c0005e08014cb12e55c804802e2fc003c080049d005ba48020080048b3bf4bc804e08046b1011c60801c080002b057bb880c00800337341958802c13cb10018008037f7013bd08034080033bad5ae8802009d6d800300803c89001a68801c080010d6992d080240801615003078808a4095b4000c1952c400060801567000e10807a10835c001c080020b01df4c80782f711400083e6d5c00600804e37026ac480dc0ef4cc019e08041b7000510804a047494013e080ba53000320804608005ad00279c817078140c008e03e7d800840b20b00116315a2401660d5ca8002c756400001008000a704956080060800313009e4c804208005d52e49108168080007107d280808068af80000c08015cd001b08801e08a98fb00008c802a45a8b80060080129700e4f8807c0800829277e60825ac92be4003a08001757cb67880b008001150203f8801803e6680010,
  0x80011501bb7080aa7b082c000a08008efb2a598802002a118002808006851508e8807e2fb6bc00d410435c000a10b4e000a213e4140044080b71d00051480049d962c001a30d79800400817a7d0001088008080e5570023f881668372dc04d01454d400b404a2dc0030081641b0000dc803406cb64000608014751abaa0803632ce7400925fee500018059c6000280809bb70001b08002080161b03016c804004b48c000e080204d002ed080100803b2d01cbf0806010aaf000540801169001848803e03616400580f6f3c003e0800e090eba0081420800e170549cc804e58dd600084082da09000108802603037c004008000b50187bc8024080023904c644802a8a549000742b728800f007d878054c0814bd30000b080285763c000181e6930000c04f308004e034c1400a4225154002a,
  0x8000e30800115055a410030080009dc2e3e080180812a85001a708018082595d000300802a023c1c038660376001cc080108505fd7880a232438400140577b4001013b564001ea422c0008a08005fb003e348006082252b0001208054cc37680092083269900012480180a44ec015015badc002e08001070146b88066080002f05253c8024045f3c00180a0c14003e01a0f800461d18dc017008008bf01f2c48012080009d9ab758818008000df0227a880e2140ab4006e122a28000a0c8ba400361be7a80006080095f0042cc81208486c400fe080052f00e050831808057610072408060080012561eb8080340800049080016199c3d9003067cde800182ddb78001a0433b400224fc4d000080a720000100800be901b36080a2080004372539480fe0800c5b0027e081a81aaab0006e16516c00224c9470000c08002e3019a888024,
  0x444c0c001a080c9b500195880600800107956f38807e0800449164cd4801eb63f50001e08093550001f480160ee788006e28932400b254f1c8011c08005932cd010803c0f09c80010080062325d3e8802a080122900294c801e08014a1002ec880140800607006080806406bf28008008010c92b6538800a18bdfc00a40e1d7c00760800b1b042a5080446576380064080022d027420810401c31802fa50f9d401248db5a4009c088d7a900003c81b208018b901a6c080780841e63000290800a080051b003924800e0255e0005e0802e370427bc802408b5fc01864a9550007e71d264002c080538100deac805e08000c505f1008066080010102ef44800e0b7128000c088400004e081522100029c80d202f540020a01e8fc001608035c3001080809e08000ef080016f00f8d5000a3c87f000a4080aa150004a88012c2ac14005808000a30f24cc802a,
  0x809e0b001704804408002cf080069d0051ed004808005e73304fc801008002d708006f10080ad00080852f6d00009480720801511031348803a078fb400c608005f304c18880020700e400222128b0003001f3500026080036d375f8c800401d6f4000e08005a7383000803608010210042ac800c08de85d00001c80120836fc10002c8800c08a829f000040801e08ab3c002408024dd009d1c803a08002c59a8618815e0800dff032c54856a080026b2384c8822e0800305009094804ea14140001808004fd004ed080540c4288007808004c101d8e88016386b5c0072c2d6d8001208030d100060c801e277728001424c3200010030b40006002838000720800a6f003ef480c20800a49002ba8801008005813631388006098034007208166690000a8802c0801615001210803a08000c7080018d01a785000c22fb24008a0220b0001e080099b002bd483000867b050000fc85281f452c001403bc840040,
  0x80269f005be8811ac8c084003c080461302d044803608011390c3740800a09ff95b00000c800e667b700024080035906794880280519a8000c0800a49069d20800e0623d40018409a54002a0800acf0878c0801e08894e9000104801201f0a0005405baa80012080009509e9e4803007480c007205239002b00801fe70359d0822e07c17c006608051d300160880260806b2d00b884802a1bde8800180805beb0147b880180804a0302d24880247ad080001e55882401c2089140f0000408220080b1bf009a8080b6080187700b2ac807c08010f10023c4800e08001fd0e2a00800c0fb33800663178b4001603d1100026080017f08001bb04403d00462097d8003008011a500a8488020080122b0244a8801e08f22f300002c80460800a85068a90801a08019cf092d8c801e020a400070080015107dbe080480803e33038610807a387d9c064608110410000f0822e08a2bef00008480d8,
  0x80014b033b38800a0818c23001ecc800e02300800420766fc005409818c0016082a100006081a6ff000f3c800209f86000e209452401e608049ab010dd0822a156afc041e0e9c40003c0802f4b000dc8801e080024b06329481e0081405700332480426eacd8001a0800d2d2c141c801e0802d3b00149880280d7dd80012060a5c003008107a50009248032a98260000a0800685002f9480140806f610008fc805442a42c00360800eb900d91080343006d80050080001f0fe998803408064270008a080140808ed3000b08801e3d5d6c002e0656a0009208001eb051a24801e092216500004084de020ae40174080136700419480bc08018d700251c8058080341908ca5481da08001bb559440801e0800fa10284648038788bf4001e080047f020098808808017c9068f58803808002d7080059f005ac90004080023962f4f08026080d463002fcc8006080758b003428800c083f23f0000a08084,
  0x89c88003e7eed1c00820801625280ea8800c0b6790000e06567400be08000491b8aa880541179f000080800dff00938080281000b8d00861080300a371000200243b0008a080060700c124802a26be9801a8d90758048c08015c1111cc0810802817000020b90cc006c08005e700556c803c08003fd486d3480b2036c18000c023b20003809a44c7000010805208664ab00003c80020800f170017c880480ab4b8017808082b50034f8800c08004fd1193708012080f86f002c4c800e0801f1b007af0801806214000ca0800c91443f7c80080816217001e948150080093500212c80580557f4002a080006b04e4c8802c30b4a002be353aa4039a08033d30491d0800808012b506a720807601c5e400d4027bb4002808001fd01278c803c081b13d000c6c804e0c5fb8003e08118b5000e9c805a082cd23000758803a08196c00c01803e40026,
  0xc16d800520818805000e94803008000fb05a4ec80b4080815f0004ec806e020990002a1a1d0c00ac08005f3849d448036080aee90001f8800c0800c5f002940804408156d70004a88054032a10001008002652c71b080a256dc540014a5402400720801d99000b60801e0800d4f001de4807c08010f30ec6f484d4d24fa4007e0dff98024c0323100014b3bb88002208054df0007ec80d47b0f1c001808005276ccf4c8042b06b78004209446df000014802a0802051000b3080e8080016f014ac08038080298f0032508048080468d0340408016080b9ad00123c800e12b548002e080061100d2fc801a041bb8000c01c3d00016ae7bb400065f12e8002a049e0c007a081564f001e70801c01b1f801385282e803140800029116b0082e25ee14c0090080025f14634480580dbaa4007e084de510000908032080245f000f1c801008a85350000548042,
  0x806221000cb88046080b76d0001448026254110004203f5ec003c08095b700d87481e60804fcf0008c880dc087409300003080780ccc0000620de02c001c0800175080070900d3a5005a0808f2d001ef08078080184d000d2080c008005e732a06080ba096c0c000c0800773004efc8002080004943d3f0805808010b1055e60802602e1840018068fb400c008015bb001294815008097b700e81c8282400000208000a7862c25407608000c708002590289ed001e218928008608002f92a2924807c7a1e640050022fac0022080098901a19080080e93e0009004cb40004e026e6401b682bc98003a080014b04355480180800aa900194480062f46d8005c0800059080050907f491005e08126590001d48024439b6c00f01cd43c014c04b00400f033b6740312c54df0001608004251121648036a65a9801029542ac001402cf6c003005e75401200ca782f000004811a,
  0x80085900d468800a01cfec0030080022d4541c480320815e51000be08012080094341f72c80220ae228008c08009711e2060807643c3bc014475909c00e00cd124019c08004a310f2fc808a0802e7907c7a0800e03563c005208009350208e0814602033c0342080057700ab1080c608002ef00753480a20aff40002e67398c0030080492b003834803c0c77c4005a08001af250278804866ded8005008016bd2472c8806c052eb00006083529300004c80040f465c005a01c758003c0811a1f002f10801a080224f000f3480583aedec01fe31be7001aa0800cb5036564803c136dc400200846fc9000064809608007d320d89880ac0804bcb006a2083ea08001150699b4808a0789a800200800eed001208803c21a880001248b9b400b20804bad005b68801401cf70008246800c00320806c7d00057880122b2df400340800025080011b0cd2e5004a,
  0x97968f000018803c29a57001be080fed700139c801e0803d0d0254188004020c70002c08002cf012ff8800408076c3000990801e08002b3007bcc806e0801d23002138803c0805a4d01b820802a0698a400ae0801087012850807c08016f90249d8813ed0f14c021099c78c00ea0801505000b88831e5b2174008608044fb00f880802e4278cc005a080023b015db080e6203e9c001c080046906e91c809618dd40002c080ba41009338805a4383f4004e07fe68002808026f5000708800e0801e2b003d6480c6050560001e080048b1204dc801204c540001c0820c090000d8802097ad8800122bb3340018080136d001b64802a080094f08ab20810c080e80f0001c8847c08000ad080024117831100b40e71a80012080010f218f84801008013f9008a3c802c0801e2f051404802a08e328000c0a1da0003cbb2188001608003d11a24c4801808030a900afd4800e080cd570001d0803c,
  0x80f8a10001808008bfa59000340384d8000c08042f1006510800613824c003c057d1400184acd8400ae5761e0006008812830000608024081143d0005288008082fd1700041880ae0803aeb00a97c801606bdc00008080a765008bd08012080059300503c8004080cca70017f480060800af1017d18803e080210d00239c8010703d94000e08009230032c08102080036d052cc480300888bf100002c80ac08056d50042548008cccf1c004693ca0800900334f8008a087367900012c803c0802beb00102c8168080821f00945c80e40803c7100200480aa2e12700106080275301a8ec84ce08008271bc768809e0800dab03c59c803c0d23bc002e0801b47005e08802c0812ef5000f40807e04819c00461fb0180060049db8004a080010706128cc03601c838000c04c5e00054052fd800120800c31139e2c801c2f18f400620c88d800104a27b80078,
  0xd9ad0002608005030266cc805e6a68d8007a091594006a0800b931a18a08012081d86f0001148032224b48002e0d16c401ca79bf88001c0801a8716e9f080366e223c00247410e4000808053fb001f94802e0802969000b1080380800029195320801608001a3080028705ac850330080011b08001330d128d03f60f8d48008a080017b2fec5c813408018d9137ad4801e08043a9000670800c08475870000c8805aa84ae400901b3e84003c70e5440042082387b0007a8807008006fb4fe168806c86ec5000140801c81000ed880340800f4f004a40808c0807091001e08802a080152500f57480120766f0001e052a140052080044f0072f08018042660003804f2b000063b45d4003044c534008439c7f4003440e114000c096dec003801f07c00c001f5ac00820e61a8002023d93801e008016972c31b8860c080021d016bb08118,
  0x800191012d408004076a8800181d25d8003e08057ef00ed4480b40801813002b3480220332a000309e5380003808011690010f08010080462503cc90803808000c114d980801e082cc410000dc80160626b800120804b49000ec48066080049d14ec38801a15c13c00660823f090000c88480080145904df9880104e3d0800480800f7f003e5880fe1b663401360809167001dd0800ed31f2c000a080017b08001af05bb61004a0922f40042080332500050880d20ecaac0064d8270c002a08019a90081d8800808011fb002a9880100802e19000c18802436e610002a79f8e4005a02d1c8008a08003c70115bc8110104f740060825484009a08014710017a0801e08260cb00036c800c088cc29000054806c02442c02f6136118004e080cef50032cc82040800ab5082b64805e08001f70c610880ec0800cfb015a7080e40802ed30044f880e48b9e80000a022bb4001e,
  0xbaef280032021d7c0016080fdf30002e880240800af311ac00801808007510c6a50806e0800517983804803c02801c014a076bf8022e08016a9002cec83ae08028bb001030801e080044f0305b48082253350002a080357702f03480300818afd0000e48020080016f080083f00dfb5000a080413502d1f880540c57c00014455258001633eb2c001e1aa2700012cbc70c00020800397003e08815c08112cf0029f080400807fc90008d080120803979000564802c080314b005e948136041bc8005a080259d000cb480061d54e800de021564001208000d306b238805a19d37c0044080007f080009d2a8bc50022080399b054828804408001c9027ec080f450cfe8008a0802bbd01293c83269b45780064080077900b910808c179e7800040802e9d00f1508002080177b010b5c806c080082105ccd481e033ffac012c0801319003cf481a201f6f8005c08003df3ef3e0800c01dd380024,
  0x82e49f000084801208003ad02e1e8800808b5fa300002880120850891000134800488c6a4004e11bf20001e080092f04a22c801408001910143fc80c00502f4004e080607300a8208016080cf9d0003b480c008002d7073b9c80061d4c78000c08002591a0d908008080044302774080700a2ba00060029b20007440a0480006081258d0037b4805a0200a8006407f8f00162bc95d400861b4a60003c0a3d90b000008802a098787f0000148052080462700fd50808a081970f00099c8186c002100536aa0a44007c0800cc700c8ac800c331b8400cc08013870f3a4480260800a3d18c670800a0800061817134800204a3380030091bc80048080067f0a25d880120807d3900b23c80249fcbb4007e183400017814ae10006608018b3058524802608045af000b68807c08011a7003f008006039e7c002a047520002008a250f000020804e0802bf90015448076,
  0x430c8c0080b219fc001e081ec9b00014080ae40bf1c001e0350c8005408079f300470080d8080042702d290803008076b7004d908142080d19900534c80ba080017f12d42880a40b569000cc02d7b8004037d14804a4154b90002a02a5ac001208000bf039378800c0af740002a10689c00120616f800985b7d580004080e1c10002108078080003d0a12e0800c0809521000f7880481cd44800140800469008470804e0b8c7c00ae08229c1000fe880d0099618001a080512500aeac80340806db700038480620805e7300027880c40801ad5015c90805403a06800020801639009e84804608004071fc72880020804bf100da6c803a08005090169e0800c57b1a8004402378000468d5f7c00442b0a2c0004d2ba0c002008131cb000124805e28b3480218027b98055e0830fdf0007f4818035c92c004e913de00022,
  0x603d7400060800dff043c38801e080c8a100083480540834e41000054802608e8b80250083a46f000498801a08c14ed00001480040803c1f004554800e2b54f000360808a4900dd4480d813b2fc00d6055b4800260801b730008d4800432f364003008025f900291c804e083b1f100016880c80801cc9008f48802a080026901926480d27066d000b2bee984011a05a97802be080058102dc0c80560800463351bf0803a08003d1006ad480960800047080061105acf1001a0801a2f000dcc801ec9df40003008051d3002f60812413e2e803a222e504002c080018501d5e48006232190001008023bf005370802a097520d00000c8050082959d0007cc808e072e400038217c30001808000b56bcae080060800595046c1c807003e1cc0006080181d00ce88805c48517000340801159007bd880b009ba08d00000880480726c8001e0800e4b15dd44801e081638b000820800c088f6ff0000388046,
  0x2181c004ecef130006c08239110000a8810e08000a3080025f02cf1d00025ef9e8001896e7580046080560b00053480600ee9bc001e08003df012a20806e0f2a440124080028703647480140df48c008e6a0f3800501eec780024080663b01f6d08030035c300178080546b00054081e60800fd301368c820a864ba000264ea6240030080146b0012dc8042079f7000d608029bf0091bc816a337bb000900b4fb0001802ce600010aea5c00018080477100033080660801d350605f4800206ebc00030080881b00122080049c37380146082209f000334814a080138b0b0018801c080358d000900801e070bb4007e08012df020088801e0484bc008c42afc400c4056b440116080023300674082220807ced0085c4810808001151004a4803c08676070000ac801608000971bb3b8802008007eb055228806408016db00114082300800b5d3a7620817e,
  0x8097d3001fb0802008000a3030f708012080022d00c80c8066080004707c4c080be08001fd080056501656d033808010e73ac8148078080037101fef4801003b22c0068080337900203c802e08051f7000438800203709c0046214998000601a55c001e08048590315c08002080010108bb1482581d8db4030a19d41800c00808f230029b88026080014b0132bc80480937c40048191ce40034665424002c2ec9c400465c43c0005a080018508003b300aa1d000c0800449a4fc7c8026080035503e93880900801a2100aaa8814808005ad0ff9d88080080017b031798804c74e86000240d0ea8009e0801c9902cbcc80fc080580d00bb1c8078324704004e5698a8006a1ec18c055e2381b800203182d8005e080e4530000fc802c066b9c005e080061700ce588008080005913922880300800e5d002f388036106c54000a0808f9f0012a8802a020d6c005a0804aed001ec0808a,
  0x5e9fc00287cfe0c003c8ac99c00e64feb38029e0802b3f003a5c81f4080027712b27c80a008003fd02d834802a080015b02da2080740578f800720801bef04844c80520800c896db6f0802608f2fc90000448016082a90b0006d880da0812efb000674820824c68401c80254ac0038080351706635c8024080cb87000244801809ac9400040801afb01308c807a08002657c09c0800c19baa8000c22a0f0000a0806d3f00129c803c08055ed00ff0c8008080015d04821480a208048b90031d08058093600041c080364f07149880180803307013438803401a130000e049ab40012293b9000520800da300327c800e0883f000847c5f880018080055d3482688018086b94b0000b8800a080076d0c990c804208006b90047708036080160f0e373c80844bb52c052808362870003fc806601eae000aa100004324806c800c100004f060224800409df40b00000c800ea708100010,
  0x326400342055fd4001a060298004e32fe3400c40801ba701158c807808000add7424c804408a4d3d000044806608006a101012080241f66e800d608005f300510c81d00c20e4009608054fd0003a08052064104001e080283d0a6680803208130d90001f480de4f3160007008008cb06df808080064180003008f660003a08003370a7c64800c080e94b005f64804a03c200003c0af0d8002849f12800260800469008b04800c0830d7f00056c80100809053005d84800c080bd19000aa4800c138d2c00502a6be40724080040f4ce3e481500800029375e048002051068000c080050300c6a0803408253c700010880560902d010000148016021060008c080064112af288012081999300049c803a0961b0002a08013693c5dfc80320199d800ae0800925048fdc801e1259e0005408001c108006c5007f89002e08039b3000a5c800625887000140806d31000208801e,
  0x8135f50005cc804862c26c004e08011833aa6c0806a0800d1301a0348006080013d041be0800208014bd038a5c802e71f280000e08009f5ce797c801c8dda4c001808002518b32fc80c60859c75000150802606a964017a080010d07c990809608e5ac30000348046045ca8006ed25554043e0b6e60001c080c9410030d8801e08446b300005480560800185289000800a0e532c000c08020a1035fac805408002a5011f4c807208000970fb6e880020803d3f0103c48022053a00000602d12c001e01c1880012099948f00000c800608021dd0025388018080b7f50023b880b00800f6b003b4880120291f400160d5c4800540800071bd7b00801a0815e21002a2c80b208002ef0800301004f99003c080de29000270826008028070b58108072086c74005e083550000608113bd00014480360a7538003e081782500035c803409a3ec0008080375d001cfc805426204c002e08000970178e080f0,
  0x3418e0000808002bd13c570803408000e304d32880d2081171d0007bc80da080021d0107f0809a22f374001e4c39e0009814867000060974fb3000014809a5fe17000380800a97006e00801e0804df9001f0480ee08029ab0a1ad8c02412fc60006201d69c003008045ef02b124801e08004a906f04080460800ae50132cc81b0096d28700000c84bca24bfc0008141f740012d5e828000cbd16f000100b6cd000180804531000fc080260bd704001e0479c800de066ed4001e5f13400046081ee3500008481460801273022168800c0801d711107b0803cc82e68005e62f6dc0038080044500e63c8144080017b01433c800a08042190032d080060802c6903ef9480b6084bda90000f8804c187bc0005a05a68401da181ab801a634061c01e6086ec001a8b7e910004e08378e90002ac8032500fb0003408050ed009cd8800e,
  0x8006d9bffe0080180e251001a2036c0c00f024e55c010aabe9f800109d31e801fa0828dff0003348070b82f6c003212b0c000ee0804e8500e1b4800835b91c001e0802029004918802e08046e5006b64809c08129b50003fc80140e58bc001e0802135073460801c03e448010e0210b402340282cc0132bae40001da08122470002dc80201a5e4c000a08002bd00a0f8800802e8e8002807f428005c08041930027e0800608074fb0006f4803637a228005811be1800500370e8003c08002ab0c2c20807e08010fd4e73b4801803df0c0060220e7c009c120c1c047808022f70038dc804208005a7031e78800e08003d700cc5c80520800c73046de8803208006790fea4c80a2ba93e000a206358c0004080128f00117c8006080071f0263e88026515f0c002a11eb980036080d3a50004348022732078006c,
  0x80ba79003b0c80601c5e2c001c1b4e0c0002067ec8006c0805f6301b59080600577300072020ac40010409bcc0002080033d08004430159290064078d2000300800509623e808050042ca00334080060d0867d8808c085b9bb0000e0802241424c001a0800bcb049af880060801565003e5483960800d3d01465083000a7d500034081357d002f88801e084937f000054807e0543f0000c082f059000258802c02a460001008000bf701e808002081fdad001334806c08000610286f48034080316d00329480240801d7b001b9c80020451f00028080001708000fb0fb5e100682312f0001c08000e9012a08806c0844c170003c0801213b27c004a0904eb100003883f40801af3000ae0805a1002240014080e851003c1c803c080448f000cf4800408000c50157ec802a0800d2d0a8570808401b048006c136410001408043f9002698800a080011501d6dc803e0800259080031d006cf9004c2481c00020,
  0x377fc002e0800a3900201082760801ead005ea480d402cc2c003a080080f09dde880382ce5580010080001f16a8c8802a08790c006201ca20033c1a79b80178080b72900022881c81816680008084576f000148800a01aa3c001e1ac088005c080215f005a5080161a1474001495fc9c00824eded8001a0800871002114800606d2380036acc3c40060036764001e0800167032270806008001076de11080460801acf0e69c4812208004eb090740801608016af0054b4805a08001a32c0d6080ce0dc68400e80fe6640026080008304a1388004080016f010e608026080058f01250c80307d3a64005223325005ca080102b574e84827c08016ed0089c4800c0800551035ebc800eba7010002408056ad007a088046044a840012082278f000738800208009eb0049fc801c08042c5038a84800e08000891a6fc0803c080649300f868800608003fb055484803c,
  0x8009a304d26880063af92c00140800f430011a48084080396b004484804e549410008e08068450171248176080101f00e7f8818c0807faf0002308018373280002e0511bc0036021708000801eba80024080010d5ec520801e931bf4000c080127300215c801c080031d39e7b4807e0d6788007e54584400721e4ab8002c0800cf11a5a608264080038b00f3e8804808006a3016088803a08001f731769480320800e753b4610801c190d28003c0ee440006008001d302b5008060644c4000480807b1700309080a80596a0002c25ade80112081744f00036c80c0080c9d90095c481680f3ad402dc02c3ac001a0802b270009c8800a080188f0034d480022e3e70000c07d7e8001e081c9c900009480e80801fe70af43481f40800b230cca0c80b408000c7033fac800a1ed608002c14bf30007c080033700d93880961f0e84000801d2f40048,
  0xdcabc00fc080109d3fbe34838e1143d8003c08030bf03822080324c81640090038ef4001e08007f7090ee080180807e35005470802808375c1000420808602baec008a9af10002bc080a5d3001608802a063edc001a080059f040f00801618d74c00300809e8f001bb4800e0800737001fa8801e0802ff500ae8c80ee0a17c000fc0de8b80042081f0e70011648014201a3c003c01ecec00340803701005ba480b612b9f0000a789774007402bdbc016255ff300138080014b08001a31a94e100a0082d96d00006084e2ce75bc00220802861001f38800c46dac0001208009f7009504805a1f98a8000e2fb184003c031c9400300649240046081ada30018d8804e08a90b7000054800208037750004d8800a076674000c0802c3900060c8032db7d68004618dbcc051c021d2c001204d5b00006080014b080017b1f95e5004e,
  0x800ddb4f4550806603c39c001e08018071004888030080033d516e88804e4b8bec001213fae800980800047056e288082080028300bbbc80a215a0b00066080326f000d8c800836dd84003a0801e7100366080320801f4b000794803608005c905bb5080280800191328440800e025aec001822b2d4003c0804e53001d2c801222deb8003408008db140f70812208090fd0096ec80ee022fb0004408013450ae7a881a8080059f005b3880e687c37c001208006fd00bc48803008010f102cac8800c0545b000840eb588001608003c700636c80e40800fd102084482c4083663b000384824620e98000fc0287e8001202de1c00f2932680003608001b1025564802a065540002209be4400080ca53b10000048012080001709b398807c080111501737080929e84b4006c08905d70000ac8010192c3c0036219ee8000269b234002a0800167031e508042,
  0x7213040004080179f002574805a3ca9080026136d0c00340800b150015b4814a786d8005009e128000120823d910001cc8036080067fb87c30801e0803c71004694801206041000060801b55000acc80428a380000060cd4ec003408009433b07248002b31818001c08004430104d08012080065b07524c80440801115005f7480d20801a890af90080100800a973587a0804a03cf040018488f840046566c7000063767f400020800a81014c80802808016190564f08014080041b005258804608657e500021c80d4080704f000cc480160824b69000dc8806e08097510069d48040494874005c08002870706ac80b804892400800457b400e2216a20002a08082fd000654801404084400120949c00046075e34002a01a9a001160806e7b00055c84320800a130086f081d207b6fc00540815c310002f48026045bc80022650a240012,
  0x8000f18e602c805a080113906549081260803f6700267c81fe08077050006488236437bf40048035354000c0e112400120800557093850800a081b101001914804814bc8c0030080154313d10c808c08013f30938b48036082122f0000b880dc0847741000090828808140750002408044080048108007db005439002a5c64ac000646592800ac0800013570300800e0800eb100f7b4802208053b9012ae0802a08012cd08127c803c08778d900012c806e0813e010020f8806c0800a633c5120816801afb0031808000e901fea08016080011501da8480061dcb380038080033b0b7988806a18ff24001e0999a8003c01b3f0025808001bbb985c0815c978cd8002a080006d9c714c804a08009c7217ba08042a5751c000408dcb1f000024802608050b70008f88066080100f002e64801c08053ab00afd480145f929c0094a73604002c029714003013421c001201bf08001e0800ad903a994806c,
  0xa3b780004208000b5080017b01c4ad002a1d6f280012080060d0507cc804a09ef3001240800821010fc881440800c890292e0806e4bb71400ac715a34002668fd2000240388a800786173c80126480424022c0a973400ae1cae98007a08028bd008804801c08099e5000174803e0805e9f0026c0800c0805d79012a88800c5f669000a0080109300ea908012080c1e70058748014094a1400d00d7d84001e16af58016a0ab314011e18c91801101822e8008202169c017c02542c00360805c7d002870801c0800f6b0d8be8800c01e8400014081041b000f68800a080095f001cbc801a0a3ed0009a0800b930197dc8050080005902c0bc801e9f14c0001e080160700484c802801f76401da09e58001d0090d38d000020809c02b9280072080620900c0ec80243f655c00160806fcd001950805a4a0fc4006c,
  0x8c72401f80800b65112bfc800e08407c90003b080840a21945000008806408000b34f9da0802408002f90b7f48804408002f5080033500a8d100040226f80044108b0000360c46e9700000480580555240026080310304fee88030081d4a3000c38801e081360700037c800c657e44001e080015b06f338805432b600003618182c01ec0800d873e0fe48082a9af88037401ecb0001c0803c0d04c9088002081a101001b7480180800d7939f494800602e3b8004640db2c001e0b75d0001e0a17cc001a02f9e0005a05286400a204d758009411c100001e041514002a080c739000bd08038890c00004c1550280398cd6d6800ee099aec00ce0dc040005205a4740032213518004608004270094d48014080529d00260c80403211d400080a64cc00160776e80092080037701d72c801e081961f000c088034,
  0x122da4004838cbc4003acce130001a08000b502554c803a080a1ab0006d8800c0a8bd000300800ce5001710804e203ab400fe08003290045b8800a084357300006c801e080052f3e2c0880380800427a1c04880041438b00044081c09f0017c8800c169750006c0805047003008806c332b600130080016f06b8808090bf8620001a083856f0006bc804c58c2e4003c0800dff2254d48368080cd810019ac827408007cf00380482f0081b6010013648084af471400180801727007ec4800608005d5a6d5c080040359e8001499d190001808022630006a080160b1bc4000808000a708001b1017c8500305ed954002a0800511217bd08034080013d06aea8802408000c508001670b5a41003c08005fb1ff428801834ecd800740810525000af0806c08001df00d198804008083ed0042d880300800c5b0039a88030080c95f0052c880202bd6a800e8396618011a0b70cc008a080020b03eac08282,
  0x4c5d2c00020d2ab8005a0777140082080009739a020802626b58c03ee0806467000c1881080803ffd000918807a03f77c006a081fc970001e0805008026650d9300801298f2fc005aa35538000c08003b9273df080300801795189e508042080222b03028480300824cf10000a4801c11394c005408028810026dc80080805f090002fc801c080014b018114800208024cb00dd60800608003ad160aec807006570c0018080adf500054c816e08000a708000c70d9e190014080023b05b18080a80784f00006118f0400400dd304003208007db0122c080160479dc004a0806f4d006e8080540a8db370000088036080f23b0031fc801c08026ef00120c806e080300d02690880120802a4f00061480426e6f30003a08016690010148188080028314dab481c60800bcb002a608132080024100867c819e08000c708000ef02430103660800e1d08007c802c091364006608501eb000250808a0857cc000611ddd0001e,
  0x92e3c011a0809da900058080601b6f40002e080874010e08085e1000fa8805a32847c000e080e5cf000728800c08000c50150e0801e0801a7b00922c80542930d404986509b4010808005650ba14c800608001072342908004021cd8002c43c0d000a0188130002a08006850269948014080002b06ab44c00a0817ba3000f0080120cacbc003ca3ff44003c0801615000e7c80aa0806c290021c880540552b0029a08378cd0001dc801e08003df004b8080041000011532ae8802a0ac1c4003c080005949c05c80269da660004e03488c008e080c347002448806008001010127f880840805527010c208018165ff0001a01f694008e08055790008a0800c080010d08001b7017419003008012cd00af688024202fe0004808003050a0f5080480801aa70019808006080071f2211b4805a0800bb700dec08162080224b00147c8282099cd8002c080658f0004a0800c08002bd10c1388016,
  0x80496d00746c8028080959f00138c800c72045c00a4112684003a08000c70472388006081198d000624803e0800dd501b2b0804808ba8002ee076edc02b8082b89d00095c8040523cec004808051c1002e5c801408f6f6100002c805a08052ff00db9880225e4dfc007e9dd0580018080015101e2e880480800c5f0031388014080240b0f1d6080460800925007ddc80d208005bf03a4d0800e99e2f40352b8b9900012080358105d18c800608003fb0dda008020080caed0015408036080150b0012ec803a410b2000020ad20400220800c6d05c718804212144c00180800b8d02fa9c8066080035f97ff68803202fd1400ca084dfcf00006083f801b970002806d62000480807c1b000690802c087d180042330a0400125c2c10000c0803c170014c8801e7fdce4007c196134000ec7ae2800222a1a6400062eea6800b40800eef005130803e,
  0x5b70c004008000e90800209119dcd036208061cd003bb0830a02b6d4001a0ac68ff0000088010080813b0006188012b6a8ac006e08000fb080024b07941900646881a000a407d5d8002e0e7f9c001a093ce8000408002572a5a00801e35a39c0006379878006073e768005c08062ff0004c0807605e1dc01a6080860f00032880480800a7f0ade4880900243980052080277f00111c801808013370090e4802c042d9400540806b5900223c8006082fd2f000638803474c610001e08178df0026348072650df000086034a0003a080002b2ca4d48176080cc4100058083b2080c6b90007bc813a080205f033fc880040808d010004e080b408006650333a8804804d8c8002a0800805095ea4802408007ed10533c800e0d9b50000601d67400a60800a9981a878803808003d1004718801c1a025000f2082e4fb00026c8030085566900005c80100816c49000144804ecf84f0001a,
  0x80871d0072ec80180802f4d003b3c80400801a230f1704800208da18000c080038b00b750803c02f2a8005a0801b23004a54804608015b51fe138808c0915a5f000040801c080597500d3688068c68ff8004674b644005408010210030cc80200567ac006c022634003c0b78aa50000048022080260b004530804e5a387c00c0080051506bd0c821294dff00030059e700004080e7dd001728803c23ff1000cea7173c01603c9d74034808005a71aaa74821c0823cf90012548032080474b0006c8801c08004690e7bd08030aa15d0000e02f114000c8357ec0006045470004e080017b1c6504800c0f754400180634b400280800dc7004bfc8056b22550004808005810040c08084082218f000068802403d63000280800905008ca080020800053080028d06b435409608989000b28ade3c008c08038c901c1ec80401c1244004a026ae00246,
  0x4961800d80becb803ba08004c101067c803a0734100050065770000401d148001835deb80090080017500ece8800608005291d8dc4801408001390d3744802e08003ad049068800e08308ab00018480460800b3f2092e0802a084216100003c80620802911000db880240804d81038d808004080011b080043f032fb90056085f65f0000a480b27bdbd80224180000756de20829e46134c028a080d493001310800a02466c002c080134900361c800a5d2790004a52898c007e0a33c0005808000df34a790803008395630002d080980c02800016024f6c003607489800b451fd80001e4a208c001a0801837012d70802203033c0086056840001e0bdf5b90000048042080069d0022008028027930003c080042d00b328804a0804ed1001c64802a08003df021370802405e26802984046b8036c08002a50ca8008072612594015e44a4a00042,
  0x8000d30925b0801408005e700a0a880460800101058ac4801e107dc0000808002770c6890801844a3800042158614004e8b1da0013c08018df000dc88060700c38008c08002393441d0807c08003cb01ccf88008045ce80010080fda9000378802408006470c6060800608010e74106f48014086e0c00580303fc001a1bd6a800640cd440022e02c70c03ae3999a802f408028df08ade080300805293001ec08086429d7c00100800883008b148050097604002a08008a500e5608046080214f0074f480f208067e50053f0802e545dfc00560831f7b0004b8802e01c854000218ce4800302be8c8003a50e17c001408001cdd915cc800c0800a3903d0f4801208007b508007ed002c5100420800dd571af948090080022d0084ec803401b15c021612cc7801f8080014b15403880600800b510025c8802608018f50024bc801e081bb090000e0801e085c5430000ec801e,
  0x800107018d2c8020080008b032884802a8288c8003a08057b500486c802c08001cd037fac801c08008e1001e8480020800bcb00200080600e2f4000120c1c68300000480100804291015b64800e089560002a02fd64007c081d5670002dc8114bda3bc0026080f6ad002a208064080103d2bc7288284083013f00067084ae082ead5000564802a08083cb011160800801e7d0000a08015cd00210c809e035b4000181186100006081e66100098c809a0800dc7138ff0809e08001e7522074800a0700800002082cff5000464800a083861d0005e880c008000b304a77880ae5b0ee40072093cb790000188032080189d0086e4803008004e100fc94801e08005cf3aed78817a0628c40006083ed110000688036089f7400220ca06800600c9588007208011a5027fe4803c12e9dc005c05793400a608018a7004c6880fe0832c5f000134827608000c5c5fb10818601da7c01f85db7d40022,
  0x1179b800100821aff00031880061569e4001aa74428001e0804955003fac8004080669b0006b48062080222b002090800c08118510010d88082a99a1c00420982b0001e080082900201c802c08013453b75ec80d808003cb00bfcc80220800f6740c698805408009c7002a608020080026508003df0073a100580719700020098b70006408c1d53000078808a37971c0018d502340114080801d003b1c83724b5e3802960800fbb1f85b4802e08148f3000bd0800c080026b08003970138a9004408003d102b0d08018080183b106b40806c1c6ad8001c08002f50254108098061580001e24aa2c00160800905006ac8805a0802e79003a74802408000c1138a1480504e5fec0084768eb402c8886284007e0805fc500553880e65aec8c000c0806dcd005b54800408094090021b480140bdea3f00000480d20294d001120824d7b00068483ba08a67800620642940016292ff80006,
  0x3d30240012050c1800520f4344000c0800095021b1c8074080b70d009814807e0ae7cc9000008805401bb9000060805eb70035a4806c08a8ded0000ac80340362ac0044080586f00197c802e74a300001e0805aef0007748020081ad0700206c803a081a91500051081c208042b500fcfc8248080f87b00138482f409898400ae08007cd391af880c6036254000a0803fdd0499f880262714b4006a373f6800240800fad000ff080620cb5e0f0000048036080282108e4808030080009550852080580814cfb002070800c0254b8003604dacc001e080044512ab908018080002908001e7091081006008002bd6e094080800800133bb4fc0800611af14004023fb74001208001f706ced0801808000e908005cb028da100140800cfb001b28805e15d26c00c802576c022c097830700000c80e0308684008851b55c0036c079c802c0082a980114075dd0004008165b5001350808c,
  0x801b2f011b5c81b6080f931000390803246ad1c00b8081f5370016d4803c0404dc001a080fb0002208e7a9700006c8092399f3800ae199a54000a222498003808003dfcea4888234080577d0011e080fcc76e6800940801183164e80804e08007550086c48030204ffc000c08001b106147c802a0256c800c808008f5417088803008007095bc688800c057d3000160800a5701d55c80320807b8b004b8080940800fd9062b98818c080050b2e9440803e080121f07e464801c0803509002484802c08023c5001c7c8060a63a84001818e5940084605c4400060282d0006c064568004c08408c70000c082b808013570101d0803206e9ec02321ebe080012087b04000e08001cd05a8f8802445c40000900db22001481d02500078a70160005657554c000c,
]

theorem S0 : RSFrame.seg 52065423000000 52065423997474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100010410410504514504510105505015154511551514504554104544105451554404105510554514545554515550554550155514555554550115514555514555155515515554545555511545554555515514555554545155515515545455555515555554555155515545555555555515155554455555555555555555545505555554555515555545554551154505555555555155115555555555155555545554555555515555555555555555555554155555515545555555555555555554555555515555155555115555545555555555555555555555555515545555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065422991808 0x0 D0 7640 = true := by decide +kernel

theorem F : RSFrame.finOK 52065423000000 52065424000000 52065423997474 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100010410410504514504510105505015154511551514504554104544105451554404105510554514545554515550554550155514555554550115514555514555155515515554545555511545554555515514555554545155515515545455555515555554555155515545555555555515155554455555555555555555545505555554555515555545554551154505555555555155115555555555155555545554555555515555555555555555555554155555515545555555555555555554555555515555155555115555545555555555555555555555555515545555555555555555554555555555555555555555555555554555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065423 * 1000000 ≤ n → n < 52065424 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065423000000 52065422991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065423 <= b) (hhi : b < 52065424) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065423 52065424 RSData.cov b hb hlo hhi
