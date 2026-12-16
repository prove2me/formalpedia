-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065042
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:08.601667+00:00
-- url     : https://prove2.me/submissions/c5d796d5-2435-4547-9341-ed1eaaaa321d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065042. Every even n in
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
  0x1ba92c00440892da3000034806408010790051e481820807525000e008076080774100062480de080036d27b448801ea0992c0060080159b1021ec80ae0801c3d0d8300804a2296e400182068fc0006080275f095e10801608000df12b04c800e2e27d8005aad27b400181436540078080926b001d84800ccd3c3c004002154c000e0880659000020804c08016bd00af9882c608129430029e4814808336430001d48104080c3cb00182c80c60376b80292400000397a484802c0801b73000a84802a080c5db000fe8809c0609500004080229f0b4a98810aafa8ac00ca080008306f4208024080d469000648802a08017bf00cf6c802a08001a302acf080260801ce1001f54802871e9a400021791b00006525c7c00100ae8ac001e08198e9000a98801807de9800740800185016510802e08113dd002f1c800e0804d05005638801201cdec008808034bb00507c803e080016102fd289618,
  0x803059004248803808000250800199723ff9000a080d21100873c80301d4f9c0018080bbdb000174800c52cb6c005403e24400aa080148d028a3080fa08006f7046b9c802a080877f01141880261ac9840016086f1001160801a4d00446c8216a99718017a085fa4d00008c8028080279b000a8c80360800949005bf880140824e65000f80804207a3b400400f9fb400686c2c5c004c07286400920802923013b5081f80d000000b20815ae10002c4813408033a1024c3480ca08000e5011460807e0802777000624800c0803ea100288c80123b4fa8000c089a3000020800f4d027034800a0802c81005e6880501955d80016080c17900024c80621f3aa800340819d5900234080080857f4f0000b080160800fa3630ef4800608026f5005a78805a080a3a900111c837a108a100126080302300eda480f602d48800d008002952bcf388126056d3c003808013d52f8e1c800608193310000b0802e,
  0x80220f0017dc80b02460dc00300801ebb004d24804e08003fd01c660801c080083f00616880320802ec101c874802a08015bb000b90811808006fd00a500800e1ac2840136080023900ce58806e20514404ea097eec50000188038024b1800340800ddb03bb5080368716d40056041668035e10602c006608003adb1033080080aa440003a080684b000294800808f464001e0252800052080022dca95cc80126b6478000c0800be10edc60804e0801b9d015c9c8002080099b5b9000801e0447640054427bf40042b048980034080009708000a3027d5100503b059000120800313053f848516538b4000d8028e700046ccb2d40006498a9800080805507014ff8803a0dd61c0020080037341160480240802e2d093bcc80b808e62c000c06e6c400ae0800eb7224a18803e6f37cc024638c8000010080319f0443a0800c0801e2f00d9088018,
  0x80a0d90003c4849c081873900174c8116083911f000068801208054c5004484800a0804045001e00806e08002dd0e266c8022080e14f001b6080080375b0003a081718b00102c803c088c28100012c80720a1100006208295f10001648010d8ad1c0036082db65000090801e08007bb004104807a056780001c08012b50067c8804247433c00320800223b31e20800a02087400180499ec001e87a0e000300800985006180813408710ff0000b880ba0802f5708fbfc84b4080640101466480241cd19c0042081ba3d000690805a71c67c023008060bf00fdfc80c0083767f0000a48010225954000e1560e0007e080894500934c805e02f0b800140807187000340802e0800373005094802001b1ac00829b1ae000021ce5ec00760fe3d00054050e68001e262404005a0802eb100460880a408004190907d0805408001cf163e68801e080010707d28481060800f6b0d03208072,
  0x9dc164001e0800d5500133880121b0084000c0a80fc0002080121f048e7880340800f290ba960801e080036d751734801a33bcb0006608021f100428c806408001a5080025f00dcbd009cae04440054087a3e90001448092382bb800f00bd968008e01a70c0002039478006416fd70010208004bd0402cc869e094270002803b04000963c07ec00260807807005ee88034080002913ffe08012025074004407ee8c000411e9ec00d2439788001408016e500f760806c0f2d580012081b81100107c8046924ac80018060078001a080b3270001f480282287ec00025fa3a0003404006800a401c7b00006080103910648c801c080e447005f4c803c086399700006c80200362ec0054080006d35153c804c08002ef0105e48036267c48003c2eee70001808004fd0bfca080800800fe924aae0810808000652ca230823a,
  0xaeb58c000c08017f300375c80500c505400760442c800860caacc006c080021d4f87b480105434ec0042caa340001239fb94006e543f4000e20800e090259bc80240671f4000e638c78027a0d914c01a6080abbb00062880224a69dc00cc08029870016d4808c0202dc004c29580c0038072d7c02e2a6fdc800344c1d30001e06a23c004202b1100014080009d021818808a08013070012f48036048ed8001608006b9004d34810e080328d005e808054080022300bc588048080008308000ad0318a9005c047e90000a08019c700591c802408000890204248054022e24000208005d101fa3880fa08026cb026154800e06107800c01777a80022019fa40054081b149001d648042021528011c03245004f808012731086a080eaafc13c00180ce794002a080065b004df88066094d56300002c801c,
  0x21d094000a080560f02b860801a080014b45d2d48060080250100b0b4803a0800853019b7881160833c4700051480a81a50c4002e14526000ea029ed40110054ac400ae2da130004604038c003827effc00480803067001fe4801e08002ef2364688052604f2c0008080312106d234801c08004070636b4809608002b3034ad080b604023401c8081dbfd0005e480be056d7800d408004bd09f5b081180929a0019a0870889000104800a2fd7f8005c02ce60003a0800641005dfc80442bc6e4005e08db25d000018802607a6d4004008007277456ec806c08011ef005034803808080e700a3e4800a080132725ef008006058bfc001e08002770148c8803c4f0d400050080084100e0e0801ea87ffc008a443350006c080349d0041c886d85806b8000c0800e35001cd0801008000a3080010103ca51005a080bc6f0015cc800e08006a301ad40805abff30c0010,
  0x801d7d0028d4800808116ad000334805a08017f30224208028080001f09a6508018082e957000060800608003d10369fc803c0918ed100003c800808009a303fe0c8022080dca9003e88804e08012df001e3c805c53372c004208b432300007081ce080154901758481980800257008dbc8088a665cc004e020ec8008a08b762300003c805c081546d000c64801682da00004a0eec34004008001cd080021d0519cd0060080541900587480a20800abd02d438801e0819d87001284802a08900170000d88002066424007c080538f000bac8032180118002ed81d34000608047cb00753080440801a3f01df488066080110b07761482141e1ddc015c0800871002db4807a08021b302ac68802a086e0ed00010c801e080067f0f1d788046080e053000c248210088933f000024821ed8f49000288562600044080059f0156b88048080074f013288804c3001b00198080078b00b1c0802a0801b83024504802a080a9bb00d03880140887e6b0000b0801e,
  0x46f69c00a04fe2c4000c08002870338c4800808ac4c004808471910000648072080101f000ea8805a08002ef2102d4802e080fc79001e788014074ea0000c08d458003001b05800281f132802ca2b53fc013e05752803de4687740168080065bab000c80120800313005a788012059ae4000e0801a87003b488012024914004e08000831119b880065adb8c00180417ec00364e52d0001e080220f004ce4800c08137a1000314804e46b94000120ac33c00ae492040031e5649d4015c05b0540004113964002cc5f02c001608000e36dd1c0800c08c9dcf000018800c080039700549080080867765000100801625ec9c007e7e8628010801af580006080037301cf5c805008000fb01967c8054051f3400c61e1eb803a275239c001608006410ab6788054080201b006cf08018178aa0001e,
  0x3a1bc80098080be250003288016080686901c65c80060800d8b00186080503b81c000180801b4102e0f080d2a39cf4003a0800779002448805a080067900c4bc81e2080059f0044008126080025f0076b4802219ef30005683d5540040020acc02d208160b1000260807875cc7000540bf8e8010e0806e930068d48040080ae8b003dec80d41a09a4001c080188f1a52b480060800fb3043c80802406e5f80036b9c4b400540800815003924801a08005e7072c108042026ecc000a083249d00097880380800577005488802a08039410005e480be08000c708001df020bc90012080103905ea4c8018080075115b3c480380931699000014823e08029830007c881581c4c9804c008608c3000228804a01cf54000c045de400168482500024a7eae80054708a200026240b44012a0816c00018184dd0000834ee0000840ed1a8001c27a7400026,
  0x80180700f7808080080002508004bd0b7f81008208675dd0000cc80ce0800119080030504bda1005801aeb0001a0800e57714674800a0956880032023c2c0130080179b00518483a80816513000e1c83560801163000ce8801c080096b01aa9080680810f03001520801205ce340006160c9000babad904000a0800a990747a8801839c04800360e8bb400a208020330040c880540801b5900fc6080a4080247f023ab88076080146b03861c80500802dc7003fd48018080550d010a6c80060808c6f000410801e08260f3000884803c1972c400f408009851257fc808630294803e45b796003880803dbb001a108024080094f02bc38801808009ef001ea8805c0849c570000a0801672acd4001a04e7c00022080009704adcc809c0808ab500090c800266f4400012ac7adc0004080002f100005945f75d416408016070049b480f40805c4700b2bc80120800e71477fc0801e026124000208003df458500800a6dc1640012,
  0x251da8006009544800c00aa538022208079390036e4828e080565f009dc8815c080136902df0080c60826a5f0003b48048080535d01e834800e0271a8001008000ad1bab4880082e0ca8003613666c00845d2354006c087fcf700001c804c361a94007e38ca1800140adf30003a0809d1500024c800634db5000200850df10000508054792508004e08050e303718c801e6e54f0002a08026dd0336ac80580814e090007ec801407478c00ac09ce940104080252701b59c80d2081aa000ba0800859192e5484384a38b401020f3298002e314724000e0aafc0023e0395dc0012080e0050010e0800e74461c000a08003df00783080180802ae305fac0806802da70000a0e50d40042538278004a08002e7a321ac8076687e280032080059f963f5c801c200b7400365974b000480f5c400060,
  0x70f00004e080033702c78c80060748a8001e08002ef008ce4817227be68048c02c160003206a3dc0070080047f293bbc80089a4fbc000a5b56480002080041b0bfa748036080037311e0d8801e20cc84000c0a284d5000014801203faf0000a080dd0f00197480b008036af04c744801818a3fc0042054d780046b19a8c000e1b5b0000ae08099e50005fc803c059d5c001c26e65c001408030df0146cc80905fe30c0004080080f4b04148054080092300ba9c80bc02487400be019ed80086c5de840076032df002ee0e556c017c502fb4004808002cf00d0b480220802635008d48805c50e1f0000a080ae490025bc808a133ab800aa0804a23001c54818c0802947007eec8042074f6800220803af3001074801213689000200800a8b012ad0800648691c00400d65e4006e0806c5f005f188118,
  0x8613cf000070800caad5f800281b4de8007e0800b03006fcc805c080089f192cdc804c0804f49027054802a08005f304210880125771040042073920002408006df0156a880621b820c00a2080010f0800409032c3101020801327006434802408008f51c78f48046cdb7c8009c080006108340082e80857d0037e08003a15ac96c80660246a800264a89ac000c2ba4940004084c9b10000e4801a08005090214a8803cc27c7000340844c450001f88014085d70700004080a22e03cc002e04b1e0000e08017f300679c804c1cc9ec008008000c502942c80ae0800de50ac0f083b80801645007920800e2a3a0c000a080002908003c713edb10036096dad100000c80da027f1001ae0809a0f00030c802c083a7fb000074805e264720003e0804be30083548012080006b08001f727bbc100640978bbf00001880900800af1017f28811a080043f00393c807e080023b593c8880180874f80140b29568003c,
  0x8045ef002bcc80301f732c00460800b9301eca8800e080bb27002324802208001bb19e34881141585e0002c0805c0f0055a8803c15ad90000608017ff009094802e365178006e080077300350c8160080fd6f001adc819a07bec8004c082cc0b00048080920800a993f838c807cdb5d54002021a994004e08024410013e88336080626500044c804605ac30000e1be38c0090044144001008019fd001ca480fe080050bd82fc880f653b724002e5898f00048080252700cd20800608004a904e09c802a0800283c93600803c080007f1d0178800cba1ef0003c080cf9b001f0880621e5ce4001e8499c800a808031c706c9e8804c080003b080050909969100240804c610187688026187fac05ac021bec00220807aed000ea0803c083a14d00022880320800e5d001b748064080085908ef2c8018560ebc00360850e37000360803008043f900564080480802ac5002af0804808001eb73b5a08008,
  0x8141a3000128806c0805815000500801646f164007408007c301c88c8016080031346f8c0803008ab053000060803608002e72ba694800cb73534002c083753d00019c80100802cb70014948018080a29b0002f4803c080019913e32480480804eb302abac800808089fb002744804c0dd67c00a41606f400707b5bec00180800823002a3c80543825cc002a0800f07013bf0806240339c00a61fe2a0000608bae1500003c8012aad3f0007e08003ad04d6dc804e100000d0800095138a9901520801dc5021d54803a08003730239408054368cb800140811f8d0001d08006da62fc007208019cf04d7808106080008b0800097030aa501a40326dc000e0805789000a108022111c54002008017a5003cc4801e02573000a061707003c610746c00a2082315f0006c0802402a618002408000893d13d0800ecf24640060092e31700002c803011f65400a8617f2400180855c7f0001dc8030,
  0x8008270f4998803001c60800240803f3b000e40809e0804e85000d3c805808003350fa8fc802a080a5a9000180802a08005d1011fdc806e0540500058249c6002300800e87140bc083ae038bdc001c08048cd0266f4803c05dfcc00385feacc015008003011ab63c8010236c3400080c2e54002408000fb19fe2c803a0988597000018801201df4c00720801ea1002250801e18021c001205973000f6080366b01041c80aa080092f004f30809608032e900088c80ca08123d90000f08002d363e400ee0800655007ad080de3b49cc004e0840f73000078805a085911d000294802c08012cd0249948042024d8803a208721d9000064848008075910003a4800a094f407000030802a0824adf001104804a251be8000a0814c45001a1c8032080100f00103080280800347014100801401b128001e080b80700064480d20498f80004443850003c25ee88000c05f2e00044,
  0x8fc72b00004880080803a310030e8803c82c6c00040692ac0025e080571300bff481f4718cfc00b808000e508001612713a5000870abb4004e0800565170980804608001c1080032b01cd05011057971c00ee038298012247fdc400160803bd7051858805602eccc006a2d4c380012080116300141c80260802d9d0a4b28806623e69400dc02acfc005a5749e0002404402800500ec348003408002ef02a2108068080b65f0020c080280c7e30002c08663bf00006880600804f810014f88564d1f9f0029a03f37c001c080b8550002dc8068080343702b9fc801006cf9c000238d0b00028080ba53000960800825bd7000700804087000870802a07cf1401a0080280701e3dc804623b8f0000e080010d1a3654804209f2500022080049d2126c4801e35259000060b2cd400843e1a5c0018080022d08de4c8036166380000c,
  0x3550000062d2f4400480b9e7c004608012231094b88188080299b0110d883f002b978015c08000671ca4d0800a02f27400120800fd90149e8804205cc640030235674000802867c005a08021c70018b0808e1d0e44002008144350008b480240800fa3001a2c81022e8b68002a0627640036080067903bc7880120803fd304294c800a08013bb0072908026080179501e1f4807c99a98c002c08c3ec300002c804605b488007e964bfc0006107e80005a129864003c080902300120c80c008003fd00a74c84020378900462204324008609b800004e080017b08001910419fd00100801085099b7c80140800a677062d4802208001af080028303e5c900301b64f80032028dd4002208068d100d1708068080061f49bd00802a0805dd300f2bc800c0800f5b4539448006080138b000e9880664fa72c004608027350465f0803c08014991f4988800e0819b2f0000c4812a,
  0x8011471450b880e8080044301a358851833bb180190052c9800020941637000014802208035d500d8f080502a8e30004c080002f226578803e09b824000c1e6f1400040237540006080035b129cf0805401bc7801e6041754001a08032a700129880222cd09c00f6080085d248448803c08002b308f7008026b60c5c00360800dd3171f58801e9c673c00883b6bbc0066480f30001204be94001a08029ed00413881ea0800a31003b9483d808024d706675c801a840a6000540800c31003f28802a080337900044c80480203fc00303b635c002807fb840126037f3800920802333047e648036080a44d000188801e0802849094544810c080014b08001fd018edd002608004c70205588046081e9550001a480300801e4905d57c803206a6180004080081520583080140802ba9001e88803408005950aa88080240809ce9004b7880bc0806a6700cec0800c08003cb0452688054,
  0x808c3b00186880ae08007450071e4804283ccf800f4059fa001b27c45b4001c080006b56ccdc802ace09d000020800a1f1c318c802e08006a332a870805a25b96c002610006c50380f0802208a4f8100006c800c080002b08000a33eacb500080804ce700048480a004bd2c003840c20400e808002c500bd2480180c5e140030080010f080011b234b4d003208707590000708030036a10006c0803be1065a08802a37652c001e08009551e1b58801602535c0080082ee2f0003d4805208014b701210880200801a4d000878807c81b8e0002c8184c8078a08005e7002eec808a039c600030080123100c18080fc080045d0614b8806288689400060b52c8000a08047bf001e0c801a15f6d0000a028b54002608050ef001330802a51755c003c080036d114d24802a083f1a50004d080283ec9a0002a08009a301392c802408053990061bc80260ee62800420800185038eac804e,
  0x63b0480012080003b0800373084db5001e0800de700b5b8801603068400380c0d303000004806a03bb98002608008e9003cec800a70d418018e0800acf007c4c800c0808fad0003648028080ca730020c48032102860007008025010033c080500806929000520804201c354001e0800815007ee08030086ac2d00010080a20800f0732ebdc831007db1401a408006b9009d2c801a080c3d1000320807808001670688d080180800529003d0080280800095080010f14f6d100500802135004c70803c08037030029c880305e27a80076080034714ed1c803c05beb40018c7f5b4000e0ad44e7000008801008003b908003fd00a219000663aefc00b408002950062ac811694ad8800acd37d9001b60850a400020343000022080392f00933c802c06e38c001808007270257fc802e140868010e0c9714002a0800be9721b18800e01c634003001f60c00ee0b8830034a0801e2b003434802a,
  0x811a95001cec801204ea6800120800107080014b019f15004424ebfc00600800a63103dec804603a17000186116a000ae0802acd0c6a1480b403a9140110081e23900009480d208386390007488040080063d00c76880a28fb86c0134089034300002c81ce0803bc3006a90818a03bc4c0068158a0400040803dc9000a5c801edbc70800440800a99002120800c06de880030080028d00da488034080335f00f60080120802c9f0498cc80200802821011cfc802e0804c0002a082a5db0004ec805a08016bd030c78802a0800ce3002f7c80b408332ad0001bc813408155f50028dc804e032af80064080204d00093080540240d800a80804627000348804a5584fc00c4082de05000744808a08006d961033881ee0804b0d0108a4805a0329c8003c0735800052080267b004b248150080016701ac34828e334b6000389e5610001608094130034a480260800e212d651880ae0592fc0012,
  0x800ac19fbe3c810c0800dbd08064c800e0cb0f802682898a8012e0805c09007f24804c080121f00870c80320a805000349de888002c08043cf0006d0802820f460008a080685700024c801202b368002609c776100001c80ac01db14000201da800088080230b036870801a0858dc015cd41044005208016db025aa0800608006cd0addcc80027cab1000c43d18f800e68a8da4002208493f70001088002080429703badc805e0800b5d86d4c8828a46cf340214080022d6d97dc8030027c0c0056080188f02fc50803a02a5ac00120804e8500eda8809604c02c00aa10a6f8030c08000d3080015b02530100220800f29008d0c80140801af30548fc803a0800edb01d5e0800213c1b4000a0245e8004402ed80001208236ad0010f4800a08001af02d25880324042dc01740fc85c00460800d8b007dd0802a14a24c00120800c250054188066,
  0x80184307e47c80603e7bb400540801bd91091d480228103d8001e1aec74000e1f0a20001c0806a8701e168800c082149100009080320d020400d2080153d01a16880ee08007cf18881481e00a53fc00980805da30006ac804c080073704eeac80e00800fb50070dc81ba08005cfadf1308030a6bc90000c08001330122588050c44408000a203f7c000e082536300012881124d0dcc00d256efe0027208001510355e4801e08012df00800080361760e4004608002e3117c48802ad93af40044198ff40012080186714c738809001f04801140800125dab9c081b00800f290651e0804812bad00166080038f009324803c50294400ec0813f070004ac802e0800239080033700de190024080b1dd001d10802a080127300bb2c8012d2868800441e15d0001013c110000e08cb08f00001c801008092ad00f0cc8036c77e0801507a746801fa092193f0000148174,
  0x80cd2500037482ac0823e670007dc8016072810003008008bf008fd0802601d5c4001e080016f26a818806426ac00006e082cea30000dc803a04f1d000a2092cac001e6634b002d803d780015603aebc00040677340030095060100000c8032054d1800480802fdb0076a8803008f0337000068802a08006c5080098500275d000a0801ca30410d0829408ec62f00001880240804fd90012c080320800ed1002cec81060802e970028b080c6080841100056480c04d0e44012008016cf005424801402047c003613f7b0002208002930071f4806e080003b080004705a8910018081174f002a2080060805e310253ac803602b148004c080dccf0008d080240803e65004e1883600810729000138802a0afadc000209485000240318680036080028322385c80d806305c027a05602800562c2bdc00fc26924c00360861e9d00003880060801d23011fe4809408c47ef0000548038,
  0x8029bf0018fc8032026fe0000a09e7e400241e9ce4002a0c981000180800223095f40804a021ff4004608021130021608054080156b16e9d88080070418001c08000250aa040806e0e94ec00640800841184794800e0800c4103fb008052063c84002c0801d7d005e94804208007b500bc8080360800595002ac4805e0805e390007c88048087a0800da0801e8f001a8c80de02c7080316146d84001204ac5800440800655ad45808058080079d2002508054086132500004881d60e8ce400e20803af3000fa8809008001fd04a928802a080170f000b1c805602c3f8004e08071510005bc80601aeea400420805ad302c128801813a18800600826239000118803068ea08000a080013706a9a48020030304000a080005331dd00804e04c88400420aa8e000960801795002fdc801a080074500578080280800241007ad08014080013d01038880540800da30074208216,
  0x8008830e7700818a2a1eb4002a08013ed005118800c6f1c8000e4080044f0aa2f880bc08000b3080031d0b09c100243c94280094083b1b5000270802a080a2130009cc801a8b689800540800709003860815a08000df31d63480628051a801800cad4800100800cc70059e8814c0814a0100091081020803ec901210c801602ea400020080491f000e008034080227f007488800601d13c00785a2ea400d40813f25001d8c841801f194002a0800971002e50800808022e5002620802a1122bc000a0800e27028f98800cb29320000e031f540046080003b0d3fc88020091e38005208080f50023c480260801e2501a5b8801c1be79000c8081f99f0001c081445ed348001202ddfc005e08117a9000648806008007131a0838801e084b44f00003c804e02934000920803bb900cd0c803a0800dcd004d2880f808004ebd7b1f886e408356d700007080101958700008080009d0757c0805e,
  0x8004a92c74b0800611079c006208006490a2e80807e0800e75013c9c80a0cdf89c010403f3c4009608037f300be108108080ec2900070080040804bf1000a38806c080064103be208026080668b000614802e0800b9b00892880c201a8f4006a08000d3035ee08006080010f080017500fb7d0032080d7fb0019f0802808010c101da608210148740030c080856f0003a88024080cfa9000360801402d238009a080017b02d36c804a08000d30566f080ee0800e4b0049d48140023884003c080743900ac1c8028621f9c002a052f98006c0810c8d001860800814cd10000c080049d00732880180800097017d0880280306180006084c7b900003c80b4027e3400e60541780058096adbf00001880fe065d7c008401f8dc006c171aac002a080cfc50008f8815008002590800371009179021a080033b17ae64801a083621500025080a008010910015f08024080015d0125e8802c08001bb0084b08076080049d019be48002,
  0xcfd20004202904c003208086c5001378802208090af0001ec800e5cc158004e0800b7b172d0c80c00c3a1c002e080279b0007e0810e080142f0975b4808c0802513008bdc80480f7c9c00220809815003b28809c0820e33000d20800c0803dcf000798811045ce980202080032909099c8218264b74015a080006508000ef179581011005c7e00024080052f5a6da880480833e4d0002088040b0a468002c07d810000c080007f075878805e0800ab50059ac801204bd38000808373330005c8800a814854002a0800151206c4080020ceefc000a0805ebb001818805601f8c400640800f9520315483540808dd9000e1c803c6c558c015608187570002b88024080005308000f10450610008027e90003c08042c5001b9880480d6808010c08019a9015ed080f2109ce402dc4b2a04001c0802d4d000ec480500804f67030124800a0814281000168806e0806bbf00328c802a080d6af002b788034,
  0x8132e900025480280802cef002ab4801e238cf800120800665207b94801208002cf00c4e0802a0808a4900024c808a08007c90139988072084005d000054802c0808f1500770c80341c87d4001208267e500027080240900d3500001880063d11fc001e08081050001e080180800a750042f0810808015d70047a0803882d27000fa03b4e400560df3900052109fbc00a2551cb801d008003a91c679881e60810f0700011c806418adac0042080002914127080440a6233d000008801e080d8fb001b04800467614c004e0802d650352c8804a080d535001eac806c2233fc002e08092470036c0807a084d695000064806408000e360cda4801208303dd000a208050d73e40000a0800e2f006204801e0802653011610800203e4f403a608003b90121e0815e08010e7003c2c800a30927000260807f3100027480b208025f906a0e080321297c40016653370009e039c4c00f408032350029c48126,
  0x800fb33d1388802408006d9323d90808408000494cb97880aa08076db000914806c08018fd0eb4ec83d6046bf000200800dff56d530801e19a084001c0835a8b000204801e08002ab0435c0808c080016105bd98800c020b30002402cfd8000408009891e8040809c0802ae30033188068080260f00b9988046067d340072079e180092080836900928c8042080006b0800301051c21008e08024b507e60c809808029c300a4d480300800e57002fa481486a40dc003c0800af100684c806208e89800242fbf60002e08008291a93ac803c0801e8f098724806c03bbd4001e081eae500118880b002bad8005a9ed35c0690080375d00b8cc803a042c30002a0802a5500669c806c089b2d30000548014080c6b90011a48006080091d14b1f08028080067f19e1208002080012503f1c4803c080015b0800175055a8d00460825e4900007880540804135017f108018080092f00354080a208665e700012c807a27e078007820e0280192,
  0x40ca8005208d49bf00003c8048082898100078c802008176400ea42250000ea08107650036dc807608000df05c94081524d119400340800065318ef4808408021b500fb1c80788dbc6401e80802597080d0482c408bf59300004481f0080404300051c805408f52c003e080003b08000ef06a221000a04185c007a0801a3f03eed880100938ab500001880380eefb8000401f140006008003e500c780800608297b90003fc80260a7f9df000008800c0802b970cc1f080a0a47bd0004e232cbc000c08023450016bc8020080015d042db480488ba4c4025c0809d2d00735c820c081f2cb0000a480241c8f5c001608003adb18898800e4a55d4004208009ef376568802a4e466c001c47d11400260803173062d10806a08007cf0021cc80bc2f0c5c006a080094300ed908122080bbc9000824806a241e4801fa08047890028dc80ae08001d30986388094080060d0073208078080037128f830800c,
  0x1575440046092c40000803a570003c064a7800520808cc50014ac8042089048b0000308018463860004208094c300027c83ce2fe4c000840803f5900189883f013836800100802063042ac8807208001f701d28c800c05dc0c00066e3d900018080028309d680800808004810325708058080002b0891c0811a08013490030548038086b2090000348052968688002c08066950015a080580800dc70715b0805a08006d91596e4801ab7bc48000c0800209016fd0802a080112d02dcdc8010080085d007d0480180307ec001408bd8a500004c800a0800bf502aff080d807fc2003741948d800ac02b5600224199b5800240618b000540a814d9000008801608008db3e18ac80420803e770032288086087ae1500007c81c610000490cdfe08092080f445003c7480280667a4006e0bc33000040c60d800a208000bf014c948066196c08002608006830256ac8012,
  0x9a13c00a808083ed0016cc8010080922f00c12c801a08000b302901880844a7460030a6433a4001408070ed006a54805207dac000121c8b1c003e08053ff0011e080061b18dc005208000a708003fd01f951005008040eb000b90801226ac4c006608000b5080021d0231e1003a03c684003c08245d500042c80f05e16dc0212190d30011428a0d800240811317001180809a0801c3d00f51c800602b5c000120f3c24008408f304000c080006d08002b3055e8500120e83c8001e080753b00065481162c1890002a7631bc008e08002bd08002f501020100f81df6f000f0081123f000410803a2f1294000c080050b00a88480540e02d40036080831b004b90801e15c7ec001e08031b10008588036083f9e500015c804e0805093000870807208001a30f7eb48054080121d000ccc805a40ae50002a279b4c003e080e653004400802408002d75d46b8800c08005db09e660802a,
  0x818dc9000f1880386255f8004608003d701100480063821100110db5170000c0800ad9046b5880120d17940030912db4007808d0f400b4081a61d00175c846e0807dfb000580806a08003f554405c800c080609d016524804251f990000e0811bc9000134800a01b4200012239cf400960801669070530812e0749a4004c03363c0014058e74006630842800040801279000c60801e0801ab119fa7c801e080050b13a4d880260801b650890ec800a02ad6800c0a62798005008377510000f8806008012c1011d2882100828a110004188016038e8c0036080055d0d0dd08044081e6fd000518806a4b06840174080004708000893db60d004e080835d00027080c208004a3880c7c8214080044f00d314804e08128cb0001088030080010f08001a5014209001808007bb8e2d98802c1195a0007e029b0c0132031c40005808017b30341d081048740b800d20800b9901450c800c,
  0x26afc0300080570700212480388987ec0006152c50001c081ab2d0002e880500839667000178804808018b3001a688094080015b05970080720801b370469bc803c57e8440008080010101b634800c01f0fc005a0aae2010000088010080521b0009a8803293510400606026a40018080891b000a84800c02e8c400480855b4700023c8094080f21d002c4c802a082bad10001508062080442300592480ee0801849065250815e8bcabc018a3c96c0006c080040900bce8831e0a99bb500000c8420080470f002b8c805603d540001601d82c00140be489300000480240804bb30115b48036081d789000838801e05fc3c000ab2816800020800b8d054f2c8010023c94000e08c8245000038805e0808f6900240c80780a9a6400ae08019c709642080083b7a90004808528f10000808060092b400006b81a5c001806630400700b5f2c036e34bbc80028,
  0x800977a6e6d8801a08008e1002e0c831208001010324b081da01b10400e2080a7bf00025880909adc58005a080bea90001ec80440b4b6c008808cf767000024803c080013741ee24804a08009a3066a6080100324c0000e188084003a0801e2b001590800c0800ce361a26880200800683060e98802808027c50885a8802406324000140468e8001e0803fdd0072c4813006ce4c003c08006ad0201b480da08001f701b6d082f408009070a460882aca6e2900058080018502b3e080120804807016ca4800c150c84005008000b3024be480a80807b1d0008a4808408001b701104480763ff3c0003e080ae8b0004c480220802f8109eb80809e104cfc00600e161c00241686dc009a01b4f80054081f35d0001208030080003d08000e5a06e01000c18523800020b6204002e08008ef0077888246046e0c015608db100032b5673c00180802fdb06ace480e821ebd400f0,
  0x8012530581ac80f2131158004608010f104010480902e341c000204a0d8006408001a5906000805008009d917b7e0803008003cb0bc500801e0a197400c0036ed4015c08053f30007cc826eab3e70001408070570033b8801c62c490005c0802fb308eaf8801608153af000264806e0802513047e70806608016ed0cf76c8076a426380134080095f6e41f082742b20d800020b0a7c0004391fec0086080d85500661080160800097080020b01926d001e8c4fd8001e080316704a484800e078b5003960a0934005a08008c3021830800c08026050010d8801c08006d324f48080380dcdb00006044ccc00965582a801a80280f8003c08004c12053b0805401d5f8002a08118fd000aec8038178dec0016080152506fdf8821202ebac00f60e62e800104baff800060803571000a8c802a08003e5080089f00400900140800b15003dc080160800c730013a48036,
  0x8091d9000244807019c5cc0032080617900447880462d9bac00149b6b240084301a8400460b430001442658d8002a080019100c684800e08001b1017f0880100800c2f1b19f8801803c5b800bcd585c0013c080aee900019882a208007731ff1a4818407ddfc00080800bb7016b2c8034080003b080017b0a21d5003e0802acd002d8880241d7bc001d808492130000f0803e0802a890095fc80e4081ed310002e48034081631f0007148074d2fa0c007e48000028879c0c040080033b1d9280801e08002cf01734c80020800c83012340810c080242900a69880244f11600092081f1d70001548126080903b0008f0837e09157400480801367000f14801c0800095334fec802a0218b80032665b84008a8fe9600022288e04007808c0f7d00009c80026634780010059ad8001e0825ca300021c80480800be1019ac4804e080006108006230619e101bc7029a8027e0b788c0028,
  0x27890004c08013d9003228803c080010701608081b635966403c60803cb501384881c8081ade3000f788068021f080024129260004e6df37c0010027504000e0800a93010aa8802a04211c0018080582b0010dc805a0524300060080f931000230807008030cb000bd081d42edcb80026533774007008008530fc3b480120208f800141f3a500006505204000608be5890000288048dacb78001e61a20c00120800a61009628808408027a7094600802e080093519146c80ea0811b00014085e0af0000e88034080b893000cc0803208002e300562480300802a6b0069a480480800f17075b8c806012cd84000408011ef00588c81b20801997028fc0848008001af0105408214084c3610001c880380771380006080048b004e8c808208092a1001758801ac3d8f4007201ba00002e802d34000e0702b8004c080059f08a750801e08000a307c95c8014,
  0x67d7f0000608260cb00012c801e08000b5080025101f4290008080d48d0002c8804c080020b00c72081d408006830083588044020530011234c9ec00ba04864800480958c8700001880080800841002468801e2789cc002aaf4b880012080483101ba1c80545265dc001808398e3000184801e0800b6f111230805208017ff01782c805c08017630023ec8096080b105000368800c2e6310003c0800e7d0877e8800608003cb019b2c801e08003d74b39d080521707fc001e0800449007bf0800202603c009618bec001b608037c9000a9c83400329f4004a08000c702ffc0805a088708f0000bc805e08033cb0157b0820a95736c00440813621000134800a0807de90019208038080020b046db08024093ec8000a080029301731c80180acdd6700000c802c198c34002408f8005000034801808002a5022694801e0a1ee8001608e390500002480380802cb301848480120d84b800160800269025b0c800e,
  0x5b56000f8080016f080018d0d4031001c1b10c800201d3fa80028080d933001068808a16f37400560ad51800100f9498001208006cd1a303480200804b1f03febc80220801327029ee080322da42c00040810f7b000594802c0801727005284802e08039ef002e8083300eb4a0004a8b9594004c0255cc0024080e2cd0004ec803612bac003c60e4f0c006e0800c311fac98811816b5e8003e0801fbb00551c80c0081dad100007c8058080031d015bdc800204ff18001e080006708001bb0a0e35002e08000170800125150ea100d408008db0074088024087770003c084cb05000088800a080219500168c8018080013704c26c81a064322c025c61d0340042034ae8003c080072722ecc080380800d210065f0803008003ad00e5f080701fe7500060a6dd30005008001c1277810803c080202d0b079880480802e3307a8e88016080f93b0004448398964b740024080e4190001cc809a,
  0x804b65000e80801c01abc8004408011c300ab40802a080157d000e3c80a07d46840042072438005608023f30775cc80960800bb902fe3080041772b800360feb74006e08009891c3a80800a176ae40030b736e401046ab31401620800e1700cec080be06465c01d40800151020b4481c4023a2c00102ead9c001e63bc58001e0807aed002d3c801808003df322be480500814441002944800608015c5004420802a080416b003cf480060642400070080063daf1220811a0417cc028208149b70017b8804a082cea50000c482ca0804133000380802e16242c003e080092b021bd8801608028bb0055bc803808001cf01d4a480362f722000e20801e1301b7d4803608024cb017af0801e0801337028af4800c0800c2527daf48044d13fd4002808003c708004eb009175003c811c14001e0805bc9000330818e08007bb05314c801208002f9008650803609af1c005808cacaf00003c802a,
  0x327e4002c08044ad023ad480104e26f4006c0806f1100491480981832ec001e08000a301b0f8800c08010af001250805a0804c57000484848078ea5c008a01cd380264080adf500070080420800c9d0017d4800a4f50d801584236b8003a0dd15400428336400072083e40100024c80120804d95001c98800208024a1009be48088095d3c003c093b7e100000c8014020cb40022424ec0001e0802e03059bec800c0804fd900e33480420800dc923e6c880628a3ecc00b40bb984000c0801ad700e81c8094080016f080042700ab3d003e04f100004812d4b000ee08befe700003c81b608001eb051eb883fc01c230019a080afb7008e7c8084083d6330000dc805a0328c0007208104e700185c80c60804813001eb080a208006cd084f74800416788c000e0801d890008a88046604be40030aeb42400a469943c00280800445737964803024de3c0002,
  0x80107308fe388044080a59d001f40804e1a45a4001e02fc18001e08040bd000584800408017cb089e14804208008e10dabe0805c01c2c80360ad352800ea08029f30138a4800a0800b6500864080241f84f8003c08019fd0229808018093441900003080140409b800363b34d4001608006ad111a5080360807b2b0048cc80480a529400ea080059f1097408204d8a8d8002c22c1e000180ab9100042023bc4004e08002dd207b9080580800eed0a37a0802604143400d601def8000609abbdd00000c850a080ae2b004f98801403dca00084043238003c03c6e0000c080128f0b5ad8801e04aa7c0064080a15300248480420801e2f002700800c0807e6b0034088032082ffa70000dc80463fa818002c088ccb10000208012084d8990001e48012490318000c0800dff00d1c080108abee0001a0801421065fe4802e08014e710ce3080780825493000960801e,
  0x1ebf280014080a897001b5080240805b19001e98805419a56000763b48f400440f9c1c009c0721f4004e0a5b5ef00000880123e3dd400363101180172080260f00593480ce01fe28000c0838aa7000070802e043c5c00240acdf4004a86fd8800a297075c0136080e275000618811cb8d2f00328080800b001d4080ec3bd2a80046080042d003f6c8024081e44b00014480260801a7b000b98800c0802ce30196d0808a081b65f0018148006026830005e3334a40048080079d4288a4800608032990007f880300801f51000a68800e08035bd00049480640800df3001b3c8210080d01500263480c847a25c0070085f21f0000fc802a087394b00015080f828732000700800de7004bc0818c0e71f8002c047530001008182530004b0806e083dfab00010480040804eaf005b448044083c1bb0005bc8006080025900cc5880e81889b80194081073f001b4081fc,
  0x224e80140020788007003a8780006d9a52c00329e0df80028084eb630000d8802c0f20c0028808001bb2a4a9081da0406fc00ba26504801020824ead000ff4801608006650046c8801208109db00020480380800251034514806c04c9e400160801df910cbc080380808cab000af0802a080009735acac800a032fe80006080b3770046448114080448300329480240803455000474804e080026904e0308020083f119000050805e3342b4015208016190035b08078080468d0046c080b290e64c012002f1b4028e0877b2b000180807e080258d06d1ac80383899cc00420800083080043f03e031005825a22002e8337fb0005c133408002404fb50002808000053170408032080042700ef7480300bd3bc7000004802202e8a8003e3bacec0054080049d0032848010080d0850023ac802408005950f8fac805402eadc021c08004a300c7d4806e08005d108009a3002a51001c,
  0x80f5db005bf8806c1000101032a008044087bf80154956e5001082b11c000f637eaa4003e0800c7300b9c880180803a4b00234880281f693800909d6a580056080bb3d009734802e080019908001c905d39100b6080183b239c6c806608046d50005988532108b7c00420893fa90000f0800c027f18001e01b2ac00080a72c4001c02634c0002080e1b500055080180802fc3007cc080400800ac1007740800e0803e81009724808a062cf0012415afc8006e08004551d5f34807603c0000062080055d00abbc80a20800283a1c04880dc0800239030840803c0e2338009008004d508cef8800601c494000e0824b9b000080801209f22401d2160938016e080d1bd00027c821218b1e8005e0801ab107683c8036387db0008c0801edd125df8805854fee80012086481f0001448014667d240006081125d00187080a008567490000308176080041b1f94fc8106,
  0x8000591a9898803032bd58002033d628001c08042b50159c080020806d6100088480540800257093c448022027bd0000c0598f80044c28e50003608014cb04a4f4805808067bd01c7dc843a08015670611e081f2080080f19dad480e4085934000cb31c1c0034080033d0072fc80607e114c001818cf3c005008084ef0003ec806a080037748f69080540801b5900e988801408000e509bcc0801603b4b4002401dc7c00360805135036d208056459944012408019a31ed434808099037c00300802da900050c801e0a0902f0000108010080089b002b5080c801cd6000a608043a5002a6c80627e75500046296d2400f012fb9400386b6ef400a60849af500007880f20801e010c190c81ba0743d0013a080092f19b34481ba08ef08000208975850000ac8042082906b000220802a0802405003c648094086d76f00009c811002894c00128c2d200004,
  0x98790002a0a9434012608002e708003e50062d1003808085a5000640802808015f7001ef080440890061000038800c0cdff0001e08051a3023b7c817a6e9a200010080006b080009d782e81001a080d489000fdc809a080122900fa08802c3fdb40000401fea8008c0438e0029e1d670c004e04bd98006e029af4023e2e60b0000608000950ad37c80020313a000244ce8d8001e080db670046c4800c13b85c001e080067f2f2358800a080061f06c264803c080a9930001a4800e080029500746080363f9f8c005208008531873b0814a03d64400180800a49001ddc800604a100013e5516c4007a081d8130005508064080775f002aa882f0b436b8011808079ff013d88805c02ec00000631211c00120855b0000c74c7c80058cdc398001a6e3bf400640809ff500033c80260801ab100304081420806a8700077480da0a7e280238,
  0x80d6ed00019880840821775000240801a669b4400640800167080044500ee5d000208024f700efc0806c0800a810e30a880540800f6b3e30c080ee080bd710004a483863aaac801e632486c001204d25800340801c2700870080aa081dcb9000604805e080035b036b108012049314000c080220f000c9c8036080ac610002288006146eec001e08001a33a9e00801404304800640a1f7000c68f6c34012206b740003408001913507a8806008004b101c45880320802d4903396480d20730f000220821d9100009c8036b01f600054082fa41000408803808011d12a4318802a02344c0120084b64d00005c84a80809e9500092480300fb4fc000e07d128004608007c90035c48006085466b00003080240fb53800ce080835301203480720818809000bc8806a2a572400080a2ff40028080014b4fd60480427d3310001415cc3800466d55ac001a082988010c,
  0x801ec701adf080181aa5a0000e4e0e9c00b2080565f00726080363eec440056080030105ef8880a208000d3023d7c82280800709008fec839c03845c036608005272948b0802208003550056dc803c9dd214000227fa90004c08007790428888018081222700049880300801ee300d068803008000b308cc58800c08402f500045080080800b6f012e80804608027170067d4803011408400140808413003ddc804202aec8012cbbd15000182c6720000408018d700c34880020c591b7000004804208073bd0009b0807c0800af3003d088044066d30005208006c54a19cc801e0801999004530809c08002ef08004cd00a0c9055408713000280800a612febc08042080003d478d948030080022d08b6748032d854b8004c080119b0020a0807e080321d0138e4800e0800d3f068888803c08001c10911b0803008011e712bf5080160800c0b103b548006082cb01000258808011148800360800d2d003194806c09054a30000148016,
  0x85237f00028c80dc089dfc0002082f3bd0000c880180800f530318c880767a38ec009808005d117d4cc808a0806f110062a8801204969c003408009d9003c0c803c705264004274049000569b200400ba1341b00046043a1c00202b748c001c5218a400780804a45001194806e221d20011a08b6dad00005c8028210834000c080118d0164ac8006080007115c7c8803065b638001e059d8400380369940042908a5800be080005319dcdc80c2080149f000f3880b42a3d400216065a3401f608000250800047b5afb9015e080715d003ee481364470000036080022d00a70480120800dbd005b50802a08282e50001d4801e0801b41000f60803808003fb0200308012080048b00517480fc0801a690042a48004080023901d58c806c0800f2501e81c802a056ee0007808557e30001b0800e0b8dfc00160282a800680a60939000008804682b12c001e,
  0x802353000d4c8066080817f0038f0801c080cb3b0003188012080009d03f69c8008357944004c0800a5700591c807e081333d003750806215bc8c000c0204a4000a0801381000d20800e1a7314001208014d5000da0803050000029ea3e0c0721bfdc4022208015bb000c5882ca080010f01259c80c610190801b608009a9001b4480de6b25d00064024bb80060109368001801e888005614f75c00420817edb0000e8804620103c001e080064d338460809c01c818000c080016700a2f0800203323c00c413cf2c003e27f5180016080cd490002f4802c034e6400720804679001a2080167455fc0006645ca800547368c0004e0800e570059f4804802355c005a12186001500a1040000e08004490f133c802208011051106a080321a6edc0034080484700074481986d188c000208186cb0000a080d65ee68404a0,
  0x800fd10482288014080033b097580803a080001d08001a33cbc350002080aced003068802a2f3aac0078035d9400b20820753000120817008000bfad7c80801e080018d08003a902d3ad05f43de56c002e0800007080009d72d801009008002b300bee0804e081fd69000b3480020802ea50021408076080005308004690377dd0038020b4c012608003730242f8801208742c10000dc803c083205700008c8070080004f03821480060806d250081308014080003b2ae3088004881a60003c080015b09f7f880128fa7140002080076d0614c08012022de4000a0800de57319288002031bec00820800257080049d019b01000c76f7b800cc08018850017d080ae0553a4006e91bd5801d20819db90004a4816e01d38802c40804e1d016b90827c080031d03ebc8801408017ff008c30805a83a84400520fff78006c0803e650015c0808433f88800440800e3b024710800c08002dd01bd28803402bbf000082b71e0004e080047f013dfc8054,
  0x309150001213572c0014080044f039184801c83a96c030c08146030001bc81aa080242900090080140ab358001c0998a0001e24b70c00260800d3d1548e880120809a25000b1480540ff07c000a3f43f80008062548001611937c00b41693a4001a080384b003fe0802208017e10050ac80de08050e3000360830c24511800120722c40002074060000409ab5fb000018802008001cf080024100c5f9008a11c054002418e30c0018043c34000c1291fc008e5348b8005008029d7000d2885d408013bb0dc1108008080a31f00914080300506e00018031c300010083ca990000f080864c60cc0024193714004e52a6600028080041b080069d006c310002080006d03df7c801c080040f8e7b5c806608055070255a880e60802dd3007d1480822bdfb800eaa9d13c00ea0800e090134d0800e0801c1300b134801608009357efa088030,
  0x80057702a168801a01f0040012080004908001254603d1002a08018eb009a4c80300806695000c4c80100859a7d00006c803003a9ec006e08000a3080010104d841010683eddc01640800c61018664824408018b90024cc80bc080041b01b35c821602764001cc080014b080051b00bf89009808038c5051638801808006110031488070080e28700016880082ca868005e0f5b44002a0800c25009f7880060801727030ad4804e08080e70002a0800608016d30164c480320fa010001801a3800004080007f0800083295369007a0961ca100002c803a08184fd0008108044081c1870000c88082695a3c032a071250008c089ff80004080156b089cd0801a08000d3167894800c7a703400520821bcf000a2085ee080899500144c80f6085117f000048800e02f6cc003c0801c4b00388c8066dc0fd8000a31cf44007402f8dc004e080b34500c0e08004082f6dd0002b8803214e634001208002330e8d5080481e8b400028,
  0x82f17700007480760800949003ae0802606b24c01e4c9fdd40036817ce0002c08003770b26488012081b5f9000334801e08004b1015f68800404e360000e1c918c0036064798004608011631d40cc813e08092ad000870854011adb000265d3664004208609e5000080807e0f14e40010100194003001f1f4007808add730000cc8068264f0401500b2a3c00180c18acb000004801261b2500070080089f028b308042509bec0018080018d0fe9dc800877c1bc005a09f8a8002a08000ef455474802401c1bc002e356700003001b1e00044138a58001e023b5400840805d1900124c875408f16c000c0892ec000868cdd400c00804787001e1481f6080ad5d006ac8801ec2df24001a0800cf701cb6880060801dc5002f748028082c77d000264801a08023b111b1388058968d78005a080229f10c4c48006,
  0x87ffab0000b4803e0825fcf00049080420a498c0064087d213000054801e0b365800202529980342080010d07cf7c810201a30000a0868ec0004e2f4f5400260801b31006aa880ea08096e5000464831818758c0024081e26f001324807c080048100359480240e78c4003c08029d7000b04804a0805093000c408004092491b0000188054080010f022950808a080276d00864c8080723adc005e08059d1000540800c08010f300dba8801208004cf17a144806041b6a400f00800a6125e12c8096061308003211a7f4002a08005cf019000804608003598d3ccc800e08007bb0530c8805a01bf6400240800971001f0480940821b81000ccc81ec4a147400620800b5d0360588550465498003e080327700067c80a20e82f8000a0803a13000444802008004091b139c8010a1304c0054059dfc004a153848003c28b850000a080006109cd5c80140800959002da48024,
  0xfdb180042434d84002c08480a900043c809c12e3d4005405746c00400803a0301ccbc803c46aa9c008a08054eb005be0805408006d30201d8806801f318005a080044f0ea96480360802d9d000c8880be085876300009c80321623c80198080095f053bd88264703d90008e080b8eb004b5480120800469003f30800c0804dcf00049880680804de1008248807e24649c001c08000a30e4324802418ea6c00960801c730130e081b80807d3900377082aa08064db000f3c80660e2710003208001bb0112e4805808009fd01c674800e08001993b4aa08046c8dd740054080003b08001070d7e2d002008010f1255f4480a00625d4001e01c89000aa080017f03005c8018083569f00004c802208000a70800683015409002ac1850400f2097cd1f000010819205758c010c0801da70720e4805a026f400014080b9dd0079488060092513b0000388022081060100081c804208086b7001a70800e1efa340094,
  0x82405f0005b88074080008b08983080ee080f5990002f480568eb118001801e268001e083c6710000c4801c08046b103c30c808017804c0078080fe7b000494825e1015880196080013d08004cf00fe4d00180acc2c001e08115a90001808054087bfb30000d8800c0d8cc004d01072600024080036db7ea28800c08007c900f140800a03c03c002a0841dd70003788008082da7b00039880ca08008cb00264c8012080079f00a230808a0333fc0018080473500048c8026061d00000c080020900e9788024080265909bb6082200801aa70008a080661d715c01fa0669e0006608030b905b7e480120801ca5001e5080040d2498009012e1d800600815df7002868804a0802db301e10c800c0801efd0de404800c02ef1c0034080bff30022d4820c0804e1d00041c82460801afb014de8800c0801147306f20801604857c009c02d99c003e02cf00003a523e24000c08036350231848006,
  0x84973300003c815805731c009a3b98500066080d7110004ec819a03b6f0019802ff20000a02d60c002402bf8c002c30766400160803ba5004b00800c0b7f78004e0b0c34000201d848001001bbb800960800c5f0086048024080026981a94480123a5c90003e081855f000304815a9c7f20008010d020002a0801c27003a8482c808077f300036c803267e398006c206840001c080336b00301880960800d4f02262c80600809f3b00020481f23e0628031202c49c005c0800277d38c7c8028082a1450005dc80020893ac30000388012080d7ad00472c800c94478c00ba0807f8700b81880240810763000310802212723c00321726280132080078d002444818a4046d001aa0800679093324c08c0825b050000948018080a72d0016f4801808188050000bc8064080005908000ef4fb865001e01c6e000020c586c001805c89c000a,
  0xc4afc009a2538d8002008006f70705088162080059301300c8078080acbd00a16c80280a34f4002407fecc001e0800cf10199b0809008096cb002d30804a02956400460e7690019a47ad34008408249710000dc80b80803ad5000c84800608018df001f6880840806f83003a508006080062300f17480f260f4a000460809a4b00b25c80a268a030006008004ff0032708066080284902bee4809e0a556800be30009c023c04c93c00f008068c5000c9480a00800355253cbc807a12f880001e6c5cbc00600802c0f0009dc8072080004f0747e080a003aaa000c8080006108c930802827258000aa08009590e79bc80b20470b800bc3fa370004808065ad0035c080fc0802113078428800a0800e7d0017f480060809faf0001c880060801d35000e34804e08243f5000c0080500801e3d011b60801c080098901222880a407036001f2080084104c92480e8080007f435174809c,
  0x8012710047dc803c08458e1000324805abde838001808011a110bd988008d6ca1800e4099a9001560800aab0090c4835a088b27f00007080061cf0cc0024080246b0bb45480120801fbb0013a880fa03a89c003c0313a400b613876000160801f850609cc804208012af1430d080200802dc7010450800c1e6d28002a080023b080032b0224a5002208000fb08006a3010201000c083ac63000078800c08008bd002b50810e080c46f000f0c800208e34190000108268b857e00044086d3e7000068805e03798c0006c579f000840810259000f78819e0805815000e7c836037ee94001a0208d8000a0801d3f138a2c8014080058f00ce5c801008003370187a48002c361b8006a0824727000ccc80140b35dc005486005c005808006fb6efd8480120dd28000360803d2100a8b480020800f43002290800a0800a6101bffc800811851c005203094801b2081228f00012482ac12024400c0,
  0x800a3100193c808e088abe10000908020461a50014416c388004808059b1009d588084048d3000c408002e708006fb005419006008007576fa93880540cde00000e03a9c4003a0429f0001e082e505000834802a0e6d6000125b674c00780823cab0003fc814a0803c0d0099488104080085d0059b08072080060d008464807212e81802f40d5f8002d00800371013660801e0597c40010081a5eb00120c802a080098f3c8df0810205247c00080804061000d3c802e08a2c2f0000c08018080c50900015080480801b47001e00802a24a3440012080033b0e062880980805e13001e0880281dabe80038125dc8000408fe50003e080585b00ac0480f0088c02700001c816c0800fb3009c848006080031304f1708018080bfdd004320800c08092ab0003488044086aec7000080804c01a8c800360800ec300714c811c58f36c00580bc37c026c4cc6240004080903700090c8018,
  0x1c4c5801080800b7b005bf880120aedbc00620800a75086a20804246114c00a6056130001e08009f78bef848032080146b0016d08018080048b186d008058080076d07ee10810202fea403720f433804fe045aec00180800a930050348024080010701811480120805df100ea3080788867a0003212d6c400040800f5b01d21480200800329328634807808030850023fc803605df88000426ea70007408008513854688024080013d029f2080120608d4005a1d5d18001220f7ec003c17929c0018023284001808c3ec0004080194525386c801a11cb700028080061703324080020da1c4007216b698008a085812d000224803010e2e4002807acc402420800653019f90815a045ce4005008018c100133480586bc28c01461cc18000f408000fb080049d030c190024066ed0009208033fd0038bc803c084b6410001248024,
  0x24834400961c27d00022080078d0b17d480a80cb2ec0132080035901e228815e03574c00f6234770053a0816b3b0000ec802e084e8c50000608024226a580008941a0800240800251006d40802a16a0bc001608013df0024c080662001e40030080089b72b844801e08029c304af58803e30436c00a008016e500d824800806b14c001e77b39000580802b8d024360800808009f50042d0806a08bda9d00008480740800a2101fdec80460800d1309bc58803c08006b9005730802a59a2ac005012e504004e080169312994080f0081008d004420839a095669700000c8458021364005420134c00242c8964006a080033d006f18801408e6d41000050803a080417b00075c800c08000a308002dd02cf4d004a0800337007bd08006053444003609479800100803a4b0127c8804e080db8f0071dc800c080142100927c804e08f5ec1000018803e080a2d700049c80300cb2ce1000004800a,
  0x13d4b8002808011ab006a68809e08046e501f364834208acb0d000038804815e30800105dc168001e158de4006e1f4c8000520801241007644802402f4b400240235bc0018080001f08ca9c804208000c5191538808c0b3f80000a08011a73238d4805ab90718000606e0dc00a20e5ff80014080179501dfc0818402d52800c601c884008608000e9187ca080c67ea75c00280801df9017c64806c080008b080022304f405001808098a7003ec4806632fa90015e08163c900031481cccaa2bc00180350dc003e081106b0005508154ac9ab80096080120d14337c812e08093d700284080ba0805f330002a4807833d52c036c01a05c000a0819a0b0001b0802401c0980018080541100cb88802601faec0028080035500b76c807e0800d1f00a020800208014e3017e94801608240d9000090802a0808ca7000684800e03bfc00040080006b0c41408062,
  0x809c6700017880240801e250130f0800619538c000a0802fab000db080360810fa300024c800c12348c000208001f700ad78809c08029a70651b08018080032b08009250052a1012c8cf9c8003a08018d71b950480a808515690000848078085a53b000054801e0801df502bc088074080025f064bb081e40dc36800ae0800b510530c48014080384b02e6f4805208000ad0f2ac0802c1742a801000809da9000f48818611370c01b6128eb000300800061038c70804e06dc1400b4a8a614001e1134f0001478ecc8002a11de74000a08008a50021c0803253b204000c04d09c008408000ad01e7ac80600800815019d8480900801ee3001fb48024066fbc001c08005771e3b7c80660a767003ec9887180144080089f0de1f0805208000470794dc800c07e81c004808c77fb0000548026214d3800101e6d68003e9d745c000a0800dff0272b880680803a150010588060,
  0x59fea000d8d9c190004808043f1000460806408009ad068da88018080017b257dd8807e08bd78d00003c80780800ad9001cd48012080009d08001152d2959005a080013308001390d8535001e0802f05083178804808044bf015a68806c088c6650000c081920818ebd0003848068082397100016480d00355ec00420800199029898800e083f16d00011c801e0801d95000850807e08003d103b26c8042031eb0004e0800cbb01ae6c803402e1f400380b552c0070082f047000a2c801e033fc0004e040ca40020bf1304001e080793f000bc8800c279a3003246266f801e40800049080005337740100740378b803d0080f11b004cc88018045528005404ff2000140800cf7261688800a080e22b000234806006bbec0024038ed40008a23754001e08004a900c7f0801e306944000a080524b013a4080067980cc004201afd000180800097273000803c08148a30001f880660800335233d548002,
  0xac91fc002e08002413de2b880140828a47000dd0802e080051571b98c801a0809b35008980807808010251f22f080ae0802d4300660483940800a397a169c80da60f538006a941a54001a091c30000c0829fff000a58800c080170f012a608012077e0400305a0cbc00160800049137d3080620f8b240016b11380006e0825d2f0001c48012080e0f3001180800415ef58003608021590100d48132021eb8009201d09c00cc080033d008a948208710574009089b134003e035d40003a080079d002ba4805a5b85e8004205d1d40032780830003001f07000ba080201b02485c804008015c10073d4802a08002690b8f08813408117a90000e0813e3f1d44008e08003d70382f880061ba104007a0802f09063bc880460801bd1047e1480020801ae3003b18818c06c1a0002e081590700027c80680801acf0036d4813010734c006234c7900318,
  0x2805400fc025d74007208002c50ae890812602681c02647cceec01a4080025f00c8e4806a0f27600032080160703f494801c080003514c2148060083c2ff0002dc8030097b96d00002480420800dc70055e080900808f59010ec0801e2a86ac0044084cf730001f4803408000a309242480127dfaf00090080101f0037b080125a5e14000801ed34007801bcc4008e265050002602f13400340800623080067f002b75000c0a2891900000c803809384bb0000148034080109d008784801e6c9c90000202e56400960800761008180805e60051c00c808005e7009124808e75ffa802c46499b001a009fd9dd00001081120a41fc002a080008b080035b037fc9003c0800955009ba0800c0800355004ba8800c21e4f0013e3e97240326034538001e7033540004080481d00045c8008ab72dc00700a884ed00000c800c08155c300015c801a0801b7300f848802a,
  0x82883500012c80620685a8002a8fa3f40036296ca8002208079670003cc80480f41dc0018a830e40038080040f0062fc80c0aa00bc004e68cb58008a08006530058c4815007304c007c1970f4006007773c00d808019a311556c80bc08002a500a0cc836634f95800600350c800420800e4b0474dc802208005170082b08014080031d0137088010080fd85003a98801248f114000608007550418c8807804a1a8004a02332c002a080552b02c920816005b6e002f0080136d000bc0807e72b104004808016af000d048010080031d05d45c801809c5ea100000c804e0803ab701e7f880120805dd7020b8c807e08001eb080079d00808900ce861fdc0016080096b27b160806c08023e302ee788048037ff80012c8ef74000e0801b370011c8802e3dae14007a01d1880016207abc000808074b100d57c80160d3b0001ee03af6401bc,
  0x8080a5004890809808f2a0012c9d16d800f00800f07002d28818a080070900345c81200805d6d001fd4801e04a4d8004e08004930829ec801208011c5005dd8804adb0cbc001e0828cf7000068802e080122321e9ac80e6030920001608007db55e3e4802c08031430279c480640800bb700fbac81800800d0300e43c815e0bbf88000a1ce54c008608001bb2a0208804211813c01b008007130780dc804e08091d900810880d80802267102e98811808246b5000af880e008003f1028af8812623d524008a4f5f8800185513f8004c0802029007e9080981bff40000c15192800b208ab6950000248012029d60006608031d500b1b4800c09762c300000c802435f82c015e12e788005e080072738d33c801208002e701d958800608000710aff44802a3978a802122bc2bc0346088578000e080e33b0001e480820801c730a47d880f0080018508001af0a12390006080366d00108c8048,
  0x63d604006a0801eef001428809668b08c0020027a54007e08006b9002810823e058e9c04100801ef708a3ac805811583c00540a8dbe500000c805a080015b02a528802608028f700103c801208028df016238801808002a15450c8804e29f6ec003a0804723000528801e0806c73018e34800e08010a5001a20802408098b9004498804e08fb86700004c800408051f700123c8038080010d017384800a080675b00147080420800551084cb4815c127944007420ae0c000c08224bd0000dc806c458b6c004c08011a50246848092080006d080048b02b66100ca08444400740aad9401f02d122400aa01b4300022080183b0fa31480ce080151f01bfb080a60801f0f03ac14802017b9dc04ea0ae6f0000220d7b40046087ddd3000060803e0804e3d0007dc800408036e3001b3c8056065cb0000a764874003219faf8007e01e24400227752a800241814100030,
  0x3a8e44000a08057a102f298800608000ef01ae8c8066083cf79000120800c081f5110000a8808008006df004e088028080119b033cd8802a080006b060bc48006047388014a0800071080033b0766ed00120a81e0002a08002f50070bc806ebaf3100004080074b190f3880260802345000acc806601bd7000460801f0d00b9ac804a08006795156b0801601d31c012608001df0716e88054080830b000210849e080356f033234814a081fb0b0007808354080003d37d178800c0800115019440801408007370c4228800a163a3400260732680006080033b009fa480360811fab000340804808010af001070810297951c001208008a50042b880340805171000c60803c080136d00202880142c95000042080074b0b206c800c0801091045254805a414790004e080080f0a2f64801808001e7c4dd2c801c08009f500be8c8020083621100032c8010b1d5fc00200805f9900c814815c237d34007c080202700da4c805004e7ac0138,
  0x234878023e036c3c00e6080041b008680800a094c7b900000c80080800a97a6a55480d008002ef008b8c808c080051700647c800a08526e100015080b46f30a801082af04802b404343000a646b1bc000c08052b1008db4801208010691cdfb8802012c45800300800745003fe880301437080034080006b76d7c0800c08000bf752bf8803e08043af0052c48042080143b06fa18800a08002bd080033500d94540262afdd800d607e33c001408013070049e480a20803637027eb080a8098777d000020802e90e04c004803f53400362cff28002672904403900e29fc043e0804c670006e080ccbee2c8000408007790fa800800c4f0e48001205640c0018395d2400ba08116a5000ea08036080c27d00045c80380810b7d00088c80c00737e400120800ddb00872080521f52340018080023b014cc48060080055dd6070480120800ed50820f880560805deb012fa48078,
  0x84c18100042480941cd634000208007f700b4c8800c0800d790b48f08066080169f019ea480221d160000389aed7000187de9a0018a0b0ab40080213a7c00362fd9a00006080457f0123f48034080ba29000f24802043b0a4007201c1080004080025961f14080240800abd004d28845208000ef04fcdc82c22d15900054ac0398004408005930d7f60801c080057703dba88002080c347008e64807eac7ea8000c0800dd3144b50802803a20000d4080091d4a9218812a080064701a4b480ea080396b0028b0800e080096b001b04801008208e7000114801a643fc0001e0804efb0003ac8012080157f000f208040080028d00b520804808007cf01a1f080360c6a8c007e081268b00352881b21c65d4002a15e690004876d120003a0801d3f000b04800811d8cc002e0800af32250c080540801867002658809c32862000420eed04001808001a500e5a481b2,
  0x808e510005588024b5f770000e062e4c003c0801e6d003a04804e087730f00002080300801433001cc0812601aefc009408079d900b3ac807a6a9558047408058f901a750821c027f6800040806cfd000630803608141d3001f1480a8080036d018894801e08003c700f078800e45850c014404b74c0004080010108001cf0c48cd003005ace40012b36ef80036080ff650002dc80140802ba302a9dc801c48ac7400306cc1ec000e0c68c000160225b4003c08010f30029ac8018080621d0007d4802c0802afb00b72c80300800fd1321fa4803410d7e40006080080f0089408096080269f000aec80320800761064d30802a1c901c003aacf3f8002c0830dd9000070801e021c74003410ce9c01ac089cb150000f4819c01c5b4009c08003550053ac83ba0800a93070650810e08011c501775480909fd61400020800b9301f27080ac0caa280060028f980002,
  0x8000ef79b8f0802a4e3ae4006c08014b7000b54803a0cc3f00060080076d00d59080c60abc24015c20493c0134080966500034c85b64d5788004832ff880008080468d041618803a0801e2f07c17c802a6eded000180829909000180805045482000300805dd7000f80802a0be22c002e079ef0005c0806c19004b5880242540500072107b0c007e08081c70021d0800c074e28001c0c4e60001a0810edd00016480a6080038f007620800c4aee4800c6080fef3005a3c800e08001fd0072a0801008073c90047408012082daf300054c8092217558006a1760c401200c582c012c08034af0005c4858e08000171012b08002310a140028080006708000a3038de5002608004c11f6670801808c027d000020800a0800ab503009c8032950c78003a36d4ac0008080008b059bb48096080023b04a67880780230c800225bd01c0044080017f08006c5009b6d0052,
  0x100004355b950812a01c28400020801a3f00953880900800ae5004c788210080048b00b64882500209880014081259f0001708004053f88001808037a90146e880065eeaec000e29fe30006408094e1000558802408009c787d8008006d8b16c008c01fa0c00d001b20400b43a9c5c00ec2a08a40358106be4001a122bb800360e8e64016c04a304000e04acf80024074ab000040800a570105488030298218004a0802f4d00e234800a0337e000241c207800684afb5801d2083264b000654802a0800ddb005310801a0838bbd00045480360802e190039b0803a08000ef09072c82480801d4b005bc480a60592e0013408006530066e882b208011a5014ccc80041f569c0050088e1c00c60e48e0009403d788001e0804c93000d7480180806d250021e4801408089fb00b56c80241c25540040022a940026,
  0x471dec00ba025020001e04d76c001a103330004e636964007c02ec44006684d1100036080152b004854802a21bd300050080049d006b30800a0809539000a8c8012080023b169e1881400802cb700e0f8801e08001af082a0c80100f2a54009608200b3000ed0801a0391fc00120822e7d00018880421f2134003a0807af50003608044080028d0057f880ac0800161157e008198080004703ca50806623943c021205c36001d891ddf000d286f88c006e045230000612ddec005242210000021fbc8c00060a40b000963e52ec0046bc752802422bc97c000a0847e000182144700044117a88007c080005308001d302c071002c080616f00a598800408006537c97708030194b500002080370700109c806601ae60003c08065710007b880e4518ea0005ac1067c000a0bc6b80044,
  0x8000a708000e901725103c201f6f4001208145d90001b8808ad4bef40004423ce4007a08001a3022708800a0808d29000264802c0916e57000034800c26c4ec000a08009eb04bd2080d257006c00a208194a70000a8809666a7f4000603ba00011402b3f8001a07bc14001804a33c00600803ba700355c801c01a57400aa0e9d28002e17ced400064d814000320806c5b000d84800a08070c30007f8800c3b5b9000080812bed000fa0816c08036b9000a6880bc080c3650001f0818642999400960805fcf009ef880300a2238018698fcec057c7ccaec000408005f30f3654802a0801459016d28805a08009ef02088c801808001af28dff4806e02925800100807063000528803c02b980001e08009490023648018083fbb30000fc802c0800abd006de4802e1a24a0003011c700003022cc20000805e9300070824970004e,
  0x8057c5010c0c801c03b67c009c02e8b40036544da0002c156208002408001af053680802e034f2c0068c0c6ec001e0808675000548804637c14c0036080042d0650a080d403c368031e38670404260300100082020c7c0024080062b0f76d4804811f244002a080422f000e4080240bd858003e080a7b1000374810e5337e0002404a248005408008830027d0802e83b17c0054080166f001074801e03fff0004201d6040018080107b01757480244b561c00368d9888001a3b032400040805d3d02537480440815c230002448064080ce8f000474806608b78930000308006727014002a01a310004403ba68004c783a5000600546f0002a080004708000e904cbfd000c080204700333c80543d7a54007a0803f370005c880660800a13183ebc80588dd59c0030204c5400326cbc78037c,
  0x556b0c007a08047ed00eb28802a08010850017bc800608cd93f0000888070080099b016a5881ac08011e70097d084aa0805107002794804201d4c801564ee774001803957400b43cf5bc004608002f90d2dc880180dc338007a08039a704b58c8012080236b000e2080466bcd0c0066395b98000e0800727016784801c084dbf9000054803c08123d9002d24800208000f108001b7108ed9000a0805dc1000aec801e04ed38005a08005ab2f7e1c8030080557900450c8060080184d12be2c80d898438400380802773002f4480f4080028101422c8006080329f02454080f8080039702ced0800a020064001871d78c004ed89690010e08001cd01098c85cc68cfd4000a7dd7f800bc0800b65048dd080668a491c003004c124003c08026cb0e5fac803c08098c900020c804208007bb08a910802208071e10031bc8078045c240060080070906e16c8018080c59f000e1c8050090d9c00a8,
  0x924a0001208003132b832c8016080259300de30801e08000134690ec80c008038b700309c801408003d100496c80e408863770000dc80ca0803b71003a5081ac0800949071cc880523a5aec003812068c012408016a9001e3c80860800a8101cdf0824011071000ae080181d00154c8078083f04700004480220802f6f001980807eac56cc0056ce60a8008a03eeb40046024af800a4545c50004c0800ce3029aa8806808103f90048b880e80a2a6800060801bd9005604803208064c100b5b880041311c00006080033d096bf48066172ff800f20800c9d4ac58481aa67831000340800bb90017b88044081ed13000140846225891c001c0827940012080325d0058e0802a0800065080008311727d001801fd640012080016f016c08804808003352b13b88030083345b0004688074080024b5f272080040800407008238801e413f1c00140fbfd4002e056628000c0806727004ec08012,
  0x110f10003e5b8e54000a2643c000060801c8b0e4ffc8032024b30009a0d383c004402b10c00f00805e6900078482bc08359c30001ec83aa0800de7007be88040c1c698006002ec98002c08013ed0083b08018124fa000340800a21149da88008080e95f00042880a606ef4c00740cd24400d008006c5009354804a08003f1137740801e2bcc3c00766411a8000eafc0cc001204da88000c3c37c00076096204004e0811cbd00106880c00476b800c6080161909d47c802099ac7c03dc03b7cc01a6d348b800462ddb84003003e79c004e08011ef0013208020246da000346a84f8003802327800540800c0b2d54e0801e03d534008809585df00000c810e08170bd00049881f80800a7b0346088060066528001a081c8af00118c80120801c09177830800c08057770088d8807c2566e00020,
  0x800527a61618800602500400720800fa300cdd8800c0818199000dc08004c66a0800360c0a14001a0807b8b00326880b8080116f007d5880b40806d5d003b40802a082d34017405c9ac0188081d143000a7c81e408004c10d614c801e04b9f000980801c45131b4080340819ab7000138807808002d71688b88026043d8c008408005ad00686c817a08000f108009a900fe6101b00335c000280ba0f0006ca48e18002c0a18c0002e08033eb017a0c802601ce38005408001c134e1908012686a64005e08002a507e690800e05deec002e0f17880042437a240062083e767000070805208000c5012354815c0dd904051e085382b00006880b879cc380098089af3f0000b88028080008b0d5dc880960817ff900114c80bc0a2c3400dc6c3894000c08002d7027054804a080032b004640801863c8f0000c0800095029678805a4d599c003654a3d80004,
  0xc8143800320c3074021431007400fe080206304d240802808007bb93d5308072080010d01c1ac8072081caa50001f8800208043e700320c8054938bb400480353a4003408006530cf7a480600f117c006e01c0d8001008071590019088092080028129e67c8034082101d0006e4801208163c700205880146a0bd000120d6d54002a0800a610139e8801e0801c730751fc800a1baa580048080003b0800137136db90074021730002a8aa4e400be021660011c08018770068a88484080f65b005fa0804a0803b5f04fa54801e0808047006670801c08004d5388488802601a7ac002a080150b002c788016176cac00860800fa10254c08028099330010a081d86f00018480280806ae7003a2c80ae08002930db93080486fcde00008080d1b1002b1080540822681000148802806aa8800b60810a6f0002cc83c608022e100212080220801609003c84801a04c5b8001c080187d168b108014,
  0x801c2d001f488018080146f00a7d8802208040eb02b524807e0801871020ec880780824f290004688002080024b1ab9cc808e08009a32560c88026a57fe4001208002bd009958802844ad38006e08025310006bc8016080ab4d001860817404a208008014345800a80dbfe8000c080087106383080360803feb00058480180805b2b00cee4801808021c702efac80527b0ea0000e080317300595c8004092d54300000c801e0807eb9000240803c2dbf58018e0804adb00fbcc80a80800a57016ed480460800ef91fdeb0832c1cf7c800b21e4a1c01106835e400c008950ed00001c80d20800d13809dd0802a089288b00001c804c0ff8340078346764001e080658f0228a88066099fa1700000c8012080fb47000e88802c349d90001006d830002c080959b0079e8804e08cf86500004c804268d35800ac080033d080049d0151810048081bd3f001dd0803c0830a0d00013880200851fc50000e880fa080017b012a8c837e,
  0x84678900006080860805fa10031f480241aeb7400160ed1200020080a17d0097a0800c08059b300053880280724f8006c191b20000608017b907d97c801a2c5760000a21b34c00c822ab04001010ee4c00a4081e19900025c801c2d7a7c05783ee6ac015c047aa40082080006b03aa708054c0d27800600da4a800d4081e63d0000e0801c080006708000891371a900120832d130000cc803e31bfc80004080006d08000bf23d901004a36cd7c00340802027014d0c802c0eb95400720801ee3001258806008008e903f328809a08008711e0b34801a0df820000a085db930002ac80420801c810026e8804a0928fc001208005950034f0804c080013d0770588066020274005a208cf800aa080189d03e0bc825c4ca0ac004e080041905d4508132080e6ef0003cc84b20bde48000a08000a7080031d034b85004429dadc00243c9044001c04b7ec0002,
  0x42ffc008c0804bbf01dfd480ea08003f1004eb8800a060f24007808048790016a4803e080118301c04881fc08013370073b08020b81e1000b408002510a7558808e08001cd7d4a8c8030080152b000bf480540800c5b001ac48102080083f0cb7c082a604df1c00140800c2f846bec800a0801367040b7880140802f4d05c350802a024cf400ba083676f000068803c85139000b401f378020e0800a75005ff480080802da9001dcc80340236dc00c60800cb30017588198080c70700322880a40800125080024b010eb100d0080052f00eaf0800c0800a63005bf8800808000fb4f27b880340817071000f608008353fb000480800b99042b00805408012530eb598804c081c23b0000c080ea0800df30015fc8002080005304b848801808001d300a048808238736c02d608025730024188044080928300238082c808000e5048f3080623c7264004223867800220801d7b040b248098080365300d35480a20b6c3000a20800407004b2c81c6,
  0x92fe4008e0804553009420805c0d40c80232080120d02f19c801e0800e2f0566b8801208002c5030c24806c080121d0b1e7c806c0802ff90064a481c408000e308001af0bd40d037c1cf4dc00021e14b0001008002bd00f2d0806e083041300049c803608148630004e880a001daa8001e08006df0fcf9c8024080116903cc6c802a0863d6f000030800208003370ef0848064975ec4008c080108500860c806408050c90003248018080252705e85480204656a400cc23bdcc005a080b705000388804004033800140802d3b016460822c080006507765880a428ae00000a08097c30001d48050c0cba4004601a640004a25a7440076468840006e0800529003f34803a08002a502f4f080d80801c13001bc0827c080280300a848807208043390018e480da08009ef001f708006048c7c007ed6f50800360baa7b500000480960808d790037708070025cb000f80802ea300f440800c08015371a7598809a,
  0x80273700df9c80f60801b050153d0841408232250004e880460813bdf00093c80146159ac004c080118d0f01748044304bf4002e084987d0003d8802009496c50000288046080585d0007bc801e7dcc1000360db06c0018080d283005874800c0800a63030da480266744d0003c0801a0500faa88036084172500025c80280c92940092238268002e08046df02e0bc801856808c0054082fad10002ac8074082aec30000ec8106038130008a01a8bc00a42f504c00e28c3df0002a08040a9001a7c80c0080e70d000b9480120800b9b03f228808c4dc74000820813e91000a14802a37b1c802280800a6f1103e8825e081dd250000b4810801f3bc00301867140026080154104a7e0801808001a5010ff0801e080064102424480100801a870008ac800e080010108002ab0c2ed9001e08016190d06948018080147116e664803c080d83700133c800c080150b0d915c801eade1c00174075cc8016e,
  0x802e1f01b384813e080229d000e288084080319f00288080320eaafc0010040164002c035074003c60f244002207c1b800d20800f2500428480200a495c003411ab4c0006080c2bd000cf0802ad0938c002c0eb64c01785de1fc001e0805efd0170e8803e0803fcd0053ec804c080017f03f33c80aa02e49002b20808c9900320c8306100005955c2a0801c08000c7013e48801208001c902baf4802a613410005008000ad071e30800cc64da8017a0d314400fc058144002e08001511d8d70801e080074500b304801803dca400260f15b8003a08007c30045fc800603a968013a08083d7000f1c8004080f80500135c802a08104bd00199880500810e07000cb88082080c5ef0017f4809c080253d003b4c801e3c04b0003608115ff000f9c806c0803c1f025bb480620810ec50025a881e0080ff2b0001b8800a08e92c002a474ae0000c18b7180086,
  0x6bd19800901c76e8002078e728006c09cde5d000010806608011a1002434807608000c1080037701aaa9037a080079f02d004814208056390070e08114041f28009e080065b00fb748036b9b5100046080af4f0003e480e4080004f0596dc800808077d50014ec812608072170030a0804e02dd84001808019fd0012ec805a080a0b7003a60802208002ab54a734800208093b500129880760804e17002424802003d70c003c0800061080075704306d001c01cefc001e080043f0291c0801a0470840006082db23000a0080700800347080045d00d621000808042cb000af0805a08004490086248174080ef9b00016c8684217fb4001c351f3c000e080046300d29880100fa9f8000c0800a574bea6080480810f030001b0805c0adbfe1000008801208097a50013dc803a080004908004d50636010018080018508001c102bb9100960800eb70067a4810e081f7d50001f88018080092f005cb8807a63e94400120281c0000a32556c00d2080832d0003788042,
  0x8b8a6000400779a0002a18cedc001e080130d004650800c0830a99000738804404f150001e0800bcf00204486a808d6135000034810e01a19800a61118f4005c04884400520f8be0003008001d3008100804e080ab0700846c800c080119b1d9a54800855b46400221bf018000e0607c4004008068ed001d1c80123fa368003008054610007c8807e0305c400442fb06400640800fa700ab24809208029d5001d7880be0801a2d02ddbc80ec08158c50001b4811e080074b0056b8815e39a3dc0558080026b05404482b2d1f4280018924ad80016080f56b0002f4800e0806ca9002d10802e0bd12c000808171bb001d44801008095bd002ba4800208000c5080020b131001000a2925fc00120808f9f0031f8800c2cd5d00018593b80004eaf52ac008c080b903004a1480160800a970397e08036358f44001408004c7349e1c8028080008308000d365067d005a,
  0x80445900791c8016080006d08000fb0cbbb106da055784005e0907200020080a2790038e0801c0800251104fb8803608015050089f480060800971001f50805002ca70000a7c2a1400140809ded000aac8064053664002420b074007e2072b8001e08001610e4c3c800c42639c00120801d7d063c90802c22d49800d209173c000a080041b005e80801e080017f0339fc801a1b5e90000a94abec0072081092b002c28803008a92c500001880020801025017fb482ee0b0848013e06966400460806d0d017cd0803008597af0000f0814c8207c8017860caf8000e164e9c001c08017ff002ea480120800a39102f90805a08063f500894c800e036620013c5934d8000c080044914f5508032035d040046b3b6e00012080222b01137c800208016ed00cff88028080004908000f1083b09002a1acd240002080315d02b670803a247ac4001202d9d8002c,
  0x143930000a12cf3c00c8080033704630c801c027d5c000208003cb05cb70800401d9b8007e74b6d4000e0b7a900006080af7f0039948028160d64001e0f6d38000e01d954003608011ab2e4710804c080178d003b288008084a7cd000038803a02ed4c009808000a70884d480580800e8f08747482d2193b50004c4a65f8001431fe10002a99a73c002a0805471000598803006b91800460800e752d01a48596080037335e990809444ee78001a69a2640046079ae800120803c11000444802015bdf4004e08005ab04fdd880484187480058086c280006080044908007e1004ecd00420805b3d0002e8807e080101f00de6c8014080006d080049d02c68d00040a6cf3500000c805608001e700a960800c080010708001371c1cd900e81e77e8000e080793f00031c80ac08125cb001f2c802c043f04008208d3b65000048803029b938004408059210002808102,
  0x98294001c0800e5903816c803e08001e7008d10800603ba94002439ca6c0004081eac9000084807829b1640084081af8d00012c807a08030ef040f2880ca0801d9501de7480a815513c00f00804111020c0480620802c230b28e0802208016cf003fcc8008084a77f0000c480a80800d8b007f6c812a080ddfb000e5880aa0801a3f00895480fa17286003560809a13000bbc822c08008e92901b48020080219500125c8036495290001c04b4080044101b70005e0996e400501a339c005e036108001a0821840046080001f08001eb0eb2494072080b2810003248126c7a0b80012080c457000b04800c0633b4002630e4e00048080356505f8f0801c078528004808001a50152588002100002908000430b7a9d002e08002bd00ccd8815208010930dd47c80f40890815000024823608000bf01aed0820208007d387293483363072c0004236f2f4009e08002ef0800949005d8100420388940006,
  0x25a0000b2080007f0c27cc8020409654003a080079d079f688086552acc00e212f8b801166db77c007007f65c0086050900055808003df007310804c1512480020080170900ab68803a080043f017c048020081d9ff0009ec8078626eac001602995800020804a39000554800a204570001e548c34008a08031f704584080420800e57006684802c08009f7017e7c803c080440b00c284800a08028df006d98802002de78005a212854004042feac00180800935156bf4800608273af00013880f608001f75f82e481a008051970066bc839c809f2c029a0668f00046088782d00003c80188e7964005a2a65a00126080cb870001d48024a2d16400140879099000164801c080163301c644805008bf99f00004c800a05c0b8000808008050dd88880040805e73001b608030080005908001a35d3c01000c1f67b8001408000f1a5bd40802e080003d07f0448020,
  0x80035b31f6b8801c080265304eed080360800be900285c80420800bcf5348a080a20811e1500426c805a022c3800b03497080016080195104b65480300800053090474806e01e56000044752a8005a08178e70003b4801a06e6f0000ab70d5c0018389994002408cc2ff000024801808000a3080021d034945002a08010af0052e0803c08000b301b168800e401864004c080abf1000f0c801201cdd0000c08013bb120fa8810a02658400de08020ed09d07881321652bc02520808e51000ca08028299f700024218268001e01c08c007205f38800c061c008015208002830272d4839a0ebd10004411dc38001c0800329031650801e0804c7900f30c800808005b3002c2c802a0c8ff000540807af5003e18807808002cf81a2588004080169f0047708024100001fbde418801a0cfddc005e1f7da80078638ad800ce0800923bb7f9c80160801e2f197be08050,
  0x80035b015108801e080036d0506f4803208002d7957b088036080b4f700584c803604ed00009c08003fb004238802e321a2c000e08939ad00011080041286880014027020008e080010f09566480b408004a3007044803e080368f001ba0807e0801aad09bd8c802a08042550005f085f80800301010aa08068496a3000102fded0000e081f9e5001714801c17972400203100dc0024082e4e700043c80fa08002d74df820803e080037303302c8054029c3c016c08005c916110c80fc08000470800067c60f0d010e08000133dfef080302cd450002a080b465000bf4801e080016710a9a0802ab571b400020acba290000088024149d80002a0268dc004208044a500144880520810d3f0008ac804e080089f0029e8804a09c88c000c08000c5167cbc802e080195b001fe0800e0876073000034800ad44030008c100006d132128813e0811501001bd4835a0946880354025ac000300800aab0181a0800c,
  0x246fc001a0807b550021708094036708003206fd940016085b8e9000168809e0352ac009a08000c5030f7880120800f07151a9480480800c5b2c2f5c80440e88640046080546d0189c0803c0c56e8008001dcd800c408008f92625c080060802a6d06b814803c143a84000cbfceec003e08006bb030b188022080013d3b6754802a0b3010000c08001011244e8803808013450090b88006b31ee4001046a064007204327803d808005030d8258843e09ab46b00000c800e020a70001608c2c4700003c8062083ba1700004080600800443006980802e08000133277ec8012080183b115500801804abb0000208001a50cb8948088080279d00648c8002080121d00a448805814e998005a081019f00102c803e081f5dd0012388024100004f6f9d1080240345c8004e0db44c001e33c7d000c604b1f400540800dbd00863c8072082b3e70000f88006080032900b12c806a,
  0x80f75500099480180d0fdc002803cccc007a47be28005822d02800926097040066b6451801b60264340034080043f01737c800c169e8400240eb464008408005f3d9d8d4806864bac4026a081a273000088817408e45f5000020828001cfe001760800f5b11888c800c0897159000064803a200cb8001e08000ef109d7c80200e2ff4000c09a1cc001c0199ec004808186b300014480a808001610bc994800c08233c3001344808c085dec003a08005ad007a5880da0e54ec01960c97c800121064dc003cb8e36c004e08000110800115348001002a11982c00746fba74005408006a3541f84815c194f9c02d4080013701457480e0033fdc001e080acbd0016c080543f7498005808011a5000f78815e080576101318c811a0800a49072868801c08001d37fc740800808067ab000a108022080085d00e3ac800c08009f7037dc48078,
  0x37bbc0058066ec40024053d3c002c080052f00644c801e08003a90402f8804828ec880024080033500a69084a40876b8900009880060800f6b003734803a08055d901ccf8802a0801367006b6480ae08000a708001cf02d5e900b00800d0179d9d88096080a29500182c8004080ff8f000c54805aa71ff0000608000df08001bb06f5ad006c080c1e700363c8038080094f001b2c829a08089c3004438801c139d10002a080d8230001748044080f847000a04801608023f900ffd880240800655003c00801403e3c8002208046f9013fbc803014613c001e6dd688002008003719736888004084ed0008c092578001810043801d2080337f00057c85ac080052f00bd9c80026e4488001c080002b080bb0802a16779c00080ac1d400460800101d73340809e08138c004001d3ac0030080040f081aec8048080e8eb001c44800602cb6800387ac8b800460815623001f8c80260800af319c3408042,
  0x801b5900681c80140401240040080021d023ebc80622092e8001e080044f080078b004aed000c0804bb3006eec80660800a5703a7688024b7b56000ee8ef9ec00f237f82000904e8b40001e0d11a4003008003010062a480780822db30006c484022a8cb000a207e7ac002222531800240801ebb001c20800c080410904d478802a080006708000ad21291d0042080006b080030506a771002a0862ef700002480bc08000e901705c819c080077903318c80bc0803cbf03758c801802527c0024080443b001c348058082d7c00480808821010374803c3db9cc001e080088358b2b8801ea036ec005c0815e99000c5c80b298d870003c0809b590009d880c80e89b800160801bef002ebc800608082b5001d7080320809c6700045480245f658400ae063968007008001c102677884d6533d14005e08011a1008b20801e080b989000534801208002bd080037101fa41004e03297c001e0800a7b0fd7e8801a,
  0x20bcc009a080b9390002a0803c08aeef3000048806008035c303943880080808a6d0058d880100800dab0d24c8800e080c433000194801e8f5a60002a0809469006adc80040803167068a84802a085c2d90002d0801e0800301b4a884803e07ce38002e32994c009ca5da94003608221c90010388036053874002a08013ff3552a880c22eacb401240800b9b05517c8072bc6ce800e40810d27000180813808037a90444f0828a080a289002084801e1387c0004208003550251848016084870001a08087cb000c7c802815a26c016e080085f60141082ba44f6fc00120dc4d8000a16038c001402a3140028d6aed400260800829007c40800a080143b0134f48372080124100f3488002080071f24332c803a08092c30020d0804a0800eb70145548060032cbc003a080011b0427f8804808002ef007788800c163f20000208042b500289c80940822ce7000ccc80300800ce3275a248030,
  0x3b2a3400fe023c7800c0a50e180144080b50d00526080100800cfb0342c08042081e27d000474800e048aa0005808006790257d0802a556d34007e0804efb00df208020081f2df0016a080780800c5b228e50806a0803bad00462c8036080010d0b6370823a3edc3c0020cbb924011e0806d9901914083ae1e0c3c000c080016108002dd01529500080800b930122a4800608314c30003d080ae1f0eac001009c71fd00000c806808083d501141c80700801b9100156c802c47e5f4000614d2e000400971a0002c0521f8002e080003d0703ec801a2523e8002232250c0092080016717c8108012080222b049d1480dc264834044c0efeb4007e08003fd07eaa0825e0f4874016e0813eef0000c8801c0802ba90008d0802408000d30ce0e8801207ab2c006c3b487c003c26cdfc00123a25d0007aa9b33400340800db700255c80020346d0001e,
  0x80007108001fd0b32a1002a048184006408000470abc0c81080343a4012c08a8c8f000024838008068ef000884806c368f14000a12c0900014290878002a082629f0002e4801e076a48000cc46460000c53c60800042f880000540801ec1000918809801d5b8001e08004cf0059e4805e0812c130003f08038080006d120a40802e7cf86c003669fdc8001e0815a990023f4816806d3ec00f8080151700295c80a8276f1400661ebce0000c0800fb50073e880120800fa704a00c8012081aaad000280804608000e31a98d4805c05c944003a044d1800e4080061100c90080cc08040a90005e88012084626d0000b4802608030670010d880660216ec0016cbb2000008081c8df0003708028080577d01f0e081760a40e400540285a400340800bf50f326482780800d3d19eb24803008000f101ff04819808013f90c373c800408009555a414c8062080045d315cb8803a,
  0x802359001e50800a0800d214a87c4808608000a3045430801008005650656d0802008014bd00107080940800c61425478801e06435c0048c98994000c04155c002c0802543018cc4802801c10400180809e5f00dd64803208017cb004c488084080040f017560801c08003f508004cd006b2900a80800aab1c1da880362fa5c4007446f8d4015c0f7d5c00821456f803900805df1000ca880680451d8010e01be24001008000a70175d4802608001336acb508010080052900eaf08038080002b597b8081c00801229118e0080ae080024100d4ac8078080033d03204c800602cec8000e080ecad002834810004e234006618eac001560800cbb26f34c800808137290003d4800c0815bfb000224807eca51f000062246b400180800649cdb014805e080048b04d1d880500f2c9800769bc184001e08004692e1df0812c08005d5004f38802a13898400201281d4002439b0d4004e,
  0x8d140b00004480ea0800125041368820a01a7f4012a929340021808019450008f080702000003c8253080cc066a68005608001cd463124807608001eb01728080749fb728009a7cc38c00c2080b54b003aa080100b1fc00020080086901dd80805e09e265d00000c8032080969d006a6080760860efb00015c806c08003b99d461c804808005b30ddc0480ec08025d9000cd480040decb40042c46578002c08ccf8b00007080f005f3f001b608010af00206c801c08003295af93c80145c2904001608000715428388020081f74100119880340804ce10006f080621f8cbc008a0800f0d0104c8801c0811cb30006c080240564a80062080978700118c80760802363001248830261826c03640802ea3017a6c803608521f50001b0801a080015101a5dc8010080eacb001f74801e080011903690080c2080098f04600c80420b0408009a087144002c08003c700f6dc80fc08183a1000f34803c08282770000d48006,
  0x2f9f401400806caf00035c802a08868c9000110800a08152650005c4801e080011b0800241016ce104e2069c340076080020b00b310800832812000160804d410021848068080329f0103648018291b140006039478005e02f5d40018b9c94c0012b26a880018080096b009d9880560802b6f000dac807c080160f02cdb483b657d268003a613fa4005608000e308001d30aa33900540800713c95e30801e080786100d04c80240800283065f748016b212e00048188d3000086fe78000040809505003738801e083abef00006c81c8080115f32e77c84620800209020bc8801e080039716143c8026cf8e60000c3b77a800a80805aef004c18809a0803119025a4c802c080074f003074801e0801021056d70801808012b9003e00801c080a55300043880480800b2d0338e880302749f80188902078001603b73c002602f1100094144ee80014044c00004008001bb16548080c2,
  0x924ccd00002c80541f918c01e4a69134000c0881fb300006c8024080034700efc48054080222b05c0dc801808003b30082ec8002080001d080009d4440d100400c0ab000088a62c0006c080090577d238800c11ae30001c08016af0ce928801e38d9fc000e0800133bb2940802804ea50001e080562f001404800e080b69f000658802a4d2cf400220800e273c378080361556ac010a081d15b0001008240080062f07d78083d803f37000c6080491f0087ec802a021eb0007c08122c9003e8880a4080078d04661082460809ab7000bb4804208035ef005aa080040802e37000888801801aaa8003e01df740004080074f564fe4809008059450006b4802a08005e7324e70801208004a94051a48036082ab8d000120801204428c001e08005571c45808018080860f000bd080060800067151ecc80c0a27e6c00a80800eef0ecacc81c4080ea7d006dfc81560802fa50010c0801c01cf3800f0081183d002bf88012,
  0x15d860013208023e3002db4814a0801499039288810208023a70753248050080022d0863cc806605bdd800160970ae9000024800c01d0dc005602ae1801a2080042d0447cc8176b3a068000c0800ec300ad8080a008000250984c0803208004a900383c807808016eb02dbec800608658e10000a08076083b5c004a080ce7d008260801208016cf014384805e1b5b80005608010a3225fec828e0802cb300852881d4351070001c01dad8012628cf1400720800c910b536880065d88d40024080090700549c806c081237f000bdc80422957b8000e2e49a400100802911000e1c805608029f3000d7080120217f4000c080df4001e199628008215e06400300801ef700087c801a08007790f9d0080900265a0005e0895fb100005481aa18d3b004520800527080092b002ce501d2cc283800080807a2d001558802a151594001808003a9ae79cc80300800313035a64800c,
  0x3c644001209e590000c1b968800361b2cb40144080c83f001774800c08005990093a4801008005fb38520c803c02aef4000e789ed8001e0833c0b0003a4803a08009f535a3a8801203788400aa061490009002b010004001ec90000623def40038080e0950001f4806c0aad4c000602a9b0001c02b0c8000208004a30295c480b4d07df400a60827db10007808044080ae59000b98802204b984001a024c80000604264c0004088139b0000fc801e377130013205ba64015008000350f281481c208024f7000bb880fe04d6b401c026c16c021e08000d309e83080062b57b4002a09de5490000108058080002f2bb4208026080518f00073c8054aad8bc00060337a000660960ecd00001480e4039b2400be08048a10023708020080058103f6b08018080016786642080100800083065f408012080064900e244807e,
  0x80753b007ed8806e0aec940016080240b0b016080600800c731694a0802c081692b0000e880240800151020a80804804fed0000a08016b5000d44803808002a50130f480660645a0001e080036d0042f4809018797c006a0ed7b000a4080122b02d9b880ae0800f4d26c8b48282080010d08006bb00d77902100801df500b13884140818659000880801c45cc480002081c4770003f4806626d5780042080f89f00024480343123b40002080ab05000a58807653b464001408025f90de05c800a08f82000244149d8000c08000b305280080a21b5f4c0066081a53f001ad0801809aa40003c08004432a4cf8802403210000e4072e280330260c88001a027ddc004008005db0048b480060803d4300f0a8801a08156fb0026d48064080015d01098c800e100003b139900809008004250d576081f8096a7b300001082fe082f8d30001148032080008ba324908046083e5130002c48020081f73f000fdc8018,
  0x801b0512c3fc8002104138009608121f7003514802a0d8328001282d644001c0800a9906de8480140a5e9c00040801edd00ba84801a2a5eb8003a085990300018c826408218230000b48492029928028e081f5fd00009c802c0e5ff4004c0801e8f02931c802411880c002a0251a000440803df3002378804ec377cc004008000b3027ffc806e2ae020003c08021af002158800613e404001608009e3003570800e01d0540042080467f007b7080124d5a8400520800e59003f48806e5268a40012027c28001608083ed006aa4801408010bb0272cc8018080062302aca4809608005d500d7a88006080265300e54c809a19e798005a08e985700006c8032394b40007c038d18009c080016f589c508440030dd001ae4fc8b401c808493730002ac80180800e2f282294800c292d1c009208001850fbd3880960809acf009cf4800a0874380048,
  0x802eeb0a0f2082180832a29000050804e08001d301053480b40803cc7000724807008000e90cc3e4801e0800595022fb080441146b80034a491600018080ad81000f30805008003771f29108004093b8050000188072035e2c00b61fe08802800b983800fe1e94e4011a0802b3300066880700f0ee800248726a0000e05926c004c08040db04b9e4800c1f809c0072080b951000390801a0313e400c6043bd00042080159128333480820808281004c3880e06d3568009a1306d401ac038b6c00ac61206c000c0674c4001e08011452ada10809e0bf4741000004803408029d700b36481200802659013fbc8302102568006602c4dc0292ac213800022a77bc001203865000ac08068ef000318801208031ed066504800cc0cd14003c1ee25c000e2ad588003c080a6cf000ad0804201f844000a08001eb142a288006,
  0x80059308fea0801820f1d0002835682000c60800b4700a104802a08003f50c89408272033f44009a08001e70845e881f408027b90056c081ce031e44006a08000bf0305708018670da0001a081f0e70002bc800a08058bd0083b880f002f5080032d3f8740094abfccc007a19b568014a08708c0048080c691000df4802a08028bd00290080120a621c0016c2253000140800dbd002768801c085a34f0001b0800608019a9094d4c809c081167d003fb4804408000ef01b03480480699dc02da0802629029640811c0800b23074f4883b208027e3004c448024080380b004e84805a0800e3b05bf6880540a5300001427e9d80058027558003004b7f8000e811d9c0022adb488005609d494300001c802e0800acfb032e080f008000350800455048a8100c810000832587d0801608008230032048014080103d428df48012293308001c0858c0004a08005d1002a348106,
  0xf6dd4003c0e2f5c000e5cd6f800221c806c0032080152501696080101d904000022a682c001c0804c55001c4480b60802519002788800a080009d13248c80480800e5902f2a4802408004bd01cfbc80380805a01000dcc80180800b570293d4802e08019cf000b10804a0833ebf00021480285b6c5c018002dbdc0302080436901d578801c080177b017d90803629baac001a082466b000af080d208001b1061db480660800329c318808030080078d0119e080120808af1000de4800a08009710038e8805008011054d0cc880041757400042032754003c0801f990360cc803833055c00120a23b00084025628043c080033508003ad009e110024086ad050000d88008138718004c08090230009c0805402bb180032080c8dd000134802a01aa20000a2e1f04009c06eab4009e080351d000f68809c0800283195ce0804608592f100006c805404f79400b66ae2800030,
  0x218874002c42183400581915440002043c2800c4080ed8b0000f08032d813dc005e1f9ad0005a080490d000e6480620a00263000008803c080326f016fc0800a08003fb0056648038080ae49000224808208405e90000488020080164500f118803a0c53c4001e3230b80066080004308000830657fd00180800eb963a374801808068570032c480840625d4000c08001011eb6348092080004f13d348804c651b4000600800b29001e0083500802a4f00926081080801e7100f430828c08063f50005b880300803d7300316880380800283009b0880042717a0003e03c77c00304a7a4c0042800600000c14c198001c08151bd00021080540800359009918800608004438630c4802a080006708001cf42c4f9003608022b704cfbc80380bfb1c001608001610523e080480800e5d1085d08038080147504baa082daa15d4c01b808029e3000b2c8034089b07b00009c80120807bc70004b082121b3f140298,
  0x8025f700156880460800fe9010dc4803e021b800052626bbc008a0803607025ae88066080038f1682f4803c0806ccb00228c803607bc18002a0805e73029a54801426a0ac00188e83dc000a0625c8001802db88003c1fd9d00048416220002a07427400b60837b9b000560809a09062401be07757003d80b7a0000a6ad862c003008363d1000114801408012cd00bcb4802e53385000240804c5700049880620800a970037e48096085b9a30001e880ba0801fb50011d4807c0828ead000bc4805608011590209808022080224f000f54800c8efc5c00a80805149000894800808015cd25f6fc802a01cc30001608001af2eabec803608008210128288048080049d05e4e8804a0804e67000afc853a0802f0500e5c080060a4a9400487d5424003c070f940070b943b4001e411c90008a08020ab013b3c80aa01df38021c080218500bbd08046,
  0x818edb001314802008000d308001c104481d0042081975f000280800c080033b00ff6880480800241022598805408040f90110b080a0c67bf00036335b14012208002f94a6ec082225eee140460072abc01080800c9505a24c804808077cf0071f48030080030186823c800608013df000d50805608024b5091edc802e31e7c800120807b3b003234800c0800c31009eac80080808cdd001d148078020f14002e080014b118c50807e962094008c0820b4b00017c80180803701000d048036080093504f0a080fcc88408001cc710d00006c2d6cc0044861cd4000c048b6c0042080032b729e808034095e68005a0801b410383f4804e08f688005c08016d3008ab0832828104000200800199057b8080100332a00024080187d000fa8804a080076d3e52dc800c0df534003c080233500b89c83d20800d2d48c61081808e41b0006008058d3000b50800c080103d04805880521fc7340026,
  0x807361002664801e2bfec00002a9533400180812f5b000e54800c0fbdc4001c5f8c4400d2236118000208001f710ad74807c0804067001d1c801ecbc6a000361409ac002ad2ea60000808002c5005330803608006d9005d6480ee0e9778016a080545500052c803a0800cf10bf400804408002dd02c97880a202605c0022080059f00bf708008148720002a0ce5c40004080218500135c802008001b108002bd00eb65001625e078000806fc980052533cdc00fc651024001a080121f3f707880fa0801c81000ec48234081b03b0000848032080015b00ef6880040800f17022950807a4a32c400280800e7d07542c800e0801bc50016108022339ef406302dcbc40044b1385c00280804fcf0004ec803c080103908f3048032080254b021598808e0801931111f6c80503cefe4007e082e3490001008006084f52500023c800a08253570008a08014049108003a,
  0x9e60a402200800eed133284836804e0ec004c080094300b0f4802008000a305509c80422f60080054080b2bd00ba50802e0802203000b64804208019a90089108030091ad000ec024758003405c0d00002026cec00ac080335b001f148072080b9f9000db0802a080025f03c5dc803208038d700b248801c080005303996082661b4d5c001c179d3c000201efe80052080eb39000354801a080cd51002a80810e0d9c240180242b1c02ee080069d2698488058080015b01096880081721680016080188f0434ac804e08000e3234600c01408003fdc891c880044c93b0004208002090faadc80540391bc003c0c15240032996748003608007cf00380c807034f74c00122de298000c3285c000807b6340005e09ad86500000c817a0685b002ba9fe6cc02320800f4f0054d8806e0800683004aec8036060df000040674e80036,
  0x80238f0f5580800e0801f3905a8a480960781d8003c04c9c0000c0295b800de080092f4f25bc801241ca58001208c656300007c803601ee78000c4cda2000600803c9700d66080c0110920003a08006f70058d4800e08e6161000010801e080024108005f3007ccd007e01b238000a08001eb16164c805a08000a7022830800808059ff0014c08084d18378010e0800989025f6c805e080042500846080240810489000ac8848c082daf7000300803c0803e41019b488012080045500483c80f808437170000dc8012a05610003607e6dc00280aab7400420800a6300de9080921678c4003a080a597000468803e01bfa400120c3038002a085a2400c40801f91002094800e0803cf100322080ee0881c4100009c8134d3417c0082132b580084bf085000d44c2e3800460805bc00060800035126c908026080a32b00065c802e080221b00bad88044082380f000a60807e,
  0xd44300060080092b0067b08018043140002a080121d007704803208034370007788042083607700008c80583536ac010a080074f022dc0805438b1780046080033708008ad00548501dc080269f005eac82d4a1dbf4007a080046903554880341fbc90008a041154006c0802a9d00303c800c076e6c004a0217a800180ce948000433f30000980806c29017fb0804c080265908f868800c08b0b4f000060803e37dc5400060405880106081910b0013d4804e08015410011d0803e2aeb84001e68a5a800661c838c015ad509a8033608005fb4418048026032f00000c08004c7a5b0d880060b989c000412a9d40012080a83700d110819208bb33100005483cc0802a6b001d7c80421cad9000500e9890001e0805f77018d9480181ad9dc0064080644300372c80080558dc00160d81200068163cf0000408487e10003a88084,
  0x821d7900017c800c080b58d002674802a08005d100ae4080cc17f218006a0803be102751c805a0800a3d4d322080084bc610000c081c583001628803a02db34007a080006b5bb6d080b20220d40080237134021608003a1bb45008120884bc00010080036d59dd208032034964000a01b258000c3237f0007208401990003248090100001329bd4c800601bc00003c0c5088001809230fb00001880600998ea5000018803c08001a308001bb0d90e1017c08020e7004fa880fa6d4ae4005a08005273c3d8080306b3e2000120852e4700003c801208090e9000eb8800670bc0c000e01c4f000726dd054008201ce7800de0807dad0002c480865fcf00009016a860012a6cef94006c95b164003e088b607000028806c0d9e20002e0810e170001ec81bc080b179000bc4805c04f4840082080078b1254308098080444b000b2082ee1119d4000a,
  0x48b280026080009d21fd1c806608049e5000710800abf8aac00540800ce5004a7c806008017b30217ec806e084f51d000178848408000e308001cd069c31005008000c5068510800408000a3080013d0562690030080079f0025988006082e84f0007748002080005908006f704391900405e5d98001e373be400680801a2303c40c805a082590f0003f8805a08009eb0129348088748c14001e0802fd1001e48808c095fe0007e080d44b00076c8004080008b080009d7f82ad001a1000029318968806402a120003605d36c0026080358f001768805247c67c009c0800035046a648126021780012c056448006895f8b8002208040f9005c4c8056883e68007e046aec0060080001724e03c80b27633080056080bdd10015d48054080de77005504807c340c2c00d2344058008072c06803040800641002cd080080888001000140808e0c41dc003c08b5bb9000024800c069bc4001a0b91e0005a,
  0x885e6b00003c804e11d420000c02ccb8000201ebd4011415705400225148d8002608000d3038edc804608000c506cfc0802cdac7e800c60803b53010a9c807002652c04a4081c6db00087c804e374718001406e7d0000c0810777002ca8804620bf2c00200cebac001c28a274022e08266050004388264084d9870003f0806208004c10033f4801c0800755375e04804a1041a000602d7ae0001e0b06fc0042080037100826080280fb9d0003803566000220b00dc0056048710003c080062b080094f00269901f209fdcc007c15960c007456a2b4007e0800977002d98811e080052f04a3948014b01a9400720801c4b020450802e080016fd4a7748018083d7b900036c8024054ccc0020446d5c00520802849029b3880420802089003b4c81b84e4b3401cc080018d085df4803c0800f7f005334803208003c7069f508004,
  0x277c5c00360802e190222d88218080617900093881180839cc100016880362303dc008c0800e2100173c800a08001eb0180908038240f40015479a1a800fc080a7d1003d2080021050d4009a029148007a080055d002a44833c0502cc00060a3c70001229e3e4001003540c001a082334b000a48802808108af00013880360809c7f000234801e08000e50800223027301001e080065b010ac4803eb39228005e99fa4401ee1944d0001603e3dc0228081b425001d6480321bbc30002a0800359008f9c80120fa0e80096049bd4010cd73e44005c0414640046108ed000500824197000790805808000fb250f8080b603fd24026a252ec00058080003b126a5080360800b2300246c80120800b0318c900805008355f3000460801e46f30c01c20801df50e29a0800c080275f004c88801c6b60700018d85a60004a059dac00e8,
  0x8002ef017840824c0801b23012a2880ba080d8fb005554804e08153fd00120881de3ce3940014080013d1bf1348018a0574c003a08007f70074108006080189b00398480060e62c800180803b2d006378803e08028bb00f2bc800a0800bb755f758800c02c460002a080279b0e436c804e083610004207161c004813680c000e0800e95013c008024d312d80036235a84003c0810f1900047c8006080913d006838841204c50c00300806d250005dc80363e3b0801e6080f9fd00030c8384080015101a9dc806c55662c001e080150b259dd0801a0be818f000004801208dce5900005880120c1b74001208006f102fc90801624b274003e080469d033e38802a08a5aed000094801e082c20f0007b8801e050b6400060938f0000a5b99ec0050038e3c00660800bb903e6b080a222fe04001e0800287023570802808005ab9f8e80809e080854b00262c804c061524000c,
  0xaf71a80008178b28012a406bcc0050080274d000d348156080022324e7e8827c080024108004cf00a6d100527d06040012038358001805e15800660807b0100816c8252120d080060066f18025208094a500296480200825c1300006480120800bc30149808024023c68005a083f85f0000ac800a082f3a10000908018087a8bb0000c080025131b400360800a61005a70806a01a16c005415834c001e0800b2d003828801407b3b00040080653901e270809201cbf4001c84ca4400aa08005db0040408124080076d0a03c8829008018ad00467880360808f1d00df0480b808010a300156c8098136a8c002a0801dd7014548812c24c2e00058080002908002a50cdf510066085f1bf000054800c08001b7080020903f9fd0032080166d01eab8801808187c30003088034080160701f77081c4080346d007d1882b00801c4f0038b880480801c13005e08803e08065530031f4801c08119390008f4807e06319800d4,
  0x800469027f4480340332940012080059531f3e0806c08851800542948a00012cf438c0066080119b004050813e0807a93000264804e08007d305782881348bad100106080821500189c826a042930006e080199900edac8054090494000c0c472cf0000048072080263b000cb0800c0811527000d48808e12e784002008277eb00005c80760805f77000750804808000c70269a0802c35c31800d603ecac008c057a540006456f98002209fe94001208044090022b0812e08027c502ffec803a080ec21005280800e08010a5001c4c81d208001cf012fc081a40800a810022388108080028308c4188254080021d0475408172080009d08001b1043a95013a08008db0070d8800413fc20000e170edc00821c55400008080127902c15080480801741098f608006ab1cfc0018080ee09001ab4806a07e57000184c06e0000608029110051fc8024080038b0565ec80440801565000acc8016,
  0x8005770dba9081e6080052f003ba480107f4874004410000b308c41c804c2c1bdc001a020e90000a145884002a1f0368003001e9d80002510424002e27e8c800f60802351004a1c801808001b105ad44804801980c000e325ea00028073170003014cd30000804876000480801a030d1630801e08032d100f524800a082c3d1000540815c0803979000ca8841408025e10029a080180800283021450807e5e611c003208002c5015bf0804e428944004c080094f0060fc8050623dbc0016080018da50ff0800e0801567004504804608004b143e228801a52aa9400fa04c68000140803fad0165588096080755f0009ec80781abe04012a0c1ba800a2081581d001cd4806e0801edd1204a8802a201adc00d20800e21004d9080e4031df802ac286870007c6988c8001a0817b8500086c80183de5bc00220800b6f0030308032,
  0x2d3d3800080d4be800281bc1c8000816d3680024080025f0d8cb0801c0a162800380d656800840399e0005839c3f0000c08006c500e808803612f4d40012080010f01b70880020fcdfc0010080aa47002ae4805c0819acf000164801208021730aac0880640802afb021fc0805a08001d309621c829c0801693000ac4823a08001670111a0800adac91c00b0027244004e0306d000300802db3003bb080ca1a9bbc0044030d5400580803e09000d74802c08093b300752c801c10e5dc0008346bbc0276080064d0800883002de90040080017b018888804e0800e3b001194803c16899c014413a1fc000e923b60000a0800529008784802c0800e5d007b648016080b1410041b8800808b51ab00006880600bf9a800282f0c2800422841fc03f6080051100b14880560845b4004c08001cd08002d70202ed402c09c63400b4022d140252,
  0x23224000b80845d31000150801e089ffb3000024806c0800ce324c4bc815e33608000941d14080020402ce8018a10d82c001208000c101d8e0805607c004006403ff3c000c08001f3009c5480862dd9880178047dd801e218a03c000c07aeac001208d10ed00008880702839c8001e5d027c00180a3e1ad00000c8024044d9c007408004c70134fc801c0809f3b00039c80e6053038016c080004326280080200392c0001208008cb66505c802a08079d5000428806407e480001808169030003308014090c98004608079250055bc805608007cd00281080280802b55003ea080180f1170002a082931b0004ec803e145d6000120803b2d002774812a082cc8030807c46803fa0800125080032902964d006e080269f0013e880ee3381b4003c08056ad0071ac802a6ffd20008a080009508003cb035f35002654ba40000408007b50276188078,
  0x547ee4000c2bec2400260809d5b00c3588004202d10000615eacc0032081cc310006a0805452a4f8005208000951eed9c804e08000ad02cdd88066165e1c003c081f2dd0011c4800e3383680006080c5a10025fc80e4080184d009974805a0e4b3000306aa950001c08001190800301035299011c081c26d000100801e0803a6d002764801c08044c9000b04843213d17802f40800043136140809e500314001e8417a800ae74c9ec00480808a5b00a34c801c086ce9f00005480920294800004080015b0800185069469006c08032cf014be0803e08148e700034c8082080302901eea0800208039010228dc803a1970e8014c0dd710015c5239a8000a099078300000c80789f8d84001e080116f059658801208008e900ed6c805013e7b4006c08534070000ec80ac085ffe700003c802608042d30244a880480800443022da882820802353110e9c800c080013d03c734800a10000673a9278802c,
  0x8009a3092f5c800c3e198c000a04303801d048e2d800360803bb900245c801208003df0114b88012492a7c005e08000f102c41880120d4184001824c1a400120800035080010110500100da1989bc012a07453805be4854e400c01ecef4000e08006230063a080101e0b400014180000d73c508802a091e56100002c801c080958f00099c80200eb904001c090894002040c01c007e05af58002808020a1000948803e2e3f24001802737c003c081649300022c807208007e100b20080241fcda8001c08084a9005e808038096e90004203caac001201a278000c08002f502ed90801e04d86c00063af5e800b4130ba0000a4827cc002a0d918800060800fb30083dc805408005d501041c804408007370043e481ea0800161080031300f70901b8084f7ff0000c8821a11e47c0200080145902cd9481600800f5b484b548024,
  0x5bee5c0018138dc4009a08001912423d0801a082cf7b0003148004028e8400240800599002a8480660800e2f0076208018080624b00303080cc806388007e03948c00a476eb8c000a073a4000146de748009a080676f0003cc800c080f9e900024c808c0803a630053e480880806647007ddc8230ab70fc00160885d8001abed4340024080026b01f9fc802e080003d08003971e3fc1003008001853e952080780801df50035d080609903f000c802d6a00004080063d9acde88066081e0a90000b48020b6f084009608001fd08002cf0133a1009408024410ec47880360369e4007411ce0c02740801bd701344c810a08014e7000cb8831c081cebf0000f0803639cd74001e080049d03e538800e0bec171000004802403dad400760811827000408800208018eb01f484801e08019db03465880b4081b27d00011080225567dc003e027b5000ea0243a400d6861630000e,
  0x800a1f0a60a48098087dcdd00002c800a08ba28001403a4600016324f540006080008908000df0312190044080023308b3a0800421c94800060800443021a14802a0800e7d01f51880fe12c28c0088080110b074e1480300467ac00cc0802a65002ab483020aa590021a0e14ec001e08005e7056400802c0801ef7000a88808208005b3074f34803008001a30164c4814acb7210016414e0a800c408004c1004da08044273718000c0c23c0001e08013bb000bb4801807250c002408004d5006e84808a08001e7037648801049b4c80068099578003c1fd630000a082b80b000b34809e080008303dcc08058284130000c654ca8004408004a303de1080049144d8001e01fa340024080049d022adc818898d62c00f03dcb4c012a4412a0010a48028c02440801bf7006264801a10e7300070078f90007a04986400b4,
  0x80881f00e690800a09bc38300000c804809f1a4001e04941001aa0802ba5000924804a0500d8001827cf88000608008e12255d480300800463010684802429ee04002430584c001c686b440012080000b08002772d00010048028e3000a806fae0004a072094001008004ff0030fc813a02ced8037808006bb0026a88012080032b009f74801640a0b8000608007b54d382c8014080147102760480161073b800e408034af00d050802c080337301c568807e08005b30327048040081c0c30000cc807a0800c612fbf28809a087efa700006c802a08000e30317408018b789700014084de75000148803008032770004e8812a0803995000ec480480801567023a84822e08007370031388110023e18004214a4cc0004041d6c001408040910181f4801c08008270096b4800c080b5ab0001bc8074044f44041a279c98010e08049d3036634801e295e1000244b8168002e,
  0x816cdf0000ac81861e8308001810ffa800160800fbb097d4c804a30f80800100803c6b032e388012027594004208002959963f0800607c68c00a8081c42d0014c4802c6a175c006c1371bc009008165e5000c64810008008f5007404801e080468b011e68803c08010a5070ad0801208001d351afec8086a1e54000d80826e9d00013084c60805d0b001a7c801226f46000060808fb9002f4c8024080305502081480020bc3380070060b2800360802a1302b20c80b6091e10023a02876c00cc08057050105d4813644f3580050080102b020048803c0806f7d000d40800a080010d038844800e52889000043e5f98002013a458003a0804c670110c4807e019e780032c14e6c002e0593e800180807f4300b1188024081c600096a35f9c04ca1bfee0000c0802ff9035d28801004ca5800c00fba18026a24f9fc00c2,
  0x8160870000f08030080036d7db83081fa99865403340800161016dc480080803419001bac803008271e700079480b40800503002e5480220356b80056140bf400725f267800b808146f50003d8800e0800115021a7c80662f6bd0004609f1ba500000c807401cc64005e03fcc00024c02bc8006e092e6400e498e20400a2080e39f001270808207605c004a0806a4b0003c88030080555100f838801603fc9c0024083784000c08000ad0294cc8024080008904d70c8084081503d00029480200813c970001dc82440804c1502aaa4801a0822dc30002c0804008021af0f0240800c0800a810027188006080004306444c800c4dfe140026096ed8009a0800595071154839608010b1001c088008274ef800280846a27000078800808030c70087888046080588d02211c8042080098900367883980660280004080076d007b608038080090500b210801808000c770b580807e06d42c0078,
  0x8a9d400120800185293948804e0836d430000d4804210dcf8012a28a99400e608095e9001b38837008002b317bd88842e6e0da400d006642c007225d268000e32858c002e080047f004500802626c7ec0012080c037000550800a1085c4004a04edd80018080282103bd888016724c8c000c108384004e080025f0bbff88030082cc170006a8803208006fb0046f480420c2110002e084524b00012c805c080f8f9000134803a080017f08001e7014a79006e080008308001f309d42d0160143e5c00ec053cd4025c080194901cddc810a12ff280070080dd5f000528831445fa40011e08002f9271944803673b8580002b1be94001e08054d1015658803c653ba0001c09bda8002c80e0f0000c01cfa8000a080e789000d74801e08015cd27040880082229380012080269b0054c4800c081159d00010c801c080204700461480300eafcc002a,
  0x800067028350802a02e59c00180800059680064801a28ffb8002e08053ff000384809e03556000420801c2b0587d4803c8f59340300081294700109482820c84200010080098fa60680800e2ac9ec00d008006fd042c3c80442fd1cc0052082dd150001c880380807877001f58800c27b410000a0214440020035d74007008017e102e6a4801208000b55c4708805ab8b39c003040ec3c0008353fb4000401c9d4002a09be0990000188018a86eb800241eb340001a08006cda3e0bc805a080fc9b0002f8816c080757700c00081da08024790013d48690042894004808020b907bd2c800c08c7b610000248066080349101c4e8804a09fab4000408191dd0002f4803003cbf40014084510100017c801c0800a6f001764800208007ed0039f88018021328003c08001fd0e413080124ddebc001e080010f030310804e24a144000a082c2390001e08002,
  0x80012501875c8032080014b0800463036c21009cd3e56800420808639010214800a080020b7e43b084680800985733680806e08032cb0048c4804e080904f00c2d8807c080035f0dca1080140a0fa6500000880100800af11fa7488008080148d0079e8800436135000320800e4b031bbc806c080a9c10085fc803408024c5033eac8030080004f0c01d4801208098cf0036a8801803c3d8006e885c74003c1fdecc00460802309000d68800808071e1005bb880120872cf7000034810e6f7648004c0e52f001701d7bf0008e09830a100000c805670d398000a0800fad0052bc819890cabc01e60800d4f003bb8806008003d7b9836881b0352a5801f208b7db700003c80323f8db0005402c968002e0a65cc008001adac004208054e900c748801849dfd800a20800239080044900c815000c0808cab0062e48024133cf4002208069c1000990804408000b3823a98800a0802b1300b0f480500800137080014b0146a50052,
  0xbf802401d46c600400b80805623000a5c812074c37c00360570d800308d7e78000c2f6df000740800dcd056f188054080664700404081480800989af7f7082a6081947d00012c81ce08003f52aa338800c04c0b000120979a40078080828500465c8066602130001a19de1c001c08066b50015fc80020801b59003160801602f82c001408007f76551fc80240c18f3f0000048010080867d003c848012080002b08000b30c9301000208001fd0b4ac4804249149801440a2076500001080b40801a93036898814e080085946f77c80020807075009178800c3144100030122b90005409c187300000880f0080c12b00509881da08824c00c008020ab070c248298024954004e080006b08000bf03f34900d20806ff70017f4806601a2380024080004f03db30800c080045d008f58807e0801f7b0014c480020800fa3003278802208007d321fd14802608000c108001670278690070097b78000e080035f00f5fc8004,
  0x8041bf003e1480460803f0b016c6880201b0e08002e080006d02952c803609162000300800f0b5cc7c08032080062301916c806a080007108000f1466129001408007450c5920808208004c708aa2c800c08012b505535c80540803e290014048042080c92f0007f8801801d238001808001a30e815880240800fe92b5990801e0e1a2c004e0807a570022088078080864d0033d88102098184005c08002bd056c1480fa0802f110427f88002c9073c00ee0800b897f2be880480f754800ba2e48d400547fe60c0384070644005a02c91000180802e0d004680815802ad1002c408001d3022858803408004190c89a0806608c4b400380803367027344800c08607fd00019c80280800cb95c69648042080005906cfd880740801c27000c1080943d8648002608004eb02f9cc80300ac43c00180da194002a0804d9b006ed880460815145000d2c80120ca3980038080057725a7e8800417dcf00062,
  0x80bb4b008be880de080003508001e70441c5002a0a2ea800a8080215b00ae88803c08003d1012d4080340807e9b002ef8805008001af00b008809c080030107fc0087b60800c0700a544801208007b50e15f08034c32e380006082602d000e34800c02abac0072080107b001b008006080046322f0ec800e0800fd10058d880220800c5f0013d4801e0822fe1000228800c666840004415c4d8008e9b634c001e08000b52fd960803608036d1023ae48006b4697800120801a6b1b852c807a032f50000a080335b00657c80620800bdd2ce19880340805b0f000a508032614a04001601c500000232df0400767bea90001a07a1f408f40576d4008a08013451e9760807e08063e9000874803a0800529354c90803c08225d90002b8801208034bb039ef48002a36c30002808008bf0cc180800607d9ac003201d570000a09a83c00720800d8d0013c8800c08007cd005d008018033b10000e,
  0x2d834005410000292da59c8024a70d3c015208031a9000ec883ba0462f401f009d460700000c807408032ad01ab0c80be087a2f90000308042a900ec001208006d900cbb880060801dc50dd0c480140804289002504802e039468000c08001c900b0a0801e0db054003008002c529fc34809e0f6358013008000a31e4c08803001a38800320801f910b401480040806f4d0002c4801a0807cd500129880ae080071f44f2f48006080031387c80080300802c3902d16080160801c2b0c858c8020358fe400940a28dc004801cbfc006008014d5020a5480f6092010011608025b100babc82040801cb70edf7482bcd0bad400020b04a000520829dcd00024c810e066d2002d208000fb026ca4803c2a898c0060080011903163c80223d9bc000060800683005dfc801e080164f0c64f8800e1a643400760800d6909ab30802a080063d07557c8012908c5800240800f95002130808c,
  0x8852d900012c817c089ecc00345c901c003c08be54002a08110e1002d30808a080152b01052480480815d1300219c800e4fc43000e808024df0196e080c602954401b208040bd000650800c084feef000038808801d17800020808c1d003f04801c08003a11ea5b480bc08000b50800241019ebd001002c76c001a08033ad00140080160802351001764800c08004bd02fb448050342b0c0094d2a11c011a8fa54000381dd35000ee1da99c00b608002cf079d3880541be420049c0252a8029a08045c700120c805a3fb4c000260c57843000004802a04a060001604dab4000208006d3009bb08004080bfd5001188800208000ad0d0a5c80400366e4001a080078b015ef0805e082b7f900035480ec41ca94004e027e80004c022f08002c080210d08279081c8080fa07000700801008001eb043260806219223c00400823a5900018c8026021890000a,
  0x80397d0033e4805c08050ef0018ec80e41a062401b4a0ce24009c080144d013434804e08798cd00004880c2080106915c20c803008c538100001480460806631000528803c08001f723e830803008018370043b080cc08f88a50000188020080706300b968805a0e74cc00040e2134003633a9b00056080521500a96481d83134f4023c080010d080025109c665007603d590002a0801cf30049bc810207942800140bc2f0000c0800e8f000fb8804208003f1094dbc80d8080006708003d10432bd00e2080aa950001e08086094b1ed00001c80580e12640204098bf5300000c802a08223d90007088032080044301e58c801e080a463003cc88016080ec5d0053c480921612e80048080737f010e2880b22063dc0038063ecc0004083a6210000fc80aa080007f080008910d099019608c78e3000024801a08011c5002cd880480801105001988807852773801d40800251080051b00b7710058080013900fae0800e0c7834008a0462d001ea,
  0x809ca300051081400805d950012d0808813a88000082f197000223075fc0012081e5270003488044219980004602d684004a0800e871775e0800a065c4c00620b0c98001e0810675000c94800a0334c80096054c54006c,
]

theorem S0 : RSFrame.seg 52065042000000 52065042997900 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104510001505405150111145100004154514544105551555515545515155510555554515555555555555515555104554545545155515555555515555555545515555555555555555555555555115555555515555555555555555555555554555555555515555555555545555515555555515555555554555555555555555555555555555555555555555555555515555555555555555545555555555555555555555555555555554555555555555555554555555555555555555541555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065041991808 0x0 D0 7610 = true := by decide +kernel

theorem F : RSFrame.finOK 52065042000000 52065043000000 52065042997900 0x410400000110500114000114100000414410014410104104000000110004010004104000504004004104510001505405150111145100004154514544105551555515545515155510555554515555555555555515555104554545545155515555555515555555545515555555555555555555555555115555555515555555555555555555555554555555555515555555555545555515555555515555555554555555555555555555555555555555555555555555555515555555555555555545555555555555555555555555555555554555555555555555554555555555555555555541555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065042 * 1000000 ≤ n → n < 52065043 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065042000000 52065041991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065042 <= b) (hhi : b < 52065043) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065042 52065043 RSData.cov b hb hlo hhi
