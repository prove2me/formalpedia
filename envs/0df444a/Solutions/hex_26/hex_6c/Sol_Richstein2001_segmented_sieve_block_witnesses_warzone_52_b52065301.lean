-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065301
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:52:26.518061+00:00
-- url     : https://prove2.me/submissions/6e87c568-0668-4a2e-a4d0-12aa5a97dd91

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065301. Every even n in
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
  0xfd29c001e0476e800240830ae7000150804a080809500fa7c808408004cd005bcc8048080257306100c801c283df40066080691700c180806008010fd26bd40800e0810217000214802e0802f09001b7880ce08368400107c340400da0817ab90002388054492a7000428008b400fa0800305287bf88072380e74010a08000a30239c086b40800e21002f788018081167d000958805e08004eb0035f4800c660d74001e08006ad3a56788062976dcc001c080e5850004748008082b4e70000c4801008000ad08000e902e0bd00b00d05ac004045c15c0024080057719da0c80200800c616c20d4804e0809a9d0001b8809a05403c002408012b3354954800c12df1400240800463273c54802417aaec00260800335014858800c191aa000106569400030036c60002461b10800260ea7dc000a027af800120800b9b001914803e081409300014880e8080036d1b61089628,
  0x1c84440078080123100159c8002080008b2999d8c0227cf98c0008084742f00040c806c09c44cd00001480461045500054073c38003258c37c002408004810037dc801209c211f000008806ab7308400800802b7b01858c8010088571b000054809c0803f670087fc80120800175059ce8824c08030b900eb508302080026935f0fc8012a6eab8004c1c9dd0003c08128a100079880620595ac005a02bcc002fa0d8ae4004c0858dbf00021c803e08001390b59e8805208008ad0a31948026198ba8004e038644006c5c26fc00a60801d090015d880360bea3400500801c8d027a34804c08091850091bc80120e97c0001e080092302d9fc806e048c98008a2a556c03660803eef000988807c08041770003f080540198d8000e383cec005a082776700012880240801867059b7080545057180010080a8fd000828807e08036b9000804815208013f30014d8833a,
  0x8000e9080035f07d4d9003e84772402a60829da30006e082440800ddb7c30f8806848fea800048754c000360806d310018fc803c0310d4001a0802d4900da18806004974802ee08e4ec01f20396880070080051700b08880422f12dc00080842cc004030defc00480802ecd01f50c80140807ced00def48004b47a64006608054e900ceb8802655c9c4002e0800ae723d900806808051a3025250800a9b9afc0096080160f0056d0803e4b98bc00a00ab48c00180800f4d00bf1c80320802d1f000b60802209ea9c00140808af1001a148028080276b00096c80aadbe2900082094c5eb00000c811c03e18c06520801de1002df080b613184c001041a60c006008088f300024c801e08016ed000df8800804ece80006993484002e045750001208002ab00b3f4802607b5c0000c0807e79001d08804c080051100b43080420f5e140108,
  0x860ac001ad3e040000408001af730008801e080127d0019a4801a081319900018882fe08030bf01cdc48026d3870004420c351c0120080467b0092f4808408006231969a48048080096b0023f480080257b400760800c414d14f88026081929d00031c8036021010008a08005271890d4807208017ff000968802228b7bc0042080156504d4f08018080002508000671c8001003e08e2cff000014802819bcfc006e08000bfaf0348800c06d54000300801fbb005aa0803006aa8000ba411b8c034ea3f9300040a3a310062a0804e3d003d8c8006080118300b490800e08002e307cc3c802a0800d7901dae0800a08008f90d82dc803608013df04fc2080664bf99c002a0801d89000a808044047798000c080e9a1000260804627cef4001208000170bc430802606bd740024181d540006066fd0005a037b2c005e083ae1f0004e0804408233c3000278803405b5300024,
  0x80009d50f8208002b3f9e4002a080000b57930880042c1c00000ebb02bc001c08023d5002814800e89c950004208012370bf4dc80180800f25001384800a080a4230001c880240804937016f8080022a501400947eac5c002065695c00060800bc305720880220978fc001a0804b59004390804808101110028008036083ddb900007c800602ba9801f6080003504d604803e5723e004d41ab6e8017e08015830019ec80129c9ca80002027a1c002a02860000421e085c002a0800e6b04664880480804bdf00be58800a0c3fe400d815578400320800f4300299080220e1abc007e041730003c0800b5d02c44880200800e4b0013e880d086e548001e029f04003056703c003808020b9000be4806a08000670e9958802002eb6800105268d8006014cd480024046050008608007d30559548100080078b38f4b48048,
  0x8029f30023b8805c075890006a0801f510f59c4815623f0d00026080bf39008b4c85b809101c700001c802885547400067753f800180c1788001408006fd54b0e080600816c490000a080845886e8002408016ed00935080100800fe91eb97080320606f4001c0946a4006608056ad00577880141ad3a000b2080077329f7e48060035004002c9f07340070480a8c01aa082ecc90004b0803e0818a2b00099481b40809053004f5c80507f412c005208005999f5538800e080fca700016c8030082a8d100007c80d008043a5006c0c8014080092b7b9b5c80161376b80024899430001e9cadac000c08000a7080010d01863d00e61b82d0000c0808843001438805808d01800320804325005e9c805408031a906f79480101b662400500800fa300a58c80f40806449000f8480449aa5ac0844080061f072e6480360800f47001758803208002f500b174800608038570065a88034,
  0x82f029000384802c081c21700068c80902a4604006a08030fb05479880120815ce500039c80200803e770225a4804e08008c3005858803c0800b990aca50807e03dc2400be075498004208009f7a4364c80381593ac003008474d90001b4802e08004c1002f2880c6177a5c0030dc0f14005a0800fd102c6288050117128003a0800c41270b04800c0813bb3000ce480a20805539004db8820008027d10282e88028085844500004880385704b8005208004cf005184804808108df0009cc80120800d3f0c9fc082f40801499004ae882a80809feb000c3880640806f6500bac0800208013d90967e480640801e2b002e2c8072081395d000750800608005170086c4800e08016d3022ce88006083e2f90001048096084db33000050801e08b9fc008a0808357014ce0801e08000b308004d5035edd0042080011b045be080120efbac005234699800c26e6d3400240804d9b001114807e080026b07d050803a64fdc4001a0800b933d607880d0,
  0x8009fd3325d8804c0800059231cc08260056f800034080047f00ee98800c080420700db00800c0349380032080fb47000184802e2f1408008c080bbcf0002308004080085d5488f880180800047080015b034369000c080501b0029408002083b3b90000c4804608193fd000150802a38d4bc001a080011502019881e4082b897000120831a081fa3900009481380a535c018020fbcc001c085f7290002348012080201b0df7a08098080062f1877b081d20800dff33278480240805713016104801a143cf000482bd600003a0800047044cdc802a0805d3d00fb58801a1002ec00220800b8d63bf4080023308b4004e080018500c6a080340804aef000648800608001cf1aae6480080804c1501e13c80040801a2f1396bc80300a32b4000802bd6c000408002f5011514802a293838017a080008b01c6a485ba08023ad00142080645011c8002a080017f046f14800e0801885100498801e72b224001e080044f0d80d0802e,
  0x29e9240030ce1cac005208009ad937f3880360e8ac4001e080364d0061b0809608005ad292bb4800613909800780430f800aa08207e900010480704323fc0012080003b189cf080080817d470001c080a608021d70462248062080f175003c708012080995300053c8300080a855000b0c80340c23940012080008b080010f01ed81000c0805e2b01c36880440804133000560807003de0000200800ab587584080c61179ac006c39ad74024a0828b8f00010880e0087e51100012880069e633c0004080100f002f04805c03b3bc0028d2288c00020800e8f000f88804c062e50000e080fe9500010c804c01aba40002da2c5800760800abd0015e480c0086b8c006e08005177463f0809a0806b4100732c8054083f0c1000054803e08004930cb9f8841e01d6c4014669a870000a03249c000e080ad5f000200801c01a2f8007a0d257400ea1861000114,
  0x81eb3900171c80440357940046080006107d7d8806e26a07c0006086232d00004080184df9b0006602ee94005408003b303d7bc802a08001bb5bc1d8815678cc7c017208000bf0f532883321bb78c041404f1ec00be0700b00054080d369007c6880060802d6101427480261f28f0003a080025102001c801265aee800320803469019b5c8006080023301d648801c080303b0015f0800608006c5003dd480202fba8400120814243001600807804fed0002808009a30072c080e613d834001009cef0b00000c80081febbc008808009350025a480500803c8900729480601962c4017a590de0003a0804453017bec8036325f8001a0255bc005b20804ce102a5d4801608006470078f08008080ce93000c20801626253c0012080028306a710800c0800185029a18800c08002e3009ea0800208001070800265025895002808044bf000aec801e080ff0d002b508056082eebf00006480b4,
  0x80392f004be4803e057c70056201dfdc00260800fe9060400801c022fc8000e072c4c000a0fba4800240b7f30002a058b9c001808012df0cedcc802c4b763c0024082fb4900004c8046047760019a108f7c01aa0801d0905cd28800a5786f4008c0800dc932332c800a08023ef006f18800235090c00460807e2b00e65880844e4ec0003c9e1b5800681e2068000a03a47c000e09f4963000008806006548806d808001eb011a08802a080067fb9a1b4803a0a61d0009608001fd01b9cc801876db14006008021c1007c748078930bac006608001df0d98a88012080317f007bfc800c080042d0251dc802408018710031a4802c08002e3018af4802e03a380004808128d50002d080360800977c9371480962ea3280060c8aac8005c0a8b200016080015b7663ec80060801c2b003048801408008db50d98080160800cc784c1a4800c,
  0xa60d10000c136e48002a6d467c000e513b18000a080019108001af040b6d001426a06400a019cbe400ae0802beb003ff0829cd58798003604894c003a080172300cd9880380db4a800240828687000e00804208002cf8c7634800a7bf5e800182e8e58000e080ca5b00014c806a0a963800120b82e40138206784000ea778380064080edf7000750804a086d1f900010c8010080494500222c804a072c9803d23e128c023e125cb80050104d28002408029230836808018716e3000b20803b9f0003cc8014080aaab0004ac800a0812c53000570800c303e58000e0800295030c7481e601bf50004c911568001e2c784c000c08001e7017d6c801a0321700016080037366fef4802a42fb10002408007d33622f8801a047cbc0064096baa900000c80140802149001d5c80540344ec0034129e040084,
  0x80e37d0004a880041658400080be4240004e14bb4c006a0810a6f0001b0801a080c56f0006f480220379f800127c21ec00380800137019aec8006080186705a1288024083be150002308054080046900c908805e02910c000e0801df50008f08006084d2210000a4804008008410385148084069804003c312bc400c808ae00d00002c8082083825d0001508036417e64039e080082322fe08807e080006b05e2a48046a0a0a000147c9868000a08008bf00477c801e84aa58000807d3d8002a28b37403540d961c011e626ee000508fcd40002478c308002805257800d20216540038080004f059114804608570d1000078802c08149a500223080300357d0004608000d30eea7c80020801241004b4080100800d550edc60801e080059931e1748032080034705ed80809027c520014e033a8c013a01bd30005a08f9540436,
  0x331710000c08002570800397011b39003c72414000087d2210002a58cea400e2080254f020d48802a051c84002a428610005a0435840026080f0f70002308030080003d644d7080840821b570001b8808408004810eac8080780803db5008450806408021490015a8821e080637d001124818c08010e700143c803c724d2c000c043984042608160c900122881542acbd000305fcf1000242e3d28000e087f35b000074807e0800445ad49b08006080181d001d3c801c04188c001208000b508001eb0a2a09001210dc4c0024080015b2cfb44803c08017ff001674806e0802821001618800a20aa7400060805b870035e8808c080cdfd0019f08078080061f01b3a0826408023bf00a6488436528564000c08005cf0042fc802a080006517f7c08026080e1bf0009bc80520801349003ab0801e08001e737d184804ad84a800112263c94002a080062b547f3880060801f99000ce4801808fcccd00005480c2,
  0x80049d017d48800608013d500315c801808079ab001f7480020801aad002eb880400801087108b58800e41a65c00040801f39041ff48020d4b76c004e0877527000038826e080eab300036c83500ef714008408003fd0183c480221de3b00014082d6a700080880c0047b5800960801597069d84804e08004550cb6c08016d1ae34006817df4c001c035844005a0824f3d0000d88008080f2b10058488048033f280094080033b12a2f080480800581017d008020080135720a340803608031b1005e848136a6e76800360806949004f44804ea9d3a0000828d65000280800a3901218080240ae2280078705c7800ae080c03b0022bc813814328c0062080c07f0042c88034080010d39e6d080c60803d0303389483f20800b650508608046080368f0216fc8020043ef4000409d41d500000c808c77a214001c09e9dc003204b47800d00800b7b062958802008001eb00b2188094,
  0x800595004f2c8014086b8bb0001948030080944b00379c802a080135d00167080420800f53004c04807008016a91d55cc80140800f670a99f4800c0805d5b0234d48006080481902440080dc101238000808003cb60fe18804c349920008c0802b990173d8800a080a12f000aec805608092b90004d8805a081d58100017c805a0325a0005e0828efd00009c802407a27400260f83b000be08002232871cc804a59ef000006080240b00764c805210cc5000360335ac0060a0da0c002a080017b010530821e07d704016c09dc1403a47debdc0076080c383000138807e0817ee100086480680800e5700169c801e08047990006808060087f8c7000040803a0a476c0024a51dac00de12d9c800540806dcf00042080148cc3480036080018558ad8c80662acec000540805f630026388028b37708003c08000fb0e9a90800805b1c0008e0805a4000e1de1180028,
  0xbaed4004e0815dd90000e88084080630d0146b0801c027c7800d208031db004ecc80380e682400342d9eac002c081272100032c800604e1d800a80213f80028526ba8002c080002f08000c704f701004ed2ad5c016c080098fae390c808c0844a4f00016c81f0080002b059e5c847c025c3c00401e8d84001208c41ef00007880140801ca500109080483b1d40001208065e300026c801208812e10000b880227616f4004408018df00125c803ad8a7880048080022d05e8a880120800281667134804808053f5009c54803c080008308004190388ed009e081237300364081425c8c4400f814ca7c01723c6be8001a82b6f400040805c4d00e1e4802a6954d800020829eb10009ac80160801c2d022008801208301e10001748026080006b117628801e4c9244000a080169f0a6c9880200c2fc8020808042890004f885a008005e74a4498800c08024850ae3c0804408139870000e88016,
  0x3e880c02fa0222f000140d4068006c08000a708001cd15a811001208026270275fc802208b4caf000018800c03e430000e080006103625c803c0447f400541b7acc00880800d2b001b3c803e032398026416f0a000e408005296780b8805e080032b2ab0c4801808010c91748ac801a020588003c06f740001c08059db02a1f8809808013f9009c5880ba08016f900f4c480c008027ef002b24803a080078d2a3870800e294274006404bad4001e1b9ab001341226480088b38338001808032d1007b78804e6c54e4002c080016100d65480b216e330005c08005f300d14880f40808a6d0005d0837a080dca900011c80d208006a306872880340800ce30e925082300802f270027108028080009547388080020850abb00009480ac08004c736831c804208003fd145e60802a080246700267c801408022e5009fd4804630325800840800d8d00fe708006080026b080033d00b34d004e25c4b8001a,
  0x80416b01cd2c801808091510016dc803601a110006608092ab002c748048461344036c0800b3f0027bc81a8107acc00380800377080042500703d0016080007f080075702b2f1002c1f94a800120808c1700403c8028080227f0b1d2c803001ea1400b4082bb2b0007bc82e4090a55d00001480d00266940006080049300b7a880320800e1d00cb8c8028c80e5c0006110aa8006808014e3274fd8809aad591400320800347005620805a0833dbb0001fc804c80853c019e0804e9103c28880e0081095b0035c8803008ea080054158db001e40812653000198806808011630022b8801e08074ab01351c80600813a69000404802e5e7be0013e08004e1022a04800803a3f4003004b3bc0004049e540008081a35d00204481da081a2af0001e881482d28f8011a1721c400361f5f480006047c640038083332b00035c81360800853001ef081580800283042460802217b10400fc,
  0x8052c90004c8802408016090726f08048080089f191e80801a1e46340018080049d1200ec801c39a134005a165f3000860559f4002208156950008a0809007104000300809017003660800e064e0400040800a2100167480cc085528b000114837a2e6810004c08000a308000c59e16a901c208143cb00240c8426048be800480982341000018801e100003b252dec80500804369019c24801c07da3c005c11664400243c57dc0004080321d0093248008543ddc002a0802ab9068918801c29c70000143b9638000a36beec000808000ef080075501495d000c0d3f54001c0801565001d648098080015101bbd4807808000c706843480120815e5900142080280800e2f0d5990800e029924004e070378000a08002f900eb8c800e642818001208018d903d2dc80121226e0004ebf1f4c003408002590071348014081333d0014b4800c080fe2700038c801e0870105000020808a,
  0x16ccb800785f232800180801b59008f08809a0801393396eac83ae27ad58000e16cc640036080682d000260802a81d51c003a0813613000468801408025d900dc9080280800469012720800e0260ec006608020110ca0788012080044503f7e4800c081e697000964807e1b88c0007c9af1b80018b54b98002c08007270847c0808218141c008a080016101dbc8810e088b2fb00003c82ee08007e10764d08068080019107d4e08024045f3800480927a9300003880120801b730459ac8054080002906a3ac8046085e681000030808003a4f000340800dcd0496f8802c08000df06e3f082b60fc71400448f438c0076441b10001e080010d08db7c801408225d9000194803c089a07b0000c4800a0c1ce0004208005d505e08c801405878400f04713bc007c08084f10003e4808ca0e314005408008cb0025cc83ae08010f100110080601c214000305043e000c4,
  0x80576d000ef08018502f40000a0a71cc002a0800e3b00bfb8810808002a10590b8805a2cced401dc0807db70004c480a20801fff06a768800c2d7280001e08024d70008a4801ccee6ec000c082b5ef0002dc8008081d82d00011c80f6080ea35000268807c0800095781200801e080163d000ad480a81390d4000c1ac9dc004e080018d014dc0800e24397c000a08531cd000030805408001b108001f300cbb900180803eef0009a880246979500024c0571800680287380034071d90002c082a3530000f88148080013308002f90217390056080142128b76c800408126d700153c808a08001af2c31c08012ac8f0c00cc08006ad006684800c084fa2d000084802c08001df02b52c802802bfec005a08003711c9770807808002b324bbe0804a0870cbd0001dc84360c756000680803ea100463080463ba174015c0800dc72b8e4c80065b1100002a0803f3b00b43c80320fa118001804dc080060,
  0x8005c91279ec824255f1200010080098900240080540e7a3801dc0880401000020821c08c5e9d0000388028022cc800544567b0003e8671e400280a84bc001e27efe80062083cda500004c805e0800a6f0c6f7880c60802a010007bc808c0c36a400b8080015d08001a500f63d004412b57c00ba080108503a438823a08000d301166c802e0800829007728801a080122b001bbc801e118708004008001b70087d8803c0ca7a00030081e2390006c080b6344c6c01fc08460cf00039c804408de0e500001480460e3e68009008003131a85a880960801279038bd4801e080326b00ad40803c080023901bf18801a080033d00f60480582e60ec004a080121d002a10801208003a9004114803a083b6dd000048818648b244002a080004308000a3037fc9001408000c70800269017931004608005510f1eb4805c1b9efc000a95bba80026075274001808005c9002cd482ca0b3a53500000883540800dd30038e08018,
  0x80058142b70c8008083f1190002cc8100b60fdc000e02c4f800282cd9a800140801ec708ef10800608065f3000484802403260c002809f2c8f00000c80ec08519d100008c8064885d74000815f0ec004808019a900157c80540251e400e46dfb4c00169e229000d8080158f04d58080aa0804bdd000334819c06c294006602254800260c5cdc300000480b2145a2803020800751314ffc802a080011b1c7260800a069c0c006c08007cd003c3c802a08026290262e0815c080017fd84938803008027c1041cb8802a17db94002c08020ff000b8480b401bd040024070454002a13c4f8000ac84cfc0096080307900283880ec3b870000ba08eeac01840800d01011c7c806c0805d4004a080a22f004c58809c082183f000e6080700800047034500800807d9b00064081b60b000438808408010870040e0800c0cb53800b008a997b0000288082,
  0x9eec000d208006791ccb8c8004065e5c0050080199300d3dc80182120bc032281a6800036082ce0f0002dc804808033b90060cc802a10000295929b080300812f830011d083027dbbbc0226080b6b10016808158081270d000ad08108a199c00004080665b001bd8800608003770bec2c801a14be5800100810f5b000258800e03d40c003a543678000c0806a91008a30801408009590189588018144fe800880800833009138800e08001e77bf4b48082080014b133548822808021f501b828808645e17c00468508c0002c23f248001e0998ec000a0800529ccf13881085fd558004e16c2cc017608008dd00890082a408000c513ea98813e082e3d90001d481ce0295e00002080058f042a6c801e080059f007360803008003ad023f00802808001b100f69080143a03b80004214c8000303f16200008183490000c3ea63800420808edb00adcc8010,
  0x7db80019a790cb400220801d9f001788805c50587000040cc22800060807ea700c51c80540803dab058ddc808a63468000020800fef0a797480047dfebc000e0804601004a68803a044124001e06790800506693880048080009701ca38866ab5c44c000e0b4bba5000008800a080018d13f46480a20800d0301455080300801475008850809808001f300c26080c0076060005821e2b0001e080587b008bec804a080035900a9a081120803c1100048c80fe0805d9500bc80800c082caa9000178802e0805f5d00ede4800c0800f4f5b16c4800608014e300eef8807a0a1fa400368b14c80024081bc35000140805e08013ff03587480ea080b501000330835c08023d5004f18812408001c99327908018080017504c38080ae32bb0c000208011d109d8a0805a638044001208000a708001c106a95900820397d4012207ab000004082e48001408001b1b8b4708024a264e80024,
  0x800335743aa8804208005db0aed44802c23bb04005e7c350000380a40f0001c09b2c8f000018802408551830000308060080017b01e9f0801808002ef00cf6080060b33ac00d2080443b009690810ad560ec01d404b1c4032217025000020802c39001b4c80280800bc301de44809e28b860000a0800685004efc8012446328002a08000fb0800577022ca5002a08003134c2f008026080099b491eac80040815503000b348054080375d00c084807e08000531c6848804a080641500301c8004080059507e1a48012080036d0219a880480803bb70005b8805c249d0000a847ba5001ae8c978400140800cb500554c80280482ac00660800fd9247830802c26e7c8002208006530b3694800c080023300fffc8068080016f4b8e6480ac0801acf0357b480660aa268025a08006f710609c811e08249b30004388116082c8d90000c4807c090b7c01fa08007bb01f1e081aa2625ac002e0802ccb00c0308018,
  0x8004a9007e48802408385c100051080620868ea50000ec80480800209080035f006d7d004cbd1e2400b41e0bf4001e0a7940001208128bf000c9c80860ab5b0000a080082701428c811609d7b0010c13ea68003e32fec40004c8ad14005663f62800640801e2f001a4080200802a4f006b0080b20800061080010706ea3d00180812c950000e481ee3b74300064a96428000c02f2b0002c08031ed0177f88012732194001c08024d70010a480323e177800dc0802c230709e0801808046d3017010803c080015d01b43880140800175080071f014171001e63170c00100806a7500029482f0210c04007808201b30000ec8396c7b1180102104c14006a03cc60001e141e1c002408302270004ec800c031cd4001e0c0e58002a425034001e0800a13001db8800814db98004808024cd0056088022080130742126c80180800397008acc80021155e00064,
  0x1a8618012c08009591ca920800ab06b2c0522142848001e0803f4100170480c60800a5701f2c0805a0801b31001eb4803c080214f01fbe480200800815007fdc807608011833b3328800c089800f0000308062081fadd0010cc8034081609f0000fc80142fef6400a2080134900ae58804208086ef0045ec801c0346a4000e02252000700817c630003008006386cc400fe094528001018000134234988018b15f880018080dc9d000a08800c01e9600090080137b0a0740802608cd1c900002c8024348b2400a2080005908001370654c9007808078530006b880e434423002f401c588002e03186c0072787f98001e17964c00060804f6d022ec080180800eef4d10f08014442ec800280803f7d017b6880900801271001998808c08001070a6f60832e0d9584005008022e103b05c804cbaa8b4000c0801df9000fb4800e0829a6b00017880120800fa30261d4800c08002cf0442ac83e2,
  0x81b6a300014c8048080485900512c801c0af374003e54a5b00022a53954002603c4a00058a46eb0005c342158002401a330006a080064d04161c802408001eb0204cc800201c01000d008027730719d0802a080094d028aac80140802141040e1c8076039558002a08003f5008fdc80080802ab900d19c804008000c1021e64801a080032b00c170801c080db25000d3880d4080008b08000c703bbf101866705ac05aa02c7900014080206500723880400800529166fc8812002716800124543a400500ead94000c712454005a034b380006269a2c002a080187d0f19288022080166900831c804a0593c000400207c000480dab50009608021b503630c806e0800503464608802e3046d4002c03f65c0018080116908e25c80240859ac000401e08400549044640026080269b00280080581f9bf0001e7f1244006e,
  0x3a74b800e208004c701803c8014086af7f00005c800a021bb800240800d6901773080080802363000f80801e0802c0f000b148076045fd8001e0e3bd400de08e560000826011000400800515bf74b0805608015290107fc80b808020b900087c82fc1e68b4058c0801e1702f93480560802c410422c8803c0399800064c09fa8002c5e30600004089e2e5000018800808182cf0005c8800c0800053080005924d67100243b25c8002405ed60003004dcc0001e0306dc001c08006bb00684c800e03275000780803c110052408012aac2dc000a4c1e0800120803a270008ac8030080016157999c80540804dfb00c4ec803810270c00160aadc00014bf22c80072080022d010e1c804e784828000a0800641002d0c806c0817fdd002364808608000d37915a0811806c7b0004e0e0d3c05660c3c9802025684940098035d040030,
  0x8003f503afc082be05f7a40042080283f00e3c08046080139f18456c804a08000ad028f608030080003d1bc4c0800a080363b01377c808a08010a501a208800c080215f001e00802a08008c338b62c806602d660004407f688005808000d30136c8801e6207b4001422888c009a020790001406842800ee02571c00c6445980010e224cdc000208050ef014fe080840829f5d0008688042147f4401860800167175ef884680820281000278803608609e50001ac8088655884000c96da3400fc019a4c005a0e6ef800060365940014209f5c0028080010702693480506bf5f400421279f00042080040908a494821608087bb0001a0801c62c1d80038080f11b000ae880160a6be400020802267019718803a080051700a4c4800c080014b43d4b4801e0810f73001d40803c1fed38004e69a8fc003c04590c001e167ad80110,
  0x825aa70000e880a6021d14001a026998001e9bc834000a080164f00235880083738c80030042748002a0800985015484800608edf8002408007ed00346080c60800a635a08cc8010082330b0000fc8036080be930008b88002080e1970001dc803c21baf400540800c25112c6c80cc0d8d6400126721b800360cc43c038a080011b026ae8828c08002f5065910808c0855e1d000158802808009430145f8806c080a8370002d080080800a3d00cf408018212210001c080155f142f08801e6e80d4000e080095502de00821044a820003a1569cc004408010f105ecb480f085441400ea0806be10042d0802eb38fec0036080143b06b6b8801208002e3004ca4801408032b3030214800408002235e38cc804208016d309867080c629e86c00de02a64800f82fdf58009a082d7e700081c81be048848000a080446f00c7d48096108a980018035dd800bc,
  0x7f757402660804645001f10816204e54401e40568d4016a08150df000bf0800aacfee4003608007791bc0f0804808004e102e68081d4063798000e066aac001c0800c890053348020066d24002402239c00e804bce4000808016ed04441480223158b800e649981c00120801a17005438801c16e990001a0780c400060800b8d00ccb0801c08000257671d880967d469c00b60317e0000c03137800245c43400018084fb4f000170802e23d7ec0092080a93700029080901b32f000282ccca0001a0806ee300532c80a8081156f003c1c81ba080036d005868831ed1414400780800ddb0017f48002080166d00d6e88054080065302fbd0808221e43c003e2661500090080396b06263080461263fc029453211c019e08017f50011408020084e68b0002808064053c28004e4072140038192d040012,
  0x80228500293080540800b99819c88802408003fd00ca008082128c640578082b7cf000074800408311b300005480140813d9b0024d4806c83f2ac000c08055b700f74c805a02321800300a7968000408098b10001b0801202be2400500d3ea400240802a13002dbc8064080089b00c23480c24e9bf8007eadba44000a0825895000a0880680800ab500b3c88010ac06f8000608025f9001524807808000658f5a7c8194538c5400ca0800065030fc0811697ffac02700854e990001e482ce12acc800d208001f300b2d48020d0c0c4001001ba8c007e4de84800082d5638004c08000bf01a250813a0800cb3047d1c80062740300022d38c9c0008080127900f8848022080074f0577f880b067cd48007006dc38008c080101f06aa00808e0803437001f44803208115550003808006019f64000c0231c40006977530006a1b50640060,
  0x10f3ac034803978400041c66bc00542eb71400960801ba700c2e880300281b8001404d170000408055c90068e880124f01ac0012080007f08000b535214100083823f000400969300006055bb4005408026dd000f9c8024cb5554002a0803571001fe080b408002e3153fd8801e199b3c026a0800e3b07a59881b0203e3800bc04b650000a02d62400509aa24c002a0677780012080404500628c8072080005903488080c0080008b0220008058a2ba3001b010000590336f08132080035b286a7c8020769f24002808016eb000ccc801a071038001e08004eb00a88c8036037a20005a0b2424000a080099b6a1598809c0845c1900006080020a571c014a082c293000c58803008000df08001b70263a90054384680004c08002390107b8805a0802e390008f48048316bcc00140808b070003ac801e08006490913c080548d29980054,
  0x9c45c00900acd7c001811a4ec007a42c5f8004e08059f500e8c48088080823100edb4801a081177f0017d8806408000efa6bff0806c08001af0ab49880920801d4100106c819c08004ff004fec820a0800b9b026d788170080035b0610a8815c9f229000c408010af003888803c0c5d90007e194fc4008606fe08001808135070018c880cc096f20002a177a4c00280800713002a0c80240801d711810148054080539500e064802402f094003e08843801360822e850006fc816a080170918c218812011ff6805100800ae701b928801008000c101366880060800b1b09a7048030080083f0020ac8006100025f05ff70801ed1d09c00381c1d9400700800053064a7c802a356c1000180801f990076808024080091d001b18803c0809caf00054080303f87600012080092f3a2834802c080307d00083c80400802ba9029fdc803c0864bdd000174802c6b062400240800e6b0dbebc8024,
  0x352f4004208078070006e0803ad4cf940018841884007a07a25800b20d81a4023c0e73d4002e0803ec50095108026072cbc0042080c277000800804008001855ce380805cc8534800761465d4003e1271e003ac08479bf000078810e08044a100ddf4800e078010000409a510500001880180196f8002a080035500465c800e080428904fc28800c082f965000230801c5c6bc800681a8c78002a03fba40028040c14007e08000c11a902880cc450270000e0ba88c001e08001fd2be9588036027ecc004e08002a108002ef0126b1015408000fb0ae94881ee0801d990008a481440801c0901187c820e3163c800087225a8006c080059903926082940803929016058801c0b0a00000c0831279000348801402bac0000c08350710000f8808e080040f00ef9480320801c9902ff98803a04155c004e25087800840800a2103ed30802a,
  0x8025d909008880341a24a000080800d4f011350801c080035f579e8880060809f5300105c801e08039bb05d3308078080023b074be08092047374003008076690083848010080fe41001e6c806806ab8c040008247850000fc8480036f540096080002f08000c505400100600b8740005a080042d03b0c4805c085afe5000224800608000e50dd5d8800c360b500018080c853007e80802e080072700666c806e08013df001fb8803c08018c10019f0800c0800bb9001c58800c35c9e0002208001910126cc808408405610003fc800e2fc5480046080066517b23c801e080d3930052b0803008007f72125b0809802d2600042a3799c005a170db802d404530000440801fe10027288084083f28f000110827468af780116054b3c017e046da0001408024bb0300c8803a0800eed0136148018080538700de3c80560800b3f13f5388036080088300b78c806a248088004e0d944c002c23158c0048,
  0x8057af0031b48040082b89d0001ec84d002d404001024df740020081a0ad00128c80d808c11c008218f4e0039214c0cc00760cc510001209b969d00000c80149174c4002eb0aca8006e9ef4dc00060800b15195500803464d35800080976d2500002880461baf440050077b64000a0801f4b0062e8801e080017f017ebc800808000ef04bb6c800c08007570388c4801c080018508003730396b5007a08002f900a078801c25428000240841c8002c08017c90015a0802e0800af300f7d480500638b4020e190de8006c0800ae503c5d0800e03bf6c022608a4ae9000018850c51c190000a189594004e0800ed106dd40801aad3bcc000408029d7003bf4800c3efe8c001a2d2a58001e0802a8b000d0c808a0804451000518802a0831d8d0007e48052029970000c08005571bbec88072080f0a90000fc8074541c04002414ab2c001e,
  0x463234004c8cf5bc006e0802803051920810813e130003c0b6c7f900000880a01be11804fa2a5edc004c547314000c0800329555474801e080b567001ab880540800a97436bf0802c08a33cf0000b880900a74909000008808208eb0b7000054800c01e3e40044099be4001008017bf000ef480202a57ec0064080002f0cf60c80261a72c0003c4a3188002a0808df70004c48040080276b0138848044081ed9700038c80240809883000764809c0807c8b00084480c402108404080e1f5400c80800265017a4c8042084fe2b0002c080240801445000e08804c024360014a10307400aa04d5a8003008306cb000058802408034e10059f08022080321500ffe48006080b5df00018080b0080067f01d06080fc2d546800600857a270001a8802a1c5c8c003a08001df01f3e080240807d7500dc98803c3a3560000e06bdac0064080008306faec800e06aa600006,
  0x7f3e300006210b04000208000ad03fca0803c153128005298111400a80800c0703c30c80fc022ecc0006080026b009270818829e960037299d73c0082ad6148002a094d91f000024803208018a718e68080180800bcf001d50802e1195140056080232f0061a8801618b34c00bc0804c6703b45c813e080041b2335b882ac07c2b0008208004250333b48006081890d0000c0802a43533c001e2139f000300e25f0000c080123107fff8802c01d620004e0807b77000e8482bc0e2fbc01e24c037800a804e6b801de080172700e04c803608001610800511022c51000e08096d1001db4801608003f114d318801408003df0119e0801e083be9f00035c801c08080d7003c8480a4080247d0007dc804e0c89d8005808002e30588d8800615e64c0038401014000404bb4c005408039e5000f0c80a2080074f008e08818818f2f8000a01b8ac0038,
  0x3f33a800fc08005ad455b2082ae08009a9a0814c828013bce4000e08033ad02007880f0507938011839eaa80080080017b3a0b58801008000c701d7a880382f8d18001e022ba400121c03880094080006d0eb8c0819214b23c005005a7f400100f1aac0020080184d004ed4801c08000c50d4484800e08035a1012f38800a4eff3c0030080016f04ecb480262e316800228e5b1c005a080132d0097508048095a00029008003fd0056e080840804ea1000e4880ee0800c0b0133448068cc25dc04681bbdac004c0a935a900000c802008026690605a4801801b3f4009a080045d044760807219e294004808019a30c1f1480600b71ec00143adb6c00720971e29000020801264ef2c013c08041e7000b1c807808002930e063480b0041ccc004c8ee75c0030080492b02c634805c3ef774004608000f108001370897d9000808384650001e8807c,
  0x8017f30212cc802e08004eb004500804402ae0800940805dd3000c30817c0874aa10000288126080035f0599e4812008164750002a48082081b6eb00013880d2080004f2f43cc8012080011b062700802615a424002e080138713a0e880440218f000fa080eccf000504807e1061a000aa0803bc302a694804008064750007d48084866a0c009c0802f6f05ed94813a088a595000088817a1e64ac015a080238f00cc30802c08001c10599c8803a0803865004614800c0803d0d0245dc802a9ea768001408096e500c2908306026d9400d808c640f00002c801c05a4d400662fcf70001e02595c001a081e1f10000a08046080244d0134ac803e080074f0083f880a801baa8001c12399000200803f5f00b3b0802206090c004e080ce51001c50801247c034006c589524013803069c002a080e4230017108008100720001e04bc44001c081443b0000cc80320800b51001a7880b8,
  0x66b8a0000615410c0018060de40028589aac0030082c56700012c801e0d18080090080004f02f80884d46d3cb0002a21135c0012080003b071e08802012f488001208d2f8300001480ea0800209008a40801e053a8c002e0820e15000078803c0800d3f670110802c0f1348006a0b74bc005c053644015a08129c7002ad8801e080110501b57c801a1273a8005408030590a1300805a0b837c500000480d2080222b0072c8820808006cd00361880c0d2b478007a08080470009a4801208000df08001d30c9401001e103664000c03139c000a079968005c156fa000eec1422c01a6080535d00191880240807217002990800a21bcf4004805637c01400800101025b64801c2e66d400720ff8d000f0080116940983080720287ac0230081eb7d00188c819e08034ff0461b0801c080033d0061f8806c0804f9102c7c080206056800012,
  0x8009850ae43480be08000ad0ee7a080500805399001cc081260936edf00002c8132052f30000c0b8d38001008016e503c678800c02cc40003cb53218000808000e302739880b80233280012036f2400320808eab0008c081e00802089018b008570080050306b4a080065c02fc00341e81240030080019101a4e480548dd4c40024095937100000c800e0814e9d0003408010100002f5f8920800604d5d400380851c3100010480583a8ffc0048284ed400900800dfd025b3c80d2083917b000060805402fc2800488c36880098080060d029f08801c0800ec30087008020080039703cd40800c1b3ef801bc225a30009c0803a87003c08834606cc0c02180802f5100214c801601c110004e07f6bc00429a62900018200640000201d1640004ca06ec008c0850971000224803005dbbc01382ad60c01a20800b653fce288014,
  0x4e078000204cc2400360801543005638800c0805cc3000280808e72ad34008a0a2b70017410cf6800ba96354c02a008005ad00ea9c82de0c88b8006a080009505e07480121ad00000141a49c800181840780076067fd400aa080038f032ca8800c0b7130002e03ce6400b40801e6d191cf480200802c690006a480400801f4b0e7264803c081412b00162c8050cf337400d853ba24002a0832a950003b080c008210eb000310806008002091edd90800c082a331000058806c080074f017480802808003971a5ef0801e080289f003d2c80f208001c900bb10803a0803edb0005648086088b0e50000d0804098a270005a08001850f0f6c80b40806a37016a7c80481285a4049e2433d80186c19fec000602f4f0004202e1dc0092080044faa22888054205f40006008074ab003200800c9aae580076025f44004e0802d9d010e608002,
  0x8019b1000fe480ce02fa10023ecba39c010a03a1c00010046620000608006410102848026037b58000a080006105253c805c080139102902c800a08000e50542b88080080348b07fe2880540234400046080df6900195c812e08112370003f8805a080c731000184802406f28400401b3ad40042088b49f0000788018080603700286880920807aa500044c8112080161907ec6080306eb200037208005290174fc83b4080155f0640ec80420ab990000e08760f900004c8012080005906e0f08012080357b050534802417d674000608004fd07343880282e5f18002c08006df0051708006083bc8900006480540802ce900307c80ae145cc0002409e8839000008801e0c94bb5000004802408008dd001f7c800408013c309e07c80320802f6f0134d8804ea35f2c00460ca560001235fb74005c087a08d0000348012080363100cda0802208011e716485c8050052154000a6d40280030,
  0x80086900dd34802408225910002f48090080571300354c8026d4044000d008181b1000ba0815e2ecccc02041c41640094080156700431480780818d7500009c806e1b3a18004c3d40d0000c08012230b8c688338067b980024080f137001b808028080130d001d10801808003b300bd00800608007450d6164806808071e1009e8c80280b7fcc006808178c30002748066386fa8005808028810220f8800608020ab07758c800e08009e309fc20809ad8b8bc0056082cc1500008081060803901010b6c82060806053000428802a0bda9c0058087330900015c8002081f5410000a0800c0829875000358806408002bd00e580809279275400040800709004c8c80240b8014002a08006b9018768805acdc31400441cf47405e8bcb894000a09c888000229ba840012b5031000040ae978008c3da0f00028212d0000362dfdec001a0800851015460803a,
  0x80010d05000480560801367015088810e01d3ec0022037f38003e0809e2d00049c8076080003b04410081fa08001cf59098c819e579170016c1b3a9802d201ca2c00100803dc1001d4c801208003c71c5090806808000e309e2c0800603f1ac000c0802ff50074a480520800107080018504c3f900e4080031d0388b080cc0806fcb00022880721b717c002a0802bf3030660806e080d945000244802a3aef70004640116c00e408003d7003c3c81040800167080072700bfa500186949c400420362e0003c0804b1f000c58804e081fcc10001dc85820800f310cdc488022080032b0097148050081d8cf001384806408098f900a704802a080001d08000c7cf7ae900f00800d8d03d2a8806008000df280de88044021d60000481e2680062029e3c006c08018b3024fc4801608016e100339080866fd504000602712800be080001f08000530b598d00300808ce90002dc8006080310302c0708006080048b008d54801e0800bdd015a68802a,
  0x5c44400a003ff9c007e9f2b80003c0800c5b04675880020802ce3001a6c8094081c06f00012c80ae08b98000da2235340030154154002208000430786d886203f96f801de0b0a54002a071028001a0803c6b0321dc800a085a7bb00009080a408007377a8fe8800a03d92c000c080089b00360c804a08002dd450dd88136791a84000e495500001611aa2c0018080035f60a49480180801ddb0554dc8024058224003e74b490001c0312480002080017b00db7480720816c370000b08078080024b02a9a0803c0aa54fb0000088196080c83f006c8481560800d79001f5082be08000ad0a505483aa0e4c80001e053564004803143c001e044e28001c080077331eb4080424fd0ac002a08143270016f8803e08033eb0130f4801629a6c0005608022e5045c04806629ae3800460803653015bac801451cae400060d45e8000a,
  0x1c8e4002c08060ad00059c802a22402000581c12b00018274bc000c608024b5020ea4805a0800fb3596280802a080c0910024e480a2033b880060080392f001c98803208001f713b26c801608086a7006d98801402d5b0000c97640800422ee6a400520800083c337b080e60812f9b00056c802817de1c01880f0454000a0804b0b03771080360e682c00560234080058080af8b00172881045d6e60019c08001a5034f6880ec080959b00023080463e1e9400a8131ea4028a03cb200036061e14000608012fd00a0a8801608006c596d2b480020803aa5004a4880162973e4005606662001740c7b88024c050960010e0820fa50002bc801c0af86c00182d3654004e080023b00a5008030080051b2393a08092085c5cd0000ac809a3cb1180048080021d080040700778900140806c590176b080540a8938001208004eb6b1b548084,
  0x8021e510b97c8072dab9d80024122c30000a08075b501aa54805c082d9af0000c480a824f004001c05d2ac000e08043ed000700803a080a59d0044ac823c083b5cd000214835a4218a000220d5114005008005e70232dc8022037e18009808022e1000cf8801266510400100802a83001efc801a0812b99000f5080c0080178d0477b08084080074b0724d8809aa49814001e080080f010ae8801a1f643c00544866a401ae05cbe0000c364548004e025e84007aba4438001e080161b006374800a0802267003408801e0801d7b0507e4800202e508000a9fcf84002051487400242a7d44000a080274d0007f8801808018550020e8805608067cd001c8480be039120000c038d48000806bfa8004e12f1e4002a080230900269884a40d0040023a080c8110029848028082bf6900006c809c33ffe4000608286490004388036,
  0x275a6800c408006170069c0800e080676f00514c819c775a1c00b41a526c03ce08008ef032cd8804608002830144e4818026cacc002003b854002808eeeb300002480140f5c54007e08001071386e8805e0bdb7c002c08001f7007a8c803608049d3000a48807e08004096f77d480282e2bac001a0a742800b209e0c40078080071f020ab4817c08eacf700002c801c10a78400da3faab000420801a8900988481d2080006d08000b303bf89004ea587fc00180b60c4001408e16c0030080bc45000334808401de7c010608002bd75a4a083981a70b0002292baf4000c9f8184006e080014b0a52f88022081447f002f04807e080ce7d000618805402bb3000c2080890900133c8072080031300e7588060a2be88003408008513f2280812c0805989000708810223271c0042080014b060420815008003df314700800e08e4fc700002c80040834c370002048020,
  0x2735380012029b940022022bc0003c3220c800740823b150000a0801c08565af000108800e08016ed00424c801003e0ac0024046ddc001a080007f08000a7027791000c080033700657880880800065047058810a0bbdec006a08000438de820800808007450fdff0807002ffd0002a086df63000054800c7a586c00060801c27007698803e249c3405d008004a9018074823a080019902b9a881200802bf9002d68804808030bf0011a8803610ba0c0046039de00006080060d4ea50c805a08004c105f0a0803c66cd0800081d4158000a03c72c003c080187f000ad480060808047004d40802408004c7070ff8800208000651dfbc480100834681000114805008024fb001864802e04150800a861fed8005603085c006a08051a7004a2880600801b3b0045d880320801e2b00968c800a5b9d70001e0800f4f001d4c80621c3d50002208125db000f5480e403a584003e,
  0x80b98d007ab880ce0842ee30001b480a0081794b000c0c81ee0802a830006d080a00802089096030800c080914f003a988014080b989002ad0800c565d48014808db4d3000078805408001071a340080bc081474100014880644e9b40008a080094dc6ab2480c20bac28000a0802225000cfc804a080037702bd808006080d495001e74801c080143b00170480601257cc01a6080c1330023f0800a0fc15c024e05cf800360020140001e0840cbb00007480100800b9b32643c80e008002231ad23c800a080031d005bb080aa087f47100010c80360936b0002e081d8b50000fc800e1897d8001e100a14001810cff40046bf89e000b00800af10aa800807808c42790000708022080045d005b448060844aac0006b17200003c0a4c28005416f02000980801fb5028c3083ac0807b71000348800c0826e5700024080a8080017f036c9080b408004fd1217b882a80800b030076488030080025100a6d88018,
  0x8000d301cf3880480827e9900016880480800851103c08803806c6e800482e8038000a4e92c4002a2e4b50004808003714dbc20806e081c0490011148132080574d000e6081bc0430d8006008009a3003e08800a0800209016a94807218eb50001a841e94001c01ef24006e0800685008218809a0f54cc000c086eec001e0801e0b0b3ee0801e080024b03f98480300f5c64005c08bec0f00001c8276b9c6e00456085954006cd98fd4002808018c70f1d648044080044912e56c806c0c3a9c004c8c7e94004e0382f800060a86cc007202d7c8006c08004e100b310801808cf4001dc08027950027888012150d64000a065d30000c080037700ab18800e31949c00420801a6b185948803a08214b500006c80720804771003240806c08096cb00034880960833391000294803e080017500c2c082ee080510b00a40c801008003a90da364801e,
  0xba06000d40218c8002e080007f02646c80b6080290500ead0801c0800449283818839c0f174000607cb00001020800fd300237c80320803109009aa8800c01a180000c08095b1000e78800a080386f009f6c800808010390047a4801e0800c893636e880547435a0003609bf43300001c807254b4500060019c9000040267a8013e1641e40176071c6002700806dcd0020008016057bac008a08116510006c0814a08019cf025a34803e1821d0001808014cb005d80800406670800320508f4000c0800a990358cc801e08008dd00adc08076083716500045c804808003df00459c809e080042d00b82881c80816b410000e880a00829c9b0003a8804e4fbc3c003008a78c0032094464700002880660808d7100040c802e08005d5104e5082a008248f50004b080d201d7cc034208001eb02380880443adb4000240fcbc800180800f17022078802a08043af019814805e,
  0x8004eb0058608054080080500321880de0802dd3006b6c8598299274001e08edb71000030800c09fe88001a08008e92bd89c800c08cbfc00060800175012fe0805e08009595c62ec801e08024790007c8804408001c1080022304e7a10058b3679000362efaac002a0802e5700147081140800e2725d118806608006d993d6748026080334706c110809a080164f03d32c806203d078000608080bd00ce5c800a0b39b800aa0802a8b0017448034081887500012c80141f2c64001806b43400580809517005634800208000c5080011502d771012a08044a50036e481d60800b1100193081ba080089f5826fc816e100001108000c57af1c100180803455018390815e48ebdc000608b50bb000028806c5a6df0005a05d6ac004021594c01c8080204d05b704805c0800035042d2480b40937fb700001480a8064774001e097600005408032f901b62880060bac283000004807c5248d400060818e63001368804a080015b08002e306ab75000a,
  0x8006a3645ab08002080069d01c49c806a843078002a080115f01068c801201d2e000020800fa100922480a809e8a8b0000148034080214f00174c80841f4e2c000e3349c0016808005b3011110805e093703f00000c8012048030004e08004a32ada4c8054a4466c007a03a1f8002405cd50000a080151f00cb34806c080077900ab6c806008014e30089dc802c080b0690008b4817208014b7003078827801fa680022122f04006015c96c004ed04838000208000bf022b14800a0800f6b04c680803208015110b485c805e08030df02a2a0801e08013f3000b34808a081b66d0003f0813403b8a8000ac001d40134088959300005c80481cfd2c011a28a00800ee08000290e147480548d5bec0006025c38007a4d617c0052081631b000fc080122a1524007a144b18005401d18000903722e0002a08001df02c4048022080038b4dd2288074,
  0x491740064a876a4000e0a05795000008801c8572500056704c74002e080035f01b888801404066000100684c000cc328518005a04c77c003c080086903bab480a42ce7e4058608b866d000018806e1635ec001c080079d00bacc8018b7600c0006080002b08001a33a5d69000206dd54005a08054a90008e0808a0d744c000c0800449003ea4820403294401920257d80012080119b0146b4802e080154900811880420803d7500468c803c3785ac001808000fb0d1334801e08002d7018d2080120800b7b0122f4800c255cb40054081e39b00027c800c0804a89000bf4800208340630001a080a0045ae0002a030f5400061584c000c008000ef037bc080440809caf0032c8830c47d2e0004e08002d74e0d9c802e08011470042d8805a346cbc0012120d50004808002331e51c0806c0800727015e58801e0800ffd0e8be48006084974d0004208018,
  0x8147a1000240807208001cd00e64c8020083fa990001f4806c87e684002203f90000d8ad997003da0800f2918f27482e80a480400240a17f400540647fc001064872c00aa30a558001c0864d63000030804208027ef0598a48078080de7700570c800c0843ab10003fc801e376ab8004e04686c00d403e4a40064080016700efc4804432b01c00100800709107454804e0b29380012031164007a08018c1002000801003402000484b6810000c0412c8001a0806d7f001e5c804808028d5013dbc801822cd84002e4120080048080188500481881c208007d363059483260850ca50001a8802a3eb304010808a7ddd000034810c02c28c00e6b65b4000420800c25003004801805d25c00c40207e400a4082659900074c80a8080017b16781c819008009490032dc80026f0238001c49c7d0002a080201b0d377c8008,
  0x8003cb0c4e60805c08006b900240880640800de50058e080920804c7302aa9480ae080c20001c0804faf007e7880e4200000352cce0c11a03ad9401380800cfb63d82485100800409103524802c032aac000413ee64003802491c0094100002b05f2d48026080cf5f001a18806c080169f000b80800603adbc0054081458d001124801008003970243cc801a082737d000f2880121923a4000a0800aed19d940800e08b7b40010084a585000054800e0865993000038808a02a1ac01e4090d81b00002481b60824f0700006080805ff320002a036cbc00845d865c003a1bafb00020080005908000f102f591004006c690000e0801f67000cec82a608003e500db88806611a85c007e03f9a0005a081960f0024ac802208003f500901880121dbf1400082814bc005a080004708000c124970100100ff06000920e6a8c01b608001070672b080043c9408004e1037f40036,
  0x80848b00815c803a08024af003138802c08001150d2a40805e2f787c00ba0800ceb07041080860800859001f4c803c01c7fc0006080138b0adf80804e0800cb3007ccc80c408000a701842c8020081052f003a0c81201aa6d4034210ed2800280800409082428803208137e3000124800c14a5e400420800c1103482880b290e5740060080092501380c80fe14529801e6022a140006090565b000050800a080059504b5dc80660800b2304c470804e0867b0500021c800c0801b3705f46c80ba024ca8005a13f35c00a20801df90013b08036080139d00da64807208029a1014040801e0800f6b0065ac80420800e170a890080080803f37001c9080fa993b3402120804bb301677881200800841b14f1880180800679d2e33880360801a51001dfc80060420b0002e08001af02880c80020a597000161fb7d40006082707d0007f880360c34140054080107b0a80548020c2365c000a080ad5f0096f08048,
  0x49938000eac000c001608002b302a3f08012ac629c0042089718004a0874e40028080236b008eec802a080af5d006630801ea3974c004e0819f51000fd8802ccda7e0004c714948000608016b5006594804a392848002413156000e20272040066080d4270061508038029a20000405257800fc080009505c46081f2084d6fb0000fc866608006b9019d708002065dd400ba08001d3013a18807807aa68000aa8a77c0032047f500006080024b08002f504a65d000a72d59000260800d01022364800a1af43000121a4dd400b60800d8d006f80808a06474400220803581000a3880265f9ddc000a0806bdb00b538801e023bec001e08047cb0017d0802003307000305413f0001e0803145000bec802e90a15800140987500024080377f01a99880180224d800100f00d80008071428001e,
  0x8059d100478c8004080015d00ca8c802a0800089080017501e07900180804f6d00067880ba0801feb023c1c803e081bfd3000d78801e080215f01d03c8010aba014003208008210196a880840800e4b06b6c080ac0800bcf0b0418802a0800f0d0a7b74805a080160f065b2081ac074c3801e612f2fc01e00247cc005a0479f801969c4194023008ab3490000348010080062316d76c800c0818ac7000144801e08015250032b8801a08003cb0082cc801008003fd00e70c80300ab769b00000c809c0b40cc00680f20b40094080d82f00387c8012080159b19f2c0802a08002d700873c80180803c290293ac801a09839e3000028801e02af1c008e08030a903bcd080023ccf34048c08017231cb1ac800a08002cf53f580803c7fcde800060808c4700caec80f0d6b894004e080042d00408080060800a311f8da4803208e383d000010805e08005e706fdbc8080148624023a0800df32db72080720313dc004e080856d000b208034,
  0x8093970019bc8168030aa4000c080861700f6fc808c19849c00e208001f700bb088168080004303af988014080013d015e50800c99c1a800060803aeb0031648006080038b0168408060487880000a388d94000c08014bd00e3f4807a0812a4f00292080422f85dc0136080002f08000ef0a311104fe3414fc0042054cf0004e072d14003c0801bd9004b84802038b7a4010c039a74001aa39cf0003c080b88500716880280801ca501d2f8802c0804e5f001e70801c1eacf8003258b0c4001636d6c80014066a400012080eb3f005bf48034094041d00000c806208005db003e30801e084bceb0002bc8048095be40048082da0300009480604c598c023e080015d024678802608001cd080021d07fe5d003008001b700d034803a0801a7d000a6880b008001df1e6758827c083a6850000a08094082d48b00049883080800ed5002018808a08006f700207480280dcbb4001e0800347371d788002,
  0x548e74000e0800ef9001be8800a080021d2723f4809e0800bdd0ed32880280800611009ee8802c02ba30005e08d1e6700005480180805b4b0014f48038080035504714c80be06289800420644340026027e68005a080018d08003fb01e32d008a0215c003780865f170001f083f608148ff00050c800c09830c000a08022db040ea8810a080c01900805c80340802849014de4801e0800b15115680805c03b708003c0800419055310801c076a580096088fd35000084807e0a80900006c69f54000e0806b0501847880060801ad70f979c80640802383007854804a08002230090e08046080add5004cd480540f84540024075f3c002a080078b08a7508048080123701c800801208007e10b4e4c800808339130003c4803408001510681b481860800871726708823c02c860001008094000a208013670a959c802a0802e0d000648802a080dcbd002e8c806e0845fd10000b880122192cc00b2080175d01bf3080a2,
  0x52fa400060d1ad800140800053453670807008028670080108114080031d0da718805c0800d2b00299080700b11b0004808040b10386a08008084230003a17b8e401740c6abc002a0818c23000120806808000b5014530801e080011b08563c81060800b7b2c9c2882a608006cd6e72f483020803605003148802a083501d0000dc80160800bc32ee0a8801e33d94400620800fb54f3c888040081e535000198803008004ff2cc9e8803808001a5080059301068900040874e31000060808001ca20001e09f733900001480ee0801efd001728805a023fc4001e08009d9018e58801a080007f0d750c805a1a1eb0007855700000120800e590057a480be1079a0002a0818a2b00117c8042169ab80032a83d24001208009eb04090080a2080017b02ffbc82b608093b300039080ec6cc6b8026e08005937c3a7c807e0d8c60003871819001de030a74003e080017b05d4e8807c0800a57001b00801e,
  0x606c0008c02a7b8002808108df000228803c08006fb0070e080201284e0004c0801c2d059cb8807a19f44401f208056230108b0801e184a5c000a0230a0024605e17c00081c820c0004562404001e03e280004e08000c1bd786c800208002a109422080120800971001e7c80060873ebb0000d080460a39d2900000c80f60800853085068800e0811eab001c64802208000ad07d748811007b53800f008004932e229883e208007cf002d0c808607d468002a08e7da300001c805e080035b005e08802a08007eb103ac480300802fd1009bc480860801f7b000808812c302c60015c0a67480058a946b8001443a4d00004080220f00b5c8803c0ba9900032909394000605dd6000245f1a2800240800eb901405080160800cf1029e5c80260800abd002c3880e80805029000798802404af40003e080b111002b0c80160800fbb00880880141b04d00016,
  0x82b795000c008246080033b00b30480da1c45c000940a9128010e0807d77002e2c810846dd0c00aa0eb2e800240803a1301dfb0805408062d5001288803c0810c4b001f1080420800d551866a480c00ce8ac00120800f5304cbf8813608025f900102c8002ad97b800280586980024080014b01f08080140a6fe8000602bf7c00240869ca700017c800c0800c2f0126dc8016080031d0615c0806e080148d0aec8c8018082af6b00010c806008216230003c4801208002398631d0803c6350f800fc080102b20b96080a608000c11ac55c8288080043f4a457c8018ce156400020801d5d007ed0804c080109d03928880f203f01c01b40804c2d0017648270080153d2178b4807e080064d0064b0803808009d90018a0802408060230016a8804e3a3f1c002865e434001e0800dd353e7708054afa5680056ae44a40006810ef00012357494003c081bfe300190c808a080022d0105e08070,
  0x80b07b000cc48088080011b4cdebc80060800281014460803c081219300043880cc0994b001ac3e724801d8038a4800180828e770001c8800608009a301c734801a080146f01b8c8800c03fa40004e5fcc240096080501b005a28800a08004c71a043c801477a77c00be08002ab468840810408238eb000398800c0803e1d000b20803023bcc0005809b1f0003601d52c001e0802f0b00f4c8800627ce3400144b9f8c000c0800a97195f8c80120804d2f0365f88160080078d0425b885a208004b1016694808208000df02685081f408008ef00500880580c5238001424e690001e08002f9007c2480346fcccc005c08003c75d0eec800a08001eb01fd40804478d7a80030c9a658000a0801b650d875c80c82d5e4c003a080028718a44080060800059028f7480ae0800427073128800208030d100544c80124554d000240819fab0000888060080703300d59880b20837ead00006c8162,
  0x802659006624809c2d0dec00142405b4003c0316f4001c097505d000024801e08007ed00daa080120805eaf0003fc804a937868001c08000f117eb30807e080309500854480360800989002d18808a0803bd1050d0c80621d3ff00034036df800148855e0001632082c00c6b4a938003c080247f02517081c206fc0c013e03f450040a081d82700032c80602c34dc001e0802af109bce0812c0800137078508802e080bd610032f4801e28cf50001408001258f4308800a59607c004a8345e000b47763d8009608005ab00335c80540803bd704fc248012080038f045880803c0800301484478800408001850b8e008026040b44001251bad0007009a8f0003c0e9e9800420801c3300ac14805a0800c89007b008060080004f96cb408036080631d001ecc81380848ad300003c814c59d3ec017e0801afb000f3081c84d2ec0004a7675340018,
  0x4549000d20831f370001e4805a080013903f47880820800119096eac8042d0563000320a30cc004e03bb7000c60800f954419d48082080003b042cc080020800c5b222cdc80dc82dc7c03b6080c3ad0062a881fc02256001ca0801d35002584802858bcfc00020800337014fc88048080623b021d7880700815faf0005b880ba08256c700012c803208020b109871080220793d40030080008b02ce74800c027bf40054d035b400060800313028e00809e043e1c0006d324b80016b0ce440062080180708c788809a08016ed01260c800c09183c001a0800943560978801804cef80028080b051001b1880083636b8003a0801ca518de548050080079f0028b480042281ec00600800eed0e54ac80a8027834018808003df01474480c008076550004b4843816add401b60470e000ac08011d706649880d4080136d0075a0806419eb58000e0831e0b00047c8028,
  0x800191009e0880520c17dc001816554c001208105f10039c0801e08002d70a8d4480200b700400220803c6b025e008060730a4000f646a8d40026080531d0008188046082aa6f0000548036080038b08005930043b100ba08044bf00057c800c080946d0056f4800e080006b05ebb880102cb48801a63886fc00c40e538c00720800f6b032070803c08001b108001b70102a9007a25bd64006c08012370111a480601b5ee400a6080021d006b40800808025b10173b081f20800a210440d4804608000bf3fe1c080180819e77000990803c0312d8008a2a51e4033208000b301e460801e080102b0015f48016080193101b9a88030080007103ed7880321411e4001208eaf0005a06eb94041408bfe5d00007c80d00967bc00181022340006a11eb8003208004cf00f9c4800c080260500e3a480421ff028000402937000240fa72800068de88c002408001070bd54c8062,
  0x80052f0108f480e20241800012081cc03000a7480560803145000e308030041510013202153c000a080005908000f10f30794078029e08004808009f700d368801802da98004e080431f02fe4480d80ae66c0038080011905b154834e08005c903dbd0802a18262403460815ae1002fd0802a0800af109d37480120812f490035e8800c080748900036080b08e070001000800043080010d041d01017c0348f8005e0800a3995a78c800208002cf01b2d88040080013711ad088018190b48000e08003979b85f4804608e110003e044974004e080015102c428801c204ae000204a2a60002a4477cc000a08003476bc4a881f408060ad0152f0818c080009734032880fc2e3900000609db04000403948c0012516378004e0828313000984802a081937b0009d8803e08002e70289dc8076452e50000c067488010a0870a150001e480ae0800119017578833608001bb631acc8162,
  0x800fd3084150800608063f50003e4803202e30000300197e00150080067f20e00083a65f6304029005d7cc009002da84000c080094d01574c80be6911a00014080334100b138800408000b301b390800c080008308002a508e1e9003c02ce20002a3b6664000c703df40096080364f0017b8801a060d9c012a08006bb62c4008006057e1c00302baf94006e8c3a3800486295e800220800757003e648036029a78000c08000ef0cbee08080a27360003a080a59700d764808a40a95800de08032590232bc803048b79c007408001f7037994812a080062f0dd280806c08056e70145c8803208004630139ac80700d5dec029c24942401680800c9511bad4828c080b76d00390c802a080493d00df50800e030d84002a0801b3b1b0f80802a085b1c300007c800608000895b2fa0802408011ab0a17b880104060c800200802ea3002ab88046d3911c00d4,
  0x8006fd182cb880f80244b801fc080009519b360c558aee130000c6d279800a4080121f001210803017a5f00024080243d000aa8809a03bb740008604c94005491106c002e0801f1b09c7208026140684002a080006d10f400801c0802cef0b9ec8801834b7680078c46a2800380818e7d00216880222818a400200267ac001826db5c001e05df5800900808c8900030880d208024d90016b4803a0d1f10000e080124100111480b41938dc019871eccc001e080108500116086f6079eac000a08001f700756080b40817e57000df880300851d75000318802653744c000a08064490008e8802a085659100006c80660945a95000018804e060a74003c0800b93026514803e0800e27007228800408000350800137ab38410014c3cf28001608021b50111fc802a4b07c800120dbf9c00300a864ef00000c80320c80b00052080025741eca4804e,
  0x805aa1003144801e292dd0008c081cb9b0001d88052223314005c081a4ad00023c8034063714001e08090070094c8801a0800359018c7c800c080071300448c80d0b6745c002037e79c01140846eb900038c803c0802209003544800a1f70b80092080116906b86c801c8677a400621ccc58003c1859200046553674008c08039af062534835a08011150079788040080de19002298800808044fb01c408802801d8f8006608004c70038c48096080895101359080080227e00064c2620800203991b800300424280004080e87500549080b00800ce500a87080667d79ac0052041b20000e696e0c00d6080018d6c87d880080800737126f88801c08005b301371080201a603000161c430400240edd2c000e085c0db00008080e8173850001808000290ec88080d2080dbcb000cb4801e08005cf013260800608273a90001ec805602c0d80130,
  0x8dda5f000038806c0800095080021d06e3c1006408006fb4dacd880f04b2c88000208027b302cd5c804608006bb0033788042080023900a944810a360eb0009c080003d08003131ae2f9002821f4f8005a028c44002c080105127814c80b21a7a08006e0939c3d00001c8330081077d0004dc805e08009550d3500809634d7cc00080222f4004ea8bde80004080011b01f3e080120c04a4006e082460002208321c50000e48026080016162dad081cc0800ffd3c2d48829a3bdfcc000c09de540018947ff400440801d9905105c80480810753002884809007d15c00420953c0000608009e3003bec801e061af8000408002ab2ef65080300541b000120808ef7007e5480a802b404010e029e800500080236b0285808004019cc800140522d000300803659009a1080d008d1689000030802a0806a8701ff2c804e4e82e0003e080023b02a3dc80040800dfd2204c48018,
  0x82d3eb0003848012b9af30001808007c90103808024ba5088007e01977c001207174800480801f99000eb88024062ac0004e4b1f140054080006d080023306bafd001224e11800a4086f2ef000070837808032a7000860808808000491521f080183d7d60001e044ae4007e080015d16f60880920800ffb011a5c800408015250ed48c8020055c1c00300803fd300284c8154058e2400187f4ea4003c080538302d7d48012080909d00106880d41396c0008e1c3fd4017c9545a4009031dc5c000429d99c0002b588000064092b95d00001880360800a63004224805c080541900042480660801a2f00a3d880e40800e6b002080803497bac800303bb2a80054baa470020c0816b490022e88220168df8001ed7d324000208167390008f8803a08016f7003c6c80740801145001cdc803404421400ea080233303f1e081d0ba76c00054,
  0x9fe20011204c04400680af25c012419eccc02c60942d5d0000288436080224b001c1480600803bc30374dc80bc07d8dc00422a7f3000ac092ce800023b79bc00820945207000030800c02ecc80038081a50f0001188004083f6c7000300802c02498800281e5688000c08001510b07c0803c08000e912d518800856aff8000c06e1e0001c0802291068bf880020816bf100238c8012080146f07f3c0801008002810073e0812208003a9041ecc815c06e56c027678f368035a05a3ac012c046064009008005e73084f480040804a5d005094802a0800bb91198b080080800137047020802e0818955000a5c803c080114700324c804208015c1001ba8800808037a9005ff88010032568000810011800160d3fd4001208000fb0263e8800608012b50451448050268cdc003c0a7c5c008eac6548000c2c6a600042046f2c0084,
  0x80138b00745080100d1c10001459538800181b998800700bf71800a410859000160d5bc400b6080ca390090b8800a08004690056c4806e08018d7118888803a0a143c008008236ad000c74804001b5340032082ef75000710849e08620dd00005c80be4abd2800260801b91002b3c800a0800ddb0010c8803c0e02800008080aa57000190809a08007e1008b14839e080872b004100802a080ed2f002ccc801c08002f5021084801e080bf390044e88026503794005e25b4b000240304680096c4d814005c080121f03b3e480160eff5800600236e80014081b515001610800c18deb8009a080134900b184801a08002b3041f50801c0802d4308af1880200345f8003402697000127ffc7400020241d8002853533800240800089026670807a0a416400a80801bf70a09ac80780804a03000364806401c194004a18b2400030,
  0x1bf2380034b33ac0003e084f2f5000074803a0803fe9027c3080080800409008fc0803c08032c9000cf880640806f1f008e80802c44df38000608008f551e5dc80400a0b3c00320531c805b2331124000a4a3dc00038080246700349080d203acc400f60865cff00004080ee754b2400320800097036080800a08001cfcf651c80c010389c00420800b1505f208801808006cd07ef48801a3ca3fc006460246c000803f0dc00fa3624d800a40800eb1002c30801c0c7218001804eb2800140802f090161e080460800ffd007eb480ec35942c007008006fd007674805613c250002a28f58c002a0802c0f00f808802e03a8840078035b5c001802792402a04908fc020c080024119e97480240838c03000164807e080006b24e2d08004080af090001f8807e080015d02d384801e080008b29bad0803c08060bb0125e882a81ab0a8000c,
  0x80899b009e28800c08005c9208aa0805c081afcf000308800a03b42401f208018b9086b5083902608500384363528004408000350445c08004053838000e08079b10090a480360481900016080009d017b44807208005d10026a0801a0c5fb400580af9bc006608008f50081308024890328000e08ddf3300002c80ba063808003c04402000120e130400061bfc50002801f56000500870e53000080803c020cc8000410560000060801d4b00681c812817c6a400d6080028708002a10104b9002c081c9f70002e0806095e2e0074208880c01202f57c4005a0800061131988802c041d10002208016bd00240c800e08026290028d0800c13b238004602f67c005607f120002a04c8bc0030080061702b21480360800a6f00a9408004080052f020b0880020804f3f0056a48082080044f25deb08018cdad0000380bd79000b4,
  0x16c90c001c0800af100321c803608403d90000608024270d380092080603700380c81840806ac9001b3c8038080051b00b29c849c080259d02c52c8212125720002408003135f53d880180806929000298803c19373000349bae8800d239e61c0036410f88004e38658c005a05b638009808043ed0005188010031b78002c0807907000340800a579c9c004e387ab000485dd38000560ac06c000a08001af061bc080e41b5988003e01ab94006608007ed020f9080342085a8006c0800665013d10803ca613b800200804e530039388078083bfb300038880780d0e680274080158f01e9f080e4083e3bf00034882240ae3a002dc0854067000208802a01ae24004e023c08000c080637d0002e080060248fc00100225840032200650001801d1e000a00dcf2000200800e355bcca0805e08002a50801b48036,
  0x8000290c23d08096080460103620483720869bf50000608300080001d08001010b892100540804c990018488096080064100cc0c800e83d6d00018088a80004c6a672800560802a8301865c806408004a90117cc8042080020b018510803c10bdc8004e0803701024804800e08ac10300004080300816df30028a0800a01971c000808001b10982fc80600801a2f0019e480303d09e400ba081a02f000188807222ae94007829b2dc00165b5d98000618ebec00862fabb0007e080443b001054814a0800823055f0080300800dc900152080104ebe8000ba0803a1500119480200800a8b02347c80468229c000aa0802ec1005e94839ada24e801b80654e8004e0802bf901aca480280425ac0030109a64004e08391c10004e0800201bb84003001ed1c0034086dd9f0000b4800e047858000a08007ed8fb6d480621377a00010080161b00c780801e4631040020,
  0x80312d02105c80a006e85c002c10000971e6404801205afb000700800a81005310812608088cf000c8480e6a21328021c08004c100c64082460804d33001e8c818402b554001408185690007b4801641f20800ae0258fc00240800097026a8480fe122008001208000fb1ab93c8028080001337b8dc801e08a20d300001880140967f3500002080480789d000543751a8002e0affbc00b40808ebd0018e4801e08009fd0017888026080064703cdc480d053e47c004a139bc8001006b6e800780800a670047b8815c8f32e00020749aa001f808005d504631080d80809a55001400841427761800a60800e173a2b0480484901ac00062624d00006080034700e994802c080072705d044803c05fac4000a693f000002879fec004e12c260004008001330237608002248b6c00b402b9fc007c01d55c003608465f70001508030,
  0x80a29500129c801a0800dd5303130801c080085101b768800e0807885005a1c804e02b52001ae08057230002948066080010708001a314563900200802ae3008068801e0804337001994801206293800ee0803f410016bc809608018370f20d0802ca222e8026a08001fd0b64348120080069dcf7f9c8012089df4f00004081141aca08001c08001af096720804208210eb00015c8020080d6bd0003d4809a0805cbd00478880360747cc0024080041908bd6480440804f6300ec44804c08000e304af94809c080028d02643c808c080b39b009dfc8058082e19b00026480f6080d74d007248823008e0e800ac08000e308000e50568b100180800481259440800616379400a84d5d1c000c0800a97002274806808013eb00b23c8040446d9c01c208116ab0002b881f8080281f000768807e04fe3c000e061870006408001d308002ab0103c90096228e94004408007f7002b848012080ab070002b0807202342c003a080079d0156a880149c17b000d2,
  0x867db800340d779000429ff72c00147be2c4003c64693c00340814dbf00045c804e08115070005288012063e94004808002f903e5448044975cc404620803941001a68803601a7f400241d8274003a08016190a6bc0800c08006cd0acff8801e081ba8700102c802a058ba8003c0262200026080217300b48c82ac080061770814c803a088f4e5000048812e392b94005408004ff1e03ec8004613d64001a023a880004080008b0800185025a410030080152b170ca0803e01c2d40034021144002c099c7c002e09d03800ba038acc0080c7b4dc01ba1ed7a000080800d4f04f8b080109d2a50008a0a9944012c080025701995c86ce0d6dd800302c0dc8000608002bd0800397011e9d002a080a4c5002378801e0cfb84001c080c595006384801a440bc0002261d0c4000c0812f5b004344801208027d10015c0807e,
  0x96c1bc0006210dc800600800151857a7880020b69ec006a4932900018080032b004620805c0c525800942007c000b60800b570069d480120800aa9004570802a08040f900a05480dc0805bfd00588c801208000b322848080a8d81530004873dd60001e080399100de3c800808906c002a8a2b0000300802a250035208004080543b005bf88042080214004e080016faeef28804208027370dab4480380813747000d3481440800293032f84804c080595700fdd48644a6871c00125cd808003408056b100063080066d3314001472374c0030080227300218c80dc0807115001a64800601b2580018081c97f0001f8800c0b031000140b7a4800160800a631a6a84807831d73c0012080241900bfb8802a01c4f4005a0804e79002640806603656400d808019ed00380480e46eb314001a080649f00dd98801248bfcc000c01a884008a,
  0x80108500a34480ec0819621000eec803c09750400de0802033067e70810208036f700493481128d8478004a07db94000a0825379000a208006080027763561c8006080036d004c68802606fb540018085c72b00004c809c0803e29005b0c80781a006c01c24e482004c80804d810009d0800a080bdbb00041480263a8950002209d2cc008cc0aaec0076098d8f10000188006080133704a28c803825270c003a08046df000af8808409fc30000607d94c000803f4cc0046089e7a30000d8802408002f51407c080240801d4b0dac28804808000e31cd8c880d40800a7f6712c080e4080049d23d02880f60826e3d000bec8048432164071a0806343000ce88004080266500abc0800814c210003c0386a8001e0800e5d152bc4806408053150004748018080049d00345c80122c18a000122bdbbc005456f66400067b3e28006606bf34000808000e51d7824801c,
  0x800139127218805056fc3800342e6c2000120920ac000608013910063908032084d71900007c810048273c03cec5377001ec0800e170025a8800a06bb5c0012116ee00018094a100024080283d00a188807a080979300067c8028165e0400c00800107021c6c80bc027ca40052080112d009dc8801a082123300077c800c0b4e9c001804bbb40022080b3a5006ca8803208156bb00019480428b0c6000060338740082080065515d29080860c715dd000004800408253570002f480380221e4024aa9e6d80516082babd00006c81aa08001eb00aa88801a080007f05768c808a089ea73000070800a0e46cc002a0d219800260801541000cac801608000a3122250801e02c2d400fe03296800640823c83000390801a08068d10010ac80060800de700dd908004051be80056049214004e08003f5092fc0801e23456c0078548aec004c,
  0x90d8f80478c0e4a8010a097434300002c802408362650000448088199a4c0044081f4cb0004848052a13970000801d4e0002805fa3000020800265080050901488500283a0df40002289298004c20fe20004208001f7080025101e8f5004236de18002a59bee40012080003b041be080c008048e50037e0808a080001f080009d116995001e1914f00050080007102e3108028080a8970001e080b6033f34006c0b863c0036080059f1ab6d08006052f1c004e1641980018314b7800280801999018a98803c0229500044080013d0800427039e6902ca08dddc035a08006df3fde80800a08072430002f480120804ed7009ee8800c186cf0000c5709a8009002b5180086363b9c02140800d2b00d0bc803808003b3080060d00940d002808010b12588ac80081dd71c001e436078003c08025f7000940800a0802d49007e84805c080645d003dcc8028080014b01b4a480de,
  0x15fb20000610558c000a0803127000e40807e08015d7082974801202b92000140801a51003658803c042980002e0800a3d0016d4801801d88c007a15d10000580801db30120f08020d9fa3002380802c2f007b608234021df80044072470001202acf4000408034e1001fec80aa07ef70000c0801549003d48801c088b20d000060807808244630006f08078382500007403c23800288db4d8009c24fcf0002c0b0948001003de18004262befc03ec0e99ec010008028d50b0c34800ebcb660005e0a0f2c007208001cf2f16008044080e0f30013d880f001b2380028080130d007788802a0e7804003044021400480863265000024801479f0c4003008048f70081ec804805bd54002408001a500ee1c808401a6e400220802479000af88006068574003e04e310002e3b74bc015e,
  0x8a40a700008c801e4b21e80054155050003a2222c400de08007570141c080440800eed007f188132336bbc02700807beb001c4c8016080ebd5000c7880065f5d3400900800595081e94809e3adaa000281654b000020803ea103c8bc803c08002d703acac806041bc3400525c7990000c080630d000d3880600800463004308812607fd4c006cc0845404080800ef93c5934806e0ca1c80012d4cb9c0046089a591000048800208005f30452bc80360680f80016911d24005a080019104cd8880542645a00006080cdfd000fb48032074450001c0367f8024608003050061bc815c0800d2d01aa0c80860bea4800241d7260000c0800397027358803a11291400b60802fb304da58808203e184005008000470800059114d4d005403061c04840802ddf00198c800c094f8cd000024805604acb000521d50ec001408029c3001b448012,
  0x800a6301459c80844e201401b0080652f00070c803407625400120804787002748802a08214cd00107480720800d1f023a90803c08002bd00517883260230cc00540ab39400242f3c0c001004fac4000c0802e1f01a55c800202a0e000280809f95008af0804401b478003a0800b15015c0c811c08312470000ec80460a60500038ce612000cc080017f01f9588064080060d0186c080c60803b89000a2c80fc02dabc0036020b50003808277250003a0805407331801000557e8022e08002a1b7afec80260826d29000730801e082101d000104803a080013300d9e080c2083162500007480a60804e2b002d30803e080553d0004248048080d5770004f4800a468810003e04b52400d617d6d8017c0800cb5001a508010080133736ecd0803c0800647002ce8802c364ba000f401b7c8006e77c6d4001013d2a400840abd74000e080120d013d188042,
  0x8007559b8600800c080371b00057880121fb25c00280288cc001a0800595006740801ca6f0f80098615cb8004008004bd2f2248803c080aa15000a20802a08001150506f4800e08161050000b08094ae60a8008a080017b16443c8062080037100485080fa080205103705c80501ff5bc015a08004c1047868812207f894013e5f09f8001c2d04b000440805347014db880060bc704007c0801f0f0015fc80d80805e070050c48012080311900a8f081d4345918000209361c00b2080188f01554080480cedf0001a0808587000214816c0802c8700d1ac811605e1c801560801a21004214800a0d18c8006c0800b9b099a2080ccbce4580150363648017608846350000c480181e3bbc001005988c001e2941b00080038110004e08000c70913fc801818cefc00f40c5214022202ed580054083efa100009080860801c8d0009ac8024,
  0x80003d08001f306e065005403801c002c0811ba90006d480dc08145d9000414802408009c7037df480300839ab10000e4801e080006b1aa078806608001cfb4d1ac80084bf3f400660804d9b0021a0808a080004704790c80f0082d7bd00077c82e008005b30e3424807a08030fd002558819008581800987c0cd800640800833cc88e080d2358a1c001e08002d7066fc080c60811db5000b048008080457d00f614800c023e9c00900c8c7400280d3d6400240804451000744802a080003508001330fb281001a0d3fb4007c080269f02c16c806008d9507000054802008074e7001234804601c548002a0800125047c94801e080151101ba9880b6080065b006a0c80420819c8d0001b8803408009430061e0827e02464403f60f2d58031c246e40001e0804be3002bd480fc0a56ff900000c801213b8e8001e08012413d2ffc8026bde620006408006170dce788042062dfc001408098f90102f480280838f510002ac800e,
  0x8006410469388014189d9000280800a85007440802a2285c40024a7e32c0050080075118863c80422f6e00004e086f1bb0000348010082282900096c803c08001dfa7d87c810a08128ff0033e880122b8d940006085a26f0000e880060807d1b00208c8094080042d20e62c841001f37c02fe08006b906bda881740807d75003b10802c080044f0b31e8803c0803143000e80806a090114008c08357ef000604800a08001bb763680806801c4f0003a03c204000c48a3a40038080080f42ad74808a0843cf30000e080100801e3d044b8080260a315400a20801169000fd0803604349c0022080041b00ef4080320803e2f000ebc804c093d39500000c80480a242c006e08037c9003548819085d83802a63ac464046a56bda8003449827000204155d0000aaaefa4006263e138006c05fbc0001608009d9013d1c80442d4ab4002a08008c30efa88800a,
  0x1cf1680028101ce800060800071089f1c804808008a50318b480326d7a2800300832c0500075880be149484003208004450a13d8838e08000670800191034045000c0809f610002648026085b93d00011880c018c6e800060bd6e35000004800448d524000c082255500006c8036474540004807ca1000020805cdd0005ec80120800dc735eeb880a0080ede300070881d009c22e70000088022080f22300188480c80800b890063dc818c06c76c0010038d9c00aebe68c000388973d0000416fa2800380800883178b58804605eefc014008259cd0003d483a008028f708a744800c538b6c00a208004450034b080080800c5b2c5f60801601f254002ac4a160001e087613b000054805008000591956bc803c55ef5c00220807159000d3880b0454418004235c3d400a8022e1c003c080055d2a8cfc80363472d003041010b80006080b6e300030c80d2,
  0x82b0f1000064804e0801655004eb88054080a2f70014b0800ab128a4004204d02800c23f4d2c002a08000e902e10080a0080089b005c4080e008004fd004c008054363598016e08000e308002dd069275013c628d64009e0802813006538806aa878e400aa080ac370011e0800401c608006606f30c000808025d90104a48030382f8400160800463005fd080380800f290269c080de0800a6300233c82460805d0b026f18801608000e3017ba480260811435000200804c096b073000018805408026d50513c0806e0931dbf00001c80580a0dac007a08004e107bec081e606b14c017e98f32801d40851b7d000030803806e920007608023950022bc800805dd54000a080727f0002d0808c37868800361cd44c0028055ee40032083b5d900024880060929d3300001480160801ba7021720808a080346908ad2c807232d288036e03a30c004205adb8000608000fb08eccc814a,
  0x80a0f100524c80160804ded037668807a080017f0507ac8076211308003c04614000320806ff1003f34801e02b660008a045dfc01061f6080006691356c0128022e7c005a0803a79000e308052025cec00020801f49000728803019b9c800fa0800d0300873c80a40812d6f00089c8120356e6c028808009e3006acc8004657414004a08081c700f580806a4babe4001e080015100ce10801408002a5038548806c08033b9020570802e0801ae3000bac803202aa10005e0801da5001dac806c081aa730000b480860800853006c10805412bcf8011e08deac003809147bd000014801608016cf0da1f080a8080028303cb408014037e38004e1227740310080040f76725c804208008e9005bc880203ada6800b8021ee8009c08041ef02a03083a2080010103906c803003b97c003c080026b017d6c804a0802cff0007c08048080326b008470803c4c5b780042,
  0x80abd30039ac80520d9e1800fc30cc0000b008124cf0014e08024b52008001008000891b58c8808408350e70001b0802a676c8c005a9a43580068080079f097378818c01f640019808378cb00035082040803509080f7882140800dc900276080140802753004678803c058ac0003408072a30006d880d8035178001408000d308001a5017e010024116e1800040804f6d0006f08048107160002c0b28280022081e4310009b4802a0800097080014b168ff1002ad25ea40030085351900003c802a0800fa100af08808a080059f046e9c8002d775f0003408000f11b0588803008010e700541882fa54407401027fdf70001a087888f000184803408000a70800251091f150002080085152ea30803c18d658006c1fcde000720801ba7037f6c803c0204340406065598022208002e7011bd480200805213008e34806c08014e3005fb4800c0804b1f0007ac8028c5589c00060800bcb079fc88032,
  0x227b3c005a044b4800642a1e60008c0800a3d0016d8807c82413000420b5f1400380801d5d06b39c80780801a7b04fdd480ee0d8510001e08051a1002acc820496fe1c03a803cf0c00ae083b7bf00012081440801e7119a4a88032645e0c003c0800ed5607144801e080144d00a240802408002e7071ed8805207667400982a11e4007e65bef8008247db040002080276d0e5e208028066f300090080394d0463b080e67390940004020424000208004a9218ba8801808028970e4d888024070120009603320c022e08025070037588054aa5450001c08001074c9578803c080024b08004bd01ba8100b6db4db402e60800b15031458803808018b90051b8801c860160001a08864b9000034801e080671f004df08028080025704faa080441302f8001c08004450268e0808408066eb00181880200812931003e48801e080686b0033ec80b409a53400cc,
  0x17bca4001408069f700c63480700802cad010674802004c76c00360a2e30002e75fdd4001a08079f70006408016084096f00027c80240803e1d006bac80360800e712cb56080080b2750001e080002f0a8ebc805805ff04002a080020b00ab90803c147a08000e08038650004848004080175d03264c80423b63d000421ff3ec0066036960007e0803d3f002a84823a034470009c118e4800440b1950003408009850593288024080115f2c04c0808c08008e100df48805a0801843008b4c808e0800043041568803808002091e1c1880a0080152528a9588110080008b0b07e88238080111503f918804a0839ee300005c80420800a670e8000804243c534009a0800107044cb880de080269b03ac14800e085e7000060da05c0046080001f0979c8804a03dd6c015a0800cb32ab61080620816da700191c80ac08408fb000564811c08afb7300001c800a4428d8002624fd540060,
  0x80026b080037301c69d0076080204701d5208024252f7800cc2cb98000b0056c60004c081ce89000258805c08021dd0dd0b0807608003556b5b0c806e7ebf08006432154000120805d95001d9480aa29f398002408007d32919808054080074503bf18806a03531c02ba1f5af0021a08006d301683c80ea0ff738012c180000d3f9cf0c006034e54003e0cb918001c4b5910007208205c300090c809209576e1000028807c080059300423080900800dd502acf08050098be0f00001080429870f40072080016f0800301015269000c0800283006ef080125eb8ec000c06bb34003c04b49c0028083c6710000b4802a0955aad000018804e74eadc000208002c57b0518804c044220000e0b2ccc008a226550007cb2d4a800420805e85000d5c806808042290004fc860c081434b00039480060a760000880ef8b00060080004908000b510ee1100860802197015a848010,
  0x801eef17294081ba02222402d808ceac0030080011902f0bc80be9315c00030108ea00048cdc7100032080059f0ee96c8310081069f002c94809e25ab30000aa2c80400740800b1b00199c80100854f4001402caac00220223c8003e028a8c001c08000131117a4801a02d3a000883ac230001208019ab01100480740804a89009b0c809a080011b080065b00c93100320826eaf0005548024087450d000034801808e3b0100005c800a08000ad08000c102b321010408023e3001238816203d0e40376080094921c228801e0801085001494807a08e0f9b000028807c080011908001eb056101004a0800067025514809a0802063008a788092080015b3cd90c80ac19088400140fb324003603723800220ed4d4001a08295b7000110801e6c12d4002ec292c80018080023305e00881f222cf8c008c085e1dd0000c481c008003470bc28c82a265cca8012693ea940048,
  0x86e14010e08011f500b3e880020802a01005bdc807c44b644001e0c363000900800ad9012f9080da03145c008484bd8c000a0808365000ae0802608005cf04b94c8054080047f0f537480040ed5ac00543777e4003c73d61c000615c5280038080038b00c5d8806a791f94004801adcc004e03f048003208038a701eba480220800581007e60804ea0263c008a08005f3009c90823c089e3530000888120080153d003e0881f8080151f002218805e713844004a080040902847880c41c071000c008000b3080011964ec9100fe1b4ef4001208002f9516f70808235e5cc0006080002b0c5b80805602e91c004e36d3d8005a498b8c008e44cb980030567d08000c08057070051f0803c0484f8000610000113405e4800c10da6c00800801b3b03479c805858821c000208176270003208030ae0dc0015a0437340026,
  0x800101275eac801608586ed000030804804e1800060906b40003e088a3d7000034800a0801c2d0e1570801a081e9f50002d480cc0804f6d004fb4800a080275300b5b08024080012503787880141288a0000abb09bc0066080017b080018d0b5e01006e08005ad097edc801208000a308000ad03670100d29a1a740180080147100641c841a081d06b0001d8835a2c7964002803dc5c003c080931100021c801801d49c0056080045500e150808e027234000c080201d005ed4805a09e51e9000018800e080017f00bda4807c091fbc001e08000710226688030080368b006798802c080006b080009d0b38a1001209afac000c2089b400cc080d6ed0003ec801e01dbd0004c03a698001eb7e1e400080886a9100001c803a0828c69000078800c080096b15eee0803008000e30c6c0080a2080abb9000444818e082f85d0000a0820a0541f40010081d59100009c80740800db7020bb48028080319100843c806c08036f7000aa4803c,
  0x58441800ae08005bf171264818c5c268c002c0320ec009c08026290641a4800c0408740096080aea70008b080124abec400360c7c60000409093b7000018801e0802ee701b18c801a24197800360800cb51caedc806608006830d237080460808e7f00f6cc84e6080047f02851880d2081c2a100024c80ba0801b9101158081760d549c002e028848000202969c000a0800ed500cae0808c0b2107d00000880249c8a40002208645f70000e4801a31a28800d208058c70033bc804608017ff001ae88050bf8378000608032cf008bb4802408057610049fc80902eb6bc002e0801541000bb880140800139080028d02ff810034081ad4f0003788050080195b00a37881980816f9d0002f88054080aa810027a08582081cbc5000b4480040804fcf00609c816a0e0740004025d7c0001e023e14005a08005650d1670800608000f145ebec8072080120d007f20800619d304004e080038b018af8803e,
  0x4d7e7c00cc08188a50019a4807a080243d11f0a8801c0801e8f0007e0800236707c0036b1cdf000301d58700076080080f059c048078080060d080078b003085000c0852ec500008480508f160400280801bd103321c80c60800097080082301e5a1007a080032908004450082cd01b40581ac0476059a8801a80810525001de8803008004eb6aa778802a101ebc001a080024b027a60803c0801d750495e880180801bc503e7e8803c0d7440000608000ad065edc80900803d1f0004b480120820f7500043080640800c6d0a8ee8803007d028000e08ac7c001208007c9008cf88094080062f01fc20804e65367c00ce0848dbb00003880044663e000380807bef00391080be080045d057b4c82a208016970951b0805a3015ac003cbb553c003402f184003e08003cb08004fd004ee1012a73ab2c012208029bf005e888036061cac009408028d900699c805a08000bf1c44008042bc31540086080024100f65081fc,
  0xdef7c0030099704000a08008530059708020080018508005270117710030ba5e9000280803d9100bee08008037af000848472f800dc0803d33043dd0825808000e906d7a0802a3d14b400b00800d3f001c0c802a083ace5000238802a5e01d40028076464009008000bf08002bd04cf750038080a69100086c8012080634f000400806403337800600800e71016338801e082066300009c80b4080187f000b4c800e0838ab5000128804c9202e0000201aedc004608000b55e71308008080013d00ec80807ec0b5640042080010d00e6008136080150b00e31c826608013f9002608820408000ad0166c0820a080183b04d5b48118080010f9061448048699504003c0800da3005d9c80ba080002b08001b11626010048080e7fb0039f080b05c1650002e3d9fec00060354a8001808001f34b69d88038402bf80034045d20001408263b900078880340800eed02e050801404d398004e080059300c0d48034,
  0x8016092a35e88092035c9c000a08020fb0012f0800e182d1c001e080443f0099c8800c1cae0000400801337177d80810ed21c7402d0064efc00c00db81c000e0803067000ba8803c771ef0001868758000ae2e93e400061ca9480070080037324dc68800202f6e400580802fed000744802a08007f717349081160771dc00ae1eaee8037e081ba3d000a0480221cb108002ad11c24000e08018c705bd1880cc0800f5901c5a080b45c3b88001208000fb016e2c80040fd0ec001e0211500012041c04005c2abaf402fe08001670dae08808a0811fb3002694800c0bcd5400180800c7302ffc4800808050a102a9dc801c027b64004a080006b6d3480802e0b0e1400540803b1b00044481a001e26c00580800cbb02e88481a6080112733f04082f208000651015a48012d481e80008048e180046080011503b0c4802c,
  0x800cf10043c880025d29cc00600803173000c1c801c03b124002c60491c00708014a4002601986800060540dc0096080266503faa0815a085e27d00027c808a019f08002002aab800180bcd0800640800869002520808408000c799fb8880440800abd00287080c008006a3008750819e18f7b401500c8c6c04e60478b8004c346110004408004b100fe48804c0be2f0001237c3bc000608000e908001cf16fa41003c08020ed03ae788024080021d0800259080d010050390920002e9b3ebc00020801069005e0081246907980038080dd350001b880302bd31800420676dc00ea0800a8100f2f080041a1138007e0840d6b0001d4803608014990019e080300800649066e4080900804dcf002ca080144a4ff8004edb225400ac1a7f3c01bc08004cf01062c832443806c004e019a280030b400d8005011c4380040,
  0x8016bd00591c810abf73a001b05cc3800028082a4eb0000f0802a10a034004e080003d08000b5042cc101c4b30fc8033402a1b00096080009d02283c808a01c890004e085eb4002a4aa0600030080018d08d0c0800c06d7b8008408318050001208008031ab00054031e5800300803c11001948801e35c14c000c0803e1d0026b4801e08149ef000608809608035dd01a72c800408007f705cfc480240801db300150c801e0656400026080813b001204800a21ae60000c080028d1f7328801408cd3ff000020801035c280009008003370303608026111b1400d008001252ce32c81f408206fb0001cc80220801a7b0f4a5880300800f4d00721880380800d81023e48806a080032b15da04806208017d5254ba0819c19ae080132a0c0bc033c0807c69007df4800e080010f00d33080420ea854003604afc0004608002d7080036d01623d00d40800b3f0017148028028af40012,
  0x884f0100002480740800f5900173c85f27cc9c8007a0800cb50949fc8012ca30f0003a080df2b0027cc80321f1f980066a9e28c0004054714005006107c005808002690f7bcc808c23ff8400ee045f6000fc04321800200362f80010088ca31000078802a08004bd005874802a0800a6f03a62080321b2464002408259df00071c8022082296f00009080420801afb00387c80020800449043d6880281ce5b8008008024cb0011f8813e0800fef066b24825806f8840010080010d080017b00fef500d20801b650157388056080012508001a502056d031e04bd0001cc080003b0b7a08804a76e6dc000608003df02327880480744c800361d06ec009a0802f29000be8800e080042d05e48c800a066d680038089228002e370fbc00120833fb5000498807a08016390026a4803a27e19000441ad7b8005e79eb6400128a69780024080006d15ae608036,
  0x8001cd1f7c1080063bf064003853b61c005e35f5f801b00807133015f1883aa08000c5013e648196080027711a10880f00301f8001805f148001a02bed400424df350002a03a574003408006fb0bb2fc800e0469e8001822eff8001008001b108002f502b5a900140807b37002200803c6e6c780010085a8c30002e8801a020f4400660213c800a835aef8006481c45000124ff0a4003c0804a45000b6480320809e870013f080360383fc00a60800049080022d07de09031a12b11c0058080023b9cac5c802a08001e700ca2082e46ffed80102080580f0037b4811202691000a80800b8d5c886080120805077000564804e084f969000060808c03d32800184c0f780052b96bec0032080b7350003d080ae182e040022028a10000608000b30193bc804208340070004208032162f0400be080079f0372008056080006104c9dc8070,
  0xb9017b00000480e40fb164038457d6e40354d2c5d40006a6bfd0003a080a8a900035480d40e46c4003a09c7e00066079284000826450c00e208000890cf000804e08017410de57c8050189bb4006a3bbbf0000c7200d8002c3578800184274d88001e080783d00057c8012083219b000168803c5d0660004e080064900377480020800595124300801e08029ab02150c80360886bb500009880820801cb7002d548120080b82d00063c83865d8a9802bc6d64700024080001f088c988044080ab0d0003408006025414007236bef0008808003fb0183c0807456c818000c06a9400016080032905cb2c80620a67a970000108028c4f98000300800713068e20804402c258008408360d100019080340c67680038080069d002c08802a2ae8c4005405aff4007204acf8002a077c54019c0fd104010e,
  0x93e100080112d50000c0809ce9000fe8806408005030180908006080013d08cab48014080305504e46c80520b6d1800bc08006f104eb608054080dcd3001b288036080acf70001dc800a08051f5000468801e868a040014080234503a10c8072080028108002dd007911003408107a10001388032d707f400580801271004bcc80300813f0d00300c806208002090071b080a014ffd0003c0800ef91554d8800c071340006208017230022ac84800800d010018ec82aa08003c700a60882780805a950134f8801007a5f800080227980084080062b003e8080160800f59002c1c8008080335f01507c8028080775f0007bc803201c750001608000e309af14800808004cf232c4c805e0800dbd6868c88030d2e89800381c83c8002e041394003c080037300fb348026d09c48008208035bf0027fc80060801cb50065888024080016152a31080ba08006851af2d4801208021130c8658803e0806817001c0c801e2b93000126,
  0x80018d0260c4802c84e984011e080259702a2d08072024f6c006e050bd0008a1a6774003a0803b11020a788014222be0004008006d3009960800601b09c004a57f8c0001c0801c8101b46880720486b4009c06d2cc00140a5794001608001c101afe8801408000efb09510800608054a900178c800a0910b0006808353e7000800806c08057d3009e9885d008dcfe50000688006c404cc003a01c0f80110ab4238006c08007db004910800a080039747e92c80125032c800201aaf08004c336900001e029fc4007408031f700c1dc8040b45a6c000608003770df3b0801265e0ec008a08001df08002f5042b590002022c0c0012082e00f000050801808001f70296c0807c08260290001988024080074f02748080120840ded00017480660800ac101893080ae08015bb01367480360c63d800d208204290000e4800820e87401cc087038100003c85d6,
  0x22b588005001c5380016080094f027f84801e08060d900033080180800035280f2080060800b0302bb0c80142f8fcc0190081a64b00066c82ba0801697004ac882b2082b77700019480580ca0bc004e08793a50001388038080ac4f000d1880540800b93003ef0801602423400b408048ef00639c801e01ba80000e0846eeb0003ec801e22893800b8114858002c0800241039fa0801c33097800a8082bab90001088032080c0d70013dc80240c24d270000048022080004908000835bbee9001e0e1324003608012cd3264c0805c05e92801080c9a88000a0800c0702ef1480b6080f425001b58802a0ffc7c002a08023c900e230823408001f7080033b00ddc9023208f0fcb00003c8020080010f04651c802e10d058005a08005f300440480360802f110049c8802a08007551e91ec80180800329007c5c804208002830e79c0808c053b1800c608005cb03df84829a06f7d8006a0803ba700135c80061a0b080012,
  0x8168490023fc802e02c1f000ae080d0c10007d4801408019a300925c813c08035a100dd0480261419b800d20802051144cd4800a080c15b00219080200ebeb0004e080024b5bac44809a0800115024c0080e402203800cc09126002b2080015d03c39c8038080011b01f70c8004559584001a08028f7074b30805ad9fe0400340800dbd001764801406ff5c000cc3197c0046cfdba800bc080052703b35080a6b9fe8c007a08000bf021bb0805e080a39700048c806e60d7f801484664880038026c680022080222102325c80b0d231ac01620800727002450810019b57000483247e000149a0178002a2acc8c001208007eb22de40805e080be090022448062080026500704080e80800dd307eb1080bc080181d286378801c080065500294080440803ee700ca888024124690002408006df003cc8821c0800cb900401080520654240042086c9d70000a88018,
  0x80004713a7788062095780700001c81240e657401ac042034004c080015d56ca3c8036080215909b940802a58443c0014098024001208150e90010608006085697500002c80240e6edc002eac5990006608064c9001404806e13965800520800aab05bd648018068cdc0096080092b079e18817c080061f08007cd0038b1011e0a5280500000c815e29b89800e2064794017c08019970033f4800a03b358006803cf8800282f6e980014734840014e0800269066354831a0808bfd00da50800c0a599d50000088046548d84008a0800823019bd880d215464400261d4a48000a080095fc5e28480080800a7f004544801e0b8fa80010116898004a0392cc00420c5810002207bf9c00320807027005ba882040b968000c60819aef001714813808004a906be4c81480b0fac00660802b4f065448800629b8b4004e0800f59061c80810a,
  0x8065a50003e88090a995c801482baec801200800b290d57c8807a1eb9cc0076080e2cd000bb880c603380400c008001eb080069d00b61d000e1041800030023da0003c04a1980016406824001a080471700084880120803ea10004fc804208011e70e4da0805e08004270086ac81380802b6f054bdc802666561801600800af31129988014081587100014080a8081f9a30003d0805e121bfc04da042a80001208001fd045c6c80260807aa100f41080360808d7100362c801e080010f08005770117e900240a5e60002a052c9400a20808413000a48801c08001390353d0807e08000c192df84805608001a509c6c8809a4c83cc000e081718b002d68806008007090b98a88022080201d00c27c8030082254900099c801e080f25f00034880720b26bc008a6f9fc000140eef7800d80830ae7000098818008017b911df588204080033d05ba2080480800c9d0019f08064080132d05b51880bc23ab3001b4,
  0x800107080074500d981008408003cb004d28809c03d140005623f9e40006080280d006248800408000470ad580801a5014b4005829ed7c00180801b4700098480484e6f3c00240d2f3c001808000e508003a101b7a500121c2e40003c4d77380020b42858004008db88003e081fb3d00169480640bd20403f6091571b00001880360a2ad5500000c843a08016ed007b98804808034190007d880b45e4800001e132e8400281dc3640006080457d0003a8801408000971c25c080060804f910004ac802208001b701b330800e08da11d000044807e0bb40800188c3c08002a0801459011564801208005090032b08012080001d5e94e480dc0800dd300173480621387900064080006b0ae378800e064a0c00660203e0003a080169311bf14804408114c5000b2c80343875c4003c08045410033b4804202988000f608007610859a481b60802db30174d882a0080227f004a588038,
  0x801faf0e624c800408009771d9c0480660802029014a788018080384b057d0880142e6130000a0f54fc003c0a629c0014211bd400040801ce1005d5480186bc9dc00140d365400a80213a402fa3c4d3802f80e734800b60801ebb01ea5480542965ac001e0806f17000598808e02d12c003015383400420cfb28001208006550048cc803c0800359072fcc807a08016db01ad5880882ab3b800688735680058080179f000c18801204f95c0030080c307000b94800608001072ff1788030080025908004cf0193f90008122668005e0802beb002eec801e7584c0004a10afec005e08000350443108060be4190013a080a0f300031c8402ab02c8034809ca2ed000008801e68c3fc0066ae37600058080089b0d3bf0802a0803db5003174803208021f1006e78801e080ef4d00097480044778dc00300d1514000808018c106fa548082,
  0xa1abf8000c0800d6909638080280805381006e10802408000fb01a9b8800e8397f40106090e40015e0808c8f0006ec827c0805dd7001b9483ae08316f100013080420802b5500eaac80b8080004f08000d30583450014157cc400345c334c00260807019003860801c5eb7080014080500300c580806413c518000c028c2001160800971003fd480540800281119d2c801c082a95f000084806c0c29ac001e08006dfb443808012037bb4000608018f5014f70800808000f108001bb172541000ad06eb400480801a4d09626480600f1af4000c0f6e1c0060d019c4002a0af9b0006243e1f4017e1367d0036808114dd0003a082b8080adf900a4f0802e272f4c0032080132d001850802e3a69d40062034310003408111d3000f78802c0802cef006eb0809c0872ab700002880960530fc001c2beb1c006608236ad0007f8802a0800a850053f4802a080148d000c008032,
  0x800463003ef08046257f7c01100800c070142b4800404899c003e0800e1d13bdc0803c0802173004498824c01a290004008667d900021080080805e9f01f9a0800a080040f02da14802c0721fc00b8315cb400aa0801aad005fb08028080462503d7a080deade4f4005c080009510c43c802a0510e8015403b250010808006d9084ae0808c05799800e287975c005a0806e3b000f90800619ccec009862f0ec001e7ba4980024380f300046080062b06e16c80f2100000d635560c00a0800b6573611c803e031390008a0800cfb080a34800abf5e7803840295e000bc04bf5801080801b9d000f88819608000710800119270085005629774000960806c59000ff480947bc234000608020c300606081620a969e300000c8026118c30000408037030259f8805060b458006408003e5003c60809608002bd00c39c80860801d9900581880160445d40032,
  0x2fb4e000184499b0001036ddd0002c0800cbb0021f8808a0800de508e97c80b8080098f314cc4819807a9ac010208020ed000780836607e6e4003c086b2c300012c826418d2cc003e080207d166b988004019b30000e062dbc00780802033002014802a081430001c080c707000198805c0fff200030080074f0ba1c080600800337121580800c0802c17061f58800a08001990ea90c800e0caf8800040815659000e70802c080175d0014f880be0801e890018b480f808006852d1dec804e080022d021550800a08095170016d4801e0802fdb06a080800c3e15e800621ad4cc002a01ff9000780831c430000a080180b8990000606af04000a3d1490002008f7bdd0000108274080005909fb288210291d98004208040df032b8c80240800fa1030084805007001c002a0803b9f002b18803c9f3a70002a1a7a24004e171aa0004e0900ba1000014820a,
  0x8005f357267080084796e00012447bec000c1b4f0400480767fc0132080047f00dc3082203f459000e496b478002608099cb001474803610d7b00006080012501e4cc800ca7957c0034050f9400020800175107c20811e0bf61c00b408025b1000d5c80c208003050360f88024080098f2f387080540800185013798809c08004073c61d080fa08017cb000a8c8104080368b009c7c805e04c0080072080e83300126c80b60821c610000c8800c0806ae1001030803409751f9000018801803aba800a40804f6700097080e438673801e4080099b007380800e0975ee300001c800a0228f0007229a15c004e080008908000e5192f31004a0c3164011e080003b738c0080ea08006f15e73048224080a2890001dc807e08021c700830881680aa354700000880240869e110000d08022081286b00018c802c0800ad901b82c805a08000e561208080a80801bd90021708016029d3c004e081f8cd000d988044,
  0x8002598ec680800c0932e8001a080096b008534809407001400ce5d3f500082080085f00eba480ae08a330003c08035bf000f188038052d680018080254f0c6088804c0c41a0003208009ef20d4dc803a9d7f280062091ccab0000148012c31420070c08002390082988038080317f0336b88006090134000a08003a90051a880b43f7770000608001250e2a04800c2543ac003808223f9000074804008b734003e080d4270002008006215f84002a080004908001f70492e101c00800071046e608032079b440072080017f01ea58804c09a7400002080002f080003b91d62d0012cdafc8005e080bff300342c8074080023b01b79c80700801981002f4c80fc0809f4009c08003d70088a480840576e400e4080003d05b55484141889ac0054080013901c38c800208007cd001cc08016080296f0977948050212524002a0923e0001e0bdbc0d00000480100802a4f003534802a,
  0x80b56900855c803c055bcc00140209a400dc5331e400020803c0d000cb080120353cc001c08012d100114c80720829a6b000b70807e0a7fc4d00000c810469cd84006008003a900820480120800ce51dab988016081d59f0000cc817ab73d98015e7e776c04ae0e7450000e1152dc002208109e7001dd081144bc3180026080154300155c8064080028101fe0c802604afd80058080035b004698800e027f8c003008003291ff75c8054098be400540bd64c00b8041ae40024080299b00398480180557c402cc08004d50a5fac80062236a0000a080874700a4ac8068080b6570008ec802e0cc720001a0803d9d005c6c80540255f4004c08000c5080014b07f5e500320525f8001c080008308000890336f1011009f790001c3059b800ce0800bdd2911c48210080f9a90002ec80d0b00964026c0805e69000a64809a579030003602337c0072,
  0x80006b080025921b551002c0811e5d000328801c0801f670010e0803208018df00260c80e80809e0b00488480ec1d40a4008430d3240112082d2a50005b8801210f44c004e37c96802340800c77016a40808c0dcfa800c404aa6003600801b0504e36080f0080010706390080800f3400001208032d107033c8072080229f00b588800608005290224d480120a46380046149f940050d41634004019980c002608011a5055370805206702c001e080efdb0001b0801a03f3d4009a080003d08001193dd6b900c8da5ac80048434698001c04b930006e03d9e4002849e234016e08005fb08e57884288acd580064080043f0cfab08012080329f004434800805f1c40054080263f00a3cc806c02e1bc003406747c0174093c4fb00000c81220802fd10006c8803634dc8c000608603230002908028080068300f900801808025f9073e30800208164650002bc80a0,
  0x828b53000298803a08008cb81bb2c80480800f0b207edc802a0800565010800801a08003cb00f244801c080aefd000f6c808c080b03f004ff48018080c433000f7c8088080dc2700456c810406bc840052080d855000c3080f20802fa501664c80700800b5700185481ee0267b001e4080078b00d7e8807e060f0c02b4234b3c01120a6da0000e01d35c00280842a3f00006c8024080ab89003ce480441d9b8400240605fc00247ac38c002e08000a7055488803e1e4624003a08017770a3ea8800c7ae11000260800935019e7480460801169002238800e08223ed000aac8010034cec001e08000614e11a080a236d16400a80802d1f039d8c80f00800745397d9480e0339b5c042c0800223021874820a0800241007d808042080059f69e54c801c45c51c001e08009e30b8ea88050080486b0018b88022c72444000c0db1d400260803f65024dc08028080f7b10009f0800219cb14005e,
  0x2a5e8000e0fa48c0066b844d00036080e7d700095c81a20f22800380063f8000360e75b4000602be3800221b5c1c0032060b20001c9f9f4800441461e0000c08032ed02fa58805e2adbb4007808004810be5e48024085516f0002948012080940900b970800e0f126400e826e43400781d56a4000e4f42e8003408040db000690803c08254f3000168800208146a10003a4805a08004d52aa5a0801610725c0068036cc4005449b2bc006a0800c5f0058388114080232f0057c080440abd78001c080023bbc0e80809e01ad940018083173500047c800c0800a6300848c84ba080033b0a26a88374096f62d000020809a97d724001a08000c1088a78800c080804700b860801c2d96d8004a03652c001608000670248b8801807903800742ae93000b822d8200036080016760ae248044080069d192814802a,
  0x31959000080407e000300863e410000408006085e055000044802406ad74000408001612295cc80120801105139ec08050080005903d4e08006ca9d840006083f397000058801e087584009c080021d0ae1dc803c08065ff0017fc80e803204c007a044dc80040080006d36bd78800e0812c8f0002548016080008b08000bf3abb7100d205b0bc005421d68c0054080081511be24809e08064f9006220820a08000670a86a4810ebd47900066377a040042080215f000aa08306034b64031007cb54006006f2640008081201d00020c80523d65c000921136cc00169caa7000029fbf0c0004080133711a66c802a0800455005af080020ef3d4004c019f7400422d21f000260800971005324800a080121d05ef5080060801d8902c6c4805a0800bfb00a2f08036079a4c00da080037101dc90808e1a90f4025a080006d2d9460801c08046010006488048,
  0x80675b000288803856297800667e5a040054528dc4002208007134764f080ba05d9240024b73d74001e2cb39800fc10faa00014080012505837881f6083ba8500008481c811709c004e08002ef08736084fa602c5c000c08000ef4a8a3c8010080366b0166d480204366dc005208002a5028c50802603cc64000a02ec50001204d45400020803dab015fc880300865a070000c88016094134007808002c503f774804e08006cd02e590802c02a778008826716800440802e3f002200807e080064709ce84801802b94c009608006538a0d58800c91f4b0000a080030501647c8078080032900bb448708080bdb3003534800808002b3009b4481cc6211bc00180810d930000fc8012080a4b9004380800817e570005a080e93300022480108238e4002608044450004f080120800c0b0debd48052085ad37000048807e080037329535c807a4e70280034,
  0x80181d00493c80ac08004a92144048012085b90002a08016db146784807282d4d8013a181904019201cfc000287037d0008009cb5002940800ae70195f88010080033d22af58801a0801f9100292c804008058550019bc804e36fca800a808005a7009fd8801408003d700d8e0803c1173f8001c08010af0a2810800c08016752b72f8802c080b6ed0001c0800a080129700c4ec806c08007c30bcd8480068f30e8000c0807b0100d6b080024a155c002ea44630008608003c70d14048516080dded0004b8808208006550533dc8014081084300037480b20d66f800f2080147100703c8088080040f01593c806e3b5088002207673400240806a8d000ec48044019d740048080277307aabc805208012fd0a1df08092080c55f0074bc802a05453800b81c35a800060819fc008c080128f01250c805a28cc10007208009adabd60c804e080040723c9b0800a080cc0d000a5c80d2,
  0x8020b100cca8804208f96400b63f0f98052608007510916bc801e1eb460000c08001b1080039700c82900021f90e400420a3c4000042af43800440800b6f033d10806608001b709b7ac80b2058980005a080443b01064480320800e0900b6a880121711cc003408000e53018e480020801459001318800c0f43c0007c080207d00127880320800be900577480a20801a230015e080e4071e2800fa2b8834016e08001a30d0e1880241f2840000c0801f9d0073f880b00bc948004819a438046e043f0c00ee0800a85cc5e80805008001c90148608028212a900030080003d923d30803c080044908e00880200833e630002d8803a0c5c4c009e08094b5006758807003abd8002a0225540030403b840002080026b0463f08012081b52f0007948022080062308182880ba08004450bb8b480620b773000283df140002c8e6d78015c0806845006e508012,
  0x8068ff000c24803e02ce700036083953b00066480220800b51060f008042080050b008ab48024080229d01953c80201394b40048080013908001fd036b45000601a338002809fa3800320b19a4000c43459c003c08003350ea25c807628c6980014082aed500050080c0463b8000961927f4012a034800008001b50006e4080017b080024b06ae5900940801229144ab080140813a5700278880ac25f83000420804f85000714802001a57c004608002e705ab4080260a2b5400040d358400122cba2800865232ac006a08a28cb000078800e78115c00040800935047ab4803208002b3b8f2208018366250001209a5c40016080006708000a302e3210060217f20002486401800060801e07001dc4802008375b50000ac80d00801ae3003084805a081333d000168803c080002f9b8d40807208001c900d71c80560841ff3000050803007d09003b80535200084,
  0x30dcc000c090f2fb00002c802a03662000966cfd94004c0b3484007824b814003208001af011288806c080160f011290806a01d16c000882026400ac71375406de2409a800aab869b4001e09248df000038802e07268400360800bcb023a608060080a10b0002a0806e08063170016b4801630b08800445d4bd0001644e7c400441003040010080a82b009ef4801e103e00004a0804eb300063480ae080083f001f30801208002811c5df48028080031d596334806e0404c0000a080124701cc1480200818b9f001f4c80a20847a800062701dc00820800223245658802a084ec59000054802a08004ff003db080d2477fcc002608000b5038c8082a00805e1b0002c0806a080c893008cdc81ec0828c3700060c84ec1f6be4003ebc20400030080ef930001a080160b856c00aa0863daf0000e0803c08009771fbc6880460eae7c0018,
  0x8010fd02591880300716c8007015f3d8019210d454004408022ed01933481ba232fc805f0081f03d000098801608000e908001250364ed00144ed804002e23aca8000e065ac40028119a240062051868001208009ad018b8c802ab726f0002408039b3015938801608004690058d4801801b45c00321e93c80042080a993000b5480120800b5d0024808040080032900d80080600818d750000c080fc01b9180096080083301244483d80800e750010d4807e0801093001d10800210726c0060028634000c0709f4000a08000e31c3680803e080013d08001850c24f5001609bb3800862375a400b80a2664b00000c8354025ca4000850496400520660000024943428002603795400040861e7900018c801a0801b0500e1d08082088fbc002408074fb0154ec80380801ba705837c800c0815fcb001184801e1ab2a000060807eb900061c8084,
  0xc6e05c024c0794b4001e08010af18eb60801608005b378e904801a021dc000280800551017eb0801e08015290018e4802a08074e7007da0806e08001c910d95c8094080f37300276c806e0bbd80004203c6bc000424c2ac00785f4054002a334d7000662358b4009e08035a100f4d8805e080160f059cdc81080800fa3003984811032ed4400360b3f90003c0800e27516938804008000e3013cf881920804859007ecc84860fc4f8016808045af0003d8800e0807735015b2c8064ae0e4c0026081033700011880840805f7701ece08024080463d03efc8803c0b21200022054a8c00020800af100189880580806f0d0066d8802a0492fc001a0f1720005252b45c0002733a380006080eabb001504807802006c006c0e6f0c001e3e784800b408f8ad7000040802e01ebdc006c080142f02e6d480202f56dc000608004cd126ec0803c,
  0x800a850020bc8018080143b03b23c806a08027d10007f88054080119b019ce0805608017bf001e8c80520705f0003808009ad15a42080043b770800624ef73c001e0a98f8001612a0bc003c0814d31001ddc80020802e930007f080240800577010298801802b9e800a823915800a60802a1d0018b4803e0801e6d0a852084e6026cbc03121093700016080276d00c2948030100002b4eeae4800c0acce7f00000c8002974ff80024080051b34058080700932a00030082c8730003c080b46805380002080069d6ddb9c802e0800b7b8f8458805a160494001e0801163011ce8806808024dd002528801c90858000680e6150000403028800e60801223003884804045b79c000c0a40d9100000c81980800c31002c9481200800449003ffc80020210b0003a02ae04002c0803121004954813c0800029080043f0e739d0014081ad17000f8c808a01a17001d80196e00296,
  0x65de34007208d37a5000018812c5aab00006e779ddc00040816769000984801408096fb0011b4800608485a100008880220800a93002a3c839e080195100e8e883000848e57000128800a0800397008244802a080001f080015134d40100ba080050b006cfc806202c2a8017408003fb005960804808a1d0000ac1c2b4000606be50002408086d70029e8802608052970002d48006c07b1000e208007375677a4801a93893800160800d87032ff48006080b6390019e080cc402eb8002417aa80001e08000a701ad54800c02a8dc00025accc8007008014d512d458804e0516240006080c00500a1a0800c0c85c8003c080128f001590800c0800907996f48801a3c2ffc00281aa74400ae0800a9701bf18802a0802485008b5c80e002e54c02b8035d1c00b208006f70939f0802608002390b471c80281bb214033c03f5dc00de368b2000a8080045d0800611004e310002,
  0x1ece7c007206be0802d608343e50001a480440281e4017e0802f41000618800808047a5034d4880783583b8004608044f900f144801e080363b008e50814a0801faf003d5c805408030cb01db748080547414005208001673ab2d080380806bff005240805a08052b100e414801892a1f4002a0800fd10014f8811801ca280044080044901205080120801591286a2c80a220db380316080058f00c714800608009a31e1bf08066080020b086d6c802c185bfc002835453403a819323c013a086edfd000148804c08045bb00492080c601b9b4001433d954000c08067030011bc800c080010d088bd48064025df4002a0804a1d00756080120da70c00b0083ebd50004b4801008050c9000e3480081a5d44001e1a00b0001e080004f080028719a0a500284ed854000809400f30000148018080429700338c8060036fec00d28314400022387324000e0804307002fe08052,
  0x5e7b2800062d799c001e080010d08004a300f3410042409a5c000a04cba800500803b9b000668801608002e7a7a2348030080018d00fb7c8008070acc00461115a0009cb67e880254080019171cc80852208000290ba7e4819801b62c001208004cf09b078800a0a8da400260800a6f003b98807c0800d2d001e30803c1d9898002408005fb009e1080360966b9d00002480060dd3b8000c08028db004ec080180800c0b0a629080749c6b480022081ad400b0080044308004fd00cae500a8098f10900001c80fc08002230078dc800c3685f4001016ab8c0036098e1c700001880069f3a14004804ffec005c08012af0196c4806c0434a4000a0bda38002025157800160aca64004208011a70093a8803c20f6700048080073700f06080bc080098500ff28809a216c6c004e09640803141d46b0001603c27c00327ab5a0003a,
  0x1fdd8000040897cbd0000d880383f99b800040675000042080485500092480200830f7900005c800608159070010d0804808005e701c2a0801208cb45f00002c8028082ede100048c80781a58cc012202fc4800820804bd900237c8272096c099000010804e0800277b77e44800c08425290000448028075ce40026b360c0026e097658100002480aa042e90005e0316a4008c0805b1f000304805a08010730046d8807825a48800160810f03000fb480540c9c9c007e1c810800140800107245720803a08034d300087c807e6fe8500072080092f53eca4800e0800af168cbf08010080017f0315f0802c0802405037268800a1aafe4006208003c70e2ae080960711740034101cf4020608000290e6140815409b2f8015802ac9804141ede4000160805ea5000384800c0800161014574810208007270066a8802a059b2c009c0801f3905883c800c082adc0026,
  0x8083350071cc800a4857180024080138b004860803208001b108002cf05cb050004035ed4000808013af05954c81f6080692f005628803e08216c1001594801208004eb1a9d5881060835e0f0002348026080011908001f70358c1003a321f5400e60854fad000280803c0cb278002208036e907d45481f4080109d006634816611703000ce03305c00cc08002ab2e724c815608051a1000dd0803c0800d2b0040588130029aa8000c05a3c0001208128dd000684809c031e9c00740804937011ef4804808002a12d610480f008000df0244e4800a080009501cb7880c60400ec0152770348015607295c00040800c6d24ca44801807c1ac003c33e1e4005c080036d04397c80a04e4bfc00320802ae30014f08022080373f0005ac8008831d9c00100801cf30e7d44806e4a80c0003408030c700f61881380802ea302e1e8827e0804a8f003d54809425ca0401ce0407b800120ae5340002,
  0x8100c026008050a1000f64801803cfac005a04d78000a0080143300a5c0800608019a3003444804e4bbb6800c0c78288045e03f44c00160d3d10000804ab6000a01009e0000e0802bbd00050c800c3612ac00dc0cf6e400080809e3b001c54805208007b50b6f4080440b2e8bb000008802a0d1774004c082655500030c805408abb23000024804244c820001202e3a4006008007db08865c801a0802f4d026c788004671b8000b0115b2000c00fdba0012a61c164000e5abcb00088080013d032fa08078301dd0004a08018fd001ae4800601e91000cc07470800b80800fa708074880240767400006a1c3f400680801a170015ec801c01bd74006208020b1000f2880e80d53a8008c0804c0100098083220827d2500045c816e3e5da0003208002d708007eb006c350022b0368800540800b890058b0804a,
  0x7beac0000c07cfc80158b46688004c08119e90001208038080008998e63082ec0800a7f0023e8812623f964001408437c003c08000c70c81ac802a08038cf01521880c403bb50006608003fd01178480420801ad50f0c00807a080101f46c27480540ef5b4008808000e3059c7c81049c85c4021a173c58010a080028300657480ee09d24800380800281007e088036080138b015814804e0800da300109080163eec740084087617d000114800e0813171001460802a080c21100152c80460b0b80020c0666c8026a08006a100290c80661733680010083f85d00025880301a4fa8005008dd70d000058805e0800581011a2480a208196d500076882060807a5700046480780d1e4c005a08069b501bf88801659cf94001415634c001008486ef00003c802a093dd5b00003080600800d55850d1080180800427097d40802619cb34000c0801feb00086c80460ac0500096,
  0x800e3b0c486c8006080481d02b398802408005031daf60805a080125f01c5848032081411f0005788028643368003208018f500a33480520c0810002466c7f8002a08001391da894c01e033798003e0305b4004608f8a6d0000308008080027700e38080360800a7f02da2480220801d09001710807801ec6002dc9718c80198080122b110718800e08003a1d370bc8352080026b00a36880020800089046c648094080f68900035480261147c00030086aa0003627742c0024080004f1bcea4802a080011b013df8808404bc1000ac080007f08008e901dfb90018d717c8003202999c001831c9cc000a0766e0008c1d1e08002e0803841000a2c80380800f5b0022ac803075841400060801d7b020950802a0800bfb002a94801e08002090094c080ac01f7880080210f980012086791f0000ec80720800eb1011860803a223404006cb5fa6400680800d5505702c8082,
  0x843e6b000100800a08000ad06b3c4810808115250012e4812610c230011608f44401201986dc000a080370300c8d0803e36d814000a080019908001fd03408100187f4850005a3a1b5c0026087c0210000708034084eb9b000108819a0801cf30194cc80a8080033d0050d4801290ca4002e20803fdd0017bc80640801b2f009b1c800e08006bb1152c880d220e0c400520802d650965d0804a33310c011e080007f05bf8082402b6b00000c08011150012a8803c08001cf916530804408a098007008023590012d8805c0b8850004e080153d0020ec801211d410000c23e558002e094fecd00000c80ea040818013208037450162b4800e02fd68000c080094d09bef0802408a3c81000028800408004e12bd76080180805a67000330803c08045f703f82882c00293f8038a080045500d054805a0800bcf0a3cd0806402656800320800f5900241480de38817800f40802f4500b3a08036,
  0x8e777402e028c464008c0801b231300548010080045d005c1c802c1f5b24005409dc0c00061b35c0003005e82000ee21393c003621e2c8015003c34800660805cd700621c80500809073000d94801208015f7141a18801e0800ce500e95c8048597f44000c0805d47007dfc809a068cd0004a08006230030ec804c196ddc001e03b2f800205358680054,
]

theorem S0 : RSFrame.seg 52065301000000 52065301997606 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000051044400515550011410111414414041541511545050514515554411514511510514451555511555514555514550155515415514514514555555554514555515554154515515511555554555555555551550555555514555555551555515555555555555515555114555554454454515515555555555454515555515455555551555555555555551555555555555551555554554555555555555555555515555555555555515555555555554515555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065300991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52065301000000 52065302000000 52065301997606 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000051044400515550011410111414414041541511545050514515554411514511510514451555511555514555514550155515415514514514555555554514555515554154515515511555554555555555551550555555514555555551555515555555555555515555114555554454454515515555555555454515555515455555551555555555555551555555555555551555554554555555555555555555515555555555555515555555555554515555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065301 * 1000000 ≤ n → n < 52065302 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065301000000 52065300991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065301 <= b) (hhi : b < 52065302) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065301 52065302 RSData.cov b hb hlo hhi
