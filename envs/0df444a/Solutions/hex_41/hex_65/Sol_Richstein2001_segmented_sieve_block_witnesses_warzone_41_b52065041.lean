-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065041
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:02.621306+00:00
-- url     : https://prove2.me/submissions/eec5b9ba-2f03-4866-a83c-679e09abbdbc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065041. Every even n in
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
  0x802e3f0016c880b0080022300a318801666fa44002c0800fef3c6214817a901df0007e0739340226080090515a4e8802a08a06b700003c801403b2cc02702cddc402d0082874d0003bc801c186c3c00660800a630327d8800608b1f6d00003c808401dc4c00080910b40022080812f000420801e080037307df04803c08004cd01da3c800808012312aaf7c805210ce1800a8080028101e2b880120801ca5000834800e3afc880022094504f00000c807801eb3400f2561850008e081fbfb0000e4806e1fce98024c0800455064000806c0807385000ab8804808003b90089f880180804357009938809408020a1011ac080320800d2106a474805208010c101b168801479e170001c3f3e8800020801bd70013b4802e081c3930007f8802a080083300a94480140994c40028081a5930010bc800c03996c000818a6c400a008d2940024080092f031ee4800c2ae8741636,
  0x8002832b07a080141776b80034096bd00012b25a5c00d210df8802be08007db0e424c801a08043e10145a8850425aab00012020684001e080f821001bd080480802b8d0078e0801c035d18004a0351dc00403f50dc007a2e77a000700803749048d80802a0f540c006c076554001e42f94800080800c2f030fe88046144984005c04448c0088057b04005a08000110800301288001001a0805e1b00e24c808808000e508001c10e2a05002c080a603002fec82260811d4d001f38854e68a52c002808006110027b480144c4494001c08631c001408128a5000244806408061e100675c801206b08800cedae70c00b8080c11900513c807e5f0a3000440800493833008802a02520400220800f29006570806e0808ba30004ac800a080280300a020800c0b6328008001b0e8004c0c1230004e059f7c001a073520007c,
  0x37606c003608081530036d0807e084ef0d0000348010087131100005480144c8224006009c689b0000148070082008d0009b4838a080262701cc08804a08010510013f480640800a7f0018e480240801b5908d714809806c14c001c0804c79003fb4806808271e700020c804c080232f00c66c82e8b6ee6c003e0803a6d033328801808000e303c248802a080058116b91c80120800e591bf7f0802408052a500f7b880120803feb00a1ec800c0869cb90000c480365c8ae0007008019fd12ed0080fc080003b06589881b001ed6800ba08007090d4c4c81920825efb000090807808003470086a0800202e80400ba4703d8001227b534010e08010c9031d388016b5c0d40014084f5910001cc805a083f4cd0000a080301e4700002a101a1c00a8081d0f3000a24807e08fea00060225560004608005170053ac803e08030cb01f3a8817e08047b10145748030080646700c714801a0853c15000188802a0657ac000a,
  0x65f4d800060800b9901a1548006080049d005370802c279718004e06d7bc00160800e5d00bd30801408067c1000458804e080d96d0004f48088040a64001808008bf00e094801a027db800d81a589801e00ae4a80270052208002208142630031d4802408004939d5aec801e083e4cb000300802408125d100022880722756ac003e0800083024568807008037ab0006d8801a080421f016a0c8082029c40003204f0b4000c1438cc00640349a4002a080067f08008e90022c9002658b344000408052610162b4806803d4240034082e24027e081ad4f000520807e08001a30b02948094080319f0031a482120a178800420800773009c74802220000110fd710804808002870082808024080000764efd8c15e081afa70002bc80820818580032785a1400ee1f66080078cc031800cc0800043080006506f5110006375c5400b42dc0cc0024080095500a89c802c,
  0x8012370015888004085380003857ff5000e4083be8d000458800a06aa940042080cf61001fb0800605a00c00248f6d6c000e0a594000820783240044042d04006a0801bbf002fa0800c17b128001e787b0c003008007b50285cc806608257b30010e0804e0804633000eac80ea048810023a17736c01040802197045034806a080285b068760814c08006111d0c6881ea080042d003624821208069890038908028b2df40006808005290045508060080c9970018108046080004303d02c800e0877729000038804208008f90059ec80300807d53004f94802804f8cc00066ad0b800500801ebb000da880040802327018d20801a35770c009a08de8801d6065bac0156aef6a000344dc5f8005a0802531013fa4801208031d50556e0805c05db9804ae39c894003c3afd04004a080819b014f8080400807af500a800801ecf780c001e,
  0xa13c5b00000880282e7da8000611dda400380802359003c2c80645cb404002612593800420329a4005a040910009608010030011b4803c08669ad00005c801608002333dab80804a05129c02da080024b1046e885880801c27008868819e4790c4002c6118ac004608030fb001ae8800208642a7000064800a04bc30002a0800067095c348014350aa4005a0800859106040803c08010c10c0ad8802a536b24001c080015b3e6ab48002311558001e021274009608b17db0000708018300ee0001604e3540008080061f002c5c804003a17c00080801f0d001e14805808074ab00417c801a3c6c50004208004691e1f0480b475b1c400660800e6b00afa880421ddcd400240800a61001664808a080013d0176c8800a338db403da6e2b100366024fbc0132aeb2a0007c0209e80054080107302bbc08008080017b08001bb0183d10054,
  0x80038f01c368801808011fb002b6880180800e2718c258801e096583500000c804220000072b4a18c03c06b91000380800139080023b05884100dc0800a310e3d7881b6336bc4000208005d50049e8801808005a74c52c8803a08007c3003024808a08000470baea083ce080ea3500019c80420802c570033408036424a9c005e040848021e6ec774005e03cc60001408008cb08c00880580816a7500181880500f12c80028081dcad0015d880140800c41053d70804e0806e93000514801e08906f10000288030791618001004a0e8008c1654c001480800a6f7c5f30801a0800d4f10375c803c1dd784000c731d4c002a055e5800520788dc00180800e4b0052ec80a20800727283200806c1d7078013808001a300e268837207bd8c03000807e05004efc800c040af4001404295c000c080c1c30008a4800a8049a8002c1574b000240800fad007e2880280a05180008,
  0x80107b4244d08024080368f02f86880240805dc700294080180cdef0000e08037df016a3c8010080072700206481be08885f7000028811208008bf013fbc81b8203ccc001205dc2003523bf874020008022630006c480105fbeb4001e08001bb01b120806cc4165800a2020a6c0014019eec0012379dc8000a081807d000174805c73df5c005408047c3002da4803a080637f000b708012103704000208001fd03b9388010537198001e08009e3378f6c809c07ca7c00da08014e7098de080300802861009880807859551006cc01cb38005e08053f3000f84821808ab240016080480103db608032097d84001008b6c5f000024800c41d00c002608022ed052b38805a96baec000a0804c8d0008d080380fbfc00004080ed1f0001088006116b5c000e07f09000280802eeb004140800208040db02bf0c805a08005cf703a78804e081e8ff0007348052,
  0x32c34c00500801433000dcc8042089b45500002080540801cf90ef01880821c17b400ec174ff40160135eac024835784402bc2a96cc02420800d6900287080d05f84d00018080421f000fc0802656c33c001205e330000a070a940020056a1c005243c968005627487c00340802173015da480560b1c325000008806608004255c43c4802a2075c8005211760c003007140c005a08000df1cb3c0800208aadaf00001c8076c3f150001a08043b500c05c8078080226700073c8538d8c72c001a0801f4b00903880b402daa0000a080043f00765c803e0815dfd0022d080fc3d2aa802704446f800720bdfd45000004806a01f380002a1f269c0014c3a8340016095dbad00001880500800bf59eb0e88028080009d0989e8806008042cb0551e88048426198000c083cfd3000180804408017b911f918804801b658004c,
  0x80314b085918809608020e7000db481ae2c70f000e4080025f18529881be0803fdd0231dc846608013f9006240806e0518cc00280821db70005ac802c0dcad400180804bdd0013cc803c02582c000608313bd000728804608000b308001cd2647bd009017edc400bc080aa4d00085c802808007f7bba2ec80020240b000120a0f91b00001480040801f850e99ac8056080486d002d28803a01eaa400cc2c124c00441a1044008403a9fc002a080100335e3d8804008199a5000108802405f880001e13670400303b58cc008a08003130b3f108366080018566303c85a0080ec21004c2c803e050df8006aae483c0038035bfc0004706b84000608000b501b930800822016000480417b00010130470005004dcb0000407bac80014d2bba0000408000710340c8801808020c30106c8802008033250313b88036a7b58c002a0834e9b0008488052,
  0x80a1ad006038801c0422d0003e05929c013001a64c015e4e0c6802e80880fff0000888330087b3800904d07c8002a1c3f34000a693b40000808003fb00ab1080c6080f17500053c8028081b14b001be4801e228dc800260803b710089548046080015b035c408002020a44008208a9f2d000078802a08097a5000f0c802a0802737024390800608004c100c774800808007b50261348028cfccfc006008012af00a314801e0800295058488802616af2c007603921000c0080032901bf908044362b5800b8084ac3f0000a881809a8d6801be08028670050a480f403575401c40805e2d00580c81f6080008b0329a080200800751010c608046080002f1292f48008105cec0016080049d00676880620356d4003008004090800445010f7d001e097a1800163907bc00920804459000f6880f40807bf10003008002a6f04c00040801f671289348048080050390f6b48086,
  0x8000f10cc2a88030080df690049a8805a043c9400246c4e1c0018080319902404c808209e3451000018801a7c898c0072043d800010766260001a019954005e0842b290001508110080014b304c1080fa086d9e500012c80020ac279500000880f60800e21012ea4804278a7c8046e9b9834001602fb20001828d0d00026c7a51c00460801a51196c38806c3f0c00014c0800923cd0af8805808000b507ea688062027d9c00d60a4f280024080006b1c4a00809c413088001208028d50360fc8024080079f01554c801e080230b00162080240823b0f000498801201a46c000208116db000a90801208148550001b4801008054d100042c81c20802209006af880380802b3f0775e8805a04f5dc003608123230015e8801e1f4a04005203a9f800720800fd90065c4800608002d702e9c8805a0801bbf00981c8026019718002a18982c000c01d33c002a,
  0x3e5ac4007e0b8f500036c8082c002a01aa900030749b50004a87a79c002e18288000720808f9f001d6480b40800d011b1ecc803c04d42400b604751000b408000ad0800281023519007c0800125361590812c08000c5080026902a6a9069e0808d79002c6c804e0801645203b40808e0801475002604800203cd6000b40298b8001c08001c1041d00802a08003c70800503007a05006e08000a7016ff0800413fd88000256534c001c08006110a49f4800608021410c3a808006080063d96963c8050081c42d00008c8198080260b000ff480400acb93700000c8042493da0000e08071690191b4800a0804d51000390806c565d88003c0800577003de0800808001df0199d080f408106390029e881ce080eb6300233484023c0f78000e6a2d9c009a1aa0a8001408004a9d66f3081786d30e0004208027ef02ebe480300315840056066830000408001cf036348801a080181d00956c8096,
  0x8007272cfcf8807e20345c0022080a793004548804408019490017c080960809c7f00071c80c6283c58000408013930192008020080150b003740801e0806859000a1c809a0804b6d012b7082cc0801835004e888012087af40016080313900c4f8806008000c708001910dc2a900141551800036098c6c005a035ae0008808000670aacd08176080ac4f000b8480be20086801dc0800bf5039df0802a08012af009fdc802a0802063018c3880580804dc9029d18803c0800bfb008b2081680800e270099f0803c080475d0004988006a57d1c000603ea000006055cbc000e0c344800960d240c008a08003e5020098818608e62401d408012d10019dc801e0800a7f03ebe883c00c16d8004e080024100eb4c802408032cb004264806408007c9012b1c8012aaad08000808003a100a98880220840b1f00027c801465f0bc00a8a374d40046080564d0003008048083dea90001508018080017508001a30141c1005a,
  0x8001cf08008a500808500465dab60005a081b5bd0000b48062080018d00d61880240800b1b00c86080122a886c0198080706300231480224126f8014608000c50ff80c800a080387d0006188008080931100434880ae1268b40084080341b0560248010080041911c5ec808c080006504225c80160800bb7006a50806008041f301a49081e00800265101f10802408007d30043c880ba38ccdc00fe04ad88015a08036cd0303cc83d20800e7d1827008038197050004008159c1000b1080141b8f98003c0803cdf0005b0801008003fd0134d0801a08024cd000dac80040801c131028dc80560e945800b4080138b0041008034080037102c41880380532a8005a0805a17009644801603a098003c08013df000e108002acf99401d4080010708003df01cc3d00ca080047f1d90d080d808002f502976080b6080bc3b000bcc806c01d6cc026e0891c00390082ffbd0002a0802a0809ebd000ad4800608073f30137408018081cfdb0003308044,
  0x8c905800320809bf9000644801e08033830004b8807e8c4d2400d25902580052080010108002e300de6d003e0819ecb0000b88064088f27f0000308006544554000e0800175033508800a080118301b4148002082c5630006d08054483f0800720803ec30329e480a20806ffd002de080300806641015f808114080863901319883ae62668c00e809cabc00b0cacc2400960282e00010b3c88000180800e8f1f869080840800be11a86c8806e0342740048281cbc004e08003d103b9c081689dfb70000a08005950c777c803621fe7000060706d40012080d9390024c0803c080067f0353888006024ccc00560803daf039fd080460d27bc004e9f6b580114c288c0003208040bd00059c802e0805a77003480802c0800dc7005a8880422661640040023c64048e080033b007eb8800a086754004e080be5d0001f880360a392c002a2745a80056,
  0x803b9f034c3c80180820575000dcc8012080ea190067488054080792b016700802234e15c003c0809c2f00033c801e08a04e100001880aa02cf1400ba01f0c0035a67742c01983ca0640108082f99300055c80b4025aa4025cab37440006023e2000240f160800440650b0001608002830241bc8014080149f06df24801e7303c000640801f1b017e08803c08001d3080027702b981003c081403500115880020800823016214800c01df5c0040080b74700015c8042080102b0445f8801e02e7c4002408000b308001fd03ba25006c0880c8100002480860972800076071afc000c08013c3034bcc803808003d104715c82fe080013303fe7083a20800b231aeeb480ba031e480020186b380006080fadf000f7c803c096fec0006059db8001e029d1c0036096680b000020806a022dc4008c897034005420e444000a3d5468005a07503c0036,
  0x8004b194ddec801e087ef83000118805850d168000e080040f15f2a480a03532440104081c2770003f4801608000c108001eb077d190044078fb000240869f5b00006880ca08007e19211d4849a08291550002208022080049d00ecac813208005d1014058800c080016f0196e0802c1bb8880004080035b0d17c0800e08008db0b6374803008007db06223c82461304f801900e0b98003c0d8de0001a080166908234c807e08000c701acb080640860b800080800de7001828804c08001390a89008002080483d021584800a080c317002058800c08001f728f2f080420b2044000e082fb73000170804c060a38003808006230874a885ec0818a310000f08032080146f0380548004514b0c000e0809e2d0008d880a20e6e9c00a022bfb40054090894900002480242c5d94004e03b958007808009235637a8802c0800c311775b080162f5914001e080062f006fd8806008003cb004038801e0800025080003b25d6050008,
  0x807d4d000d6c80100836e2d0002f4818e789620043e0df36c018607b84800725a565c00120810189000190801601cf440002080092b0230e08022047b2c0024080cbc300024c801e08c5e1500001880420e3c4c003c0840d8700012c804802985c00480806b0f0006b4801a080019100b4c8808408005d10833c0823a0aaddc00300801db70e287480be0841c050002d0802a080f56b002484800c08011d70078cc8026080a6df00a1a8808808019cf020bc8807a08f0fc044408002331ac80c804e080b6b1001810800a0802bcd02646c803c080a175002904809608002cf0454988018080028dd8136880061ad9fc001408002f500607c803443f77c0062cd1978005e0324840042080071f007f088026449e3400408f2b2400743b5ea40070080ff8f0004ec800c01a55c00064d7a500048030840002a0331a400420803c5305cc28806008063670059e8801a,
  0x8002ef006b2880560e179c004c0be80c0044086439100004480420802eb7005e28801e0800593006b848060080036d4048f482080800259028b5482e2080124100289880200456280096080052725cb6480183726ec00120808717003968801239fbd4000a4add5000020816bfb00013c800c31028c006c12f44c001c04c20c002602edf8006a0823bc0008080abdd009a84807008007cf48fb64800e081d8550004b8805a05b22c007208002c504c24080d00b0d60007a9ae67c002e0928e6d00003080420801ddb001614812603b700000c05bd8800502aa2880048850da8001c08000c7055c80802a05985c00083992fc002208023dd0faa88802403dd1000080803e77000580801657bf34003e0888c3f000148804c0876c00014080026bd273a8807e6c50ec012008007d300ff9480122ef108000a080052921ca148224,
  0x18c1e804062cd0240008037a8c004e08001d301661080160810cff0001a480300802ff900060c801a7cab700024080094963a268801c63f930005608016cf00c614802e02893800360809e8700ac5c80180ce034005c0802d710a639c80700800251021ef480602ba22c000208005cf0241d0804e22332400520573f000360810edd0011ac80300f22a4021c087a73b00002481a65e1800009a0800b9b00219c802c08430390000c4800c08001cf01e82c8154137cf403c80807e730003c48030074fa40004044c34005014793400102213ac000e080017b08003130239e10054021f6800540711d000243eb498000a080019102f5ec80380801445004fcc80a6182fb80002179614002e080e8790006d8825e91e75c002602ac7000582fa4e0003201e58c009a024ac80108038028003608000950fdb3c8042,
  0x80076d0106bc821c0806863004a4c80ae082562d000120814a0800f4f008424823418a04400720804fa5000d8080c001da0000540784f8002cc8590000300802c81009a60801608003fb02e494809e08000f1010a68803a081994b00095480600800dd30cff5480a408857ab00001c81440803d2d000544806c08007b5037eec80160801ead000d50800607b0cc000e080064100866880060c924400d271a4e80018080026b080046301db59001e83f96c002a080079f58881882a40800c5b06711081c40801ec1005638823a7cf43c01180805f27011e5c8030080309101d40c807208013ed004c20809008007ed0c894080140800dd5004648805445e5f000100800f53007410800c080152b000f7880020800fd900140c803025c2a4001802aa9c0036080540d01fa48803602a58c0010080429d000dec80560d1c800028080049d05a750805a0827f9d00006c8108080042700932482724705e8009008005512396f88270,
  0x94838005e07ded4001e0802af1000de0800c2c8878009e083434300025c800408006bb0781148026080022302b3b8802a57c9dc0076305e0800441298b0002218ebd4015001ac4c01a6080959f000500800ab3004c005a0803cd100bec8800e0cc2041000004804e083acbd000380803c75944801140800a756b816081e008050d50117a082be08030290080d481120cac80004208012bf0b60948002080266900249880460801223000eac801a084e91f0000e8803408086a70002d0801299e3f4000e024550002e5c5d0400480802c4100099c80364d1618001a26c21c002227cfc00236868cc400ac2800007361d4c808a0800eed0064c8800c1ab0b0018208006c50160cc817425ff1c0138029f5c002a080146f001ba08018b587f0004c0813e910003d88008023f3800460dd274001a08001a300c2f8805e68fd9c006c,
  0x80002f0800407160d11003c1f0908007a07d10401b0080402101192481962bd8c8002401cbf0006808016ed08f9e081b00802d890005008012081167700028480480801181001d9c837c08607c002a884d000044156a7800340802fcf01647080600937b000840804879008568800208010e70e4164801e08025ab0446688006194ac4004608134bf0000f080180573c0011602db9c0010080c59b002d24816209155d9000030815e087f4c001208000490a717080963375d402100587ec016c08002f5019b0c806608000c108001910b5621000608101ab00119480664ace38000c08012b305e17080440657f8001c080017b0d5cf08002080006d072eec800a04bee8002008008411957e8809c92f860006408a86310000788026080079f83ee048052294ac80078a8f5e8005a080496303d55481b872ac7c02b0080d52300798c80de01cf9801b208001990169c4801e,
  0x80f63500016880862df55c0004080164f001bcc808408043690003848012080003b08002e30e4be900141f582000fc08007450023c880580845a610000488018049b1800300805f5d000708803c08286930000f08080091f90001802258000520956f4004a04c148002403d300000430e9e8002a2cb35c003024f5dc0020080044301a98c844a16043000161325f4003264c4e0009a082fa4100006c805a0808735003498809e0801feb01e0ec805a026c68001208000ad1be2fc80120800b9300bb408010205c2000ba29d6b400320800bcb395ff88234080015108001a30450210178387570004408047c30006c880282119c800780d02180006080013d080016708601d00360879495000090804208002cf07122c80420800469019cf8802a08008bf014de4800c0801bbf008634800e433de000182cac10000a08000c710572c803e040de000949083880024,
  0x800eef03e558804e0857ae100016c80040e69f4008014c06c006c48314c002e080142f011d308068c75ac0003c0800fb51886d8805e080017b00dd948030081421f0000b480020818ffd0000b8856a08bd5c00060800e570a4458803c4f2a1000100802a2f00d6b0800c4bed4800440800a990315b0808e2a0204004208002c546899080540744d8003e086dda7000034801c085b4b10000cc804e08004eb0a80488078080bb97001c9880660800115068634805a0807cf70023b880440801073150e00816008007eb0d2e4080020ad11c00280dd8d400180808405002394806e168da0000a01a0dc006008ccaeb00002480380350fc0112acbbb80704080160f03b650800a080017f08433c805a06aab8000808003290099f8801008001070ec208800e0808a5f00e134802213cf9800081c5278000c080560f004190802808004630088208030080051b17ebc0800e08040670099bc802e,
  0x8008e1009228803808092570001b8803c78e560005215a07400140335b4006c01a3240018a3cbec0078998f5c020e08007c3b13000802008bdccd000040802408012af105ff8806a0800cb501e96c817012878c02a6084c48300020882c40801c8d0faf90801808003a90082c0803c080481d00b918802a84aedc003a080011b30f7808078081e0b300183080240800067a1c0b8805a673b3c000c382944000c08005db459c848020084a1b300037c8042081041b004e20802808000b51cfe3080a40a41b80004080004f44550080060e67fc003c0800065046f448038080060700f26c80464c068000c6193f8c002c0803bf500b7a4802e0800a490033c0800c783318002c0a3debd00001080180800515490120854c02147801540bb920010415e97800d60e6c64000e08008c3079ed08088080392f028680802a0c6a5c008c0801dd7051a0480664fc2580030,
  0x2691bc0076c3ea30004808006df0e8ce0801e0801147006b34802608449930003688012080041952bcdc805e080e54b000828800e081dab300022c8040080157d002244802608011d1070b708016089fdc003203824000a20800be100617c801008007c96eed94805036cdc400fc080006b0f3514801208069010159a084c80198d0001808016a9011ba080e8080011b0cee50800202007400100402b4003608001610bac00803008164f5002b20806c0825f45000b288054438ae00044098a08000c080811d00d1808046080032b380934802608220090002a8804e0a47ac000c080375d001d9c827a080010d026d00804408009a9bff668800a0800a9f1e0324803244360000460800d870016ec800c705f240050027c34010c0800e210c23ac854e4f6bb8003a1f5864007e64fdb800125c4eac00e408011d701692c803c70dd0c000e8cb088001e25fe94000a,
  0x189900001a83eeac0006326b400396080043f006db4825e02e7a8008e01ba44001808008530051e480180ac0d40054080050902cfac8008bb9e14000487eafc00126fe74800300800c89148ae881ce294fe4012e0805c0b00ae2080180280700084080024102e10880820801ad7010d4c800e08005bf003e38802e08069a30041dc8008080d4e1002e1c80364179700058080044f927fc08018080003b080064708eb31007e79575c00262ac1b8002408017cb08948080760844e370002dc810408a2e5d0000948024022bf4013008de37700006c834a1d3330004c080049307ed3880a29914640012110fd0002008019990033d0801c080295d0007f8802a02177401aa0811c1d002f10805c080011904ba7882b6080f5db0000fc805401f26c001401ea0c0018217ff4000c39a994004c0a341c005c080014b03d5dcc02a109cf0005a,
  0x802ce901c9ec82960800cf13e897080220803c43002a9c807e0801a9307ce90800e01aad4002e16a2f80062391ff4004e03c3e8000a0800be104bc6c807a08001af0371508024080975b003ab8806a44193c00140801d9902f254801e0800335411290801c08db6830000188024053c1000021b9a54008231f03800261127d400426beac802a408015910e3670835004e8b00118080006708001910a1161000226f2b400700bbe840062265688002205cab4001a080011b6aa900800c0800e71005908801202f24c00547f56140006804ad000460816c2d00030c806c29ccc4002a0f81d8005a6e6d2400aa08015171bbed0812a076a4c003608032d1000cf0804408000df0967588018039e7800960b7216900000480040800d81004194801808002bd0067a4800608016550072488020080049d0097b88036080101f0118c4815c08001b10313048082,
  0x8003a102a24081dca9e5980016080681100051c80080873c3900017c807c080300d057b1c802401e834000816fc040040115f74001a0813d9b000a5880060800fb300287c801c0997bc001e091772d000018809e08004a36047bc8012075458001867e3f8002a08089db00d1a480540531f400ba01f418050e0800125080025102793d003601d1c0001ec0cec40024092454002a08000431235b881169ab64c0022080038f006048800635de340066080092b1130a080e60803f6500051480120801159445eb0809a093416d00000c80d2026e98003c04b42000200b39600006086609b00017c809644c48800360a414c009a48e3e80042080055d003fe48006080033506bc8880020801aad02b90c80120800c2f01fa90800c0f73d80016080146f000edc805008426b5000164804e088196d000070801c080025f015888837e044b1402cc100007f957cac8034,
  0x80042703c8e880120801a110070a480360634c8036208adac00e8080001f0b63dc806c0801d4b0254ac801e1641f0000208022ed019064803c20a094001e0800b1100b428800408067bd007c5080087e9b80001e0e2c2400a822a07401442fb4b4005a0d002800061b81f4003a080008b167aa880388285680028b801e8004a081640f00010c80400aef6c00422be1e000200801efd0690a0810c0800df3005bc881fa070de403760cd75801760800251080040901157d009c08c41150000648058080dc85004a6480660800dbd12829880cc21b9d0001a672f8c001608b5123000030801235e74c000218b968006c051b3000120cd80400469c7ce0000c59fda80044081a91b00044080b4af0238002e0800bcb005e2c8012080215b148a58801a080bd9500130c80c405e3a4005008130ff001dd4813c613e240162,
  0xef6d0001e08255790000fc80603071640092af6e50001c08014bd01b678803608a853b00002480aa08080030031b8800c9f2ec000d00253e0003c0800aab002b088062080548f014cbc80300809581001b64801e0812bbd001a4880ac08018370069f080080301a0005e082114900069c801a08277e100011080100800047080016746473102fc3b984802441f0a70003e080d7c00166040680006080027704f83c801a0806db700842880a0080a373000588802c080079f005bd080a20800301018de4815401e7bc007a080050b0651b080780d2880002402be680052083057d0006cc81ec6f01ec0014d4d3a40016080125305e758800e08000ef028c348006027040007e02f92c000c06157c004c03012c0086bbeea8002804fed800b6bc21e400a607968000900800d2d536b208332ada49c000a166b4800261d1604000a,
  0x8008230155188202086259f00018c803207c52000b8080315d009f3081400800067080014b6a2951000a0802ecd051abc829a075d68001408013c300df0080060804a1d003bec802a080093502d4a080160800c95788574801251db9000ce4f184c0018083f5d10002a4802e97bb58000e082153f00081480a808003cb0058ac816c0803cdd00354c82c403d0d4018c082e5250002048006423be800080871717000058802a080271700228480360800d8b07c798802a0a1a7c000a0807925001e00804e08032ed0005f480200806be100085c802a08015bb004690804c043068004a166a2c00060813b790001d880100800b5100463880364431fc00c804ef7400d603975000085003c000480c83b000e40800b030033b880b42f3000003611ab2400b85eeec4000208035dd01d1a080840804be90018c882140710d0015208016a90e9bdc83ca0801b4f0010f8801e08006df5be6b48006,
  0xfbb70003408e7319000018800e08001c112ffc4807c0800d69011064800608041650004f8801808ed58006e0801c4500191c80f6080086904e970807e2b183400e20800dc9197fd0817608006f10340648454080092f0b42c481822d5c480016abeeec001453c12c0022080028100a7a0801403ed6800122d06ec002a0800035590800800a0b30f40030048aec00600800373031674804808005cb023ba4804e07a16000420801d0904bc54804208006c506e11880a40388d0010203815c00060801337001c408016090002100003c800281fa900034097c71f00001881940800aab13eb80828e0665d40006cc96e801080593c8019c080078d0194d0800e0d1a5c00ea08005adc3f020802e080163301151480207c2be4007608007f7921e88810a082e01b00007c8088082c1dd000564801e0800137027fd8805408018d10057f08060080038b7028d080cc0277c80038,
  0x806f530006b48008208814005a08045d9000c2080520ad8bc01f40848c1d000184801c0811f0b00014480147ce47c006a0800dab53fbe080060957840014082a49900011c802402e1e4004008004450eb77c801a75a5d00004080058100328880720e616c055a080023317f710800c02d39800840804f63001d90804c081a8b7000228807802e098000202795c001602d918001e795a74002408001cf080026b032f3500682a1694002ab93170003c0802e07000e0880a8066a18005208084ef000234801a0802737000910801c0a1448000e0988e4006402304c0128082c84300052c804608147c7000948805c0803d9104aec0802208010a30052d4800608000350800049078871018004a0d00024424b1800fe04d3d401a8981c6c00540802e1900f20480600803ee10007ec806008024dd01e4a4809e082101d000d88805a080098500568c804809e38c0012,
  0x805d4700041c8004080c365000804805c0806e750027ec80480861181000044800c0800a930b720c809608699490000408010080035f5740e080540804b4301357880ba0afe9c00a2080014b01344080201caf00000408026d500f3d8801a08037c9008aa48058598d7c00a249479000420804847001194802c2bb7dc001e08019970252c880060800d1f00139c800a47bc38003c0805fe301b8a0805a08005d514f94c808414dd74023077c15c00be058d58005c0804b1f00a5b080ea0806c310002b4813008004193a69748006038c100038080023b0f962080600325a000360302fc00300569ec000c5a023c001e0879931000040800a4f6d0400248146ec000e3699680030088313b0000f8803408053fb00090080f6085b87d00003c83aa153bc0007c37a83802d808008f91e6158803a080177b0a884c800c080c2cf000d5c803e080bb270029f080063a41940010,
  0x80029308002a1005f69005a080037713657c801e08042730003b8803c2aaa50000a08002570800445009355003c081d42b000864800e0705c8006a0800b111bcbf4800c06291c003c0802029002904801808019ab00659480ce081807d002698800c08008a50035008048a7cff000ee08000fb435b048006080028702cb08827c107cd00308b6eb80001e0253b403c40800a8107f80c80084591840076080001f11b5c08048080043f017850805c0252280028080b587004c08801808b69b10000a88002080089f0da96c8028080dd5f0004ec804aa52e10008808003f150cd00800e0800d2d019814801208003c7280540800c080417701734880180809c5f000c688004084aac10000308012080634f0016bc805c0776e400660800683010dc8809614dea400fa080050916c4b88030022c380030080051b003f48803240063c00280800067080028710ebf5047c080562f012b8c822c080335b025e2480aa08004fda49ab080040865c8001a,
  0x802fcf004f008030080003508000431d07e1000ac56fac00320800a3100836880300550a800788458e800ea01e8a400780800f4f04609481d20800295051f3080fc08007610244c8814c09b0e002da7f6704002a08045bb04f7588008080bf7b000218807008008ef032f588078080071f002028805401a2b00042081577b001d64810e24e610001802538000180b2ad00008080074b0143c08028d45170000808000bf08001fd1b31a100242d0628001803963800b83da20800920533ec002416b464015008193e100085c807808c47400a208046e5001a088030080078b6aa068801c0801d5302a660800c0800b2976dbf8802c08007db029cb0802424a978066c08004d5009b90801208004fd03966480100801df91a30648014080064700862c801008118ed004ddc80360800b1b085d8880423c6b7c003c08005fb4aa864805a789318005408004c703edc081ec08005930b6f588008,
  0x8006bb39dd0c803a0800529041250803808016d32cffe0833492aeb8003822c568011208023b100a2b481d42644ec003008007cd087ce4800811b0cc009c08002837cae948028080275f0e736c80323b97e000be080116303f054806c42dd3400242c82e400480e220c008c1c2f8c001601f6b000c808000659550a0801e11699c007e0804e910058a88078b5fe08020a0696a401920800a49204e8083c605fa7c00180800fad01252480100ae78c001a0807169007910800405f328000e6f5eac010c08001afd4268c800c50c8bc001203cbb800cc080267b064da080240f949801200801d890276a88092024254002e08000c50c38e8802a043fec001208039bf000d20802648949c00100802b3100edfc800608067790008e880b67bfb0c004e08072ef00b4a0801618035400d22800003b626b080840803f5f0005888044,
  0x35d2000ba080de3b0002a480962a25c0001608000a70d686c808c08000e5136d848072080055d08009a300294900540a1391100001080a60800cf7034fa4810a098ad000547da4a80004171a2000aa0808f6500e4a4809a080026b5a67c8813e0800b1b451bcc801401c174003608000a301f23880ba080013d04b2e480f408000f1188dfc854608025bd0047a080065a2ae400662b01e8003c08014e700129080140800df302f9f8801e08b4d8d000034804e8444f000541e4838001c080075167b810807a084e75b0002a4802408006110035fc8022080443b024990800e0804b1300764c80b80809f7d00084c80b015fe2c0118986b8c006608006d3008b38800e3d0594000a05b6980008080b5ff0017f8801c08013ed0627f08018091f200024080028700a93880206a2718000c08000ad0521808058082515f0000908026080df55007a448022080008b08004cd0273c100260801b37106624808ed6bf18010a,
  0x7993b40022a29b88000e0591bc008808009350027b4804a080037107d6d8800a0374f40056a863280034023a00005a8660dc006c050d240168083f85d00015c823a1cc0b000960888bd10000cc8002080028374cc0080720805b4b0005bc807c0802479000b1c801a055c10004e08026f500dec4801608018d71b26888044080095f0024a08042080b7d30029ec808408025cd005744804829e66c0030080083309d01c809a01dfd0031212942c011a0800e9b003f18800202963c001e2d3218003c188ea00006084337b0001cc800c092f1a500001c800608062dd000430805208004fd0047f480b608003e51a2ea0800c08012230023d8801c0268b0003208001b1010c6c80a808003970b318c800a02e428000c0a9d70002640eafc0018080013701e914800a0800151018ae0837e080671900054c802a01db5000080e1580004807d5f00048,
  0x173e8c023c0801e4f0905bc82b0080006d08001a5155c35008c08029ab01516c801e09eb10001607c8540032213b200030080094909b000803c09bed8021a90bacc02b20801ae30182d080380800a6f001a8080180803c17000470800ca8b768005a0806a910013c480120e842000040800295076248801e09354d300000c800808006d907d44c801e229f7000340802e1f003738808405eb6000080198b00058080127305b4a0803208047870008848018877a3c007c0800be9005fac80cc080340f0026dc81d608017c912c5908150d39c70047801b24002d815b3f00036047ddc0022080071f0fa4a0801a41ae5c00060f82a000400803b890008a08006069f3c0032080006d456b90804608073930013ec803e67ecb8002e080179b0326dc802008019ab000e24801608014a1008d60801216a88c000e72a76001900934800042080018db9a4748068,
  0x291f3c003008020ff00ed9c8012080029510ac70806812fb80003c0806cb300636880120801b4f02b5f4803a9ff510002c08069e50023a88018081698000608039bf021e2480244c39fc00700812763000144803c06482400504c9db40076080062f15bc1080da2bb2b400245aba64002402399c00160829c9f0000c080601c12800048080040f0818d0803c0807d03012d68802611b96400060409a0004e06b80c005808002e3055e9c81f20801fbb020c70833808001eb00ad80800a080018d034a34800208005159aed588058019c9800140eefd0016605a4ec000c0800989002e74825803633c00120805d19008868802c0802773000e808006085bc7b0000dc8070081b6970002ac801a1c32a0002a35a994005408000df0c1b14806a08015110017708062080c47300327480a60800101032580800e0807ba100061c8052080048b23c940803e10f19c0094,
  0x800b8d00eb28800c080014b00c700801e080096b302d74800a0829731000090840e08002dd080037101c23d0008041c2c000408003c701026c807e84438000a2082bbc7000294800e205fa0001808006a1005470800401a268000c08e847500003080540805e9f001098805410cc8000aa242d5c03fa0801afb06db78803e087b12700013c808406fe0c002214c19000b608099cd0003ac805a08000b5080033701c39100820803037002f94802a0cf9480012081e58d00021c804e08125cb000108815899b638014a080215b0de3ac813e08b9d490000288058080232f008538805a098429700000c800c08007bb0e67e48036080099b005bb0800e4bb5fc00640800277094fa4801e350b50005a0804c6700a6148014080c839000544802402d36400060808fd5001f40800a08000b501539c801e08016cf05889080f0080051508ab1082160a499400ea736350016a0461a4029408091030002e481cc03ac140054,
  0x800653014604810e187f68007a261814002e0801931021e8881040803ad503a300805a0270d4007c01e8dc0008189034002a080109100193082d60243f4009a76c3b001f499af1800160439d4000e05de6000040801e89001f3880489674e800620801813001174802e08032a7003018807a08078850018ec8016163f98003c08020b1045f30801a08191ad00056c8064080062b080075100405d006821cf94001c0802f51002e2c80bc0801e250cd2a480700802ba90158c4800c08118c9004dc4801a172fa800463fd8cc008c080244d00767c80c408163f7000bac8144080047f004bcc804a08235f3000b2084ec0a1095b000008801e07831c00a002c82c004e0804b0b03ca5080300ea7b000600800bcb05f970806c01a98800620801073001004804008006d30d2d7480600800f07002184801e52f0f8000e08002f500a0048058080008908001cf0f966d0080080458f008d2c814a,
  0x600ffc00180b3a8400300800dcd3c0d5c80b4080016101b2c4809e2bd948017852d268004a077ce400a0080c27d00048c81380823035000474802055400c00780800bfb623f8c808a083f9c700005080520814e7b000edc806697512000303e3ac00062080030101688c80040811b310001ec804a0800059080008b16f8e1000a080134f0216cc8020080025105ff148052080b9ad00019880b40803079000c0083660802267008ff4802005eafc006a080330701a220800808000d3231fd0801808001c9013a20802a5bd644007e0800493289d30805e01b09c0504080139d023844800e08011c30030d0805208022e5008814801408052eb00056c8010081bfd10005dc800e080050300333880240801bd70060e080301cbe0000461000265011f34806e1ab4d800180800c31001d98802a04c0b400780802065000bb4803c080307d000cac8018080130d002584804c0f816c00ba081f2af0000f08014c52b2801ea,
  0x800af309ec948020083792b00004c807205be20012c52f49800f6271994001008000718eb084800c3467f4008008005ab00687480360a6f63b0000088054937730007208013c3316fe482d0081c93300009484fe083e7e500005080042678580006080113903726c80360ea2d00044080f99d0003f880286a7d48006203f55c0030080868700046c80ca080023300a140800c0808dcb00a2d8806608009eb0419ac801208005ab0065e8802a0800dff00be44806001dde4001208016db0e0e808032080998500047c801008005950086048032080006d080013d09b73900400801445261708801808044db00b5c88080021c28007c526290008a08048310005f4803805ef6c006008017b90062ec80f40802905084a5c80200295f4005449322c00760808acb001d7080600803ba50010b080140ffff8005408001b113da20851608003050800529007a750010080271905f154800e080e567000148801c080050308006070077410042,
  0x1bd40c0144b67cdc01d496aec4002808009ef09a16480200800d872aeec4800a08030a900df50803007ac10000808008f928eda080d608008cb03c3b4800608366c1000378806008010bb0892c88054080022d04e00080d846a9d00008080001f0efb40801608004bda289ac807e08015f7000ca8802a5bafac003c2a425400f002e8e4006e0293300010020f100050d2953000dc05afa801d004d4f800de279874000a081f8cd0002e88030072978004401b1c0006c08007510c37d8809a04fadc0008043ea4010c080157d000d4480380b08fc00a608007d3179c10819808031210146a082ac080179f013a5880800e5088000c081bb69000d9080100801567001470805c080051500c2d8802201d76c007e080009d01b0a8801e0837f85000384801ebcd720012008002e7073020802a0804f09033fcc806e080033512cd70801205c53c0004,
  0x80386500190880a20800d01011f0480142de9a4003c42a3b400720800175111f4080c019dfc000de4bae7c002e083596300010880321006ac00ca0800059080052902fdf1000c0800bcf00979884040806f1101261080180811d11000260801c0800c5f0032e881c408009ef00b2a080ea20614400400800fa10b978480480d0efc001e0800f431891808006030f84000c095cab700000c80a81520ac002c01fe440088077484021c08008dd021ad4805c4e1d74000a080010d129720803008053ab000b40803e08041110012c4802e2487d8000e0e084c007e2ce2d0008808024c5012e40801a084975d0001048328046dc4000619b93000360804a23000414802a0e0b500054085a427000048805a0813363003114801a0a2b2000b4081cc1b000f28802806cf48004a39310c008808005c9710a0c805c62b534008408012d1000cf480888254ec01e8,
  0x8000e30117cc801a080091d010fe880301d8c18030c110f5001d8c2f40000140800097075488800a1abc5c0038081c3cf000604803a0a16a0008c0802bf3000aa88016080518f01ec6c80500e7af400280805bf10168b4800c080015105b7dc80320a2f70005808005fb003480814408008db078b8882f606222401560426e0001e08347050006dc8010080008b08001bb023fdd0066b0e90800060800137080050301f08d004a08126ef0002d8800c0805917000880809c080002b08001c10c2c19008e050e8c00b6080586d002d408018081e20500013082da08035a100b0dc800219250800820800c730302dc803c0800251039594804aa56508003c0804f25035c3080060814999000e24801e080013934d3488016080040f012c54806608005570a1df080567015ac001e080b1bf00129882d42e0980011c08120770025d8808e087ed5500003c800293a498000a080033d0358bc801202dc3000c008000a712225080b4,
  0x8c7f90003c08079570009a88080080010f025948803c080341b003f40803a08008ad00201c814008244d300015485200800a5705f90480980b2564004008005c900744c80060310500026a9b994003cb21f0c0006080a5cb008b008036080004703b464800c12211400060800a9f004e70801e0805761020c2481120279f00030088c4c1000030803208005152193ac810c0de60c0066080002b065e68807e08395c30002ac8150080033d03e19c80440251a40046080321d099a0880800c5e18021408008a5266490833e091af4100002c80344950cc0008662a14006008003290b2b8c800608111d30000d08018080909d000620800c0800a67002af8803c0805633000cd0801c0804d9500220880500802ce300545880d20800a3d2216fc802208006fb02c430812c080abbb00046881ecc63060000608003ad08005e7005f65000849381400600819bdd0000d48046080044f006df8803c019ec0000e080202d00c02c8064,
  0x8001af008430805c0811d530006f8804e080037304d68480460802aeb015db08032083b33b000104802205e1880024080b309007080807204f0440204080fa130012fc809e0ae1a800520e1b040018b4c36c004a064ed000dc01db9803ec0720e001b607ab0c005a0807a5700424080400800ffd03bac08012086eac5000054800605f2b000320dae4c000a3a5558002a5994e4000e08004b1005a68803c08008bf02d95080040800935008a18800216a9a40034400404000c69df74003c0800a31012384803208000c701a758811212a3d4006608001bb0246a880200808021012088815c080139f008f20845a0632dc0044080240b04c214804c94ceb40024405b04002489f4cc009817756c00be0434d0002675b44401ea3a8630008c0851001000118803401b330002608017b30022c480180c78640082,
  0x80059904301880601f4d88009c082869700023080280801421003c0080c6080058f002d9c80d20800779a6263083e008001bb0082f080300801613002270800c08024d70046788096064b04005a080029500b338814803e5c8006608043bd00e754811a08000e902e8a8801a080014b08001cd08ab8d002210000e302961080260806bff00184c806c0982b400ba0800167028f588058969798005c34a1b00010032eb000200289d0003c125968001c0800f590a6fe0803208009eb031c7c803a7125a800500803c4300eac8800408002810a6620814607f0c400880802af1001434851e3e17e8008a089520700002c801070d1e40042bb78b0004a0b0e84005208009f5012b8880ae08032cb09093c803008001850091748006069450002a08000490800083289d1d0012991878009801db28001c13c29000483445e000320805e7500bdc48048080011b08001610aae85005201b5b8009c,
  0x80783d00096c80660d9158005a699b7c026c080078d028ccc80060801ee30993e08022179c0400360dda30005008028d9016e1080d804d1e002d40cc618001408003fd152e70800a1690ec007e3d7940006008008db109c80800c08027b9078978801a08039410027f4800408004cd0315cc806605766001b207319c01b00800ceb0016e4800a0810bbb000258800808193df0000e880280cb1780014080013301190081ce01c2dc005a081a69b000370800a080003d08001190506f50054ccf24c001a670ac000400804e4f00aa40825408002f90cd52881cc165300000ebc153c0004085b0c0006080146f006e70800e082b27100016480820800cfb008a30803e08003d70c259c800a05f8200030db1a40010402cd2800d8186538005e08043cf03021c800608220e500024080ea3a926c01740c5bd40062099dc0003408001510125e88008,
  0x8b36fb00005c818c08e9d050000148076031548009025b888003e0b87cd9000004804612348002420808e73000314802a290698005eaaedf4001e0801bef011f70807208ad27500009c806608030cb0009008012080080f00222c80786eea64001e080465d003ab080600801e2f007a708006316494002c521104018608007bb13798080f608005f307eab48078080169324c59c80240889b03000064802208282050004688024080046900375080360803e0901adfc802608cd6e700003880705b6938003c0801837005340805a0bc3c4004208000fb028ed88044252e0000a001d04002304032a002323f40bc01b837927c001e08ab703000050800c028bc8000a6ad8d4001e43a3e8000c8b9230008c022238002e08bade100003c80320809b93000988801c08043e100144080a208000c7455664803612e610003648771c0042366120004e,
  0x168a440498080550d0016bc801809e29e300000c800e08005170072d08016080017f2526b480980e375c002a2cc560001208028ed000c14801001f32c001453ea8400103f33cc004a122a800016d259c40026749158002e09cb43f00000c802c045a7c007c090954000608000ef1a5a10802a080016f07fc74826c0800b990053d4811205e800006e4d84bc022e080044900501880300436e8039608028d500145480040800ef900342c80420800be9016dd0802c610d18001c08006cd0023a0802c08106c7001768801c0806ae1001e30801e08000970d170c803c12d4ac00840a7d840008088930b00005c804e080025f04f3a8800a0801f91002454801808256f900062480c80826ac70009d48094080001f08000251042a5002a08de181000018808c084dc890003408064080468d002088802408006d306e550800c06d1e8002a1ac6640068080b23f00031480e80800fd903960c82fc,
  0x85fba3000030801808098bf002dc080da08007b5338f7480780808acb000fdc821601fab003420800dc70012dc8016080016703e1c080801d7640003408001cd008958805c0811563000ce080ba08b0f750000c480042a40d400602a6384006608adcd1000078802a0800dc948a79480320b38a0002e08000d3080082301afdd000208002a52ff300807c0808c9f000558801a08014751fc78c80520801acf0042f0802a08008dd03c84c80e0278cbc005e1bc2a000c00827013000060805a08013af04352480ae01f470010808018d10060c08224080019901d9488048080017500a538800c0801d75182a70801e080e61b0001e4804c84ba840012080011b0786d8800208005cb0388c4803423f6dc00620800a75019168808e5089ec006008001df02042481b2080042d08005fb009aa90354080059f0028c0802808017330396f0801408678b90000f8804261054400163680280030080150b01a47880083d2bc800160260ac0018,
  0x8003fd0805a480080802c57002bac801e8a37e800461ffc5c006e080687100050080520800fa3001dac801208020ed001d88801802ca78000e2c45e400220e584800420802a4f04b2f4802405fc34004e080021d0246c0807e080094d0a6aac801e0d44d800aa0290bc0006080083308fd888042080314500049c80120be1000088080064d003a50809004bf30002001d650015c14d268009a4504bc01e20810c3300176082d4c885d8017c080148d05e1c08018080cfef002590808e20bb54000e08c5d4300003880fa08004cf04a7e480720803fad024c00801e0228b40002cfcdc0003a2e9c140050037c04003a08007cf003318803019594800a20800af306c804801e080159701a838803e46c3cc001e0815ad500196081a208009050627b481087dea6400500530140040368dfc00023f405800180868c510000888004,
  0x8013910960788002528d9c000a540540000cadab580012781d64000c11684400420802f4d019de88048c25e18001a0800a75d0c57c801681c4c8001408000e30886d0801e24f8240064080170f280f8c80020ec0c8001e12502c00708fb404004e080005308000c5253ef100d40800293016fb883be080062f008ba481f20811ec9000348802c084bf0002408009f7d2ec18801213a10400041bef4c00381557bc000a08001b702da688096080017b06054c800e047150008404b9c802d49b5bc0002a080711500f294801408129d90003348028080329f01fcd4800c08000470da97c80620800745386d28800c0800c5f1b6a00801001d0a000ce080080500cbec80060e8558003c084bc00012080010f01012c80180803c1f03d384804c08000952ac054803c08020ff00531c81ee080006d0c8f8085be031654000c5bd384000a08004ff14a0d88012,
  0x800dfd073974803208000bf08000c70a0d21001208052a5001e4c8054080062b02bd6c80280a0778700000c800208018d7000c40801e080ca75000e3c802e08805810000788014080001f149600806471239800a4080540d002e30809608004ff009b5c801808a39b1000034804048eebc020608019970d554880dc0800043ae7d1080a80cb10000de08008f90020948062052b8002e029f1c00144080016f22fe78808c080010f0521608066024af400400800595030a8c814a08150c100024080423943ec0020080075101dbf480120803cb502a9b880180800cf10019e880120b79d4005a08007c901d6b0803a1000277023064801e080d8370001e0800e083f04f00004480460800d133253688068080010700d88880d608aff2b000024801208002090152e8800e086d0b70000a481a80800f4307dbd480200800bb700dc64822e3a86b0004808001cf080065500c94101620f039404e60802ac50079d08022081050500054c8008db7e64002803f804005a,
  0x805beb00176882d0080068304749882642d23c00042b95b2c0016cf7710006001d6d000320800bf5012b2c800608004e13b7160804c08000ef186618801208005bf00dcd4800c093864002a03c88800020801c55072514800a032d60003208363c00b20800065025db8807e530ed4001ac408b800280860589000108802c391580007c0deee8001e368a9c0006080011900d2c0801802721000060800277090fb48006287268005a04659c006808026b300a82c80480801aa7011594846c08004631b708c84400803e0500715c8028080250702009480180800989b647a480e008001190b5724810008008db0109ec800e96d4b0001e080300d010714800c1ebb1c000a08533350003488048ae1ea8003c08065fb009b40801a12661c000601cd80007e8531e4001e0802e9300d13880040800445020f40803203cbe400301561cc001c,
  0x80025700628480ca0824a490004c8802008001bb0800265047a090072222e2c003608064db00ba2880b405f1b000104695300020082c8f7000190805208000d301d0948008896f0c00180800e8f021404800a068208006008013670044e8806e15287c00d68e87b0001e0854c4000e08002c547642880480800409d5d6a8802a01de94004c08009fd002b2c801a0800f7f002f9880e40326c001fc05f7a807a608006bb007edc80041d4b7c00500257d4000c0808bfd00d9fc80060246d0001c24796800240e8b900018040e000018080005911e8f0806ecf6b3c000a0800137080036d00fea1004808001f71eeeb0800e090e74001603b8f8001e450984000808c64b500004c807e08006ad563cc08012080078d00a504801222f628005e21f2c4007e0801f6704e0c0803e0cdb3f10000048142ba21c0005439bc88000208036d1003bec8336,
  0xe71bc001424e014004658da1800360e2c44003c08001b7013494801405476c0060080007f2aa60c807209d1833000008802e0818f35000294812208023a7043cd88214082b60f00018080b00816f0f000520800a08090c5000fcc80662e8240005402f4d8008c0800133080015b0af581012c0806421009c088102080051500a52c803a08048970008708078b9b2c0006c1bd6f800140800287080031d01ea41000c01b008008a02ecc4007e08087590055d881c806c90800d608000b5080010d0ba4750030aa3ea400380802bfd00343480341fd04c00480811cb30000fc80120806df70002d080140cdb68007608032630006fc80c819e6740052021408017a0807e47000504802a08000b502dd20801e048954035a080094911a69080180803457014c408032080044300ed04807e0800cb9560de0802a08001990103c4806649274000101a7120001ab4e534023801e42c0260,
  0x809ce300146880fc08004a90141508010080109d002a30800c08021f100274880380800b9900144880100805975000fd8805a2fba4c000e0dd3a800244c343000285255a000320801b2f02f27c804e08002690ec920801687dd34002419f104000e155a50011e0800ceb057d1480a8080031dc14f3480483f1e84008a08002a1010560832a081d8b500008482c60d35800034080006106ac98801208011590159cc801408470e300013c801e080009509bd5080ba08167cf00031c803071f474005808636b50001a4806e1e18b001f608006830510e481880c035c004008003c78e3fd4801a3ec080004208007cd4185d4800c0c64627000004801e1f611800520f0f84001e31c7880012098db0500000c800c08000df01bd4484aa0800239028308810a08005e701075480282159f400080806b59003ba4802e08004cf042e58802a08004250036248020081ab01000c14808401c45c0010,
  0x8002393b3a78800608038dd001674801a24f2c80012085533d000124800a0908c2b0000308042087c14d0000248092080055d031028800a081675d0005948054080018505eb9c800e0806971001730814208004450f58a480120807bef016f9882f00800593d63fd8802e029694002637c9c0000c1c9558000c08e810001c082c1a70007f880e40804417005a908090080356f05df908060080020b031110816a0e7c5c0208080585b0006cc820608077e100814080b80877a77000030800808057d3006f40809009a314d000020800a080080500252c8006080001d08001c1101d01412eba740c00c4080059312743480c20805077005df880c405de7000320801a2f0029fc800c082368d0000648036063458002e080045d4846bc812008ae1c700006c800c0801f990013ec80500800e2f001054805208ce5cd000030802ac16374001a064ac8010603f57c006077b98c00aa0817c1700021884c8298d48012c0801237001160812c,
  0x5bd0a0000e0357c40012c189a000460b787c01581ef0d402f417fdf401081c420c0010080cfc5000b7c8066100008953e68080080712f0000c17391800102e5258005437101000380bb8e0006001baa0051a0328d4006c04848c002a0e3d00001e080006108000c150c10d400ca8102c0012083dedd00034880180800bc3186948800808007f764fa98806008219050000f880100801c2d021d9880380800209017228800a022254005a080bbf9002fd0800808226b1000b6080ba08116e700208c801808115930009bc8022080007108d8588014207e500028080444b004d40801221375c0026088d98f0000b081d803e7600122081909f00026c813e0800377715a608568263eb000200a8310002808296a100018080bc080da9f00443880489fd2b8002e0803cf7000dd4809e080217d0356e080281baf50003c1e66480018,
  0x809d3100135c832a0488d00008080174100afc080120803541008e1c8016293a900014031fe80048247918003a0800a6f092e5c80020808cab0002c080361005ac001e0800cb55195688034080eb630017708014080364d002738803032c5b80016d09e5400020f044800d802c2a80054080f175000160800619fabc00220800833009930803e5aae7c00185b6204004802236c000a08000a70d0980805c18429800488ba69800060807f4b00b374801236ae88003c08028970aecb08042bdfc3400a614d0c000680800b1b001550828002f07000127a838c001a080bfdd0008c8805208018770021fc800c08022090422dc867e0803c6500a3e0803215e204006c13c084001c080035503672c800e0802f4d0021b08010c230d00002088a98900010c800a08036e9000c7880383bfc78001e07714400160ad3400030,
  0x8006f73065b080280800251317f40826a080434f001b24801e080019901593081aa4fe81c01da09e90f7000018809608010e704d94c82be0eda800020083734b0005c080064b376c0006080047f08d238801c08000fb08002090319b100b608b7a7b00004c807208019ed01a920802a030b74001206bca80004080c7750056a0805646e2740042c1cc70002e1f45140054080796900267c815e0459b0006423923800260800025080011b5db9ed016001fefc000e080007f1e5d40807201b0ec000a08000c108000ef01ab3901ecb75fd00326172424002a09afc45000010805a080b1e5000254802e0811bdf0006c08126083f98300015c800605ecf8003e373214002a0f9e78000a0627fc00387e2d6400423f6a30000608002570256fc803659d098001c080003508001b10f8e2100380b5a5000881b50a001440800cf70015d880b4951d500168080a4570067e0843e,
  0x80014b080036d0101890026087411d00006480400804cf1017b8c80c608004190149a080b409210fd000048819a0802e010009f480481b2554006008000970b98fc801804cde40022080085304b5408032083e6630003a48022080009506f37880c008085e100fee880c22b92bc02160623f8043e0801f9d0129a4802e182c10001e15cc0c0024080204700074480360800dc700216080602300a0004a080ac09002d4c801c27f3b400b40835c1d00009c8006080179b0019e0800208079ab0071fc808e0800a3d005e80804219941c001414775401ce07c0d800a208019b5000a94821c0809c11001a0c80100800b990140f4801a0804879000f58800a080037700a7ac80723d0c50001a080268103286480420319e8001645a49400300800883574be4800e0800c11001e1080820f0354001a189ef8001622d70c000c0991d400720800d2d256b308042022cbc00240800cc711b94480aa,
  0x194afc0038080027700d42c8016080022d08025080089c91c0000a39b5140036b3b5c0007e13f3ec000c080015108001910553d5003c04da6c000c080024b047a2480d8462e94015e080033d012850802408044a10049b8807633a41c00060801a210214b081560327e401100808dd9001bdc83120802f8108d20083120806a37000a9c80760f8a90003e080007f0ed5a480600800b23001b948022025890000e2963cc000c15430c000a08008e9026868804a08001c108001f709260d0058089c34005a0802e370007b08006080052f0551ac803210b8c0007e0801cf90026bc802e08015d70037c880185939e8001e0807dcb000e04801e080000b9c54c0801e0aa874d00000c8044050704001c0809fa3003ffc801e08004fd021f48801208001df0495e48006040248007e08011a51156d483fc28c65c01e21d3aa0008e2753ac0036a2c288000c08003472d87008084,
  0x43ce0006004a0a0003807ba10003004f2b0002422e7e8003408052c9000d20800c049ff800060b676c0072080921500b3b8804408077b9009d30800a08002654834ec80fc0544ec002a0ac590003cd7d858000e080142f00c04c802a080051500c968800c52d110000a0c5dcc00200804fd9017e9c80360801f6700b4b08070080229100069080c2081543f000124809c08053f5001cfc8030080343702465c829a08010a50062008240524680039008019a3001be0800a08000c5080010f659395000c0e0f1c002408000ef063204808a1764180006080491f0068dc802689e780002411d7b8002e18fe04001e080025708008db00792100300806859009e40804e0804bd900792c802a5ad7700062557c24020a078b0801ec1f0e200010080094f016f80808408082490004c880449069b000b23ad73c000202c678007c080594b0030908012,
  0x8029d500109080461fb15c0032080025f21d54080660806dcd00970c80280966ef100000c80080800f5300292c801c0536dc003e0800ac19d382080281e7e90002a01f5240078080006d080033b0c996d044a083bc17000078801e0800b9302e5cc80080800cb302eeec80240800eed0353448006080069d0ccd58802a08023330084d480160247680006080092500279c803e11471000480800071080035f0fae81037009a7a0003c1c56a80120080341901b018802a3474cc006808004a900bf8c8048080062b003584801e0800e950be988803659150c00307d0c7400480266e400062ddbb0001630b724001a02b3f000043631c80030080120d0a0cf880445e8140005e9253bc000608001610ada78806e9adb94007008000831582a4828299bb08000211210c0018080810500a57c802a08000df0138d080120758cc0042d06fe800581e496805dc,
  0x3f8c400080802ccb05b204803008071c90003ac80fc081debd0002a480ca01bd20022ed5614402d0080222b000c0c804e08006fd95d9188020027ce8004c135f9000ae0800c6d00e58c80022f68f000360806ebf000e2c8036447608006c916d6000180800ed5000fb0804c080904f000618802c02a700009c093e18001209add400160819c1b000348803e082be4300052c82fa02f578013c08013690543308176d93a5c00460800713a9ccf88060080010d02f5f880f85da3280160166ea8001408018d90c1e80801c080457f0012d880721d8a7c0078080088305925c801211dff0000c081070f0006d880620f72c400340811d3b004a1c80240819bb500165c801a2ff5f0004605d18c00449c40e401f605469000500829ff5000110800605170c001e02037800403b47f801fa6e0384002a0247a00198,
  0x800c91165354801e218520007ebd2ba400064c7778001208167ad000ef480480801ab905885480683ca7b401f23ce35001020800295015d4c8148162fe401b26e8f58003a080e87900021c80c808004cf0125848046080059509efe88048253248006c022740002c464348001008000b50e1258800c9acdd000445e5da8006c5cca70002202eb54002002e6cc00540807e9b00082481d249008000e407279802ae0818ac700016c805a0800377009f2881c8080875b0002d8831203ae94001e16bae800468fc2bc006c08003fb003b64801a08096000100800cf7020d008018081282d0005108008233b4000100815f43000420800602e2540036080e869000138803808004930114c880100800755066cd8802a02be24000208000e501bac080dc0801e89002a4881c8047568001408001afb3a5b08048d238c00052,
  0x804b4901a7b4802a08004a36f2b38813e0c74f4021c0800137af8f9c800e072bf80096042fac004814e4e400d608025b1003d5081d60800fa3001f3c8066081a771000118800a0800be94351d4803c0800049056d9c80183d88ac001e165b40004a0365cc002a028a780040080047f0061688248071a38000c129cb0001605bd64003c080179f000a5c8032046238001e08166bd00278c801207b18800b80324a802402d3408020c03274000ee082751700035481c81058ac00b008071f500021480040343d4006813178c000608000f1287690800a01dafc003c95f7b40002080fadf004880804608035a101370480320802a7300cdf08078a4f1a0002a0801777046d6c80168eb96001d0a5f08000de172bf4018047629400220800043080029530498100020800a7f8bd3b4805e0800ce30213c080300800d870973e08042,
  0x8002f90206a08038366cd0004e0b34dc00060594f80024b8448000460800ac101197c817408006cd059cdc81865a2400034808019ed084b108288080514700c8a0809e188e840024080006d55c7fc802808007791bad048074080adc3001054802a06cb90002a08218e30000d4801208000f10f5e1880426bbba400103af77c00061f5888006208005cf11736480c40634a40012080bcb9000dc880740856f0002a080026905b93c80c0099fd9b00001c8034080016110289480180802ab90017dc808608021e5009028809c082b90f0003e080549304480052aa7654005a0821aff000c60803203568c00040823f1d00045c806e049aa8015026753800cc0800aa901c72080780d86b001bc2876080172abc8ac0032080038b01fa30801008d1a070000308078247320001808011450016b0801208005274486bc800e0800119050110809408000df080014b024fd90006,
  0x23dde00018048570006e08008bd1648e4807208241ed0000b080180805ebb008e40810008000bf018fc080f20ff51403f4022c1401aa080b1bf001e60800e0d77f4002a081d2430011508004714d380084080069d4475a0806e081251d002cec80541df8340018080154308204c802408004fd008b3c80061ba6e80004086c1610000308042080d48d000d5c80205c836401a408065ff000724801608365b3000198800e080188f004c24802404ea9c004c02736c0102080131900e838802c08008dd03e50081000809f7d00030080cc0801aab004bd88350080d5f50005c881bc080009d0256f0804675d4dc0042080230b009240801e364584006e04aa88013e04952c00a604d16000a46853d800726608fc00fa0b81400048080064914c8b0801a1ecf9400661038b00046080101f3ee5fc800c0802e0108d354806c0801e070136d4800c1e6f6c001e,
  0x80019913d4548018080b6e30006e4801e08028ed0028f8800eb8a50c00fa3077b8002002249800de0204d4026408046cf0111a480d2a57bd001f208070c701aac4809408009f711664cc0360804087000a68804408718670001d0808889a720004a614b84014a08081df00027880d2035984006a080007108006ad0465c1002a088f54f00003c80120b4d0800200822c550006b8801c01bbd00054080156b046458808a01caac00a2027390001a08007e1006df4803445fe3400180802267001c44801e02c0b8003808dd8cf00002880d008183d90002288024177570003008001a5047d30833e323d8c002e9fb298002408000c508002f50369f1005a08010af00894c807408001b14415748030080150b0010dc8178020a54018004b93c0050021424003c08162d90021c480400800d7900336c80060804577000420803c08035e70538c880021fd7a400540df234002e,
  0x80abfd0002c88010080010d0741d88084080315d0009608054da689800f60800119080048b00d3a5008a07090800060800bdd02fa548050080317300c41c80060810505005000812a083fd5b00036c811a15c228010e08003d1111a5c84ec0800cb90546b48062cb30c0001e03f274002a0800025080043f063471004808020e7003920804208bbc5d00005c802807cbfc002a080014b04a08880c0091c6110000188002080008b08000df03aea500060802b1300b108802a081e143000d7c802a08162550025c0800a08179db0000fc80807273640024b8303c012c14bebc000a081344700013881a611bdcc00040808bd900bae48014080ce2f0039d48004085176f000054803e2f31b800400b0688018608553f900014480bc08043f10134ec80a2091f0d7000010810c08019b50effb882ae08135370001348220080061f002b14801e0801a690f66c0800608086d100255c806e091f480048081c26d0002f8802808002e7080040700bdd9005408000ad014610807e,
  0x87b2c900006080f808000e345b6f0804606b3c4007e08002f927ebc8804a0800c7323c84c81600801ca50139a481d408003591c28f480ba08006f715e628800e0804109003a6c80240807b370005bc80be08019b11ccc388002995674004e08004d5002db8819608005810800593008245013a14cae8002208289cd00095480627b2690003608004430299bc813008012df0f987c80980808233001d2481360435a801e208062ff00a08480ca681b10000e08d76d7000074805a0801e250287c08006081b3b300013c801c101f4c0032022618002e080595d013f448002145118000ad7fc9400aa08001375cf5d0805408050030008f8801c080073709cc3080480800053303660801208037f3003f2482a8b7051402e668ce2000e6080a897008abc80600801aad21df54801e0800fbb059b2880b20800aab1c59fc8002080107b00b27080542d7028005e01c134003c080018d0322d4801a0800e1d009d60801208002775b4a5c805a,
  0x7b325c003a0800c73025e60801a08003050142ac8072081e58d000ff88028080b2bd00337880327abb5c002221ed3001c81be580008608cf03d00001c80420801e6d0035f080420803b5901312480902f0adc00be05db7000ae0800407008e74806202f990002a48adbc003a11c80802a808009a90041c88040080032b012018800e0800989001c54801832dc440046080684b001740807eae0d8c000208001012281c080402043c000860902c1f00001c802a0800557005320801ed5550c0034399924030e0d10e0006408013d9026c58805608002a1094084802a1b7978002e087e2b9000024800205f8e8001208043e100136c804208025190ddc3081a206decc010a080122b0062d880520b1774009602929800320867ee50001f481184665cc000e0800de50046b88004080064100f27080140818a3f000098807e080048101cb048004082b9c30001148132,
  0x800059a14180801a080687100419c81ec0801471001d9c805a07f1c000220802aeb00087c804492394401781104b4016abf6f30012008016db000d108010080fe41002910804208025e1009aec801803fd5c0006080dc850022b08008074000006a080d7270001ec8026080ac7f0001608034431ad8032008000b308000ef31fca9001c08000174f680080020800df3007744800404311c006008043b50260dc806002f88c001229dcf000ba886e0c0012398448000c08007f7001da0807e02aa44012e0c2db800a27906c400360a3ffbd000008801608027b9012174821c08038e30459fc81c20803a4b007ad08002080a37900a10c80060800259064360801808000b302e510805a140edc0010080710500024c801a189e480058081b0e30002b880f20800509012bd4808a0856deb000040807008021b501c32081322fe89c016a584ac80028080675b0160c88060080ba530002e88002,
  0x845b7700007880140809311000370808e0800655019734823c0900f7500005c805818c444000c0822325000ad480300889bb500009c85109317f4011c0800959031c4c801c0804fbb0300848084080514902cf348014114ecc000a0829aad000120803808005a7004f708072082235b0000c4800c2c48840046080160f00496880080801b2f0bd9b8804603d8e4002404ba74001e0800dfd0f3a688018080125300e2388092022634000a08000973ca1a0800208045e300e7f4802a024818001c02b6b0000c08008db0566b8803e08001d300d9dc80d809c5c97000014802a031d1803180800d2d1f60888634733c20003c0256c8000c080789500b67080680836d750004c0802808031390153908006aeb3f40026034748001608055fd0017f4801208024af007068801a2e0684001808000b308001a301439d0052080451100084080320898bc90000ac801808032c903449c8034080042518b58c802a100022d01a1f08078,
  0x83ffd70001e080140802383106418801e09db261000014809a0800fbb004f988150080064d027c1882460806f8300045c806e080166d00d78082ce01e74401b808000ad08000fb218a0500160675180080080075741007880160a848c0020080051545490480425967f80030085b235000088801e0fd84c006408768400420800d1f0243f0802c87bc68000a101994006606f6a800300805f11001818800e08cc7400f0ccf2b400280a5dec00a2081436f00013882b808000b502adc8800e098c01700001c801801ef7c005a081263b00297880600801505000ab880b2080a057002b8c832604c5c8000a01b414005a0ee26000142bbaa8000c0c85a0005a132be4006c196c6c01600804a5d000b7c8012081091b001bf08002080029302f0bc80120801d7106ef18805408001910cbba080420803ee10021a480e8080008301c32c800e25ae70002808414950000608024,
  0x6842fc00468b20c0000c05cbc8009c1353300018081cd930000c0806008001f30b1a8080020804bbb03d15c803a30a458000208043c70009dc806c084c4c50000dc80d6080a75900048080c608000e5080025101b84d007a08002a1046700821a28506c006c0800125080035900de6d0036080275f0cb11880900801a51013428802c08060d901a6f08028080539f001bc0802a080b465000fcc80240800ec3008dcc8020082d061000a5480520813a81000fc0800e041eb4008808002bd07188c81ee080004f08000bf03a79900847744300126080b61b0029ec81c6164f2800b6407504000c08021c10012a480ca08016e508cf40801a1895fc0090080229f001f4c80c408006fb012ad480a808017e10efd24800e08a61db0000b8803a08003fb0258b4807808003c7003ffc80360379980030056688005001a7b8002e080232f00f78c800c080098f0a7f1c806c08002650074c4800208060230007a8808a0822ce700019c80460809ca3006df8800c,
  0x8000fb0800115031bdd002a0279280142080052902e1dc80da080cc2b000a9081ec03002800360810d9b0008548072080049300a1f880122b640c0004081a8c30000fc8006080094d0022b08030080085f001dd080380802c2300052080400800283006c60802404dce800960662340038a8eecc00540800eb7001c94800408000df0188c4804a1c1d3803ee08114eb001ecc8048288ad40104080ded70032b4828c03f1bc013e080131903fed080c608040f70004d4801e08000250c2778800c0800061080007103d3b1000e0804bf70158b4808ab23ee0000c08003fd02ba7880120573ec00109fca14002007ff94000408026050040a48026d6cab0004e08000970b1db480360ac6d800ea08012c100766c803c166eec002a0b8cb8014e080094f56003480ea0223c8000e08030a3008bcc80f608279a10002b0827c782ac8018a48d43400c80801393018b0c802404303c0030,
  0x80006b2adfdc806433660c00a80801951008e2c8384080588d00239483ae3f04f800e00807217000688803c0759500018039b00002e081e20500177c807408035c30054c480960ed670005a7d04ec008a0800ceb0012288010080370300a188800e02059c0018546d6c00280801087080b8c801208013bb0037c8807202c52c00081349740016080112d010f38801408e0b4900002080b2080146f0192b4801a0a58aed00000880ca080113902de4c80506c37ac0256080307d00187881a608005ab207934800a08000710aba68800e05fedc00361ea34000600800445020180802e080655f0056f4801863e8bc00c63b7cd8003208005cf1ef88c807608002873e1b88804409546b7000010802a08009fd00c814803c080033b0073648030a533bc006a0d9a10003008008f5550dd084a637e1c4005814d8040002080189d0014b0801208014b7000b2c80462884800032,
  0x8212950009288028081be53000f488054156ea0000c08006a11a8f98803613cb3c005a25a1d800380808ddf009ed8803c11e94000402307c0000e026ecc004808254c90000a480220e38b0001402e46801740800a210661c0825c080067f005358801e9449ac00aa0875547000148809c0801357003ac08070080c9af004e60802a4baa1c0030080026b0fde0c80085a24f4000a17cf28004a38030c011208016f7090f30811008016ed007d50837c1e1a28001207e234000808020890009f4800a0800b9b095f7080200801337003f70801c08004430321488068027e68002410000f124236080ac08003cb07bb88803e0806db10023ec804c080028d2dfef4800c08096a700120c8020784ad40048080170f15367480760804e19000ea0803c0808cdd00064880620817a0b00024481549cf1bc0014080534700152c80300801b59120724813661ac28009608135c50028a4805c,
  0x1b9324003e01e50801840807b350003c08018080062b608190808c08013270cecc8801202d29c0006080013d080075500d6e9004001dbf800448b7a40019008006fd97cb60804e080d4ab000534806e08008dd01d4b883880802429017a7880200805a67022018808a04ba040006082dc1900005881d80800281011418800e066f3400420986980028080080501a478806c08002590b3040801a0801181002234803a0800e871d3268805078e24800de08016970081648006080006d2dacd080580800209009180807408000e9080095f0125c9002208006850287dc803c3b47bc007272cdf80006080214f017cac8042080351d000498803c0802b31001cb080449b5058006a0c5d24014c0832ecf000334821c080017f4dbf84814e376308008c7543900012080983b0016648034080169f00123c80123f64e0004e027ccc02240c18dc001e08003d72c354083c608019931e4b74801081abb4009e,
  0x11749400460800a850021a8805c083067100010080123021ec002401db8400d80804d5100052c8072080f293000400802476b9f80090083343300005881e008007092c10b8802808015b503d5d880240807877017c40808c0800bcb1a6c0880e4081c6750001608010149040056008000ad080013d092481002808000c1026a308012083e6170001448026080023b0a03c0801c080091d0ccb58802a08000956608648048080078b0031a4801e23b5d8001aa66d44003443f29c000208821b7000038801c717c30003c0800f6b001518801808a4380036029b74001aad7698005a080161900efb480120800d3d008db0801c1f09c800540f7890005402fd18001a01eee401cc27750c008a08045d9004f68817008090250003e882ec080148d0055b080382ab860004e08003fb048b2c801c080962f007bfc80140832cf90000dc80b220598000180874e5d000030802a7b9f3c009c,
  0x8005c905717480020800fb55d2c80814207eccc00120800199013f38800c08179830000c0800c03eb680006081bfb900012c8014080a0f10004c480840f76f4004e083a11b000050820a0800b5700790c86ba0802ea3003788806c2e00d00048080020b0105a0800a02066400420240180012080cdc100345c803c082f8cf00063c808c549f9400047afd24002a0337c8002c0800257189e60800651fb14006408cc82d00005480420800a1f018b2880201b9c0800287f4178001eb343e4001208000bf034f088062080b1f1001ab4801808c993d00001c805208001c1080028304800100300870b2900006080240e9718005617e45c010c02981401206197ac03840824e750001a482a0080008b0800427050bd5006e09fc700094080a71500016880180801ecb07acb880540817e87000630800e10b55c00a880f5fc0004080abbb000864806ebc0ae000286575d00026,
  0x80071303b7488030663ac800b40800b1500960080300800f53022aa08036064b6c0006080089f077d188006186954000e0816d7700250080360800251007d5c80964805d801e004743802fa39636402100800fd300110c80760802ce10005288030080028302aca88018166b180008080025700a98880360817e97000464800608000ef01b8f0801c900e5800240801ae30561908036364bcc00064367e8005408036e900597081b008011270375f08014084916b00020880220800c957c596c808a5d6b700048080167502ce80804a080589700029c801e0802fed009b908730090b9bf00003080020845539000244801608011f500b760803002ea40002c0805c1d000b98806404476000320829203000a04801208acf810000388006971114002407e1dc008801f4dc000e0802c59000568800408018fd0035d0808c0213c8002a5b35ec0012080015d116000801071aba000ae,
  0x80122b00ffdc80760804723032ef8803e080210d066b848018080092b064894801004590c00080803979003efc8006c69790004008f615700003080e6082789b0005a4800a080476f0012f081380800fd3513060820a0800d1f78f2ac81700800a750095248162083409300081881549c138000c20801c8119f4cc80de080050b0f8d40801812c1f000540800a93148fa88082080031d158e1480420800293009ea080080801a170425f0804e0800d8b00913c80a008018b9006144806808065c5006a6480120800463003800800a080074b5ee32480020800851195268804c4ce870000e080017f0da56c8022080cd9f00063080f06f4ef000680801ec1041a4083186d02b0008a0c9314007008009ad01497c80120802e2d002178802a080115f0010148038080614b00f58c82bc0808f830001a4801e08003fd074b808062752234003408004810800649003da500a808002a502c78480480817693000b7c803e0618f800d808003cb0069b8802808014991e96a88018,
  0x311e90000a02bddc009e080017b009c40805a0ab7fc003a080044900f858806608001616c31448026093200014e180f6c00aa0c77300546112e64008e05ac78004e0813f610000fc80380841db50002848022080170910f87880620800c0b030a848028035dcc001808007091289ac80180802acd03a53c805c8c599c003603f5800036080164f090a7c8070080fae7005a3c8020085a23b0000ac800a080545f0046e0806c08020630112388018080383300286880a40f6a1000dc08006530069d882a8d27a98011808010c1003498801a7959ec000a08001394fc7d0801e0802cdb000bdc800e0802c9f09c308806a08030d100062480740803341000a64804808007515a108483460800355028320802c03861800460807e9b0018b4813e08128e300018080e408002ef007a58804a080018d0f484c805808349af00006c8014080386f0173d480964dfb60000c0b47b4300000880047bb400003e,
  0x1e8bc002e8bb06000386c1930002208ece15000024803c0802291001d948086041948001018e418005c080067f180970803aad561400720800175080031d012a09000609c5c4003c0800067051e34803e08b0fa7000028807808001a3015658802208004190345fc800e08117ef000ef88016080049d1e0ce48012041b98004214d1bc000e080683b0129b8807208003a109d3ac80581ee5ec001208016ed005880809c08001190b1f488128080729b001298801c080d4c5000540814008038d50007c086f40800f4d05b6c8800e0803bff000d0480063483b000281a84a0001475731800040817d23000e7080740803cdd00edb880100811f890003188024080003b080004f2c73610002ba7054000a1cb6d8006e08089db0001b480120803d97003c28805e065664000e08002dd4fb850801839e3c0001c0800b893b1bb880ae08009431c04f4809e08037f10004f08070080661d000450805013b2900030,
  0x64374005c1ece540052403830005c3923680024080028d0997f080120801ef700c58c801008a7807000024800e0802947006670801608093970092f4805478ab0c0038080094903fa0c805a080041b134e58801e080259f00062c80a008051a101ae1482520800dfd00196882582a34f800ce08003e500add481243662640288080299b02b2b4800c01ed740024080425b01385480ea08003ad09f1e0800204672c006c169114000c0340f40004081a7a90004a4801aa87bd0007e0800107080050301f9dd00120803b4501df90805a04ca84000608bbb0001e080480b000ac480060521480016080906d00072c802403d524005a9328e0007a080058f00422c8036a72d0000b8c8ac90000c080017b2f6b3880c208065e300a78c805408052970073ac804270bce802ac06a1b004e6034b940070210a44001a080ac93005690800a08001fd080037300b7fd0020,
  0x8000e908001190328d5008006d5bc00161241e8004e04853400ec08001af00b954801008012b3000d5c8008702784002a0a3390011a080010d080033b032f2d025e0805c4b0013c080cc08012b5019c28820440882000400edae0004808571000240800425004b78801e080ee6300012c816808001cd08002ef0113dd004a0aaeaa1000008812a08001d31e501c80264d5a080016073cd40006238fb000ba08007d31b8de4800804be2c00060d2340000a04eccc00fe3f7d300016080035f00417c809e0fdac8000c083b6ed000310803c0b2d0c700000880be08007ed235be480060811d53000c3080180800305005400807201bda403f808087bb00020c8466022ce0005408009d9506178801210ffd40008080109d00d28c8046080121d37def88044033c10006438566800023231740004080091d003e34802407a54400680c105e700000480421e4600003a,
  0x8056ad004a6c80780801025002af480044c275c000e024850002e08109630002ac80660800851135b28801e080c2d500927c803e57df300028311d00004208002e71ed9d4802008003b3049f34800a080062b72139880120802cef02d6e48018578274003e0807079001628801c20a6600060d019a0007e03f42c006c432e7c000230e7b8012c080035b08003a900bab101d2080072701cb9c80020807525000788809402b020004e02cba400d4080060d00e43480b808d4d40044138f04002e083d68700058880320802b330067cc808e0800751050c588086080797300e99c80940b70b4042612cc1801f408036f700242080220800e7141e83c801416efdc0018024dfc00060800a9759c488803608012cd0018a4801208006792393a8803a204bac001a080042dd08d0080600c2ec0000408008590139f8803c080026501884080a801c8300020080e84f001c90802e,
  0xb7274001206c68001660bd2f4009e080116901c288804c0a3c2000180800dab00c150800c3000003d04fa8c03008eb19b00001880505b2c38000a0802987044cc480c0080521500a79480020805cbd0173008052202104002408039ef005c1c807a0802ac50a2560803c21d688004203b47c00401f9ca4000808000b5042c34808a0811221004a80800a080109d17052c8020080235100193c8426165b600150118fc000e2080d20d0042848144084d0c900033c800c080357d002e2c8020080258d0057ac800c08006419f5374804e0800aab63219880ba0820497000724801808011f500ae1480240e975c002a01e578023eaf69440054031a1c001a01b1d0001008224090000f0800c080033b006198804ecd5c6c000c0800e0904fbe4802608136bd0011a88016080023b0126fc800c080061f00462c80d208022730007b0818e08061c700064c8498081a7ad0002cc80de0802519001c488072,
  0x69b0400482f78f4002a0801bd9011f10800e04369400640801fb500174c80d208535fd0000a88042080139106ea9c8024080080f3c369c805404f41c0122080ae130004d0803c2d8b58000ad8a5fc003608002570352f880200bd9e8002808002e3080fe8805408006d34e73e0803808005c92a571080fa08048cd034a94806201e818007c1a32800024080112733ff7880d40830fd1000370841202b59c01be0888d0016c0800925029f8880120f4c2c001e0800c413bfda880082bd938001002e188001a080136700e36c800a08000bf017ac0803c08006bb5d4f08804a0800853324ecc8036021b7800846c5fc000644c6698003c080127104a880802001f9c0001e08404c00240870c3f00014c8022081f555001038804e032604006c0805c4d00978c81dc0800c250982f482c2080fe4d000d98808c08007f7006ef081e02d5a5000b20800d130018fc8074,
  0x1a7cd0001c080007130e5f8804a1921e4008a0801c1905e3f0806a08023c900a8248068287a5c00280801b6500993c800c083aa81000144801288638000240800e570f01988018082ed1d000858806e51a1fc001c25c344001e0802fd1000528808608078850028248058064224061a0849ef500017880466aacc4004e01d9a0004208041f90033fc800e190900000c08000b502b29880469ce37c0062080082106f778801c080022d0dff2080620801ec7000d04803c0800db70147ec8042109ba000060805b67001f5480340fa92c0050338a44001c08053ff00030c80fc05108400a21afb68003808000a32a7718803008003fd051b388006080073700518c8022080007f572d48803e0804b43000b54808a0da3080048080b3770002a8807008c763f00004883f20800a930019c483960810c5b000d48803a084bcbb000054802008024cd002ecc801c08012c100255c801a0a7432d000008806a,
  0xc0d66c00240397f400100a9c2c001208060bf0003188074a808f00040a4fc70002c0801ac900ab9880423a13ec00720211f0008408410ab0000b88208080064d00b2688056080716300094c804694110002780800b99009bb080c60235dc003408000ad02600480260800f6b5f98d08180085fe910001f080e418933800de08001b70bc4d48072080219505bac8801602e3ec003c09062f700003c80189b9ea4004458fb94002e08000b308000bf387811006e08004a367c634802802757c000608021c7078018800e0b0f7400340801247008b74800c24af740030129d1400300812b6b00183c803c080051708eac4801e08005ad146148802c218570019808dfe005e056e620024e6d5a6c0004080022d008bbc802a0800f250529688036029dfc000ea9b5e0002a08013f93125a4800a08606d3000078801e080137b00b61c806e01eaa00048,
  0x80c34f0016088008082fb8005411ec900046bb24bc019838ca0c00a2080017b352470827e0803bcb00094c8472080391d05ef5080922c1434000432d7bc00020804bbb013c4080541780d8001208010c1025ad4807e0806e95004648803c080045d004f00808225110c004a01b29800600596480004703860000c080009d0be3f88006085433700003c80b6080043f01bcd0808e09e88c0080081928900032c807e0800e590eac28802e080141b01b69c80440812f0500011c812015cc6400787809c4007c01d25c002407dd8400120800071080049d022c8100b45bf66800240805f470078908078035a60007e7b7d3401e8080277f006f8c80721c5d30008e252cb4004208006796a8e7083d86ba420001e0812e0b00117c8050a5ca34000a08027950151b0800e0800e95115dd48088080386f0028d4808a08335d700039080300800071080007fd482310026,
  0x800f950f517882ba40309c001e081a16d000088802a059d2c001c029fdc002a053d78001e110b4400300fb64c002a08005db0962e8803c080050b655ad0805a25041c002408001f73987e4800c081b0590003e4807808011270b321480240800065335e44806808004bd00edf480061ab3a80060cb0fd80030080721900068880128c66bc00165bbe88003008000530333d8800e08002654549cc8018160ec4005e080025f35b6b0809c08002f500d2a8801410000174246d08036042e2c006a0800a9f0e859084ac08a8c80478080a53b0001f88084714c60006e08132cb000154800c0c2bf4000c0803a2701619c800427c24c00600800f2900213c8018080ae0500b334802a0cf2880044080183b0f0ac0801608001a308002f904eb4d007a05b7e0000a085ba3f00009c8002080ca090006288030080b6b1001348800a080047f02c07c801a3613a0003c08008c30228688070,
  0x836dbb00029c801e68e2b0002e45a08c00240996dcb00000c803008033ad0022bc80f6080605f022da080fe0804f070007fc804808017630034348060339d0c007671d468043a080022d0cb9e4810c21a8fc0006068bb00062499e94000c0fdb7c008201b8d000120809467002004801208019db01d53880140806475000280808a08007f700829482f203c108006601e6e40032080058f0057b880120801d75001e0480060fe8b8000408005094d2e60803e0800be900796c804608259e10002b8803c080481d000de0807e024fcc003e08005b31bc328801214c1d400ae23e0e80234039f4000721301d40172080efe100055880084418a8008e08018b900ac14805c080125f0142fc800a080003d3ba48080ae086c05900015c801a080102b005710806008008e90bad108048030820001c080008308000ef0344b900180800c0b7cb28880180800823263cb8816a087255f0001048496,
  0x83931c0074080425b0027ec8046080009708000c73c4b01003008004a95093a08042ca6e0c003c080316d019d7c801808042d30018e48036080004798e4b8800c090cf2d00003080440804a450005a8803a08001390142448054080092515fe948012087bfbf000138803c16839000740dc048009a08039bb001c2c80ce080908b000aa880360800419088b8c83285eb03c005a07b22806860a7cec001208000e508002d701d069001e08e22c000c03e1ac000429d24c0024086602f00003c806838305c000a08002ab009450802c096ae8002e025ee40026080e8510015d0800c0800d8d41ee88800402ee90004262bf14006c3ed084005608478e5000088802e0d5b340044285ddc0042080018d02bf40803408003cb0d73e8809e14a1e4000670301000040280980036080003d0bd474806e5d0c40000c087f08001c080006d0aa61081c401bd18004e,
  0x222984004a08007ed2b07908034080025f08002ef027949002a08d9997000054808a080136703eb2080ae080013302afcc81c2046080002408037750009d880bc08001eb08002b303b841004603683401e008012fd001344821c08002650089ac800e0801f75000a60807e08054a9003f4c804c093fcfd000024818c0803a6700ac44804414de9c00160801cb5000b40800c080055700355880aa8cf3ec00660b5af35000008801e090fdb10000348030458d340042175f7800eac2cbfc013e0801e2f00e2b882e284dde4006a080da5f000180800840aed000100800cb30063f0800c385068005c0800f31055b80801c080058f19a8988014080c3cb0013608028080003b08000a703edf1002c0817c03000f38803a0800b99145a9480380820e0d000304800c080013d0253b480d208107fb000208849eae7b4c002e0803d7500054080140804679000f08800a019df4000e08097b1001f588042029d14007cc5679c00c8080187100d13c8034,
  0x8411cd0000a8810808004a90dff38803805c5e8001e0a759c01ae080a37300099080ae082fec05120800c310014f080160805777003aec803c08029d50977c4804e0803a27000ff0800208b1455000034802402f61400422af2e00018080a23100763080c008015110077b0801808067270079008004080445100364880381e975800a6a33914001e080045506db00808a02e494009c080147101266c80b0081742300097480580828715000ad4802008024f70ce9b4823a040f100540080074f005ef08180080181d006f7080c408008270022f8802408000fb5ca4e0800cd2f79800062af8c4008c0801247085544800a2169900018168360010a0e05dc000a39b208000604121400600800161086f4c800e080100f5b17508006023e9c00720957fe1000020806a703104000c0800955002a9c80062e4478006e08025bd02e22c807e080116910943080362628140010,
  0xb2e2001060800fa303eea4801e080006d077448801e08008a507b26482e8080121d3baa448026080a5110002c0803a08000e3011f1c80200f7fac01660800a97a125c0802c08006a11591788018080ac090034e88048080062300a208801e08003d18360448058411894005408bc5c0026080229f0014c880e40808af100688080a00802513015b4080203f0700001808024cd001eb0801e099ae40006063da800460802ed30013748032030b3800a05e981800840807e2f004b9080d8080006b1f0ce0825a08a82c003408019b50084548020b20d3c00364e24e800544bb150001204b424003a08004257a1e8880ec08005db45544080cc0800fef0064888048080134302bd18802a08211c100055c80a808001a3013a74801c0816c390019448042174fd8005608b36bf0000148016080004f2294a080b6080026901eb74804e358f7800de08009eb0032fc80a00265bc0060080020bc91a1c808a,
  0x8000b3096f008096c6d824005a080001d300de080de08008f91acf64809e0805ed9011eb88022080094d014ed4802608020b9001558802e17870400540800e17046ca4804e03b6280110020c98004c0800c0b72b4c0802a38214c000e5a71300046084696900014480600801a9301818c8002325b80002808005171ca4f080b61c147400e408005650859648088080017f08002ab06e4fd001a0aedb801541b17d001ee0800b2900911c80d60800d8d013068818c08027b900fd508020080164f03ba10805456507800d8021c280112047034005401c4f4000c080065b238764807a085cb4b000100807808000ad14713080240a3d480006becebc0196a333b0002a432a8c00784b52ec0020163edc0108760bbc014e0800029080067f06ace100b6071ddc01c608002c505a6d8803608095890006fc8026080099b00325080484f2b20002a1587d40036,
  0x4099f8006c03ddd0005a08977950000cc80064008f0022409d1680012a3640c007608295610000d88018080013d08001851654c9001e08001370925d4801a1b84c8005230c99c0012080006d080008b5674b1002a080009731610480300c8ae400380807b5f018e14800608003fba6e460801e06a0f4000a08005d50a32f080180800f4f01602080c8080007f05e550804c0800fd9002c88808a08118c70002f480205d00d400ea04bef0047208531cd00014480ce080002b080015d0f9e5100480cdf00004602556c0026c0377800b40bd340007831e65001360800617369d8c822a08002ef00ab10801013e690000e08001cf126f7c80820420f0003c08036e3000468806c0806f83008e80804e06e79c000c39d3d4003210f6580058080142f009048800e08001610209b481740820363000124808808002830bc91c802a08007bb0b0490800c0488b8008c0585e00010,
  0x808893003b2c803c34bd9c003a0802b4b0012d88006122a6c007e043e60003608003ad3f2acc801459b7140042080019108007d300d769015008023e30112d8816205b19c00580801b25010bcc802408001bb008a24805472585c0096085d127000198804206b0f4042608026dd002e68800e05c50c00220801c8b01315880ba08001190fec4c808c080044534633c801808026d5001e1c801e08020a1001cf0804c0801d35146058803808c77170000288022080051b00c78c821608007e10077b8800208004cd00cae4805e080009508003fb03b659006206065c00ac080f9b90000fc801a08084650048f880a00c9d38000e0369a4000a5393b800920800065080010d5b3c55002a1ab48001a408082310058a880060802ff500592c8010029b140006080001f0ef100804ec48ef400b60800e7d03fa48800a080062301bbac817008a6f1f00001c8090760e04022e0800265059f3880de02776c002809fb4c008a,
  0x355c400249ce164003c080d45f0025c4803c080095536808c807e6610580030084e2950001a8800c0a8d600078019df00036080050b0356cc80a60800239052668806e06848c009c1ef17c0102080184d1bfbe0805a467a7401360802e37064680821208464030001c4806a08023030d3b788026080108700167c806c2e62c400f424d62c00f60fa41000840221e8001408000650300a080be01d874001e084047d000108800802613800760802cad077004800e03e230000a08001c1019b3c80241a415c002408074b70007ec824008025010debac806c08002c501e87c80980800c5b27f0ec800c08003290b5de4805a01aea8004208001910120dc8042cf7750036009dbd00078080061f050560805e034524002408004d50229ec80022bbf88002a02cdf401780800ceb002ab48110080e08f0009c480120801021003410807008000c5080028d015bd1000e,
  0x80e383005878800c08004bd01e5f081ce442904001e1ddc98000c154fc000580902100026029b6c00221e7c8000185ed7300024080247d003fd8801a0818b990010cc800c08072170164ec801e0862d2f000080803a080041b09bc9480080390f401600f6d7400f80801e2f00711480ac020f9400d2308c7000320801feb0bd84480720373a8003c52ac30006401fcc801d403a4a0009e4cf0cc0034081c26d0005ac805608016bd000a90803c08013af041518800c6b7ec00184023aa802b20804f850017f4800208005033d9c3080720806ef900031480be08073e7000270801a080445100481c803c08003ad092414801208090310001a080462225640002088fc4d0000508022080133702f3948012083371500004880aa08031ed0039c480280800209078d1480440800abd0f8b9c80040805a4d008d8480fecf270800185e9f18001c0801ef7055d708002,
  0x4cc9ac00100805b67008cc4804a456598001008122470008b8800e0800fe900bf24804608011a5001470803811470001723e62bc003847cc8c005875630c000c08001f3058494800e0831cdf0002688010082029f000078804a19ed9c00586397ec006c0801459001c5c8026085d08f00004080cc080230b0361e882260219cc00f8043abc003c08000591936c4822608006493efb9880080800f0b00641880ac039e4000782d78f0021e08011fb00137c804c249e1c001415dd9c0010036cfc00ae08aafb3000048800c08000ad080010f017ac1007a08000f10113448058083b36500030c801435726c004608039af0007f880c601c404003208006ad009e08800408045a30017d0801a080068500794c80420ed5d800189018580084af0780012408002a117ad98807e08194e90000cc84460820ed30001d080520800be9019194822a9e78c8000c9048e0006c,
  0x22eb400240511440072087acdb0000a8800e079354003c08011c30010b480101105ec0038096f0f7000014804608004c108008f5003049003e03633400760817c630000f0806c080001330c138859008010bb0b0968800a0802ac5000c3c800608034a50095b8802a0800053080008b601b85001e08004430172c880180809c49009198801808126a70003a88054381ba000b008000ef135f80802e0801307009ad480187915a4001a2390c0001e0386740006c4af180084899cf0001608024a100635480860800517b5f9a88034019b9000860800c6d261eec805a080118d00fad0818a0801fff010494805c0214e400340801b9d017ea482002074c40046088c2f9000030805608002cf006af484e40802231000cb4805a0806b95019d5880204ba8c8001808002ab009658803c080183700754080460200dc00062ac37800440b98a000060801ae3000ed4801669a2a80030a545a8024e,
  0x3668800280800463007818801208199370000b4806e0810567000b18803a04db740042080064d280170804208004d5138bac802a080013d00dde8802a080074b067974800e0800db70035c8806a081f12d00057c80da0802225000b8080f6565394000a01f980003606588c003e4697480058080492b01c2a88078080da090021a8804e0cf0e4002a08026f500847880d20873f390001bc801203ad40024c0817015001de8802017301800120b97ad7000004800a0800257108ed0805a97e63c001a082c7c1000058801e04932400220832b7f00019880140e6ce0037c0804813008c288050083ff590001b8801e08220df00017c803608040b1001060804608000c502cd3c803cb6f874005a0800727926928808c028750027c080010717bfd8804e0803daf050614802e046020009086dd80008408008db165a088008080c18b000248802802710800920801e01001d3c803c098f26b00001c8154,
  0x800df3770048800c3a4710004608006a31c57148014034634004e0800e3500aba0803408003d7a46208800e0803af3035884801e080adcb003d6080280801ec508d2d080140801a510471888040080092f0055f8801401f6000100794400010a0fcc4c010608004c701dbe0804e0807faf000834806c08007cf002c6480924170b8003c5274b000280800815013680834e08000892f090483f608505b7000108801e0801241059ba4800e080005908001371908e10018087f6a900007080064adf74000c08003b900fa64801608027d10084608014cbd218000c2aec60003a080033d007c44803201a2d8001008088910015a880060813c870000e4802415bb5c0048082be6b000a5c80620ed4400028080017f0d9cb0804a4602ac023a02e40804c2022fe400421640200016085f7ef00003c800cd228bc003208018e500300881fe0d7ac4002e1c73a000320801e6d06565c8072,
  0x805761000474800e083ce21000040801e062c6c00060758c8002a0906b8b00002c80300800a39006194803c16015c003608001af069560810809f3def000010852008000a7080042701545101ac0800d2b06456880340800161013a10803002e470001e080010f3ce73c80060803f7d00172880086e50180030086a38018a0804b070102248014086654007608062ff0066f0800613476c0086a04ae800e208013912fcb4480200ad62400340805e1b00033c803e080565d0002f0804e080aa6b005fe4801c66addc001453b13c00360806a750016d8801c080020b9a5d50800249754c004008002cf5489648072081de6d0001f8806e03fe5c00820800f31623c58802a092b5c007e0800b15291fa882b2036f9c00301814f4009c08004cf00e7fc803608462d9000330868a08000b30248348020080fb930057f4806c19c534002a0801efd0036d080180ac34000100800b9311c3a0802c,
  0x2b70c4001a0808f3f0005a88088080708d000318803c019d10003008009ef02e5f0800c08003e5022e78801291c3ec007a08001751006008058086794500003080066a473c034a08588e3000190810212431c02da036888004a08025310cff04812a08000c104d8508026070264000a08030fb04ef908014080094d002408802e01974c00ba01d8f800620800ce506e524804c07da54002c081314008e080a223000d988020087148000a08005ab017c1c802a08000ad028bc08032317abc000a01cc980006080019923139c800208004cd00ad78801e368444001c0904d4004408d0bc03e208002b300dfc8839008113510004c8800e8cbb640090080bd950029ec800a108c4800f62dcdbc002005c74c001c08001d35ac18c805a0801aad0012308032080048b02497c800c08008290044d4800c080f5cf0013dc804610569000480810c00132,
  0x80321d0184e0814a2a8784038002275c00060801d9f0e54c0805201bf84000203e10800cc0800095080009d05cc010084151aa80052120eac000ca92dbc003208005b376e088808204ec54006c080ded70027548020080083f00acb48018024fec0010099cfaf00000c8030475cbc002a0800107080011b14152900620805bf30053bc81901317b401b0196c8c000e082d07f0000688016080010d01ea1480140800239080091d007c9d00b81c4c64001e0c5fb8001e080035f0532448008126a0c003c1f7f3c00060801795027878809619939c000a0584880078080019105fc2880a40801c55002750815c603628015c08006f10202a0834e0477c400760820b5d000be88138080009d040d88803869bf68005a04a6b400360800cf10992f88024084da230003708028264a8000120801127008e14803c01d01c00967621f800200803aeb030ea88016,
  0x8001070280a88036083962b0004b4810008016ed00ee1480181ca1fc0056a47530007e080981500592c80609997c406761dffb80008136748001008001cf037b78805a0819bb90003b4802408157a90000cc801e0518a0009c08c5c8005008001cd0096288016048eac027e12f3e000ae04deac00120877f09000020801007cf80003804e6d0004ca5a848000e1418bc006a08012971beb08804e0819331000144803cb8b00c0042080d643001a70806001e8700072080197900834c806008000890f515480540ba1d40032082ea7b000080801e08005ab0ce96c802802e50c00900801ebb002f04808c07bd24005e0822ccf00060080200800d692c2240801c08020b100b7d8804208013af003dd4804823931c001e08fb38001e080127100ddf4805c0811eff0001ac80c40804f09000cb4816a4ac1f8013608006c5261204800e0853e570002608040,
  0x313e9000300800e4b5f8050801a080033500892483de08000df305aa080a06a1be00030890ac000a80801565002c1080ae087714001abe53200052080252700c87c806003d92c007468c72c009a08000a3080042703d921002a0802cb3000a8c8020080160f003814801c4c539c00200800565043f04803a0800167018060801422274800d00810df5002cb8804a0802681006d9480161fa418000e080365905b75480880800043039204802c080ac7f00198480600809cd7000344809a0803c8505a7e0842008002dd015660827e080f15500178c801608001a3038238802c9027a0002808073f300183080f0028e900014055eb80036122f2400840854e630000bc80400803e11000ffc8002085c7f500005080284ff3800104573898010c08003b303df20800c067ea8002608140dd000364807c08001a500a434801e2abda80014080219705d3208066056ddc00220800259009cf0808c,
  0x85238500003c80141aab6c0054080471702564c800a08031a9004350806c0800907077f5880200e180800062adb2c007c15033c000608039a70677288020080115f0b67c8828c0803d4301ccb0805408001a3009e28803e160364000adbd3c800da08001c90800359014cfd010009fe64003828607c00f03f5d0400ee08044ab00139881d60802867000bbc806a035268004e397b240024089ad2d00002480841496640020092e04000c23cd4c001808004a3380e9480160803c110008e8808c0800a673ca460803408005e7003528805a1e243c02b40805dad003be481a4165bcc01d4080026900897480160800c2502e8c0805a6d82dc000e0800af30083308024080eef10000f88090081e8bd001708808e66b91c003e080078d027710805808002ab02c4c080543b0f58001212d6d400307d229c002608687d70000b8802a69eeac00a808bbc7b00004481ba,
  0x85d3fd0000f0808a03282c00062eb45000625cb45c04f20800371080043f00f5190330080a47500044880040800dc900bee0800c080038b1075988050080201b0d7438803c080b5ff00019080548c20b80024081de85000280801c02a768003c020310000eae7dd40060020aec0022036ff00038051940002a0800101080042501a325009a0230580042080029500722480129939900020c39470001e143c1400160922e87000048803c0850039000210800611703c00181015ec00a20800aed0108f08008da57e0004208018b30f4c1c806a0813af5000828805608009230060a480e80eb68c0470b01104035e0800e6b0b991080c030e370000c08092c50016c880c26e6624000c0803aa5000fdc803a080006d08001af0598c900546d776000120e955c004a080b3450004e880300b1a28d000008801622983c001208000a705a1c8800c08008e906d0e08006,
  0xe97f4002a08001070b3ee880340801079001cb0802608009e30cda1480720800e57004120806a68fed400080804ec1019dcc803636e450004e114644004008000f101b7a48146080017b0df5e880120801039045db48084100002f90c11c802a083dd89000338800a0800d8d0022bc81980803925013d94837804bffc02220800851113250803243ddf40006062840002208057a1002d0c80120d24f8004408001370b5c7080300477d0001e204a0c0046217d28000208c1a4003001d4940084080155f00858480661b0410001c0800e2f1225c8809e080051b0499ac802e080022d0f76e081dca0fbb8021608005d500356c803609127000340801ea1000f78805008004bd009a88801c080cc59000990815e9d4b3c001808017c906fbec80100800c890036cc80060493f80008080cd9f008c38800c0800d1f0011b0802e0805f650245f48044080019908002330481cd000a59d2280084,
  0xe664000984729f0044808004c708007f7003781002a15f414003203ccf8004601e564000201bfc80006157c6c009a08024850152288012080011b08001a500e575002a080060d002880801408006cd006868802a64dfcc007208000d336d660801008001510800199037e01003c0666d8003c0464d00042080047f08262c806c080e095000dec80860802e5b00fe6880ca02226c01040839f310001dc807608015050110a081404085e000060801f7b02cc5c80c0116d04010e0820f5f000398809008000a38decd8806c080ea19003a0084da5ee064002e2bd31000680800061a1866080180fd99000522343e4001eb03f10000c080043f0a4e68801e0ff80400c6080013301b7b0802a2c8a04001e082e1270000608042be3f74020a0800b47030d6880f811fb78008208307df0001ec80600806ebd001ddc80360800233063e88800208000530800329187875002a08000d3dbfc508042,
  0x80009508003fd021d9500ea08015110f21a0805208003cb0043bc803e0800b472230c08024912818006008006fb016e88803a08002cf0b7294800208008ad064f4080303468a0002a02d5d400120803ad5000b3880067f81e40048080006b037a3c80a81c210c050e08000a307bf6080f80802e37002ad0805a0800dff001a2c837e080007f01c6408004080e071000738803c080136d019740801408004fd007088801062ff280014422350001808007bb0025a0802208005930162e4806eb44f000034200298001e5efbe4002408002810800305009e35000201ee900010100ad000063886440078080134f06867c815e080035f0d472881d40e62f0002e04097400061ae0f801262afc84001819fe84000c4d6de4000608000890263b8802c0673d0005405c2b800540801edd139360800a09ef4c000c6ea48c0036088bf3f0000488048d1daf8003c,
  0x80020901395c806c082f44300008480140804dc9000454800c0807187007c24802a77ad78006c080094f23c6c0801e01ed0c00547de12c0058034cd4002608043eb001720803a046efc000e106f70000a0803df30030248020080064703cd1c802e08122c90018608008087ccc90001108004080204d00cd38808c087bb000c4c74cb8007e40cb24037e08008bf3c39f0810e0805c87000e048408080139d0049d4806608e287d000018801e0803ab70272948012080092301f7e8800808c77bf00005880a20d5fac003612f3c8003008002f53b8408802808003c701cc0880200816741000158802408002c508003e500bfe100120800b8d1cfb1c800c09991c0004080adf50001ec80e608003370e3b90805a080096b2ade64806a021a98001e35efbc0002098ac8001e067ab4000c57067c00900ebe2c0006295708001c0dea50008c0ca588008808035b7000768801a,
  0x884d0700004480062b78a800120ea514006c02338400220803a15031d88802c05ae300018080260f0b0f008024080139d0025e88054080022302a0b0801208074dd000604803a08235c70000d8854804bb1800160725dc006e030260001c081ab37000ca8807a08001e704730c804e08000ef374b2880400806ca900c58880362d593400380800c9100176c807803916c019e01d110010e080159b0024748172143310004808000535703008002131c3c00300802d1d0005148004081237f00080480120801cb70091b080505807b0006401ce18004e03c1a400660628200012080002b08001e72f646d00c00802159007ca482300800409022384813613881001321a162400a20b4ca8000249e4ac002427b0d400ba080067f018f088028242988000837d87800961453940024037db4001852810c001c0800107014ab48384,
  0x80056505331080860c9de400100800557002a5480120802a5f00a20080925e61fc03ea09789210000288040080754d00961880067adbf4011a08003cb0084d88110080229100324881080d3a3801f039e3b80012080179f00698480260e0c68002808000b50458588054080009d0370b08060080007f6f5e50805a524bbc007a0828dab0002688070080de0b002958801808005d5005298800e4ef43c001e0ca100000608044bd003c0480420f5cb00150080035502f71080a00803be30101d0818628ed4402d008007d30299dc803010010400a2080000d170ac0802a0825e4300006c80060818bef000f608036048354003008129e500021c803201dab0009a40785c01e8b5abf4000c080139f005d2c801e0800e5905925880060800e6b004934801c078fcc00720800059029cd0808408b3f8700001880ec6f8e700058094ce00050c7460000820800509004dc48014,
  0x30bcc000608062d50002e080dc0803ed70176b8801861c51800060802c87060cb4804208020c301aec8812007b0d8009808007e1185e4880760814563000bdc804a932db8000c15cc20004608f4cc000813b37c001ca4676c004e1ecc300018080163900c3c0804e03bde4001e4aff8800080800125d5ed9880420800551009cac800608019ab1ad8a8804e43d7f4016c080041b10f92c815e02c22803480802c2f011248803a071cdc002a080247d012e40801e046284001e08002cf00cd98804408006fb49cb4080a8083047f000070812c08073e500053881420800be90837848110b92ccc01020838d6b000050800c0805fa1000688801208f788b000014800a080006b08000d303dc2100800440600022081645d00147c80060808675000b1080202abed0000a03cc6c001e08003470b52c0802a1691dc006c080021da4bf8c80a80804efb013b548084045aec0036,
  0x429744002003405400289dba14002a0800e2700126080680350b00016035a0c000280ffe0004e08051d30008848012080059502fa20809a083cdc00062a79e00066d70fdc00961e0078003005ce08000208175f3001324800c08a2f2300005c806a08188801e208dd76700006482620802975092a90808c01f4c8001c0800be105e140807808007ed1e9a50803608025ab0280a480600800107078f2480cc0803fad000e04800c0804c8d000c3c808a08006cd0a04a082cc263fa8002808002ab0155e8800e0800d3f1d7d6480060801f91088b70800ad75854000c1b34740054080025100897c801208001f3015fa88056080041b004364800a08006a1035d78808638d0a4001e08001250f14b08064082d3cb0000a8801e04485c00020800151080015d0163d90420433258032e57afa400360800191080061f00abc100420800eef0060e48024ad703c00024f42300042,
  0x4ce284004c0800a8ba2f06c80c2110270002235b65c004a0801c4f004ce8803434a2500042030d2c00020800bb70038f8802435dd000100080a1a5003300802c15f328000a1f3d6401e20800d030027b080824116e400260820cc300008080520800e871fc94480b4b8e2dc00080805e1b005e6c800a2413b001d601e8cc01d2080009d075000803808038410052308054033d78005a0b6bf4009a08011d1070b0080d40806c2b00fc588004027e10001816d52001ce4289ac00cc0801bd90009e481467f4ae00018099fb0002e0802ae301b8648026080250100c44880180800853003718800c0800c5b7381c080060802b990047cc80820803b4500177081200800edb014df080384f5b8000401fda0000860326fc00a808011c306ddbc8552080142f000b008012084671b00008c803460d8fc005a0861c0000251571c013c,
  0x8005ad01331081860ba4be1000004800608007134c5a1880283a68a80030082e259000408803608001f703a1dc81ac08003f5097f04810803bf6c00be080024103859883380802a73000a18818601a2940070080cf55000834802a0800a2120a408801e0c13740062080cbb90004d880284aa2b80020220b580102082ea5f00006480760779b8002008003a9008728800a08024cb00a80c804405a7cc002a0801b2f00e6c8800a080065301bf6c80cc08096a901068c807e08002e30121b0800849fb400100080b6e1008640805408036d1002da8800c0800017730c80815e080bf0b006cd4800a08006470c7dd080083424a0005e8eb27c000208009070832a0805808034ff0004508024080b4e3002bf884c87bd2a80060034548000c0214800026020bb400480801e1700759480526a38000032136cac001208709b10000c88082080130700120c80446d850c00169513c0004a,
  0x8030e5001800804ec481ec000615ac6800f2080268f00817480543204640030080585d0042ec82a6080648d000be081ec08001b7acb0088078080768b000d5880880801d41006eb8805a0b0fdc00020800923007fd080d0080036d06939080181107c00002080570100c7648018d6697c0010b22b6400241f83e4001808018eb004a64802c69a95400220801da50e49d8806c075a8000cc38b6380072080da77000144801e07108800021d5b640034083955100042c801aafea48001044a0d8001e9b4edc00806750740030080bee500107c814e0800fa3011af082d808009f51a6f20831608002a50f8d6c803808001a300df9480a60c5d1800180850c80024080004704a1c0808008007cd07cdc0801605de7c0050429a4c004022a3c4007281fa5000d808bd535000060801a08c6b2f00002c800a08005e76fb6888008080015b02ebe8800c,
  0x7b42c00200a9f4c0070318dbc0006080052f00baf0805c0870c8002a080ae2300a05480060bb0e8001055939801460803ae10094ac83fa0802b990924d8807a0802ccb013394802a616cd0002408027a7000638804208012b900648480100800989024504806c987f8400542b0134000226b1e000c40807ded00034880801b2638013002c838000c080098f504ae080080800b8d2460b0806017ab50000468dac8000c0801ead000f90804208000b50afdac81b6080085d005700807a08039cd00071c83d808015672b6b5c809a080010101f398800c08015c100807080c808036bb006b80800a0809c7f0015cc81760800065080023918c08100c66177d4006c7990b402340801d1b0a919c8022080be6f003e70800c0801a23002148801e24f0cc0066700ef0006c08000a308001f3020149005a08005ab00a974805431a4540044080975b00072480304e334c004066990c005a,
  0x1bd144001c02e11c004e06f0d800ba05f82c00c6b1fb58001e2550b4007a080065301f7a8809c74144003100804d410107a084f208251c30000b480021465a800160803c650430a4801801d70c0048080517900099c8032080094d003958801208002ab0173d48006099b78001c0c9c00001a080d415000bb4805a2e6228000425fd1000140800443007e0880100c5a1800920cc65b5000004806a080009508008f501b3f100ae08072ef000954801421404c00880800c6d00515480020d1008002e0800b932daa4c866e0fdf0000580332100038080a55b000560801e128bc4004617bea800680803e33017c08802a6655b400120375100028417d80002008099c700664080240800f5901ac488046c2856c005403afec006cb15694003c08ce2a500002480385336fc00f42b053c013808005a700bc4c8018,
  0x80aa8100026080100803ea103c60080aa05106400340801ee300459c81ce37e078037808068450004388008081d471000098810e03a25c00287ff7ac0138082100d0007bc81f808f5bc008010460c004e08004070166c0802208003551b09e4800615aef0000e18c8a4003a080038f11baa0803e08002b300ac848012147140003c08001a308001a5064fe9004c04797000500802db5010910802a03686c000c18a4a400460800b650054a8801a01c27400360802593006908801c08048070378c08248080280300083081fc08002c500a8188164080245f04481082680801231012ba0822a08039dd00356c800616eac000b2080894d00441c801a0808da70001e88034023dc0000e07795400782d1604005e094a28000202ac74004608d888000c0800dc918c03080060803c11006c3c802c08008ef0ca73c802408533410002cc802a08ae30001e0805e2b0030ac800c,
  0x80b834001c02e62c00d208017410a7520876a699a2400300801a7d0c539c805e08003cb736c50801408005cb530288808408026270102408030027d600048183e30004e74384c002e0800be91ca9b8800608001253cc4ec80e408003e5004c74802a08002c5005a90800e72053c00460800f7f46e0a8801a043934004c08ad92f00003c80860800a81005e70814a02a4640022080074b019c98802008044d7023168800402019000121057bc001e3d8ff001a408031b102bc08802a09b583300000c8054081a26f00018c865008007db04447480a6100000b573000800224398c00160800acf0015308006080370705571c80082ef2dc001e034bb80066b4ca1c004810000432955d4801606b610006c08000590f5088803c049560000619fdc4005408011831c623c8032083f145000268801c14f190002a6c0c9c0026080472f000b9080460851fc500030c8002,
  0x8013810a2d7c80063714e80006080335b0276dc80280800d0f001554802c0d427c00181a1e5c009c08059bd000364800428998c00020800e2100244080042a1968005a08007c9005d54800802071c004e28c64801480199f800248b0980004e2ac6540020189364001e09ac580088216a3800c20838cc00240bc9e4004e09919001800200b0014a08b496d00001c80c0351bcc040e0807b55000340802e12f7d4006e08cf18001008012c1006438802c7ecd700016080009d08c1548036c49158010e13e8c400360800c7380325080a20800283b4407480623674a8000608009e3101474801208151510002c8802806e748000c7d8950007208002231902b4809655224000843cdbd8001e08002390302dc803001a904002a082b43b00007880080801fe1054b1880720950bc000c,
  0x80052f0041a0803008169df00144080c808027b3000e508034c816a8004e080018d3f60cc801808017cb0090548344080c7730025ac83064a235800160820d6b00009c801e26c7000014080017b01b9e8806a08009efa947b480a2080006b08001373a0441006009de00000201ce1c005e0ac2c00072080122300fa74800c080759d0166d4801e1434a8001208000e9010fbc806601c638004a0cca64000a080cfb30085b0800628f17c00321a36000058080289f01fd70800601e6fc0024cdf6a4000208008bd21fd5880480802cff0219e8804c6bab700014090e59300002880462aa92c001ec1f3e00054080115901a9e8802c080580f000f20804219dabc00280800a1f04c35c801208003350bf958800282edcc0010084bad90000b4803001b12c009c083101b000174803820bafc038e0800fb501a5e081d408038990004c88282738264004408049ab01bfac803c,
  0x1e0880028080232f0014b8809263c554031802f8f40120080193300256c8040086f9400300486b40030088c50700003c8048074544006e0801d5d014788816645ea8400bc8ae88400402c3c3400080c8d340004086d2c50000248012080005908000c11286b90026bd694c002208df649000048806c080050b009e10803808021350e36608048080006b1e5c3080708378700056061c9400100807aa100c39c8032283280004021d500013808001911d21d0848c05a0a80012038e2c001a385be00042081558900178c800a08029a1001ea880061b1fd40032b29198006602cc3c003c080006d0beef4802a0800aed01378080180803d370003d0803c08018d7006938804808ab52d0000c8801608009590078fc80485961fc00b401b08400e06a94a40066080181d2093d881260801a4d00509c812c083e76100004c80060888da70000c88064,
  0x8f826000b0080049d00b0c080300803367000fe08034027ac8002c0800a130028608052080fcc500102c80c0086bbc019808005ad01fe3c80263c3c80001818dff000420814cdd0000f4816e03247000180825c130001c0808e08019ed000a8c80480af9d4006c0805c4d0004ec800c0819b910017dc801ea9a7480066082236f00072c805004e6dc001c081683b0002f4803893094c001e13eb1800540805cc9002470802401f85800be08021c100ca5c83720803929001248800c01fa70000808003a93327a08030553dc0005458c978000c0a2500009a0802029002514806e13eb5001cc0bd7c8027609ed9c0090a1c45400485c3004000ed22960002408006a3923168807208fe25d000034800c099a0c00188c4df40018039bec002a026d68000a1aa8c4000e0802dc5014768803c345200003c,
  0x80074b00d47c80e6443a9800240229d00022021bac02a60765c000ae2688b400142caafc002425f2c40030082cecd0003c4801e080076123571880b8653a78006008001c90151388056080df5500193482e0079eb4008c0804043000dac803008029c302af8c8036080103f02c0088010a1f6280024080085d4f617081142a9a68000208062270029ec80120804fdb00032080780800c2f16643080940800d790020b8809208093b5000814833408007097857b480d2031f6801340803217002750801c0800d011b8208803e080275f04cd3c801007c38c001e100000d080004765a061005a0801867006a1480ae23f0d0001208020b90fb6948032080d493002a58803a30027c000608002e3005178802c0800071036b30800a01a2bc004a41b088005aa24124001e08030d1027248807e1794140048080006d080052f023015002a080096b011b2880520b823c0090903c54050a,
  0x8000e3080018d02713d00a2084ca29000328804608092d5001ca4801208055b1000348800c080090700cea0801a08009c7046c648016080025709b64080480801181009f30805c03a3a80010080160f15d038801208057d10018e48024080139f352314824c01992c0474214fec008c080157d2f839c80660800b6fa48c28801e0802903005d94800601a54000283adc70000c0649c8001a0ba3cc70000048016080013d03c8e880440809e510009708040080006108001019ef1f1033c063df8001e268dc400326d1bb800300801f67008d98803c08000a308001b110f701001808092d7000fb0803408a9645000048807808021e9000858803808015b5307ca8800a032334005c0800d01048ee480f071df14003a08000c7ced588844040ac980082a4e59c000208004691833a080160213fc00b6351a58003c0801a2f003170801208011ef0ee67c800a03f1f8001a086d967000044800c6b0b0c001e0800d2104d7108016,
  0x2fe44004408041bf006184802a0b0bdf500000880100801231002e68803208d137500008c80580807187001cbc806008e16e9000024803c0800cc705acb480240800a9f2b12a480ae0c616800060806341022ca4811a08032f90015a880b4080f4750003608032651af403cc02096c01d4192334003008003774ddf8c81680804fd900058c839a034848000c068700001e0811be1000144802608008e1010fe8803a080006d13f3bc80081aec040010081cd9b0005f4807e08001c900a8488012080038f045da4803c08000651be5ec8050be00fc000a04e2b8001e1ea9bc00428c7ca80014080223903fb20805402a6b800180800139080055d00e55900520f1cbc00e00844f270000ac81d208002cf9618c0835c75c1e8012c0806f830003b08012038bfc0064080008b08000e30a2ffd006c0800409015a2c80500804e3500044c80303ed3f400180802d6100d4a480700803d9100d31480080800c310014a48210,
  0x800463591d4c824a70a5e001aa180a74004a0265180024080010d1f78908064735078002607386401720801af3074d488144080632f000810801408000d3080015d177a89003c0800cbb001990800a0ef61c009cadc4e400c201d2c0008208013eb00a614806e0801efd0c4ee08046094554010a080351d00efc0805a0a9724005405741c013273210001600800925006540800e0319c40006080a837001478807006cb2800848224b000c60375fc00442d1fcc0046080e9b9000c3080360dc524015c08024410b487c807e08008ad2fbf508236085f8b700004481f2158260011408558800163806940080080327b005cec80420801d690a62588010d059a8009808043a90004e8809c08009710113c080640800dbd0014e88024080e61b000150810e0801d9f07ccd480180801b4704c1ac804204dca0005008009490333408006080e3c50005148040,
  0xf27f0002014b9f000a0080337f00195080180a5c00002c8239b800040800d2100c9608002080199300133c802e7a6ac0008c08003f5a5c968858e08cf85900007c801e0bd8b0020a080023b0232dc801808002e700e4c4810e0674500024080139d2eae5880b80806f0d0002b880500822997000698800cb0ea00004608000350994bc800c0801633002a2480ba092f28003c468210000e080844f00dff4802883d8ac00020800b1500e300802eaef09c0026080c0310005f8800408019490162f08006062bd40018027804003846402c008eb981880036b3edc403a20800eed07c338802405cdf000e4925638003208030710005ec801e0441680052110544002c0cbd5c0162036c280034080723b010e00803e0810a75001844801e0800f5300ace8802808009a904270880300813b61000f78805404413000da0805ddd002dbc8024,
  0x52a1fc003c080017bb21a24807808003d736746480c208ed8e9000010803a080063d012edc8038641c6c002a07a4b8000c088778d0000208028080079d08dc90840808002dd00b700822e0386dc01e80f8764004e080107b01ee18802e0800c3104dbec8054080ced70002f4803e08410390002f8805e080092504125c809e6594400030821ea0002208081df01319480323a44380040028878007a08001b11b362c80580909ced000024804a081993700010080660396a4005a0821dbb00008080040321d80104080222500355080162c6eec004e08000e301ebe8800e080161518056c80340800463003e648338407e0c00900f47b4011808c003b00002482c402db0401380bdb94004e069a50008077c4b00024452288002208003a100b8a48002080022da346c080180800493039550801eb621fc0022080bb4f0001b0802c02f06800ba06c574000a,
  0x8123fb003ce0808e0813a570015cc80087df05c000c080690100049c801623fa30001408003fb7f66e8801e7d02cc001c10ae8c00200800ac131f96480480cc3175000004801808003d100891480dcab590400b4aa2af400aa01c4e00004027fa8001a08045c7000e54808209c8a000c00800d797f81e0805056fa40025c0803b030232c8807e0803bcb059b14800208004e10364a880100893203000048800c546a500036138c5400aa08013ff00769082e208007f741dab482e608018d106438080fe08015b50d4da4800c0800355008354809a080229d0006a880140800a750a9e50801c082d22f000b58801a159904004c080027708b8fc8008080114504a5e480a0080021d204f3c806208038710006b880040a8a500012a9cd04001e0805671000330806c0800a7b004308800808039cd0018588040082ead50000a8805a08062d70007148006080f485000288801e080006d32181c80360719400012,
  0x803b7b002598803c09c2d000086628c0001008210b5000120807808003350a08908002080003b0c450480368a614000d00511e000063f0aec000c0c768c000e16232000360f8d5c001e0800e3538cd888018c7adc800c608005db3378f480ca4940280354080052f017640807208028c102b2e485040fefdc00c03f1f14001470126c000613bfa000460802da9000744800e0802beb0202a8804608008bf05e7dc804a080add5001a7880041000011c4a0d080020801951000a0c806c5948840028025ac4002001a4ac004e982a180010827298004a04075c005a080e455002ce08012080001f080f5c801e033b8000360801fa50069c4805e08207670005b8816208005cb33045c81ca0bd10000d602490c0074080016101778c826208005150325c882c00b84080072689434002208022db03510080780290700038,
  0x1cdec065e04c0980002080281b007744800a08004090b796080300800c6102388080b6080021d05b2948018080e84f000cc4801607b13800da0e74c4008ea6d088006649341c002408000b325bd148096027d38004a663ee40034080003d080035b04373501280802209001c0c802a08101590017f8800c08d361b00007080423594040034073aac00500dd974003407872c002c0808699000284802a08002cf29b990801208099cb00f64c80ae0800ad9642fb0801e06eb6c004e6447b805c8187d88000c080099b00b910800c03acf8004427ec900034,
]

theorem S0 : RSFrame.seg 52065041000000 52065041997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000111455555110551545555550554555415455555455551555555450451550454450454514551555554514555555555515455455555555555555155551555515415555555544555554555551555555555555555555551154555511555554555555555555555555555555555555555555555555551555555555455555555555551555555555555555555555555555551555555554515555555555455555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065040991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065041000000 52065042000000 52065041997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000111455555110551545555550554555415455555455551555555450451550454450454514551555554514555555555515455455555555555555155551555515415555555544555554555551555555555555555555551154555511555554555555555555555555555555555555555555555555551555555555455555555555551555555555555555555555555555551555555554515555555555455555555555555555555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065041 * 1000000 ≤ n → n < 52065042 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065041000000 52065040991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065041 <= b) (hhi : b < 52065042) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065041 52065042 RSData.cov b hb hlo hhi
