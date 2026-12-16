-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065047
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:35.513481+00:00
-- url     : https://prove2.me/submissions/51ddf71d-c7ec-46bd-a1a4-4c16b2b976d8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065047. Every even n in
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
  0x99ba000260801139006064800a082e7c9000600800611c724004808152210001a4802a01ad30001208001cd007ddc800e4092b00006052e04006c080f13d000e3c80d801ac44004c027b64003609e26bd000018817005a6f8007608010c9118e9c801e50faf0001408005290049e8804057a488001e08057230015b480265e30000136080012501bd44826408304790001ec84d6046de000280800151080050300f5710060080090704b210802008004fd525cb080122b68dc000a07a7a8000e0805fa1000374802a3cfff8002e0800b6500b07c804408005e7003e5c800a08000970eb2f080660841689000384806c0b99dc002a03c7f8000e0800c770148e4801203f99801020802b69001d9c800a08000c704f1a0801408fae8002224443400ce5fdea80030080247f0041f8803c08013d900430080160805c750085d480140800a7b086704809602a5801604,
  0x430bcc004e0803e770005a0802688e8b4008e080b7d300070880020560bc000c0823e5500034480460802a1d0120f0802c08001c91612b8827c1a25400262080d0e700086480bc1dd664003c5d6b44001008009856bd20480360800043244800800c09e0880092a476bc000a10743000180801181036a80800e08021b5000cf4802e0832ecf0000488036081cd410000fc80500809463000694817402c68c02460800329004d788012080005308000e329cf85001c086f037000024802c2a8d140052080013d14853080420806c8f00029480140806a3700026c801608105430000d8804e080fdb700272480b60800ffd07c3f0802e080005938909482ea080033506326081da025d6c002808033fd00180c805402814c001414d1dc0042411178004008000c10253688026081241b003c8c801c3cdbe4003c08004270185ac802404e3240006019de8003608004430a5b64805434d91c0042,
  0x8cd23d000060802008003fdaefe6080040800a491924988002217bf40028080020b3422f4803c080139f000ec48018086e53f00015c801271d8b8000202ccec001e083b255000068807e8744fc014e0843d8f00042081f41c0538005a01cae4000a076dd0001201bf54004e08046a90449d0800c08e398003283f9bc0028049bb4003c07f32c005a08e844700001880bc080067f02968082aa13f884017a080003506c138800c0801d5303a9e080740db238002e03e6f40024082f14001404e8540012246098005a0801ea100658480cc092294006c0827851000794817e6cc7680002381bcc002e02e338002ccce870007208621cb00007481da080243d110368804c08010f109654080cc080006508000b38696b900500800191012328810c08008230087f08026080050b00ce5c825e0800d0f00143881a80800fd3041b98808608011d101682c8028,
  0x80024113e57c801a0809e3b00dfc0807c080042732f268803019a1a800600800c11009f78803808fe4a9000038804c080037725cce080120817195001e9c81aa3a6c08045e01d94400300800cfb00a514800a0c4ba800320827f350000648030080783d00037c8096022aa80024073e4000400c144001b0080045d01fc2080805b4de00052080149f003444812008002f513eb04800e080eabb001ba080240800871001ca880de080011504cedc8028080079f138c9c801801a0ac005a087380d0000d880380808b5700d138803002b358000601cf7c013c080d34b000dd48050080015d87ee34805e08001b10428e8801813ae6800a401d480006c095f3800de08052190009d4802a188df800b20aafd3900000c80260800b23003bd8809a90840c002c0800fa305c71c805e080102b05bb60803e080c2cf0002ec8420080003b23a76c81d40800815002adc81320804be50031b88004080a7c90001b08018,
  0x8899b4002e08000170ae48080360802383001884802a08003fb5ce2c0809008e3200014084159d000068804c032fa000260800c5f7569ac8036080078d2e47c8810008007c912ae4882b808025070232c8800608002a50a5294800208008f50048c880960806dcf01927c803c1b9124001248d960004e06b8fc0048083b7d900053c800460abcc00b00578b4007c0876e1f000114817001df0c02ee4d4ef80010213c7800b010fa7800184566c8003c6c88d00016080363701efb480321f4320003a0800dfd4eaf44804808006fb009b64801e08006d304ea208048080007f15a710803e0acb7c00120800e9b006a70803c08000fb08001eb018aa9004e28e074006c08002a500c82c802408039fb00752c8216020b3000161000011478d94800e0da30800300823a0d0001488088080276b000b588036375b640060039dbc000c8217fc001e08001856820688072,
  0x8017c91d57c48180035d3c00080811f3300094c802a1a6290000c772628001002a0a800b60800d55002194801009ff04b00000c800c080013711d5dc802601ff88005a0804f07000e14800cbbe9dc00d6080079d0347d080140800665010e88801c08059ed001d708012121434001408001253473bc800a0800161013bf0806618c69c006c0801da713e8f48032080337301f8888046057b34009e0800cb30047c0804608007f703ab6c82dc080483d00038480540800a9900204c802c0d395400f60810001003950802e0bb5e4003002b0ec004a3d1b40000ca9c808004e0805e0d00050c80ee08006170b24d080f8044e4002aa08055850252248162c21498002c080268305039080420a258c00360800d21005020804c98191800140249e0001e02aed40022080195b02766080022d1f7c003409804c00502a53fc0024217dec0078,
  0xb0d2c0370080093509e49c80200803d190058b4801e0816fa50011e080100804e0b0003c080624df4bc00160805afb023eb08084049c3800240b2380001a094df5500002c800a678378000e7bc39400160582f0005409691800440813f6d0002c081180806d2b0126908092080c1330094f483ee0818afd000b70800e08010a30acf3c80180804a8f0031dc80662fcde8005e126aa401e2080283101e39881de08001cd08001e701899d003e08037030017c080520a65e4003206dbf8007e08012c133517c801015627c0012da0ce80012081dfa500083480aa6568000016099c0c002008005e7906284801ea0cef800246b0710004024a890001e06654c004e080002b110a18802a072e7c002620cff8001e081316300041c808e43d1c003440800eb900426880400801a1700382880420808353000ec4803608000470846a8804408cfca90000408376,
  0x8f34bb00003c8444cc195c000808088f300cd3c801c131f9400060800641127b48806201b50c00480801f390924ec802e36b988002008025730006f88024080357d00ac60803c08013f3002408800c0801b8305b9f080186e3ae000300fec80000608008e10031f4802e01f218000e08f11d700001c803c0800bfb0383a4800601b688001e087a93f00002c806014c24c0012026c980054294d10001c080022d080051b009a390080080510b001b388010824a78001a08001d30264bc80520802dc500b28080440802ea30775d8806608050e3014bc48028080b70d002514808025a40400722435a800420800565147bfc805208000250800059083df100c6080042701e74480d40800cb53bc7048078081c17500013c8006c59ce000100253800014080068301820880180a5cb47000008806008190670016d880883e19a80054043830006e16426c010c08bec2d00005480ce0426e00072,
  0x11b280006a0802b8d00a34480bc08022e503ba9480302a3104003cbcafd4005403266c008a08005096a74e080160805e7501095c80c23f0950033608083570061e482d0237a6c03d80855c1900004480042716d4003c0801597002de4805014bbdc003408000171b19bc801402a10c001c08024cd000bc480368e1be00002023824005e080013907e12080240801ac9006a08802408002d70375f0802608001f7080021d08d55d001606628800080803d750430e88016ac2ccc000e0803a130070c080180814f95001bb08010080002b238710808a0800c91370e54801e08036bb000ae0800c5ddd2800180813a17000df8808c03bcc00004143b68004208174d100033c801a02c500001c5fe72800120aa1cc00364f5a68006810000174d5ec880f0a46d3800040803455003780807e09ca6f900000c80d2ccb16004aa08bec6f000054803008013df02e2fc803c,
  0x8019490222fc80120831f870008d080446371a8004802b6280034080024b00849080d89a9d40060806ae1001aa03302c00cc05a284005401e92c0046080fd31000db08006080010702163c8024080cae500021c803e1000029a71640807e080863f0001ac800c0822661000c94802208000ef05b758800606b1fc005c0800db701d9e4801603f888001e0800277080028703ab0d001a08090df009c688018027fc8003a080011b018d14802a2ae430002c16aba800187519d8002e0800ad94c668c80600800737d6b06c8108080008908e7ac8048080170f148ee4809808371c0012080035f01a97880700c84780498080d480360bd81180056147e5c00369b6050002a080e275000614801e118880002808025b1029f10808009f7ebd000010804e08004437327c4801c08023f9007764800608000c7421b908006080c69700111c801822148400420801633002c108008,
  0x8374f900022c805408000a70c3d4c807e0727a800ee0276cc00a8080091d20e98c86a2ad785800200800fa7001ce8805a08017b903631c805408020ed00edd4805a6d4f08000a081e611000984804a080b269000f70801e08055a90111948018041c5400160800a670560e880380809ef5003e08801e15746c00b4080f20f003cdc80040800335018c0c806008090e9001b6c80660808423000450801e0c6054000808035bf0057bc80400804f7b00711c802654957800240802ed302761080220800011625fa48002080157f00a798802408006830a2ee0800c080090527bcc88070080526d0003d8809208116bf0000dc804857260c006008034ff000c7c8484080010d025344828a0803d2d00743880900811e6f0004a880c0080058104e8688004080045506939080380807673010400801c0800ae50186d8808c01a4d0002409b5a8007608001eb01218c80a801a43c00262e3b20008e080018d080075700a9ed000c073ac4000c,
  0x169450044e0a9884002a080085f79c44080420800565029e14800801e3940042080770500125880366e281c000c26305400460895f23000078801811a528000e0800139080043f0270f5002808d03870000248014148834001e080470f000448802408074fb01b3708136080b49d00969c801a01987000220800dcd04ff14813e080051101b51080b691ba64000608000ef043648800408e51cf000030805008006fd129eb0802218e6ac006802cb9c001e140180017e080232f000c0c80320b9920006404cd5801b2080014b00c52484de08021350096a8808c080bdef0001608004029598002012b7b800220800337006e1c8014080076d326ecc8022a0d1180032083a0a500016480700dafac010e01ed980012080161b15312c800c0efc7c0008da15a4008e02ec2000200802f110005208078084d1f500013080100801e4f01fe9080020822f030003ac8018,
  0x1ae8000e604f78c03b2080006d04dd90806c080031308003df016cf9002050508800a8052208015612b854007e08804000cc080158f0bedf8805406dd000018080844700b7b0801608020fb002f34802c0804b6d000d1c802a080215b00aca88046087cad50000b4806615f660002008006b900682080040800e710516d8805001a90800340800fe9002fd0801e080006b08000fb03a2b5002a3a5540003c080191b00259881e0080051b717fa885160705b4008608000d302b8108006080fe050011b480060800e7d00f7a88022089b8c0030098d9c0030065cac02fc59bdec001e08000ad014e00802e080088316056c80260209a80082072a14000208cb65d000050801808005030341e0801c04bd68003c08004b1062e50800c080096b00a698803808079cf0005c880187197c8001008039cd0009d8800e04e35c00360801af30cc0708024347eb8005a2071040132,
  0x802ea5002c7885220802eb70007048064080007109318c8042080083f04aef8800c080f72d000ff08014cac49800181605680180080378d0228b880e808005579734e8806ed0960c00cc08000c101300c80121b1790000a08004431a37fc80601617540018080009703b9dc800243dd3800a6085eaff0001a4803c080031d00bf7c81020802ac50244808018ceb3b00032c5ebdc000603c4a001a80805387008670801404b038004208102790001ac825e38e1d8010c0801ad70086d0830839e500000a08095050032c480cc05b08c003c080130714bbb48042080c311001c388038030a1800d808085cd006608804e080223103bee4802a709798001848f9c800240844fc30000508028029b80003601dc1c0068080bb1f006844800a080a1870001b080020a7bac00220800251098a18803c080df67000150804201eb7c003c031bb40054080078d2953148126,
  0x501c000bc1ad21800360800745005d14801c08005811e45548006210468005c0800e710622a0803008005f30a9a8080a2056194003412edfc00da08016e501fd60807008035bf0057c0800811aa30001687554400066340f8003e08012fd001e6480300806ee300034480b89f8a54000202c8e800540801aa700b600804c10cde8004e0800dbd0034d4825e04977000d25891f4000207c2b8009408002f508003710078c1002008001fd074900801e15124c009a0800bcb0060f0805a21e94c003208002f9089bd880ee06cf3c01a01aa86c00dc18a89c008c19568c00d8080207d001b348094091c2c00020ed970006c080c39d004bf880ca022134007e080109301bdc88108080055d0076c880800574d800c0068d8800220800595006bc4809c080e91700114c8006080043f02ba708002080115919c564803a0eda080080,
  0x8003c701d970803e08020a107fbbc80700801a51070584800e8c0db800401fbdf8003e080387101c9cc801c01bd2c004806c4740014153e540010023154000c0800d790d1eec809e080ebb100011880dc60afe0018ea156340052080001718c360803ec2d9dc022c0800ceb00fb1c82b82229540060d9281c005c0828793000074804e5330180016c2d6b40030447744002a33c1f800080800283069de880cad4846400320cd9a00084080055700e7f8808a04d58400d80800bf504203480040807d8f00294c8020119984001c62a30c000816745c0016080007f038028815e4aa73c0124a6b36c01d0233e0c01080dfd8c022280c12000480854f8b00005080be187b6c003615022800380800a1f70aa58803466669000c00802ea3001350801e8588ac00784d18c40012,
  0x800db70401e880180801fe70145f8806ea4d99400d85f537c004031794c01469d62e000a20800b233eda3c801608000470800133243f91003c63e11800140874533000110804803224000a6d70c1c009e0292d8012c0801093001c6084b63097540010080007f080032908cab5001e080005307429880a808476750003188048098aa8004409e6d31000010800c4e75c801fc080033708004b101146100a41dcf48002a04a7ec006c01ccfc002e080edf1001d70801801b360001e0426cc00060800ce5003e28807408537000420834b1900010480823cb928002a39171c0002080217300071080b80809cf10007e080060800de7006354811cd1470404fc1fd3f4006e03cd1800040800067b0dc00809808001b742b71080640237a801e2080875b00025c800608031210048e8800408001bb214bf080b408000c701b8588056a7ab24000c0800419010a54800a,
  0x2dcdb4000c080bbf90014548034d97c6400b41e1314000e09de2a9000010801e5ebf5c00240807ac001808004937fd9a480340800a67005fdc80080805e2b000c1483c6080021d0979e883961034ec002808b286b000024808408009ad00726c8006507378002c080026508004250072510054081e229000148803cae8ed00034080052900a1b8803cb8af1000540806aa3015918801a080032b010fcc801c0800af101c3d4802a1071d800ae385c8c00142692fc004044031c00420b3f4000240800419070a588050089ecd100002880282ec368001808002930b6a48802617fd5c0096080881f0045e080348d48d801e81d438800700803eb9049b48816201f974045c03c504002c080da0b001b4c80b402500c008e080fa130002d0807a08009551fb254800c0804a03016444801e3163b800120805c510051ac801e745bb8000c08503ad0000b08004,
  0x8001af00c450803c080f755000d6880ce18e0bc000608007ebd85bd0801e080071f0047548012080887b002150802e968a9c002c04ab9c00040814513000da48026677258002808005fb028668815c558f6001284061f000c40bce0800620805ed9004b9480100323dc000e083c0970004588090084d55700009880580660a8000e2aa3c400220a5a0806f608003d700738c800808b18f900001c8004180264001408005fb00c91c8016080112d03bdc0801ab6420c0012051a480034040b00000208031ed004dcc80300803e0501474480b808016250028ec802c08003b9084484800c53c744001e1b698000340800779afdbc8802a0800bb9443cdc800e0800d0308a7d8802eb4e154007e0e547000660873ee900002481561a71680038080013d08001f706b829004686f6dc0062061b3800067c0184006c34a48c001e2eab780012,
  0xe3698003008022bd0008d88004b48df0000c08000830c03d8801a080631d0009c48028089315d0000b480540807217000b9480089a706c005a08058c700c728803005e0d8003409ef4000b0080008308000951f6ae14082ac761c01920800c2f205f0883609a390803de08001c900fe64801a120638003c081854d00023080482e550000520804d29000594804a13b72800360837cf100052c800a01a868000208303df00028480120804e3502e660803a0800971003174808c97c82c00160ee6c8001e08002bd031c14801e081e149000210803e05bda40012080010d080026b01913100ba080067910a30c800608009ef0045d0801208033c10296b480f0d3a474022c082ae2f0001d4855e3e1c48002008267e30001a880102ddcc80020d49c18009608002cf03f88c806c50e8440018637ab40024080fcc50003ac800c0450ac0034248694001238c0880024,
  0x801b3b1c0f5080ba083738700060c827e3bc560008e08013270025148542083a4000360800f1701d3cc803a0802a2f0882608062161c140046076e3000180e4ba000680342d0002a0801dd711600c8016081eeef000ed080087acb00000a0802c770006cc800210b21800763e5b0c002c259dcc00220801de11afb2080e01e89e00088080107b45fcf080c033b67000080801885083f00806a34ba44003208137e10033088082080bcf300015c803c08004eb613c8c80304d703c000808002e7377224801209c23800d889d388002e020184071027c0bc00100800cf11bb04c8026021860001e080075100e2fc80583650c400860f43180010080321700c46880123c309c00180801655001df4801a0800c6d1232808036080dd390011ec8012080cce5000190800c2b39e800120603c4000c08169a5001b64800a08071fb000df88008,
  0x840bc00940804c57031ee4801a83f348001e08046c70028848090080277f004d5c8028082e20d000054800c08002e304c11c8012080008b08001df02f37100020803847000c44803008044bd0051348018081a7d10003948016082aa2d0001508132052e5403e00806ca101b68c80060edb60000408018a7000ee8803c08002b3080058100b82101fa0849201000094823e245430013209a494003e1cd090002a08ba00d000034804803a8dc00220e1048002c64913000300801273002210803a05b9ec001808019db04206c800808008bf00795480160802f09003c908042080a3af0008dc803e1def70002801ba800026261674007001f11c00020823f6f0000b080580800371980760808c5504d800a00803941002148808030eac8001003c0d800b427d8c0010808016af009f9080680805189003ee0801008042850006c080140809535006c28800c2654800030753b600028,
  0x817f210000e4804855ffec00060813f87000e10804e1516ec003e080e035001bf8801808ea80f000038804602a44400360824065000510803e952fcc02e2080077300491080820803c53000714800c092964000e0fb8e8002e0800089b028cc8036080064102301080b00d1650012a0889329000024814a08001370147d8841c080039700e2908054054748003a0801ea101a1b480200803d1b016a0c80a0566ff4000e04f208000a08148010027fc804a080059f37a53080308bee30003669613c00dc15b934006214b828002e08017b3002eec807e5ebdb0006259638c003a19d4a8002a6822e40020024bcc002e092568025a04a69c00580914c4002008073bd0003bc80460800607002c28800c0800bf50133e085600800b0355e1a0808408008291610f8801c08282190005a0803ec6a54c00520800fb5122ac080120800e17002ff48044,
  0x8027c500ce9c800a08018df0328088038841cd80016080970d00030c800220fa68000a0802291001adc802608003710a03e8801c08017b900ad1081c2c2405404ee375550000a08002770eee6c801e080161905136080c808002dd04d5d08030260630002e04c4f400a8db489c0050080109d12c8b480420800137010de0802805043000680906800010089c7cd000060802c08008cb0256b8802806c618005608070ab003b2c809c62093c000a670a400006080d2e3002e2c80681a3e3c006c041a04002804c41c00262ccd1003b41075a806b42c24200010080e621002580802648d8ec0040080102b04224c8002080021d012a10801008003d701347080127b3174000e517850000c136a68000a080089b001a3480a8082f04500008480060800bc30917e8800e081e4130000f4800a0801dd700dd28805a045d2c0032069380000a,
  0x80c1e700049880b60807c930022ac801008000ad08002e704c465008c08024cb0e027c80121b4d30002e04278c004a080279d000b60802a0800013080045525f33d00549a243400a608006df0048a884880808c99001b08803a16053c00860802fc3004b88800a3950640002080018d025a908078080008b0f6800803008000f1014b608052257874004e0cc12000120800c11551004806c08004c700627c80ae1f4a4800083a3fb80030080a5290018c880e20a785c01f863399c00680bf7da1000004801609f8880026024c1c000c24cc7400900eaeb40042478ee0009c0802f8100129883ba07fe44013c61e5f400120645d8006e0800c0708bd2c802408e6f6500005c80601cec4c001808000fb0b2e04805a080990d0013f08040080036d03afb08054081a885000498806c080004f02e77080480804111000cc08044113c0801420803b3903d83c821e3ae658004e,
  0x1e6fc001e0800815750348801e992f04003e0811bc70005008030080006508004c1038c6100be4782fc00aa1c98b0000608018e51cae24802203af80011008003a10074e080a00800df30079e080c801d650028ecd5bbc03b41f88ec00160804c8d0017a08026426574007e0614f8004c4e90000054037518009c083210d0004208036082eea1000114800e086d9f30000988028080099b009e28806e0800c41079bc4801c08004a302dc6c80120315f00060080026502e2f081280800b9908ed00802a0bb7b40088080307d07596c800c08002d700558c80264f48e8003604067c00284290cc00242d3a14004805a0b400a208324a900036080060f903c005a01c4a0000c080ae23000ca8800c241bf000384b470000880804969004350801e0808fb3001974800869a8f4004c080be7f00413480480802417011f1c80ea080071f093a988288,
  0x24e22000a40832279000248800618143c00403c6864006809f38c001ed79fc0000a08000611a57f480d80805461003f6c80ec5a7d44075c080023b06808480cc0808ff9011a04802408006fd0032a4802208ca2a300004880780801c3302f7488002027f04000a07dc4000a80800da3348090801e080076d1b3ef48050080031d00fa34804e08003a9220bc8802802ec98000208046250047d4800c0e2a74008801c764000c06167400200804799004c3c80040816a7500011480600800a13002b44806c0814afb001c74801e0800139024f48802a02fa3c018c0804327004efc806c08020a10f0894803e751c78004e085cb4f00028483f6080551b0107808436029d9c006e0806c7d0078c8800a080166f009204800e080033d28c928802e7724640002025e08005a1065a40016acfd58003008ce0800840800cc70034e08014229e28000404cdd0001e,
  0x9fe64800c40800fa70027f084320745440018080006b080011b02c6050002c187280012030d240060080f8770032e480960801b9d0108b8825812215801e017d058000a080141b0182c4800608039fb01da188018080027701ccf8806888a2b80016081637500080480300804645000c54802608001c10b9f0080b47bc578001e080453104766c802208001cd023c8881580215f8005408001eb0289408028080079f0ade50805a08051cb003b9480080800373073c1c800408013d9005bd4807e507828004818f37800240807771004530808408007133a351880b4080003d08000a7419e21000c0800313a94628803c08003fd00579080140801aa718264880481c056803640800527d398f08312080262704f044802a080001f08000e912c079005008002391286f880120436c400a008001c900a194805a2d0ea0005c0800ef90cc35880ac080a0db007890803202ead4004602712000500800745024880805a08014b70011b48016,
  0x39864017601aa9800d8081451f002a0880160452dc0020c0fb440064080268f0008f4801a1314b00004751ab800060560f4002c0438a4004c1a9f6400180804fbb00039c811609dea51000010816e3061f405160800053080020b05b1f9000a0801fbb01782c80120b1ed0000c01c9f8005c0812f9b000920811408013df02a2188016268a7c001e0800481047310805a33848400360801b65001710802c084cb4d000068803408002e76ba3f080660800be108487c80060418f8002c0800fbb3f290080e801a91000500802033013eb0803a080015d08001eb00d1dd002a081006f0002b8803805ebc8008e04f7dc003208865cf00003880280460f800080800c416cc2f8803c08009770703008034080894d000df88084251cd0003c321b880024253b90001eb7933c00c80804445008b24808216da0000540800a758b4b98802608031c3001f8480ba,
  0x1d109c000c0806c9101dcc480140800cbb0015ac804007197c00aa0fdcb800540800e3500100080a894b1f002200d659000c80817527000da080ae0278b4007e0818cb9000928805430752000beaa1624005008009fd008324800a08015f7014010801e0805ba30014c480240802b990151748036080002b080006b10164140e0080103f0425008010082d59900012080c8b3815001ba08003c7041e7480a808006cd0242f481223695f80046080110503ef04801808004cf05f8ec80121064b8005a5161d40036163788000e082d79f00039480dc34a46c003802474c00b80235a40020080b21f0009ec80ae76c8f8004e3ca6b4004609bdf0038c042e7800fa022614000c080094d005ae480021ca00800600800593004088801c0800755024ff08002080105104b58c800c08003fd04bed480960810dd1000148801207b6c4003002e0ac00e8,
  0x16d3e8000c08006530064b080d8056fa00042400f5c015e0800da3004360805401fd0800480844b8001608070bb00134480122f1a980002080a2890002ec802a53c6c0001c08000c7080074f018d69007e01bccc03980800eb15f20fc81180801655003c8481c4038aa401b018a5bc0006080020b05c4e88016080029302081480203d427c000a08006fd0069a8801a0800a5705794c803603c458003c080217d0ed4a0803a080084101110c807248c37801d40813b1100012080aa08057a9004a6c801c47d204000e335af800040800925026370809808003cb0966408084080316d00d2088016086acc006c02ebb4004e03bcb8001408ee217000050807608027c5002c04802405121c0470080890b00044c80f4080425501551c8018080035f01a064800e08003a9080058f007889000a08003cb02085c801ea89bb80006080b1400b60b7520003008018071f43008022,
  0x80035b013388801c29adb0001201a28c005c08000bf2971c480280836c4700021c81702655940124080510700300c838c08001eb0800301020cbd001e23fd38000a0800a97002124801e140a48005c0227e0000a080082300ab54800e0489d00094080312100a2188030082bebf000078819a049da4023450194c00120a80f8001e058634002e023f1000960e38ec0006081359b000108800608008f5c180cc811a080220f0051a880b008024f505e3d880220804e2b03ed5480420805e7500351080de0800bc339015c8002163cf0002a054c4c009001bac4023e0805f7b007d40802411914802c00801bf702e418800a08042970041f4801401ae8400840f6eec000602b778000a08003b3014d0c808a0402000024799c6800960800a99046b2480500800cc701a83c80102a43ec00020c20f80010080003d080007f049ed9001e09abe1900000c80a2,
  0x8014b1000d7c802e0801337000cc080060225240008080d34005a488170000c08011810087c880c60801d4b00f0748024080534700398c802208099950084c080140816565002ac88010082bb590000d8800e4631bc00288c2d1c00560805e490018208042080244d04478c8012081b037001708803408041210004b08026636844002875444c04a008000e50131d4803a080178d003c0080e445bec801fa08003b300e1ec8006328c780070a414f8000808018d9063e488094080067900e5e08228085ed810000f080142271f8001608cd540056080652f0044b08022080025f10fcec80080804801001e14802a0800115085f88803008605e9000028800c0979c7d00001080100800125126d50800c08002811cdb0880140802c6901ba30804808540c7000040802a0802b2700296c801008002d708005ab009f2500982ac3f40030080024b0495ac8018da2a0c000608044d7011a8080cc1b7438001c0800d790603908014,
  0x8095b9007f8c8032a85da00138080b26d004330819e07c73c022008006f10029648024080071f018ec4806ca0113c002a08048970005408014058c18001c0800b9b2ba760801a2cb0ac0052a576980054080016f00e22082120c31ac00ae08006650bc9608016081254b001be48062100010d6f7630808e080315d002b5c816a08351110003808046080398b001fd4807a0800bcb95a50080040805ca700964880500800c73003538805e01a124005a01b8e800840814543001b608044080357d00b878803a325b540008084f7890000bc8072080042d004e5080060800943003e24800a080b9d100435081080800ddb01c8c080260827d3700035c80760d87c800b60800e59058624867c1e684c008608013ff120158822004c788002a0802203002db4800c090ce40026080092b00a5a0800a2eae1400080803e110077fc8048080022d00b39c800a11e6080068b2dfc8003008019a90071d88006,
  0x80050326ab0c811444bf0403160802485000fa8800c1a72a0001e0805683000654801e2f005800360766d4006e0800853004720803a19b56400483000003c47b0c802c085930f00002c8024b4fa54003c0804a3900958480c6693698002808003cb4e5f888012848ab40032accf6000220800757031fd480960811b130003f0801a080033d01276481cc0813d9b000384804e08138110002b883cc08ceb0024809c520000436a63800143c8c9000649bb098000c08020a1000ff08026080366d00368c800402a96c008c08031c708a524800a0826d610005108014080599f01a698805a40168c00101559ac000c0800be110566c803208000f10862188174bd6e9001a2cd9e8400504a62e400040872a25000024803053e1f4000208021af0cfaa0803008000c708001cf092d8101660800985005dfc808a08023e30044a080a40a87e8006608001250b630c8004,
  0xb642a003660802b6f0405b48014068744064e01def00066080c01300042480165fa408003e04abe400067d36b0003c0831e8f000208800c080069d006c80801008002dd5f4720801e080f7c00066e7c780012082e5e90002f4801a1385c000489c6e900004043cf8003808005bf00f48880760801fe10c4df4800e068db00070080205f00279080780424e000b002288000820800065080006d644c050012427518001a080036d1bedac80406f0aec00320e23c000600800a99008d80801c090c69d000018806208017d500c09480280801f4b003444805c0576a400f008006170044a480ca0835c800144d6fe000cc088e9804920802a890628e4807008015f70571d4801e3d89480066081ad3b00033c806c2e46f400140804f6d00085c801603e6d00014683b78004c0808c81010f50800608008ef0205a480500882dc006c,
  0x25d6400e00ac30c000411685c025a08453370000c880222cf0f40026031918006a08001cf00a65c83c602ff28008a12c09c006e081e92f000088801e044d1c00300306c4001c08025cd00912c807a966a90002808006a312606080d2080013d16ea2c801401dbb4000c0800935007a7480240a399c000a080156700d620801455be48000408004097bacb0807808116c3000300807a0806253006dcc80900372ec007e02a73002b207641401e608016f908b4c08190080075501a9a080fe16499c00420800c9d00d8e08048080045dccb3908010080d177000270802008000ad04c130808e054ce40078080538100216c80660309d80054080003b1cd010804a08016190187ac804803a57c001c080040704b7ec8012080f5b10028508026080503f003eb480046ce994002a6240d800080800e7514cc98801c0da340003e4264840052,
  0x800139080040701575d004408004fd0e0374801e3b583804f60802f4b0077dc82b22f3268001a08017f30d2e6c80060801c2b004ad8803c080006d061c10800a2e7214000e0e2d00008208005c900858c80149e876c004008024f70045e4801a1e416000e20800f170a3584800e3886c00030080d7bd0036e0804e0801acf13a36c80340801d4108cbbc80480d15bc003c30ff9c00b00800a75254c84804802af040016080024b00b20880680804c7f020818804c080013d080017505727100361168d40032080017f05df80801008024f5000ae0803001f20001e209d30c00300803f6500205c85e20d97780034567cf000080801433004520801e028814000a08001b18015d08024cbcc2800080800be9003ad880644b50d000a22b950c00300b3b2c002a03f948001a0801ad7026ffc8070021fb400060805b67000af8800c0801253000f0080620808335015fbc8034,
  0x14f8500042028fec001408a341b00004c804208013d900172080160800de500c9e480aa080065b537620803c0807d0900429880160432540078094a2090000248014aaa1940006080587b003db8805419bd7000240815913000f2880460800abd13ba8c803c080007108003c7036dbd006608006a10024d8831e24c5ac00a2084f7804ca0587e4005a08f17f300001080ba080188f02300c8028141b4c000608cdc0006e8276fc002808014750ffc6c8012096f30000e630a64001209f3d0001c0ad838007404313000180f20e000420802c5704819c802205a588003e08007c900fadc8054080797300377c813008013af005cdc803808152650000c48004080094d0530648032080402b048848803c03c1c0002801ccb00074a48c5800c65fedcc012458b57c003202df10004008019970038d0800c08006bb480cd8801808000b51b27a88006,
  0x100002b9e93b880560316cc014a0b5bc800c631747c017e08382000960b7e4c006e08025cd001168800601aa2c003408044fb006024801a0801bd9002e108052080083f01d40c803208000c10654c8808e4194cc000c08009eb003e64801e0851b0b0002288060044e080122080138b02a6ac83780bc045d0000048088080064901251c803c099f14d00002480244459440012080576d007d708018080a32b0080a08044043cd8001c080099b0052e0800603777c01d4080444504ae4480380800f95010804801608015251a5ef0802608000a708000ad8f97f500c0084dba9000154803c0864cdb00008c8066080016708001f3064b8100600829411000340804825111000a20802303002a7480d00951b4000857850c01120343f801b842ada801ae08001bb03cd8c80300800053048abc8096080073702814080f23124c400460812f910002108020052c7000064508bc0036a668e80004,
  0x8006658c86c880f21e7844009a029ee005360800161155294803404e924000606f180000c080062b0db8e880060806439004c148036080041b06d3b0800208003cb0502b480ae03b9b000060800abd006c44801004e17400540674dc000608009f729b170802c01aeb80028080038f0f1f08800e08028030054d48004c529ec0002048c20002208396bf00011480ea08000471f3c08801a10392401ae035c580072082a5770000e4800804f84400940470ac0032209df800f00286d803a20bd805900000480160430f8004a136934000a0802cb7076740804203e90400320802acd0671d880340d0ef000380b8a0000340803cf1023988802008015670e72d881ce090e62f00001c80362ec5d00016080b989000e4c803208001bb024a4080581271d0000c080090703d42880260800305c0c4e480221a31d800261b15d4003a,
  0x1af9ac00f808008e1008d7c8034089a85b0000cc82720877e803e80324a8000c0801da5001e008036080007f080008332e195007e0800ae5017958802c0810a33000f4080120800b3f0343ac806a1976880098081061f00020880d60811ca50003e4806e08037a9019c9080220b82b4007808011c51cdfac804a0e4928001002e6c800680800623002d38801c93e220000e080830b000dc4803a0d977000269563d4004058d72400260270f8002a23771c0004080993b0071948264085b0490001a484da7bf1e0007410755800423db4dc003008003f112b7ec8024636e3c022216d948000a0292ec001804986c0038dbea74001008007b5012624803e071ab8000a0d09ec001a07ebf000b812e4c0001402bee8000608302b300029c800c0e702c00be087a49100016880180800295027af880600800d132819288048,
  0x16f7f4023a08010390cc2a08036080210d00630c800209a98a90000108010180000508000e5786811000292df1c007e021b500016082dde5000384800e08005990088888006109c1c001608020c502ee90800808001eb080027701edc100300f42a0000a086a049000024805c080033d0665e4802a0800a6101c54080120646cc001e01cca0001c53d9180020080f0e3004a38810e0801327374ac481622e0718001c081d473001470856c08b1ec300002880ae0d1324001e08011ef127ea0801e080615700046c803a08269b10001b08098080201d009c80805408001f3214ee88010080f60d004578800608034690129e4801e080021d00bc70800e080708d015ddc803c0803a03000a34801c0a1b0ef00000c800808141b900229c8046080011908c2f88030080014b02287880785ca408003808005e727e968808208012b9107cac80800800e2f0844e480101ef204000c08008bd5b24bc8086569300001208987c100001c8042886408009a,
  0x8000830373fc805a293330000c08000ad129478801201d86c002808027b30039e48048250704000c080b1e5000204803601e93000d20ee044000c04b924003e0816add001fe8817a0800907001fcc803008045f50282ec809c08015650011d480fa519198007e3bbb54055208f74801980f90d8000e073fe40010080006102529c800c0800167080036d011de5000608010212a0d388074083db410000e0803c080040f44a42880a8081ce65000ef880060808bf7000304801e0807e29006b50803c1b12580024080127d0017b08022080061f1e72e48036844920003c0d2eb8001408004cf010240802408032150021388028035e38000e0800905004c0c806008001c90135a4802e08006a301719080560800fef012fac802a080116f00eef0805a080107b0063148066080332b0236508118729cc001da0800727024864802008010f305c06c813608017e900096082c0027ee000dc10daa800ea,
  0x21fb60005209741c007e54b4c00006080103d03b90480120800515bcca908008080009d273d00803a080032b080095f0047ad005608107290015a080104e3540005c080085d0084c880a808003d726dba8807c3180c0013409872801ec10aa8002d45a7248003e080029501e15480360258b00010639390001208ec8c00200f2c9c02d0247214000a4775e800020801999001714807e07c2e80034080002b08001670d6a11009e08006172a6cd4802276b7b000c008091f300f630804a054bd4003408001fd92034c800c47571c001a0801c4b0de548805a0e791c004608065570019f880ead8e8ec00120800b990185108048768b40000680517c004808041f3012f84804a0437f0052c080048105a6d8810e0800b890034ec801a1725b80028080dab3001fc880240800bb90024908032087837d00008c80180800265080036d011f5d006a08000350fcaf88032,
  0x8020b1001e38804005fdd8001a30509c00422809d00012100003ba9bf2c801c0803631009d448098080074f00e7c483a20807af9000c20834e037bd4002e080064d00dd588018081e8bf00013880b60747ac0040080007108001c90275950018d4e26c001a080283101fad880100802ccb0abc4880365d9dec00600802ce300335480124c71a8000c08004eb005be0807a7d204c0016080006108000df293281001e02c19c000617e4b80044a3429000a00800067080015d2cf731003808006fd87340080ba082051300152c803408001b72da16480e40800dff4917cc80660813c7f0026d0802608e763d00001480f4045ad40006081ab550002d08054080074f117eb881320893bbd00003c800c080009d2495ac801e080683b0014d08002027c5c00100800cf111637c804e03eeb0004808007bb0050a080980800fa1003bf080c008001bb080022d03f531011eb2c10401d002360c01ea103140000e08002b308bad480a2,
  0x8000fb0800551014ec1000a1f7b8c00126427f8003208029ab001214801e040c2800a20800bdd88d9cc8072083888b000040800c0801855007dc8803608004690c58ac80220800f2901f2d8800c2f4720001203c57c00600800bb90c936c800e081d7710001a0823a08ae2c040208017e10088d880220819643000bac802c127fc4003a36832800e60800b1b028eec8004087bb3f0000e4803c0800c2f0016a481b80cf1b4002e08025bd00bf4080140800175518c18802808017c900b47880020824cd70003dc801e397898001023ab580020078fc800640569a0002a08003134214648006031c8001aa08be6c0024b8581c022e9a95a8025a1070fc002807605c0026294638001e080213503b38c80460800a63005df0800c0801933000d988072b39a9c0072080e57500015081920800d8100198c800e080319101f7f080060a70bc000c080251900cc348042,
  0x8001c101562c802e0803871033a98807e081f4c900072c800e080cab5008e408016a16b5c001e08001330d7028801e1e899400480802d1d011b8c8060102c9c005608005090111a0807807c2d0009a0ef81401560805e8b007170801e08000f103e544803e587c68000601fe1c009608002f900d22081c80533b001b6080529d015b2c80e808000c70800409024d15002401b4a4000c7eb1cc00a2051150009c0855bf1000078802617597c004808036d10225ec807208001b10800377014a09005a0b62e4007c3752ac0020081663f000fdc80120801f970065a8800a1000017b181b4804808002bd016b84809e08002dd017ac880c00984bbb0000288186080406700cf44807c081fa030001d480243740c4005a0371b8001e08008a5006aa480a80800049983a6c83123931f800f615a374026a961f98000201a374001e0801ef71197e880780807a1b001c48804e7380440006,
  0x228d0002a2099fc000a08d4dfb0000188048540468010a0800b7b00206c801c08030c7067d34800608126410001808056082494f0009ec80ac080185511840480240945cc000e080026b1153d8800a1f4cf4003e08002ef17cc488010080ddcb0016f883743fd28004320808587000e2c802a08065ff0066f8803c10000b31aa59080280800035080006109d80100020c197c006aaa03b800320801a6b000ca4805a55d35000ca0739ec00200802b4f005fe480760800a8b0892b080720804b5903783c801e515910001221054c001203ec880030060a980054084da0b0000608066359484002608000b527024880b23b00c4000c080085d0bc88c80428f2818001804ccc800260801bd10420a4800c080064700be9c80780a95a4004c1a856c002a0b65f8005c08011c30011e0806a0818f490005c480240802635001c44802608005990302688358081589f002b68822a,
  0xd63d4015c080010d043044c00829c914002405f0bc002404b0dc001e4989a0006c08564c100008880b808031030077b88228081d077001008831a0800edb00a934802208000e50128708014080035527c98880120af58c0012080085f0027e080069a087c002206fab0002412c3d8013210863c0032080035903098080b414ab6801b07cde28001c08004cf665580801e08000d30800293012445006c1b0c54001a0cf9e800300800755002a88801c661020000e080092f014224812a080538f00675080d8084dfc300018081100801b2f002260801c08000f1014b98800c3caf5000021bea1c006a0802d1f0069d8802408013ff0015308314037ce8003c0800b1b003a30801c0816f6900034880180d8a980050bec988008a080062f033ca481360d3cc8001a5d743c02aa080006790aec081702f02a000060bda3c00100800aed002f1c8032,
  0x829a6b000098800c0827d4f0000a080e8080116301af70802408002959c7c6880740950b1b000020804e080aae900030480700359f4000e08000a301a5a8802e0800059080010d07c4c5006c0800d3d009f3c82cc3f876400ae080275501fa60824c08047870006688064080002f08000491d448100de081a3bd0001bc8056080f21d00021881920801231338bdc802808000e92b4db4808a080040f270cf080243d804800060801619258b7c8072080004706edd880189f62b800840277e0000ca2cdc800480800c31062298803cd93e00000808699c1000070801e2f823400280800f29048c8480800800cb500fab4803c0887d4000408061c901a12480149b82f4008a080ae8f000428844a08003e500dbec80dc0496740018021204000603426000080571d000040801bd7000948805008006f100eaf8801639e7cc008a0892f8002627973c00522ff178003c027e40001208002231f890c8354,
  0x803c53005f9484fe4415880030664ed8006e358274000a0adc5800020800a1f056b1c8012080146b036260809a080065b0ae654800c080223107808480b408080f50029c48068080052f00359c80184105ac0046cebfe00002088fcb100011c80240800a6701bf4480460800043bfa978803c0803db500069081ee0b7f99900000480240800c9d4ae87c8036021c80002208207d10002c4802c6f1f240006b5503800040fc150002a08002d7041274801e08005a732724080d2080024b5d261c8054081c0450008048078778f1400c80ac99c016e0800269381cf880602a46a801ae0802a2f097c5c80120676680072082825f0001bc8038080198100491c8054159f3400c4080026b080038b00e6f500720802fa50042308092080232f0083d481ec08037ab00076c81180800773002364803c0288fc002a08013ed39e2f880480801ebb0c7188809c0800dd30040b08026a82f2c000a08005d5265530808c,
  0x80004717ad748014081f8590009348028080060785e3cc8014080125f006a648030085019d00022c808808015830098c4803608168dd0003d88006023034000e0800359004370800c11364800120800cb904da34803a080009d235c80805008000df0708a0807c476d18007e080103d03258c8020081b4ff000164800a0809ca30005e88006080017f011cdc803862062c004c2b8054031408045530012c486ae080006108000c7075e01000a1d55cc0014081676300022c802a0821361000b90801c080141b05923880060804d5900513c801a08001671a8b2880127764f4009a9f75600002086b0fb00007c800a0800ae50024d88062c89dec0010080058fa067dc805446533c001e06e4c00026080a18d000794804808c6ca300001c802a68dbb0006408000c7021ca8800e0c63333000004807c0818bef00044480600802f0b00054c801e081cac30000a88006a301ac001a0801a7d03a3b880b20800089bd3ffc802008845e70000648160,
  0x80481d00fa5c8006080049308005b300376900b05336f800280811e5d00016880cc080003b08000df4b9ea10012094c44005a517758003c0800c910f42f0803c080007f08000bf024679012c0800293011880803c083834d000678802408002091f3140806e0807b2b00025c801608002dd149178804e08000b5038d3c80182527bc0008080059f24f3c480cc084cbf700007c80600800337080a34805852c6a40020080136d014dac80ea0800e3b00214081e6024964046e373d9800ea43b62c019e128f7800522f50a4001e0800137024ca8805616ccf400360800283233330801c080169710fa58800c08003350b5d40803008ddd050000608008080045d0063b0801601eb6400140802f4b0075f4805841643c001846b92400600856f2f0000b4801e0818f2f0009608048196f50009c034098005c3de820003008003b3a1584080ac03ff480090080690d0002e8813a080478300634484a808004930054248018,
  0x80259d00090c801a1ea150000a52e564006263eb2800160800233023d548008164b34004c093789900000c809cb65e24004a03e36800724daa64001c084b34001e0800007213900802c0803325083618801c08002951416f0804e5910b4000e0800653ae88d880460804b3100161480262e7fe00082096ec7900000c8084c3c5ac006064611c004a0bde8004c00800ec3003c008078080062300c03080200b57b00088085a4a50000c0800e1b7d2c000a0800097080025901f6510006030eac00566d96e801fc08000c101926080ec08173e3000da881e00803139012448800c05aaf00078080169f0033408016069f240006080161302abb8801408005d1022ca08034d88628003e081473d00022c83ea0849475000038800608011d1001c0c80460816f2d001b30801203f7ec0002080f9fd002af8801626e0140006080e6ad002010801ad2c4640004,
  0xb907ac00060802ce10005508048441d00000c4394d80028056f2800800802e030004e880160800593004aac80129894d80026109d84000a080078b00679880083197f8001608015c5000fb48014080058f05d6c4806635c7e8007008007c3013f98804208009c7001cd4813a25df60023a0801a2d0030a4836c07975c01260801633007e88815c08072cb009d708076080096b00ea24808c0802a5f0480bc801c0806113012c9c801808005030091a4800c08003c70a0cec801e08093b300063080148b4b480010080002b080003b2b7d490026083b377000434804011dc84000c05dd44004a0807c930003d080400800ae76db63080140807895016d68804608011c3009b1c806608026dd0341d0809606812403da08005c920797082160811d6500055c81fc08001750800581021fe5000808002dd080051b0098e500160800985102870800638f184003e08000fb0829d8806408028bb02c8808018059e500044080004708004cf04856900e2,
  0x3dedac000a7150980032080526d000e748094080051101d6048006b542e000ba02504400481ed2cc009618a95000da084ed670001cc800c0b8f7c008e02e7280014175d20017a0648ec02c4668d5c0354080e14300011c80100801a3f001074808680f8d0003408a443100001880680a7b0030000088004080033b00a2f0803ea2e1ec003a0803a6700e460803e4f56bc002e0808e750017e88048c60c1800b01784f8002408016752191d0802e97aacc00180800aa97d05a480060317b8000c0701a0005008012c10abd408030adc5a000a8081328f001f308034080004f0360d8806e0800097080026b03235d001c080017f09195c80d80801cf300090c81f8080082100240c8342080007110695082f4080446f03c6a880060803bd701308c8050276bbc00181197c4000c1d5c7c002a575fc00006cbf34401385f05b40054,
  0x1d01dc00e40803c4304c4bc800a031d88005408000d307d790803c13798800d207fc8c01a646ccb8001c01c29000de08d395d000054801a080034700e6008036061e6400a835c074008e06247800c60800905039084805a086fdff0000488204d5e6a002f40800449022908801e08111170001ec8092229318001c100002b2164e0800208290830002bc801209e1acb0000088034161250002c6ae4b8007808037f706df28805e0816c4300054c801408da1c000c08001e702d3ac800a0812f8f002148805c080045d009f40801246ce7c026a037f88004c080ac370084f081fa08616401fc86f6c400600800c6d015fb4806e0800d6900114880300b5b38012a080006b08001f72de9ad002a0800abd5bc260804e08001150114548062080040f01bd408060079280002e04fe8400120801a69113d00802c023588000c08da300030620e900012,
  0x800251025140801406fe980006580a9c00040804327003d74800c080023354f27c8014080c145003c64804e35e3e8002a02f684001e8dfce8004e157574001831bb0c002a0226d8001833950800660810e1d00233c809a70d44801a4080005936c600835c324988020404b8c0019201bab4002a080051b128f9880360800aab00ec74800c0806f610010048072080120d0216e080406fed60000c0801085001428803c08003fd0b6850801208002654fbf24802a04012800020801223000c34805a030aa000461faf64003c0859f5700008480126100080012082d6f100071480d20829ebb00099081e003c750002a0804205007b0c8110080047f00f45480b24b9d08002608099f100052c80ae0344b003b828e18000ce3c0d340084be294c000a080119b014dd8800808041930097b8800a0800029121a4c80bc01b664000c,
  0x1235880006b1af440002080153d0a6588800a08001af02222480420802bbd005f70801a081bf290013ac807e08001150e3a808064037de80062b160ec003408d12b700003c80aa0a656807f8080017b00e6c8817e080022d04b174803e0800f5b0353508010080075105e6508020082fecf0000d0801e10bcdc001e0e84f80016135bac005a081ed6300076880063e6f34000c2f30c4002602d2a8001c01c050000c080006b08000bf0dc489002c10190000465f001c0008062bb400060e5a78007e080f93b0038e48004080dd5300069c8018520e9c002a08000e301b390801a3b070400700849f37000114801e100380004e71abc400207f2134004e020f0805da2cfea4031208009f502db10805aa35a74004413acfc00760800b470026e8804808017f3001188800805e53800785c6ae8000a0804c6100030c8012,
  0x800e95001c588082080f421000114803e0802605000898803c0800d1f791260801c08008690d3788800e08003df04165c805808005bf013ac4805a08011810183a88048180000b4ef288807e1323e4000e0800641d1af80805818cbd000369cd17c0042031ce000485b0f5000840800a63ac417880ea080c03100215482ea080119b001a6083b20284c4009e193a00006a2d3ef4010a23f43800043280500008a04500002e0801bf7050544803808004ff0058b48006080768500039880160801b5506cc0c800608000a30387908006080205106762c800601abf8002a08027170d88f480560a6c58005a08036cd00b81c800c80a91c0084114bfc0604080092b18804c834447d9dc001e9c1438000408569ef0002108014082fcb1000238801c0800bcb12c690805008006f1003bb080e4080091d152468802e0802e6f01a79c8018080032b01abec800e716d400016080080f2b8f6c801e,
  0x8089390003d880960801a23025584802c0d4aac001601da4800a8080b15b0011288014091d44f00002080a208010c103a22c836c0800617177b54813608005f308007130036d9005408055970012308036468ec4000c08e88e300003c8026546ca000161a177400120800f25003f30802408b7d610000188038ba8c18018473d2b000ba0801b6500bdcc8024090e98900003c80981c9034002a080074b0331108006478f9c004e198c88004c0800dcd001350804e08024cd00606c802410000712a56c4802c0800bf500412c801608003371c7508801e08002ef0196d4802c0378c40018080b7c100a23480520801ae3003240815ec2aebc04020805dfd000a0081ecc3eb580046ac92e4003e08b95b7000020800608003fb009b8c800a0267000032080031d080055d0069650046785550004a080129723112480c60bdc70000c12b9c8001808161830012b880e801f608005408008330360f0802c,
  0x4bf88004808013d53172d88004895e3000140811d83000778802202d7a4000c0800df300aa4c80561dc2c0003a0803eb9004a1c80a4082db5700016c800a5d9bd002280801997034920806e042e74009c080417b000c1c812a080116f002748837e0817267000c54804808000f10800239037ca5016201d83800ea1325c400b00da404000684de5800181ebbd8000a04adb40002080015b3050208012b66d9400482d2abc0054081522d00041c80120430600006bb66f4001e525ce80084518dd0006cbd36b8003c0934c000060802c5900064c80180802383002294801e063848001008004bd0067f880381690b800780800fef0042688064080052704d580802c0252580004194d600042080432500098480140bd61c006c06a24c001e0843d81000260802a01f3540030080134f0565248390072b9c0022,
  0x80121d02261080120dbefc001e055eb0003c0801867000d488028081f4150009d8801e53370c003c01a7fc004e432e58002a0803833000834808a080032b046950803e08005d108006fd004845008e8e5f48007a08011ef0075ac803a08004d5008eb08048080259d00cea080120804ac300183c8008080040f8016dc800a3fd15800140800fe907ea908154535818000e08097f700019c80ea1af128000c08000bf1061c0801e080094d0393148082080267b024900803e0a68a4020a0803aeb00ecf081da0345f401ec037fdc005e027e58001a080099b3ffb74803a1bd380000e1fe1c401b0035c74001c0800823018ffc80260200800016080181d000b94808408cb05f000024811408023b105c7248192c64b00001205c364004e08000171c3d40803e030f5c005e0210a8002404ac4000d40800a6f001e88812a080194500bbbc80c0401e5c015e,
  0x3a8f68006444a0c0000e0800cb945b8b480460367380036b7f7440048080050b0dfdf48048694a7c0020080010702e67c803608001610b6c20800c080008b1c6628800a08008db1b894c8084081e4750004bc809c081196f000abc803808083410026bc815a053430009e0c29cd700000483e805ba4c002a080618b000a50800e0f4d54001c02d9cc003808053f3002164808408000e55e5cf4802a05c0b0015408002690a3698803e2f0c140022071c580018080004305b2d88002080bc410097dc801e080337f08751880420802597000fdc80820dd8b001ca0800373c325248186029ed000360803b5300d03c8034087f6c0018023ebc003c082c07b0002c480180802cdb07b9b4804411155c00460568b000360800283080029300c4d5006e16895806129bce3c002e080015b491b988018161b68002a0800c2f003354802a0810505001350804e0272040002,
  0x913d38000a08016eb00473480420800af30043b0808408020ff021e588078207c1800bc2f39200072080156703d6cc800a0227e8003807e6c80004080357100a7108006080490300b334801e08257b9000c18801a08008bd6ac2d4809a08020a10f36c083f20270ac001e0f9c20009c6bdcb801905ac1f8023408000891d7060804a030734001608098f50097208036080d37b007adc80060806fa3000468802c0804c7300403080165da8cc0044080089f0098b4800608709b1000110801c509ef8006e08005d506caf4804608001370281d08048024a200026083bdc00123db490008e0801bef00096c80f00b547c027e0800eed0a9538802208011810082bc80264d7e780060144db800c00865e1f000028843208eab7100003480b409e2ac003608001670697908016080296508fa0c803c080010d02d3848066295b00001e01a2bc0038080d71500034c8066,
  0xa229e900000c801808090250005c480120446100044080af6d0071388016080002b3f83c480d2b9fa7800020802fed01715c80120800313007c10803a08005090060e48024d5f1a4004a08b30f900002080280207900038884f60004e08030a9000b9c80064119f800100800a210029e8800ebd7fe400480300ac002a0802cef000db8804c08000d3080013701f441005c0804a8901d6c8805e04ea8c002c081b59f001814803408211e10004ec80486ce04c00023fdb38004208000d3012034810e22c74800f008020650fa2f880fc282680061e062a4c00603f84940082b5e480000608a640b0000b4805cd2b8fc0070082cfc3000abc801a048f580028082c845000708800c613a4000504c3460003a0805e0d01d13c803c081faab000294802a3158a0004246f56c000c0804d8302f9f4800e0829e8b0000e8801c08000a71ec8708024080bcf3007cc880e0,
  0x80570501033880bc080389900a570803c080043f004dc881300af908023c08366430002e083280800067080020b27b2b1000208008410689ec803a3e83080024080d235000210801e0800fbb15a50c802a0802c17001a40802615a5140004088220b000054806208000e5039c38800a6b58b400a873b3fc0006080ddc500010880080c22880042080e833000494806a080002f08dd50c20c07f35800a2080de0b005fb480189f206c01000814f570004ec8014098cec007605499004ee082c13500071c80480c497c00f05f02cc011e08087c50045788018080061701e198801a0bf1db100000480060801e6d05b028801e6790b4001c080a6ff0020f4807e08002d714ae28800c06ab300018080036d094e008014080016f01b128803608014b7006df480460854a000140801b7f001b88808e217e2400b651f830007610395c00804ea9b401ea0800c9501b9f085de83066c0058,
  0x8006bb013fbc800e05bd68001603579c0050080195111a0f480ee1746000024080cf5f0001f8802c08d15a9000020801e080631700b4bc80b202c4c0002a0800175036294807408e52a300002c80100800265026b14808a08032d1004c50802a0805f350003b48006080010d5ab130801208011a700207c809c0803841007b2480080800af1023684806a1fc770005440fe18006008026ad0120d8801a01abfc001003bc04003c08eace900003c80960800397092130808c0e468800b808008dd0a078880aab70b2c00e40ab09401e6080531d01ef2080cc0579f803f00800b6f0091788028080142f0135d8800c086400002008012af05f440802e0e892c004e0800dcd0bd8b880cc0801583004e9080240f3ac8002c0acd900010080f661000210803224733400b4093aac001003d70400380db2a40022080c2530018908072080223101de748036080358d006d80806c,
  0x60aac00360801591009b98802e080bb4f0006248144080223900105c861a0804b0b000eb0802a080864d0017e4805a187598001603b3c40044080110b00137c80a8080d559000424800401d19c001208004a9877278801e07b15c001a03c95800a66b87f400122b0158005c080009d02dfe0804608000c54c26e4804a594f400114080867d001a7880361f6cfc00400802b3300156c804409c1f2d00001480520800059080008bd39801004e0819ec50012fc80726ca080001e0800da32768dc805008024c5012e74805e2739a800867f229c0198069a3c02160801ea1007b8080cc0802d9d00051880220804fd900af44809608009fd456be880f869255803480800abda79518800418b25000181272c000a2080555b000384804801b654003008005f3008a0c8002038dc8001c080015d0ae510803c648b88000234a39c0028081564d00026480240466d4003c,
  0x58e58004615f93c0018080be6f003d5c816802f16c00ae09a26000b0328e4001c808001b104c4508190c80af0014008003a936d2b080640805b01000438801404466000b408005ad1aa568803a08000e3047c4c8060080ff4d00015c804208026c300078080200806f530007c080a2c8e4ec001c0a97ed700000c807e08006cd1763b880180800f67004f088042080110510b6548018080101f000f5480020800481590fe080304ba18000d213b724002a5f981800240b3ec0008208002235d2244814c2ca71c01c04f3e5402c00802821003adc81f23d55c0001c08000bf0208c8808408024a10031808008080154903a75080fc247b98001604dd6c00240594fc0072d462200012be905c00320800373007498800a08192af00170480620d87c000a866acd000220801cf30029348074082306b0002d480a208002831117008064080146f004d5880c2,
  0x5aab48004208a7e1500003c803006918c002a0800757008e80820c03f2a800960817b870000a48088996c540012363ca800320bbc6c00045e0f8c004e0800e8f10860080365f7174005406bf64002a102d680032035a34000c08006833ede5480280800a6100c87c80062b9a40001808589c9000030806608002abd2f80480180caa7c002a0c3b40004819b990001403e9d800840801a9302df808010080035f120a20811a01a5d4041608099bf001600800a08050fb004dac803e1eb950002a11d134004211387804322478c40172080481d000cf08012122dfc00084b910c002e1e504000060578dc000861d23c000c03f2b4004608000b51dc400800e070504003a071af0002a080b40b0026c48018080003d080021d0441b50066080015b02742080320acf94004e0801dc5001ee0800c,
  0x9cf664001608950800840a34a0001e08066010027b48056084c1ef0001e8808e03413400360806faf001cb08038082fdc100028080280801edd0020d0803eb6c60c0012284dd0004808091450002008016072684007456fbe400e808024af0743ac85d8082f24001808007130cb5c480300801039087a64800a080012501588880300806be10061388074020780006c1578e8017a080013908001a50746e5019e08000e901a048802808048f702887880089462080006089b5400107b51e400300800de5018a8c805a08021f5004ae8803c0802987006d20804e0803d9703026480200800ddb0087bc801c032f64006c080b9a1001254807a08002c503db80816803cb90012008004bd90e23083e4124798018008067ab00ee1880100803d1f0272e8800608006fb03852c8002084c44d000038801c080079d6048c0808a08001fd2ef1348024028d0400060801ead142788804e087abc0042,
  0x2be6c005a100006db4f78081b2c7268c004e02428000240812365000248800c042220004e0801d99000a6c804c08174890005f4805008006c515204480280800af3001fbc834282c668015e0800a3d004784819e0802afb0050808028b824b0001408007bb17157880604b858801600227b8005a266de4003c0800ae7028b54801409d45400045b338c007e08001f717fbb080080800de50027e08006b66a4c000a080268107b90080267636240012080034704a6508078039b200022080b28b0001448062080098f004aa8821a95487c00147e511c047825abec001223e93800da315254000c0800c832e667c802e0800593911d0080ea0800d2d50d774801e080191b001710806208089390006a48028413dcc000208001fd9c5ea8800c080026b006140807e084489900035c806608046c7008d88808402d610004669a98c00320810f5b0038008036,
  0xbd11ec001008000d3013e8480180801f9700093c804a44abc80022093414003802c24c00160842ad30000788018080092f02e1b8803608018a700a074805408000c704686c80d40801c730020a4811208003cb0102a880ea08013df3d3b6c81340805c75008df4805a080f697005398804008a468047a18e8a400fc0802f0b00177c80920800985929d08803cccbba000667db0cc0016080065b002e3880600801147003198802c5f045000240804b490042c88036084c68b0000a4803408005cb00381c817a03e040007a080616f013ce480460800427020f40801e08005510066fc801e0800607028ba8805a3e4f3c0074080615b007b3480fc11ec940012408170007c0801f75003f1880c2080127d000ebc80ca6b5f80007a1db214004c08762430000e480f008031ff0008c4803223cef001ce080004f08002a10378ad023208011e70045f0809e0804423031e5c801c0803d2d00087c80240808b910066b48060,
  0x800ffd00f4c8804213c2fc001ea0ea3801c2080c7e10001a4800c080112717652c809e080307d011300801e080017513108c803a0804549000630801409d1a03000008807e08009c7254b8480a0958be40270616164029007e83c00180904a950000348004080685d0026c4809208035510449f0803408005b313459880080800b99018c3880ae080084100f2748012080100f0016a8811a396434001608002dd017118803606f69c007208206510014888002081c735000134808acd61b0001208001e708002c500c5e5001e0809aeb005ff08210082c8c7000310805408001af08cb28805809b1180018080268f00a9f8803c0800185080019908f0d10006063d44002a100dd0003e080ea5f0023e480460802ac50008288024080017507eea0803e08008e900b6ec84560807d4d011588826408049370053308082355ca4006c081ec73000624801ebfe5180026272af4001c080004708001850424d5001a08d87d5000020804001e660001a,
  0x6c2d6c0050080348b01a2b48004080055703374480060231f0001adb9f6400460800e6b004170806e133f0c00180800ec3112e2c8010026fc40018080399b02e2b4801408030df03ca6c802e1cafd000181a442000200800355d280208040080078d0128a080381fba300004038088003208016c300578c8030c3ce0c00345538b400720f0f4800500882580024080526d0006b0807808005b300674080120801979015b24807e88af60001810000250e9530802a082f641000214805a1846b8004e08094e1000efc803a0801615006e288008080082703c5488154dc296001384dad50003208014210079cc807201d84800c40800119012de081d008008bd005a40807e080142f02605c80480c6a9c009c318854026e0802af10677a080320800cb300b39c805a08007eb02f698801c87c510003c5e86780024aa2bf00014bc8eb80028,
  0x80856d000c44803c059dbc004608007ed004b78803e1aa8a400be7cb2a0002606b8b4005a09aa600040080146b0049e080b00804e6703c50080de04016c00100802b6f0014348002080b01b0029e080040800665502818806c58fec00050096a6000520800fe901973481b84b75f4048608000a7016d80806c0800ab51193388040110dd80042077c7c00c0186e7c000c080a39f0036fc801469f8a4003608000950800469022af900480873db300002880280800233032a7880180800d3f4c8cd880ae0208ec004a080076d0195e880880803833002dd88042101a54001e6f05880006080d0ff0017ac800830a244005439fe3c00421838e0001e080020908007ed00848d0022388da0003808116170001d0800a080610f002ba480481c70640072080006103e6b88038081881b001a68804e080044f2044e4805a08012af01889881ba085b9c02d007ef540558,
  0x22d7401f6080440b019230804808003050800397018541002a037af40104080013708008a500e7dd015a08035330197d08002a2d48c0016029d00003808002dd2dd930801c66319800c208016250028e480d20803c6500079081361ad60c00d80800281009a5c80a4080617900055c80580801091027a74808002719c00ac42750c008012e93c000c08cde530000148058080017506515480140802cdb0006c480e8080074f0084e48044080cd570073f4839a82e85800c6080180700caec805412030c001e0802185044208801408015c512f0b0801c08000610d2ac8800e343abc00600bde84005402ab8c00ee18c9d800d40802527004850804c080022301150883380800ce300369881a808783050000a880022a57c4001c080093500be44803608010c9013ef080380800035080025714740100100698a0003c08004491a7258802608003ad01afe4803a10013ff0056b88062498afc004c07cd340038,
  0x80269b032d88807e05cddc001208007570027e880360904b401964557300074080090546323880180801a6b004078800c08000a70373c0808408002e301fda8812c031ca0002a2f1d940022080010105bb48805a08f862f000024801403b2c4002e080065306ef7080187c1b2000183852f0005a70f3440438080014b02c34c838614fe0000100d7be00096080055100c774809e08e60b100003880100945ddb00001880360800e57013e9c808c08015110313648048da6ccc004608002f900b298800c080031308003ad00e9a10098524fb0000608156590005b4801e08fd680036080632f0215cc800a080e0e3000b28801e9756cc0054020d84003228646000705aca80001266eebc00200c4f7c04b408d18c00a808000b30450e4809201d3c000060800251c8df1c806c01f9e4001c0803d7b01f554805c080127100289c80421bf2180096,
  0x80023b30c0b4c02608017ff004ea0802208002573658a4801e1b7fe0004e080a81d0001a4802a080062f011790803e08001fda0066c843e17dec800ea080143300313c804c40554c0080102424002a08028df003b3882ac080064d01576081082bd8f0005e08001b1080038f00f06d0056080041b008698806002baa8000408001510e9220800c08009ad00304880b4080028706f3608026080511700271c800a0802c39097740803626847c003006488400080808e8d000b0c805e0800565cbbe7880480800fd1001f08801e03fec400e4080010d02cdb4809605c6880164080f859005660802ebfca6c00140800f0d01a944805e08346870004e080780e997001640850280058083d06f00031880123fddc4002a3cb5800186080980500057c81b00800c070307d480f008000d3295e6c801a920900000c055fb8006c0803a4b0205d08022084782d00015c816e08329c50000f0806e8a69340036,
  0x800101023fdc8036086ae790000d8800808594b50001a8802a100d6c01c017af3c029c0a28f07000014801c08430b100009c801e08000ad080031d030eb9002a040c2c0072616500000e53774c0022051f600066853f44001a08002f91365a0801e021fac003a022050001a0a432400280860f4010802be9c000c080c6a900990c804a08015cd17d170801c080021d080045d01c2d9000c08001cf1506608030080033d0231008002080026b009bfc802801989c006c14ac5400c647f65801940351a000d208020ef002fcc81cc0800829060f6c80722ae700003e08003df01084c801608020a100088880440801a510009b0805a60f20c001c04cb2400140800fd90093a481c20802b3d02067881ea0804ecd021b9480320800061256d0080400800949043980800c080d7a7001908803808006bba84f58806608005bf004a8c801e06b770008808008692140e0809c041868007e,
  0x800e57014100805a09e334001e092252b00003080020800d8500d1d4804e042790001018cb10000e0801229000ee4800c7544ec002e08001f700ce40805408ec71f000018801401f510001c080c07d000318813e080048b03bd6c80da0812e2f004018804c080568f00d41080780800185673200803025e4200006022bfc001a2bdf60004c080004932b06880de080268100135c8588080049d0050348024080177712858c8050917bb40028080413b00165c80140d824400065ae150002a0dfe64000a080044518ded8807e08001f7153ad4800e53dcb0004e08000ef01bbd4800a0801c27175b6080186f3f9000146cb7f8004c033090001202192400020ae30800cc083ded30002f08010b0793000c8080006708000a398e401000c0800b15007b28802a36868c000a0846ab700018080f80ce0f0034826ef0000ba080abfb00647c800641d88000a6,
  0x2ed4400901095c4002404c28c002e32f5c8007a268ad400a00803d9d01a46c80140801091001a8480c40d58940048024324000e87cfe800060803ae50008fc80540cc284001208000b30142a0811e0800223d2a83c8342082e2df00006082d20809f4300f2a4825c08001f3019854803c080170903603c8042068748001a120b240048024974000a06717000261c3e6400120800af3001ac0801e020b6c0028080830b000aa480a402a9440070020a54000608000490a5f00800c69e38800020814467001954804e08008330034e8801c16e090001e080035522095c8014080170f04013c80280802f4b00c3b480500801d090df17480e40801459007afc84b60802f4100eae8804c0805a95000870802a080002f085a4c802a08007790022f8801a01f1440022082c69f000090805446936801b01b9f18003e0801ec700156481c8a5e89c005e,
  0x8002f5700ea08018129070003413639800b41a18a00054080bc6f0036788096080708700e10c8012080594d000b28804877c32800120a4402100000c8044a35ee40034080079d00564c802002ac1c0022127bc000480800167027330802a0824463000714808408031a901ce9c80300800b035e24d4801208034010020d0801e11d3fc001209e2b00054084856b00013881380800133052f3880e6081435d00041c804208019fd06fec880360822cc1000094800408006071f7a6c80480800b570035ac807a04e850001608056890168cc807e330888003c08002e78205f0850c2bba1800a004ff980012085af2b00003c80200e93fc002e080160700fcd8806008056d50021d8803808014e700efd880cc02b270006c08189ef0000e8800c3463a0004208012cd009ac4808e080258100090080fc1f063800e48ec5c0002408448c10000a8800206fe3c004e0802831013ef88006,
  0x15650400320c513800243a7b10001804958000701a5aa0005408007e119669880020800d8d115bac80340da43c00300c34ec0036080281f000e4080a4692f7800460818e8300135c800608f0293000060803002da8000560807a570006ac80c408007c99d96a4807408f4c570000148256086c1cd0000a8802a08000290800119928f75002c9f3c1c003608006fd0795a0811a01ef8c055e4c4dd00018080158f17c6808004080083f001bd880061c73c40038091fc400be272580000e080240b01c5bc801808264e30005cc808808135530000e4802a08094630002d0801208025070539c480140829327000764803408043a9003bc4800c05646c001208004a9004560802a4500e401ca080078d3cc8c8808a1d7e84004c080b9390039b48024080059300666c80543b70e4001e100002b0f006080360b277c0068080020900dc5481d408001df18743c8444080032b009d3c802a,
  0x83779300060c800e24d1c0005808003350800527008bb100f00800655096a5080080800607004d60811e1f80cc002c14831c0004080013901905c8048057f840036080052f31ad488054080006103a620800808003d101abd08174080a1050030f880a608052970015848002085a9c5000028800c9fc080001c08051cb009d0880540800647389b20800608007733180e480660801f010196f88132080017b083c1c800c05add4027e080175d03c3b0819c0800b6f8a17b8805c023c200088023fd000900800851076fb0803c01ee28001a08c6e9500004c8010040554001a1510d00070082f6090001b0806e0800fa3003224801e08007370ed42880c6b63d5c003008079af0002fc80420805deb000338806420be0000447ae64800a280330c010c0817f510000cc801e0800a7f0103e081d4068808022a080142100119c808ac5b210002a313534000425d07c03a417e10c00e8,
  0x512c00018080236b030770805808057af02a42080967ffe8400d40804bdf010f24806408005d102a21c80a40e138c004c03390c000e08018070043488010b61888000e01f5c400be0800a9f00237080fc08011a500a758806808018df001498814e0ba92404caac62f80196080003d08003130651e50014848384001c0804bf70373ec800222f178006608179f50018ac802a0323a8002419e5600052af155c0008080016747bf6c801c0800dbd0aacac803e080049322049880c02636980100373d28003c0809cfd003cc0800e05965400a0054d14004e0236b8000c080033b0062108048083002300006080260800ce34cd3cc801c0800eef03924c803608002bd08003b3008c71000608010fd005fdc80201b19f400dc05f21400c812a14400660805c770003108018024520006608006a3018c7c8534c137b4000a08005cb06d878807408df63f000010800a,
  0x80102501ce54800608059e9000b58801a3eafbc00640816aff000b0480080802a6500112c800604676000400800a616af56081100800a671745808046080006b07911c8030176814006e2905e801a41a89d000660803e23006cd4859403d30400480b767400180db004001c03f1d4005c08123df001fb4802802424c001408153fd0006ec803a02d660002a08001390c8664805a0212b8001845f31800721188b4000c080260f00078c801e205d1000540805e0d022e1880b4080002908000719a69e101a00825c6d0005e0808831b87000660800a21119664802608ff4af000028800a0801d9500201c802a08162a90020108008083680005e08045f50009548032080189b0010a0818c185498000a08000ef11178c800c0891d650000e4850a08024b5000f18817008b088002a51fd340024ca05d4000c8630e400185c863c002402bda4001e,
  0xc00b8001c0800283165b7080320800a21002c2480a2090dd80006080496900037c806a01bd38005008006f106e798808a8aa3340244081dfd10005ac802608001bb219ee0800408001a50f05b880386f45c8002208050c900183c803c3b6bd4002408035ef00119480cc080312d00402c81447e4a04011c080c76300943c813c068cc4001a0278e00024080637d000a78801202c824004c3622a4000806952403be080004f080013925143100123a2114003c08005ab0a49dc801a0803e63001fc08024d8ffb8002a080071302828c80a208004eb8195e080c6080160f0039ac817e08012730050e880ba08081b3002094805a0803b110004b08050081e0530016d080220809bb10009fc821c05c2bc006002e11c0014080660100116c800a08013eb33af68802c11f540005e0a8eeb700000c8068042ebc002810f8b400140806fc00060801bbf00925080285a3ae0010e,
  0x804ffd00c340807808222730008908060081b1490009d08214080233512df68805c0b0fb00484081152d0031c88074080015b0514c0803c0812c49000bc88018080065300fc6880241759700004019cc8003e07f5bc000451f5640024080098f02d924802c0eea3c000a024510000e0844c4008e08001a31c3158802a08031090a106481020801ad719e6008030080076194a2e08018027030027e080abf50017d48052080c7750061b081fa083ffe90005448052080a4ad00016880621f4a1c00720a23273000010808808082850010808176213a9c0028b3136c01d4323afc01da01d148001a0859bfd00006480120806b2d006d7080040859ec30001c88008087d480004cc7bf0009c0808f8d0040388020a8d2c8009c3a72c000fa033a7400061536c00008080051b00d730801e0822cdf0000bc802e082d3ef000a6884dc0803dcf048ca0802a0800cf7062ccc8012,
  0x8e5600122080032b2e918c82d008018b300443c800a081133b0004f8805c0865f0005a0825eb500031480880800551022efc803c01f5cc01ca03ee60015408014bd025ae881fa2f171c001096738c0084019ddc000608000bf321b70800208e6340036080015d77d160800a08020fb05fea4803813f7a400640800259005f64803c081314d001194804e08000c702a000800e8b7bfc0006465bf800221e0f540048264eac002c078bb402f438ac14049c539d24013a04f5c8007e8f1e6c006a08165ef001338802005f9180082080028d0517a48006dc29a800249e295000140ae0b8006a4b279c0062080033b037430802811aa20003c09ef580048080521f00b568801408000a37ccf90800a054a74007a0803cf7062c388046038a6c000c01b4140014080052f0654bc806a0a57f801c4,
  0x802e070050e0801008005ab00a50080080829f0003c08018710055b880600803f3704a918812608005818400148456080475d0192408402356b0400122456c8000c0802209008a8080ee081a2c90002dc804e0695280030080ee4f005b08802408004c10037e08006080067912413480480805b0f003d5c801408037a3003524800a0802a890011e880421763ac00200801d8912b0ec8036081ce97001bc88010080019900ddb8801e080102b000dd4801e08008efc09cc080500800ce50047e0801e287f440016d15a58003c1bb040000c08029d70713e880723d78d400320f0d6001c6036edc01ca080169727614080a035b380004e490224012e080045501277880404b85c8008009d178013eabae64012c08000c708000e908b7a500a2080094d01853080fa080dc7b00018c80420b29980006078aa40060563574009603228000bc082f70500005880721f98640082,
  0x1b8b80050081ccd90001e88028398928002c0335200048080071300cd308010a69b900072080014b01488c81e608000715e560085360800aab8cc50c809a0801669005d60804831ffb00014081ffff0001b8803c080a2230009b0800c48c1e8000c5adf000004080003d043de88036231a5c0006080b80009208108af00011c80364bebd0006408003c702092880020327bc001c0c36b4004802e914006c41f4cc003e18000057d62a8c0c60800bfb0043fc80840800a9905b57c80d601b978029a080566b000b048468095f3400185359a4001208009d90609f08008080353b0026e0802a080d783000cbc80781c9c9c009408006850045e480ae0800cc700385880420809733003954802409bff7f00000c80320805c4b003a2880407aba58004a080716300050c800a507cc00002099ecc003c084952b0000ac80060837b2b0001b88040d858c8008c,
  0x80080f006778804c8ac1e0003061b18000680801183005ab08024089855b000058803656816c0096080024105099081b006247000188f8c40000a0803fdd0037ec802408024bb113cc48044087084700010c80120802e1f00a6b8802a034844000608008db11a478800608138b300031c802884f204007e080004711b980801e041c1c00eace77b001b80800133106a0080ee045ef4044a32ca300020080062b0037308214081d8e5001a88803608020470b019c80740ed16c00220803d8501a730804a1f7954001248f878001e0804faf0004c4800c0808d79012b44804e02ca8800360234a400040800e1d001fd4804a080003b183a608030650680001c08005c9018d6880780531a8011a08059b30137f4801808213610001ec80180e7f84003212da200036080055d00e974800a6ec0a000200801a11002320804204a68c00360d72700004,
  0x287d8401e608000c1080016f0969d90080565288005288442400da2c9680001e080509f0195d4801ea15eb8000a080006508001bb2ee93d01260812b7b0034c8809c0814e610001b0811c252cc80012bb9fcc0018080872b0008e4804204c220002a05174c0028080b9510007ec800275aa780024080059300a91080580800eed020ac0800e07fcf4004c084633d0002dc804808003fb1f881c860e5fe4200058635e50007208005cf0066548006903840003808019a30055d08064080021d0369788080193178007008709b70000d880320d79d400300801039004444801c0800115199434800e0801091008990818a07f23c002c5f7ab4007e080075100bdb880060800251007f3c801c0753cc000c08017330050f480260804ac5004180804e080092593a544808208438710001e08018080ab01000150801e08000970960fc80f80802ce300511480c40800acf7070ac83180805989003e94822a,
  0x800c070268a48030322d7c00901926e400120822e5b00007880fe080397905246c806405757c009208008833fb38080180803fcd002a10802408006ad04ac68801c425490005408027c1092178801408059db00100080780228b00012580084002a0809301003058804c8a1e000024080a5cb000738801e0800b1553943c8054415d4c009c250794005a03a7e80042344acc00680800fa73558ec817808028df09eebc813408071ef000374837c049674002a0800821001bf080060800a1f2ceddc80f208005db356b0080047b59b800500803b21066ea8808a55b7cc000a1514d000783dd040012201a22400b40800f250024ac8028d66c2c002608000490594e8804610cee4005a6a42f8002abad1c4001a08001cd0310d0803c08000e902f7b8808408007377bd4f0809417bd88005009914800340800b6518c18081ce08000c1d4e67482a0,
  0x32f9800540803eff042eb08034261b28005a0eb80c000c08041bd00090c800217165800240802e190018108030044350000c08084af00147880945edb5000d40810769000e38803a0800823004d4c801808004cd00e37c806e061718010c08009e3003390801e080155f05607c821023730c05c4080353b00105c802c0911740078080042710127c80060802dc7004a188024089cca30000508016080984100db54801208003b30063608008080094f009c1080060812d0d001724803a080076105bd708048483540009008c6d2b000060805c08016330b8768802a0800a7504297c80060825f51000148805e08fce0f00005480060851a970000c0800e080a5a9000fc4804608006fd0069188020080062b00bc78803c22b2200018145b70002408016390714b88018080f931003c9880600800137553838803008017f500c9c880d0080035b08003c70062e904f41b019000c008038650032f0801c080133709fbe8803e05a3ac0028,
  0x80b11d000bb8807a175fcc00060803c71001328804c08001d3030720807208ab953000054800c7dd2dc00300800e3500fd2c80480d373400300800eb900345c8084080038f003f84810408d353700001480360785f80010080002f58d1a88036088e63d00002480740801efd0024a480d2080002b2c290083900fb4e0001c08086e900133882fc09a3a0500001080460a145bf00000c802cb0ab14001008016d31140e480740526ac001c08021350012248060451044006e85fab0005408b51c9000038804c051a50009e17a1840006081ce0500009880045354a000264372f4001e080002b08004270a2f59003a080d2c700546c8018463efc00b408005b38b50e4813808006a301dab481ca210838000608069e5003d6480f6080100f004210805e08028c1000f5482ccba562c00822fee1802120800761039f64801c080dbcb0006e4800608005570b055080680801bf7009340806408004d5005dd88020,
  0x8000df067ce0804226dabc005c08031a90036ec80a0080621d0237e48054083735100018c801a08002810800529005cf9007c0262b0005453a588001a423ddc00060801db302be08801207a2ac026e084d9510000788314080183b00344080160800d010180248018080540d014d548024080010d080037702466d002608000c5043190802a080045d20c164801221e0c80064080042508007eb004b9100a4b6ada800640800355004980802608002654d2b14800409de3c0038080095904bd84807c042f8400720800161331860810a080012503664c8012533758001e08012bf08ddfc80520800de703d4b8806008013bb0a732881d6b1524c00306282f4002e1a922000f804c7900010080e74700021080c21c7af400161d4ae00008080e5a5000170805a0800773010d14804608001f7049b3080e430766801520306ac0162028ee001f008026f5002e80801a09436d100002c8018091d0fd0000348052,
  0x800fbb0e2ab8800201972c021067433c002808168530001a48018082134d00089480300bd5640002080006d16bbf08046320d24002408123e90002948012026148000e080010d02f8c4805808114c10010a4801209c06610000188014080035b080094d0041e100f60800a851f963c8058080023b02a63c82120802345052660856a0c88cc0022080011b0316f88006080350903a254809c08016750010d4804a080008311f65080a609f534001a080271700b77080043511f8007408095ad0006408022080e41900011480600813cb50000b4801e080003b07f8008030080020b007c20805408fc5800c608147bf00065480200bd02c004e17525000520433bc005c08276b500095c802208025930032708074080044f218258805808007e142dae8841c06dd60008208008bd633714804e080003504458080f2080ea6d0012ec815a0800f0b00511881e20800a6f02a1cc8016082899f0001c880380325280012080007f1b9a648022,
  0x801273029f04802a0802a010c83d0803c0768780006177594001e08000c108001bb01af7100a20a4d6c003e56269000a2080240b00394c806c08001750cb84c80c00805ea500667483fc03f04c00a803d1240316080fe630001208026080006508000c135852d00fc084ffaf0000a480461107f000140be4980030389bb80016c19614002404cca400020598d00058082af25000120803e3e3a14002a1424b0000608001fd00925c801608004938d538880140802b3d0109f08004080028100b8988024080050300aaa08054080481902b5a880120801f0d00237c809608002a1080038f01573900060800871014784804290a8180018092155500004880660803afd008a0c80c008085b700027c800c0802c0902936480564b5488001608183f500122480140a6d6c008a04b19005b214137c0016080008b08001f71f00e1003008024c5040080802c3b8e38001014c358001a0820a5b0000c4802e,
  0x5cedc004208027c10cd610802288b1ec00060800a75012ba0800808010510935f0802e08111b30004d4802c08016f700217c8118080061712a91480b0025ce40246080044500f500811a080027702ab6c826a073ca8000a0815cf10001a48404050f6c0046080118d0c4bf0801a1f8a0c001c080ece700051c800614a138000608002e70105fc80241575840014080fd9f0002448018080016f045a0c801c072e1c000c083bf530002c4802408003ad0b30c4801e10f9c800660806ef9000414803e08080f500af90801008001af070350803e079244002e0800f6b076938809808017a50086388070080047f28f278810209836400d40800a4903fa94820e080b82b0039c080c808895910000d080180e2d8000280800db700cc30822ec1bc54033e08051f5013c18810c0804855009fc0801ac517e4000608019b50fc800800a0b6cc400500804b3100512c803601a9200018080f8b30002508016,
  0x8074ab0001f8800618c93c00080802a4f00461c802808183bb00045c803604d22000783d23f00026088f89d00008c80700800d2d051e34808c0806779019aec82a6081683d0000a0803c08055fd006068862a08027ef061384800a080031d034500800e5325ac001c0804bb503ad048012288858006e080010f0183c4809a08204a10000d8803205dab4003a08000bf09b0a0803c08000a308001391b95b90026022fac000606f050000a098374300000c801a080452b045a88802208026b300a20c80180bbcbc00b408006c505a9fc800c08f415300003c80120800cf16596708042080036d01b05480303602640042078df8027893f8c80192cf299c000c0800fad106b8c800a0807dad002bc8800e3b314400040800d0f059ff48024080cb3b000c5480c008034ff000ec480120802f6f00e6e88024080316100051080d808001fdcd01408018616590000e248cec00960803e23001bb880b89ef2380092,
  0x44fa002c64d503c03760801faf0017b882182d6488007608020e7003aec80440227cc003408ce2c003c01b21c009e08d0f8b00002880280810c8700070880540800943015990803c0488b800140800d5507ad10803c2410d80012d23b3c002a080682d012e60805e3e3b8c001a0544d0003009ca10004208008e9073fac800a081216d004488800208005b300f6a4805e0800599003e88807208001fd07c49481100c93c4003a087df990000c0800602019c0090080037700a0d4802051c14c005a080028da28d208028175c500248080015d4f6940802408002b35df90880b4080025f019ff080ee08000fb0a70ac84640800a6100319480c0948524001c12e5ec001e162e88002008002cf09dc1880420800bb900a38480c61653f800040801cf301e420800808247ff000af0801293b9a4006008001df00c934806008105190003d4808208247090000788018,
  0x43590800180804eb50185f8804208000ef061d54800c20399c005a084a3c50002a880280a4538003008ec080048080010d00d9f8802c5000002751d7ec02e02e02c0048080031d0218c480620801349002350804e0800151080035902ed8d00ae080034703a7a8802e038f1c00028a0188001c187440002a01971c00120800a6f02c118807208009eb01c98c810208033cb0376e080aa08005950067ac81020813ad700311882220ca3f4053a080158f00e530804e080102b103e5c801c38d1d40006081c6d500033080680811851000520804c080022d080064d00a309003c080033b343d1080920802a6d0560548004080a69900651c800609ab78003c080074b3085e0803074e380000e0805707005524801008006491e06fc8020388114001c0800137031d4c803677eda0004e0803c290006cc8072044460006e4b545c002e12fb8800304729c800200800f4f001478802a088959d00002c800a,
  0x1e8ac00900803c0d0008dc802c8f80dc000a0807741000e58801420c620000c0812a630011a8804008002570409f880420800f310030848012082418d000c6080180802eb704d7f080263853c400180804c570306dc809003d42c03c00806dc10068a4831002efd4009e021b38000a79046400122d7740000608b80c000808001f349139c801c5d9fe4000e080123129c1708006058e44005e0806c35004bd8801e080986b0005f4804e0808461000b70801284d2e4001e0801a89004fb0801808001070cd920807202607c0074082a87500019c804e080074b0178e8803a080480b004b3c80f22c02a000240b36380070283548002a0b95ec0020080582b012f8c8018bf443c00280800d0307266c82de100007f039dd8801c082a1910000f08008accee00046080260f0007748668080d537000284800608331330000f88024080642b0157708022096ee6b00000c804a,
  0x80015dbcdacc806c268d0c00ac08000c5657624812e0800ec300bf38849c080235306ed3080b4032aa80056065ee4001e08023630009e08016080055db6d9248048152ab4006016eb7c0056083622100015880c408000e90110d080122ffed4019e089b500008842d8000160b6ab4008a0800515044ac08008082e6630002508006757c4c00060804b850213b880340800779028290805c080166d000da880c4080042501473080300801609095a908002080023301cbec80667b47c0008a1beb6c00183fdba4002216243801920800059080038f02b5fd00980917fc051604e7b800400801e7100103880140801021138bf0801610802400328c6900009603e51c0102080016f08003010114b100b83341a0005c080312704be0880249a2fe000280800c770793b08078c7dee000300800095080019903b7c1000c080217300ccd880080800eef00ef7881000582480042,
  0x8484c900024c808c080010d04a5ac80180800aab035a4c80640803b030013d482ea0312d0002808000fb127a4080146ebd98020e080001d0ba1bc800e020c2000062989ac00fc0801e2b14d7ac80c008001cd60e39c804e08006fb1805c0803a243b64002008009ad047e0c80821889e80008080194911cfd88028080112d065b08801401d6000034ab6588000c40c080003008001f74a7d2080080832700022080e8eb001d7c829a080230903b9e8805a0218f401f8023bd4029a081cafb0003c080205ea180003408003712aed78801e08011270d0224800e02194000c429fcb8000e0800089829abc803608011fb264eb08048080118d01aa20801c080013905de2880060bb59c000c0801aab0543e48102080040f0093c080ba1c31c4004408009c70276d4803c082f6270007f48012080007f08002a10e8eb90036081ef6b00088c807c05772c0074665894003c0670f400d8,
  0x8000ad0778a4808c0801e1701e584803c0821ce50014fc802a03fb500046080023900f0cc805408001cd00e82c80d40800c890d83c4812a08012b300108080f03475e0010a171b6c003003ea5c0006458c20002a01d0740084080b56f0022648016706d88000602367c00368bd520008c734288001c24edf00074024b78006a08004c101c4c480c216ddd003c0080564b02aa70800a080b43d0008dc804a0800e9b02efa8808a4709b400120800c9119aed080220803e4100456c800808007570050b4802808034af01ef3c802c0805ed90095a4802e95fe9800540e7ed000c60a28940060062ab4014a0803dcf00243080ea17e7340116080d50b0032f0801e080017f0182a480224304700006080470500594c805caac2cc00b2087588100016880cc092fd0d000030803820e220001e0800cbb0042f4805409290c004605ff70001e,
  0x1c82dc000608055c9004668800207411c0012a56fb00034080150501a38880120801945000bdc80ea08033350007b0803004c7700020042dd0004640869c002402877c0074061bf40054080079f00c764800601b2c00060080552b000500802a09287c006c48952c005e0800e6b12ac6880ba080014b4cc1c481d00862699000074807e08000fb08adb8814e08009eb28ae5c813a0800c0b017ca881380800f5b14cff882320b7e7c01b60801cf900c0a8800c0bd2a00030080025704ac4080120801e490007d4802c1d648c001e080358d001148800c686350001c0800493007cc880620800371123374803c085e631000244800c08040a3006f74800a0803ab7001c5080242ef3980050080e68d000188808e366c6c02426f64d802aa7562dc008a024960003e144b14009a0800f0d02cc7080260c4664001242824000040800dbd00b0588012,
  0xdb80c005a09003ff00004080302de7a000ba0800cb31d803c80060acae0005802ab1000962943cc034e2bb648039e3b87fc001c08001a509c3fc803ea926e800040803a670063f0807a0823a65000adc800a08583fd0000788020080e33b0015c880161f81a4004401d97400ac08148d300033c8096080a427001890801e080062f00323480ba0801bef08afc080540801a2f0f7e78801a08023a7049124803c661304003c065cfc01740800151060dac833a080015b68db28803e0800c9d01106c803c10fb1c00183dacb400640802e0700360c801e080005308000977c2b71002c080b819003208802e13964400240822ef50004ec801416790c002825f7c4000eb6d020009c0808c9f0003e8800a0805afd0041dc802c080891b00019c804c0803e1d0038f482f6060c5802bc3800003c915c081dc08030b9006728800408060d9003d8080982c9cf000b81c55a0013e,
  0x806f83000384808c03a19c0018164d8c000a08002bd0a593080064c3e0c0078080074f005c94801408100b7000244809a08f9397000018802c7bd8200084019d4800a831e808002a54aa2400400a71e4d00000c8036081d1cb001728808408000590dd040802c18e8a80064b5f9e0003c081948f0000d880a408000b30ac52080640800de72ad0f8800e01abac001202073800520800dab0346448038062a74001003b2d4003603f67800320805b4b00046481d20802405009d508162080db1d000f248258385f8c02ae08078950003a0813008002934bf600800c0830e650000788044023720001804309000285fa660005a0814f8f002f34805c039de4003a080686300f3008044095ef35000028804672aca400020f3de8001c08044a1034cb0800e0de91c00d20480b0000608001d300aba4814e09c738005408006d90073208056,
  0x2639c00040800fb30c0f3c802a0828caf000d988032461b94007c082c1dd00015c800e08001010611808034145a2800a20a257c00b60813b6b0004b884c2019a74004208008a5004160800408011d7008e388008031498000a0ba4140020b37cc4002a0800a85002e6080040800d2d632688801e082434f000abc800c080080f00201c800e0b07b800be271f44001e0801a9301515080800800935009170800a01ad54000c1c9c8c0024080038b0048e48096080010700fff080300802fab0632708036100764000608116a1000318803c080038fa46e808006080082301f7c480b4c9c0240030080031d21beec802a53a2580018bc9178000c0821b9b0000f08014023438000408000ad08004cf05c0a10006080c2e30016448084081246900023480125dec88000c0800ed1294ed080020802af1000fac803a0f9048005613f694016c080248500a4dc83620805bd50028108232,
  0x806a3d00035c800408008c300dcd4801e08011a702a9a8801a033eb4001c0877323000054804a027a48001e080084100244c801208021d70729e8800405b380008008031190005808066080055d0142ac803ca0cb94001008016db002b5c800208043390003b882506fdb48008a08113590005c4802016de5400820803f5902a42082840ce9d8003401a4f0037267ddfc0014082d54d0001ac801605dd980032031fdc00042515bc00060800097266700803001b5a00056161554005e08379090001f8806208004fd03c53c803640d398000608056f3003124800a5387e8003c0bb53000840c9a3800200802615022d98802e22b03c00180800053080016f14729500a80a083c001a1473f80024080030502aa90804007a4f00072083dc9900008480500800d8b157e2c8028080158f000c3c803201b518000c174100033069f4600126,
  0x7ebd0000c0e5398008a47c91c003201e0a0001e1c9bd40036080158f001508800a08025cf039cfc80180814a29001b84802a05bc2000ae0803347033e9480121c4d60028207c3a4019808002dd00a92c8440c7eb9c0034cac4dc002405cb44009002fc1c00200800af13921bc803c0804325000c2c8042080045d08005cf006d6100042c3a180006424adc00aa080002f07fb98804008023dd036f4880300927cd30000188012080090701b864800808addb90000ac803c3bf444001eae6a9000240805dd3003a18801208013670023fc802a08009594d60b080a8033920004c84c378001a6907f4004c02547c000e01fde000ae3a9f9c001e087655300006883160361a4002a0c055800c6080179f012aa483ea08000674a7f1880780801529001d88800e080092f30836c81e025715c0078080a5fb0028548046023ca0001a,
  0x8003470074c4808a14664000020250dc00640803df3008814803c032754002408026c305e4348014023e4c007808016d9104384800a080016f56f748802c0748f00090089b5610000d08024080001d08001610dc0590030687fc800a0661158001a08052a5005ac4807e080388f01ac08800a4a35d400620804db101e52080340864d80026080007f48089c80100801df500174c8066080010108001c911df010002264b44007608008271c22d081d0080017502df70877408001a332019880a215ea5c004c080059f00416480540801505031f8c805402cc940006286830006c0906d8000c07cb60000e08135f500020c80060803541008168800431c710000e08cdfd900001c801009a3a5f00000c803601e7980038080141b158458800a03452400480800d0f00aadc80540857d67000324801a08a19e9000028809401be70003e0a60f4005e417a38000e080bf40016,
  0x95cb8001808000a7168af880ae09dd1c028404d14400d0469164002a06a71000020603dc022e29ecf0017808008e101b660801e080046900450c800e081802b0000988052080004703a6d4c01408018430b9224805e08013ed17358080321f062400100800259008a5480620eaf58000c221b60005a24247400945e65cc00028ce640004071ba40001809100a100003080800805149000cd080461f638c029c0800b6500d2c4800415b514000208011ab0014c08036225c34007e17de18000a262b3c00a40803599005b3480640274ec000e0813dbf002368802e0807f19000204803c08008a500b664801a0800b6f001d908010080ac15004470835a52db74010a08027af00a5888460080136d004338800608006f70ab48c8002081573d0001e8801c18042000260804a45000de4803401b4a4006c08012cd001224800e08e925d0000588052,
  0x801b47009058827a0806c290189b481ec3d7064005a080092fd14d98814a17d8f4036c0761c40008082950300005c802a0a2c8800ae0802ab9006ba4800603a9d0000a08001b1015d7480140a984400282e557c005a080005307f53080200800dab24983080060bcea1100000480160800c0b009a38803c345c60002a2b980c00083c508c00129154b8001801b398002403482000040800cb9003618803c0808ad10002a0803008000430800191037501002627589c00600815d63000754801801fb7c00f6080477d008708824cc7cac0024c080986f000758803423bec000aa0675f400fc0814a01000d6c805e0f5628000202f8b400823bd7b0000c77e2180024080092500cff080540c0c180030080c395006f188032080c953000334801808018a7003bbc8018a5617c003450c2ec00fc080739f000a74805ace9d30015c,
  0x1a198003c0f8d100028101c4000080806c7300113080dc03a548017402ed70009c0566e806a875c708004e04428c00780822f9f00083481bc5c019c004e08d499b000018800241331400180807c670033748018080092f06071c800c080015d080034702ea7500180800cb900217c800c100b1c000a0805b79002df0807a0626cc0010acdb5c0092081698d00102880360800c410083e4801e0796700042080b0690024dc80120800373005638804e1f471c001608007ed0cb04080422026a40326080136905665083780801357040e80802408059570004b88004080003b080041b128df1008a913df4002c0802b7b02bcc4805813edec00300802b3d01b7748020580acc001c08000c705742c802a08000fb29bb1880120802831001a7c8018080071f026934800e080293f02b3788018080648d000a18804203441400240805b1900628c80d2073ad800b20800b99036e1c8056,
  0x135d2000024ee06c00820800119080017f062e09006c0582c000480800b5d0013b0848803d72000660a734400168b2ee8004a08001a30e760480063c3758000a14007c002c04f16c000a08005d502962880380808cc5000658803006fe1800460800035080008b07e7bd00320e582800a80807163012cc880340806b2302061080020f2cb400540800edb00fd1c808208006df1fae20838008013270024a080420808e690002448040080129707a94c80388c9704000c0802b99007a84800c8e5f3400360802f570119508004080025f28765880420801f9100fbac80186679a400ba0e5da001ec08004551105088026c0ee4c001e7d3a40003c290a9800067270ac00823cfe280006c8f76c00507dd41c0112080220900541880082d5c18002408024f50006d0800603505400600800151011224808e40a86800480803cdf0016c88008,
  0x80164f0044e88054080be75000540801a08000650800287098fbd00047888440008080d117002e6c8016092b98001e15e9dc00245bfbe400ea080d21f0017d081b2025114000608042970017808004116658002002f378001e0804561003d7c809011ef940004079bcc008c0e109400dc0a0914037a100026b024a3080460800da30d2d14800608011a54b8898802408024bb11a030808408004d5028f08808c0dbe90002a76e004006a08001df0d4c88800e08002cf00d7fc805e08001cf139fb081b2199d3c00283bc5bc02a84f1cb4002a080015d05b208800608006ad20c074807c08006110049bc8032080194901249080180a7f6000220ac8efb00000c801a141ad8006a08000b306288c807e080018500b83880b685a02c00160942c0002c0802d1f01622880ba080048b5f62b48022080611b0074708056069bfc01360813adb00256881b808144950020788004,
  0x4bc0dc014a0802ed30083c880220800f2908835c800c08007c90653648038080dbeb0001f480280803eb90056f4804813d94c002408024d70006b48048c9113400023c7570005208199af00009c800615c2a0001408000c117e82880040b2e90003008001eb00f630800808005930060408070080004f080008907fce1014c0ef7e8022c080264b005af08030080220300f3f0800e03068c001001fcec00020800853076b1080706f06f0016a7dac8c03d8343e340052100001d0a0de880540a8720001808004cd00d4708020082c66f00019080340805ca702d228803e089c4401440815f43000484803616f0e80034080099b1c8ab080420801a2d025fbc803e0803ebf0013f08082834c9c002602d0a0004615a284002002c2c4002e9374b80014080134f002390807c44044804c401a21001248016d8001a08355ff00035c80664453d800d0,
  0x83601100027c802a08021dd001bc08062075f1401020803feb025e68812c080014b3bcea0801c41aeb80056033fdc00307f056400a80800f4f172dfc81cc080366b002f1c842208001c1080020b00c9710018081d07700038080580801d95001950c02a0800251089e5c801e031a4000240800abd0040f8800e3f47a400602f27fc001e375020001008137350036c08018162f9000667e29940012086e7a70000608024542958001e0aad2400b0080165500107c834008066b9018b3480da4238a80018042038005402d53000601ac0f0021008001f3025450800608004090048d480de2b833801ec4f94f0007e037f340016080074b002aa88050080230b068b28800401a160001e35c37c0078b22b1c001808033d3000cfc800c080016705beb480de0284d0002408029a700988880ea0a917f700000c803205351000fc218a980306,
  0x8003b3025d4c800c1927740170080031d0c9bd480e8080094334515c80a20800e21005c70829a04be64006e0806557000b20804c8fe398001408009a91d41a0806a08008ef00210c808601b7c001b60803c2900abec8066080076165ac08803008007d300239881d46d4980001c0800b230017888036080116900bebc802608008db0191908012080785301a21c80280800eb105088c80728247d800420e66c4003c0402e4001a039bc800040806193001200805403a0080084082401f000cf080b008007e18f33b08124081715300148881a00806f8f007b38801608000bf01abbc80120452e80054b0a2d000b6036b2c00829daa00004ad9b0c4029e080024b080032b0062d102ae08169b1000164803a081909f0022e0800208106070012c480ea080899500a38880040b50800050080002f098ea080100815151000840802c0803e5703aee8801623af5400f058ea74006008006a30af08c8084,
  0x8e1fd1000034800404c6d400021d50d8000c08057b5000f20802a54d154000a091f2af00001884ca08003cb01becc806c0800aa909f0f4801e080107b00e63080520800c5f27a1dc801208000c1135ca8800608002cf022374800e08004c701a8a08016080015d02fae48002172990006008012370097d0809a08007b50188c4801208019fd0136c8801e504024003c11540400265372c80016035a0c000208006fb004eb8801694962c0042333858006c0802cb70008a0802008023e301b26080360c4ae402cab4f02004de08a2c40014082407300050c8006037e1000043840a8004e08222250000fc8066080008b080015b019d410006b3b62c002a080e16d0052e0802009de20005408070750006c880ac08114dd0001e081b20426d400b808019510022d4800e080146f004fd080164271ac003008041e7000504803808314db00007c8054bf551c005a03a0d8002e,
  0x86600100022880420803ba500987c804408003b916381c805a07a2e800dc12bd60027608002090243e480ba359a00001a0819e0d000c5c81300800f470017c4812e080993b005c3081120820e6100006c800808203570008e48016333930018e11c3cc0024080102157847c811a093d339000028804e02dcc4001eb5c240000c03504800dc08067130011d0804a501e5c001c2f730c00240a670400023908c800fc0803f5f006ce080ac26440800bc18ef50004e080327704d0bc80a0a2c204011a08001cf01b480824c08122ab001608800e0223040006080044300ab40800408000bf080016f1d52d90026080280d001c04801608002bd01e6c08276080350900dd948104085f7c0028183f540038038e640046080001f20df00801401d8580018081f7ab000478800408001b10800593008461031a08082150048a4802e081d7bb0013508078080f2a7000120805c081c3af0001b88072,
  0x800959033c2481d602786802ce080020904b8ac80262824000046080007fdbd5b4803808000675a511c809c02667401ce08000430800067061ed100161a9bec00060800bb938362880084b66c80048080003d08003ad0f1e290040ce1d080012306f54003006596400020803d79000a9080100d0590007a28e75400181b34dc0004086814700006c800e474e9800f6083fb6900007c802e081bf790007e08018092cd000660b3f4c007a01c6d0004c04c7b8013801a568018608003e5346b24869c0800125067b3c806c08020ab12d3ec803e0816a1500083080100802d71018690800669ecac00320800fa30e4b808060080009708001b118b8c100760809737003bac802002bb7400121069d000ae08002dd021c448024080465d006e74803610ffa0002a08053ef00039480363dcea0002208186400080801693008084802806c1ec00020434780010,
  0x80269b006618800604236c00ce082595b000140800a08005090039e4819a2e1c38000406f030004e022bcc002408175d5000b4c80326cfd780016080070900d6ec801e08002e308002f901d4c1009e08059f5000584800a067fb00074385e5800220800061080017b0edb7d003e0800419019e3880400800b51017ad8819436e5a000c00801d3f02b6608012310c4c00240d904c006416ffec00ce1755700346c963540048059a9c0018c7dbbc004e085c89900013880320801a931655cc80120816e2b0000a0808e08006830c51cc824c020544008a1000139011bf88032295454000608064390003388054080138b0fc9808040373e000014080481d00384881b00800be9205048803a08004e1051b64800c08146990003e480563361c00040080059f4ff8c0809c080262904fc68802a0802c8103c1bc801408075bb0161548066081370b000340800a0800e6b0927e480c80a31440184,
  0x800d3f009fa0806009a2e000340800107080035901a9890030086fdbd0000788002c375ac006c0801e4900076c80f0264d6400cc415ff402040805c47012674803c02975c003402517c003c080109d00212480020800259016720805e0800d8100de9c800c086335900003c80720885a800080a5baa30000088052080026b00edcc806c08012bf0045e480420800aed006378801e17409c01286f6734003c081bd3f0000ec82d6ad59a8001c1ff110000c0237a80048089f977000018806c093f3000440837c690001788034678cc0005c117938000a081534d00060c807808abf4006c09d65c0012335268005a9bb41c001e0800259056c58800e5ebe8c002403cbbc004c0801e71042f0c804e081266700030080120b331c009e136760000a0801f49025104817601ac60026409ca5fd00000880601d8fa8001c080e77f003c60803c,
  0x3e0ffc001e082609900006880a00802ccb001488801e08033eb007c8c80d808066950205bc802608001cd1c54708294080007108001010d27b901380804b130006b881301cfff8006e3ff55400360803607000d30804008000fb02697080ce63af64000a0804679001c80800608085cd005bec80060810e1f000438803c37a730000c0d924800120801a2f009f9c800208125db000610806401bb280020369b9800ee0801d9500090c80f608f2200056080116f0205b4835a080061f0059808076532974002a08005c909a1408044060dd8003a0a0b15d00000c800e1b61b8006008001d307c198802e0b57dc00f63e77e0009e0808e40190ccc21c0048080006d08004690a8175001e08001df080026b020329000e07a5b400760800397007470800c08030c706a218801e01d09400ba9ca518003c0802ed300627080fe0800071334d74826208008290312f0827e91f304001002c3dc001a,
  0x8002ef027de4803a080187d000fc0806613cd4c0078080095501f2fc803c08006df002094805408004fd0755ac8080337ef4005a0954f31000010800a080199301164c8120080035f33da4c80480855d6f00033c8104080043f0034dc85d008000e908005ad02e61d005a07af300018080127d0034c08012080546b0004dc80462d81900012084552100003c803008000c5080021d0205ed0128b9276c0010ce430c000e163a80002e080102b023ab4801407c45c0082080004794f278806613aea400382a631c000608214c90000d080401364d00020080020b080036d0315b100180800595395740801c6a2ee8003208020e7006ae481660801025006f188048080147504d26880120800251191cac800e028e680096080019108001df00a5ed002e25da00003e85742c006a08007b5008e50801a0800a7b28f3c4802806ab3c001202e7b8002a08acdd10000248132080063d01db5082fc01ce280040080065300fd68801a,
  0x80059328950c803e09260800580801f9d02b1b88014080003b072a40814a064fcc011e08ad5000b0080013306dc90800a209f7c004e080069d0035a0803601f9bc006e0800067080007f322169008e10be34001815248400062d954000140801393001258800a08007ed02016c806036c1440018080045d4062b481440a632c000c63333c001203ccf000500854c49000070806045559000a035817000680800757051e20807808002bd0107f0807030999002523ad10c02ee080ed2f0008108038724a2002f2042b04005008045ad00937c800408003fb2e1ebc802c05a3bc000c0934baf00002c8024025e04004608001fdae03308008080b647000940801805b070009c866e4800c0082298b000b688016139314001a389bd800469bb584001a15f508001c0803457060600800803fbb000180889e3d0000408006,
  0x97c77000180800013080001d3e0401000e08004a301e124801c029bbc0012064788000c08007270456f0801e0542040026080064700c7488028080125307918880209efbd8005e3691d40072584898002a0a1e8c0014080011900f85c802808000e55b3344806e0234b0003a080235300d5b48006080288100057080da182654001008016a9013674802409be14008a2d006000149c5618000a10001332331fc80800738340004080159100630c80420809e230017e880020811737004c94800a08000c108000c77ac281000c526518013a034114004c019fd400080800acf001b8c80420806e450017d8800a0805beb007f148054082422d00015c809c080112715b94c81380576fc0162081a4f100156080e408000fb03aab88470080cb35000518802a025634002a0e1ef0006a1b522c001a08027d1000ad8800accc834000e032378002a0800283006bbc8058,
  0x801763004e18828a082cd6d00068c808a423c1000a2195d6c000402231400ec080006505cda4803c4ce3c4000a03b3a0002c0a9a26500000880e8085d431000078803e1bd78400d0034314001808004190072e4800e031bb00010130e300038080022d0800449010cc1003a0800eb924a6148096080c6130016e080f6071bd400967d2ab800a424b9c00190080078d1a3ee082cc0a4c5b300000880180803143000bf8800c08011050422c0824c0800c41009d488018036c98001c08005db068c408018134a9000261b14fc001e405a5801ce0f87ec004e08017b3002110802a03cf940004033474000c0818ba70008348084066f0c006c080438b0318e480e408139190004bc80060802ba30271f8807208004634b6e7c820c0800d5500d23482a60801e070051e0803a3ef13c0098061f9400640bd2f4014408880d900006c80120800293005d18800c,
  0x80172300d79480800801b65000eec80120803a4b0064608028c2ab70000e7a53f4001608011c3008448803641c43c009673eed00014148498009a2c75dc00020aa1b000a6067fd4019808011f5059d8480140ed2e400ba05b088002408027a70a82f0807664517401c208185ef002340820a0807705007fbc80ea0800e950b7c188216080156b0b3184802c151ffc002460c8bc00060816b1f000100805825eab0003009abf0000e3f02a4003a578ee0017008002e700a780803408013ff1e7cc88002080075500aedc80960801b7302a56880600800139080048b01d1c90004080005908000a70df9e1006c10ea080066109cd4005018ccbc0006081d5870019f0802808000c571688081fe08011c509c48c805c08003df3b6ca4825003515400860800827001f608022082bc0d00006c8024044eec0086088dcfb0001288082068a3c002008000b50800269030f750046,
  0x5e84800180808095000a088032080f47f00370c801e11b718007e143a44003a2cfb38000c08088ed003630808c0803e09009cc8807202f14400c00d14ac01bc08068ef00e0d4813c074ff400fc08b62c100005480200801ebb057344809608211a9000380800608001eb080074f00c815001c062634007e133a40003c08058ff00efe88198080d1770017b8829007e238008208004071a3724805a0800751615cc080380803c890061f0802222a5bc0036183d200012100734015c0807ce5002acc802c0800199080028701c7fd003008030a90191a4801610d3a0000202ed2c00b408098bf002d2c8090080280303fcc4811a0801da500cb2081ce01afd4012a08000bf08005270202b100140ee8b80004547500006e945b5402a6080037308003d10097a901840802ccf095790800c0489a80008080b85500098880400801b25001b78802601b16c000a0800a970100388132080013908001670f97150090,
  0x10d06c003616a948001608025d90dbc5480120ec3b80036080f0cb003c0c8012080006d080057702aa09000c08007cf1bd1708024080d597000fa880140800209017aa08154080b0cb00076882a013c51800de080111500b82c80140812a85000d24802e0800da302197880960e78ac0002024838005a8529ec0052080027702c670801e0801afb0101648182080080f0c4ab0817203353400840805f9900af148174080044f00c0fc80020e7c2800121ca09c000a8738a0001aa9c9cc00180c8d1c0084033634000608004cf029d88801e08001b17698dc800a08007090ba3d8809e0196fc009c02c5040036080a7c9000a488010041fb8003204d95c0018066f5c027a0808a7700027080060800047080043f054e05020434323c00ba082bdb100043880260800a313c56ec80ac5cb14c003e0a44a2100000880d206fe7403940817dfb00009c801a0802a8300daf880a0,
  0x8016d32e5974800608006170257488018034ee8003406f870000e080f54001002eb9c001803c26400180800e9b001f5c802408095090004a48084903e7c002c02f6240046445bc0004ecd4bec00381aa77c0024080147114a19c848c080ada50042948174592d9c00049ae63c006c0800bc300302480240800fb54914cc8078085f33500009c801e0800185013518800c08000e907da00801e0ec25c00020800ceb0b1740804e080028d01048c801c72549c00ce099670000a0400a4004208035bd0066a881e001c9f801584f97a80040630c480002080877100051480a20802717003b80800605c7ac0004094069b00002480261db0a000a2338294002880907c0014080dd7d000b848028080100f39675c801e08bc0800fc080c641003f60801a069f1400342bcaac024208165e500244081da08103bb0057d4812c,
  0x42f39c002c6f13c4001c080103f54051c803cbb5b640038d55194000a327b1000e008015bb00167081e60292040078084768900004c80160800b11001d888224080d1ff006d4080700800b47001860806e080ae9b004114803a41649000f096d650003229b0f4036608004fd006c8080222e3b9c0008080310301e85c80042d96e4007e080028d008b3880140817df1001400804008003a1021a8080420806c19002f9480f80802ccf000ac4802a080013703b308803c0f0140000408041090156d88030091b8df0000188002035ca400060805aa302dcf8804008004450062588006357d5c003208003710110a88028086fcfd00016880a408e87a5000040803613fabc03900802807000a3c807005efbc054c1540bc003608005e71bb310800c485028000608700cf00003c80b6080aa950007408024080003b0c4dc8806638b5bc009608007790532008034080486d0004688032,
  0x80838f000318805608003d70f5b7c81de021510000c080001f0800053cde949000c08008f5d12800809808004b10f1cf0807810456005823cd2f4004c234f9c0026088de330000e8803408042e3001d10800c08003fb00d4e8805a093c591000024808a080010103345080480800b2303f1e08026080c8570001548028076df400800801b3b00163c806608000a708001f702064900122779e400048552ac007820622c004e02a300004e080dfd50016748014268fb400522801b8006c08002b308064080244e3c18006008023450e47c8805c90af0000300877bdb0000a0809a07185c01dc0809f0500b39c815c08361b7000824802e35dd2000ba22284c000c092a0c00120800a9902e95080180803a3100864080da2d9b8404c208007f7002be8801601b744006e080071f01f880808a081619f00143c802212268800180803db503a7588050089de80028368f280066,
  0x8011c5022178800a08000171200fc800c04947c005a0827f5f000108801a5beb44000409bdd0f00000c805a080119b10bd98806c082cc410003c0805ac720cc00360808717000de080a402883800fc0800a630191e080de0804b0d00098c80a008001c908004a901b7a5001293c24000664e26ac005a019d40004e3c038400a225a2e0008c08008f90e35e882f408b4a6f000020806008002dd0583a0805e081f8610004a4820008361630003d48058080307d003ccc811a0800d4f5fa00080440800f0d0a15588046041ea4002408077d500827480320841ef70004c08012026824006674057000100800059981b10800c08000e50127f8806c0809c7f0003c080e69fbbcc02b60f4638004a0801697001b0480820835257000270803208034190042bc8054085b151000094802e13ab0801887d700800480b5f78001cb5a130000e0800aa908f12c801002cc04005a08058c10182408054,
  0x801df5007eb8802a08179c000621ac580082080092f022044809244d9e0003a080071f004884803026a084000c03584400560b52080034d1c9a0002c0a29580028050fe8000e08000a301b08c806a080db910064f880560800ae74eed14804e425c800174390f0800220801d69006f0c801a238520007846ba90019c0801b9d0011888014810fd0002e0803f0b02b164802a0800239035520801801aaf0009639cf54000e0295d801aaa2c56c0058089b33b00009c80c80835d610000d4820a0800761006b00804e6cc58400240800955007d0c817e0822b1f0001e0804e0810d2d0002c480ea08064a3000450800611bbcc00060801933000f488008255a28001e10b164003a08038650542b8800c0800fb50135c0808a0801de10fc1d480c2080663b004fe882d008333670008a8802e0198fc002a5077f800de08674b3000024801a,
  0x1c3d4001a0800593018580806408054f70048d8805408017770314d0802008a4100018abdbe0001009b580006208015b5020c448012556838005e08002f9009e648012080011904c6688120158538002a0801675004f14805a841050001a076c54005e08000a708002a508e6810140080033b01c40080480800d211ab0708118179ac00146080008908002dd141acd01f208002c59e581082dcb97b98002a7e59bc001601cb1800240e5fb0000e08014a106fd1c803a026dc0004e15d25400120bd90000a20812bed000924802a0378d8002008005570abfe8804208008e9008d7c80460800443009588812e07cbac00e80884847000054800e02537000220cee2c002abcbab800080805171004c58800608004cd0054bc807c3f984c008c08b651500002c801c08007f71d400c800c6696fc0078252d8c00e408268750001a48108028ee40506,
  0x179100004409ea28000aa43d24003208017230e500080520801b3b02dad4803608048b900723080500800337006a70841a01d38c036006ebe40046019d10001440c62800104ffba800380800b6f4b87f8808208003b30eef74800e175208004208013ed01dddc801c0801147002664801208011810055c8800c023400001e09e7ac300000c8048573d8c0042080006520e1d0806e1aed5c00520800d6936f2d080b40809b2f000b588008142c88001c1f0380005a1a2d64003c080850d0002f48020080094f01084c800a1e5a00001e02da8c003208004a9043760805e0fe6ac00420401a0023c08794fb000038831601bffc02a873fc24004608008efbbec60807e08009eb008cc48006100006b0bf898800e21fecc0042080095f053378802808015c504de38808c0804b85007e70801e080478900f2fc80888c7954001e0805383002418802a,
  0x25cc48000c080260f0514a0803a0801e25003c9c8066080062f027420809008003370081c080060800f17120804800203d0f0004206a0940054082d8fb0000a4803a0805e2b01b030830613772400ce9eca2801a8081b02500127882d646bb9400660803373048de08002080003d05aa1c800608001f300a0f0806608027af0441d48012190be00058080095f004cb08014085f4e5000068803c08028bb001510802447d6f8000408093f700cc0080140b193800060816183000254800a2def28001e080001d08002090d002d005089ad0c005a4dfc680090080d63100015882b658055400620802beb00057880360802d9d018aac80e209a6c80176063c4c016e08004ff006fe080be080045d7961ac810408108cd000c94803c0803a6d0024f48028086bac500003c8090751a1c00541587e4000e036310001608003fd01563c801a08006ad008cf0812c0800059031a3880360801d4b00457c8046,
  0x1a1abc00320c2768001c08005cf223a10803c23254800240f201000420c63cc0122081ac690001b880160801d7d0071f480f208001df114de8805a037a84011ec69918035008000b5080010d4a561902701666180082080419300f9cc801a069f70006401a32800500804a1d000ce880100809c3500bcb880120825b13000b1c8024080392306a5fc802002676400960801e4f048df0803a03a92c0066080014b024bd080500851997000050800c01edb8005808001c9080ef8802a08315730000cc80145bed4c0184687324003017de1c0006542f580054080f3af000b10801e08016450019d480f28ee1d004bc08059e90228b880de08205b10005d4818608035c3002fb0802208009710109ec800c0806b2300693c80020529d0004c080035533c6788002080059501999c802208047ed0039f080740800dc90051b88082080045500fe4c8090081ad070003b48054080130d08a7a48032,
  0x80028db0763080600806737000f3080084cbfe0001c44b128007a080aa8300604480e80806113028f44856c0841c51000074806c9e8414003008007c317c74c801008016db007ca48008080018d080049d01cb45001c0802be701818c802a0809d27002fe88038080077308fb48800c089d5000ac08000710ab048802408002330064b08018085d0af0000c080200804c01038c80800a13d6940050095df400600896a3300008c80580803847004fd4801e08065e3013c20802008021850276a0804ec26d14009c08005cf3ca1ec802e0842b810000f0800e0806295003f14803c0800bb7095354805e08001676ef8e08014080392500167880100558a80038089b5c70000c88070157e18010a080aa3b001154828e2baba801b089b8e801d20803cc700102c800c08433fd0000548026027a100016114174000c0804be9000abc80ec081be110002bc803a6b41e0007e06855c000e81d658002a39bb9c0064,
  0x801079012a38803e5a373c003a3a5768000e0815e1b002294803c0801607000b6c806c038d4c01b62250e000b8080048b16e030806008003f128827081d0080316d01d0f080d2083bdbf00020c801c0877b4900003c801821fa440042398dc0002a080526d002c7c80080566bc004608000b50d917080500800e3b026b1081080805b7900d7608028080016189469080a40809023000418800608081310003948126080016f080064700c591004008261eb00039080660808b57001a348030035de4008a0800f2518bcd080182b44c0000808009e301483080840b1c0800d80800097170228841a0931eeb00001481660eff58000208002c50080fc801c0a7dde300000c804a0822aed0009988082080904100dca480120c3780001292da44000e0825a830001c080580800fa707d910803008aede1000030802c0800b29003b6880a80800281036cb88166021ef4003e01f04000400800305032c4080b008011e7456fa08058,
  0x28cef0007808ac9c3000060800e0861e4300023c807008006cd0048cc800e080063d2cd4a880340804c610286e0803e01f99c000605d89801120803f8b00315c8048080f8b70016a480ba0801609216ab0805a08003970148d481ce080326f0635a0831e0800cf700998480d4080026985b6d4802434087c00340b8ca40032ad28e8004e08070a5011a74802a081128008a0804fdb008ac481780800de7158f64801a080a0b5000a00801c02b4b80020080201d001a688108082c3d10003b8801c043ec0001e08000c508000e901c0150042080abc5001080803c080029500f1f8801a80c7ec011408019790056a4805e08004491260f080441294e800d002e7e801a60ae21400780844f090000ac817a080563300039881cc08000170e2e008012127554000c080074b0071ac802a0810217005b50803e07979c001e080bd4f0008d8809a080024114718c802008010b10406b4817208024d700d3e082dc080c56b0093788060,
  0x8033fd0015cc800e088af00018080b0e10024a0800403ee38004408000e5080020b0328710036080032901e02c801e080c2ff0001a880245ce9a000786df330000c08007e1cb2fb8800c080219504c780808a2e7cfc000a07a388001e1e971400f0080f91d0000fc802a0802da107cba8809e1da98c0006080da5f0002208022928a7c013823631c003c04f40401e608001391540c8804490e620002a08112b7000e248072080acd9005af880287172e80578322e38002205bf8c00386c94240088081731b0000b4807a5337d00016086c2f30000248006a349b80026080017508002a5084fdd00b47654dc00ac2b299c000c2ef32c002001de64009c04093401c2080024b008bd88066080336b0046cc802e0802fdd014c10801401daf8000a080017b0f78fc803c3ff45c000608009fd0194d08032080644300140c80045e8a5c005a,
  0x3eda8800760802b3300585c804407e2e4000a080062f50cf10806e080c371007c64802a0800cb301bf8080280800175080038b03efd100080958a5f0000208004080007108000fb0a7a190038d28998006021a498004c081be15001950805446abc80054082ba69000300808c082bba7000218803408003d759358080140800c91260ae88016023e8c0096248400001e0802add005acc80d808009f500f414808c0c9a1b3000004814a06ad48036a6bcf3400300800cb53ac53c804a080009d0d55608004433f0800140696d00016263cac001408025bd00116c804608018a715441081ce089266f00006c800857aa44000c0c0df05000004800c080077900269c8036080f2ed000c988046080023b04f4f4800208018d9008228805a080008901a644805804d4e4003c531564013a080169f002908823808002d7006c4880260e87a4026e0804955000a50827009563c1000030801201c134000c0801733080c048024,
  0x5d31fc0042082705f0000a0801208798cd000074803403e88c003e0800f7f00459880a20800b5704fc3c806a0800287013380800e063c64000408011a701fb54804201e6d80096082ba8f0000e4804a0da6c8007e01d06c006a0e71f8000cc47fd00132045abc00861df6c0000c080080500366880e22f7bdc017643dab80288038d2803a220aa8400300836f3500006480520e38e000c60c92ac001e3a8d38003e083c96700019c802a71dd7800241b6ac0001608006bb002fac801208298250002d0803608020e7023bec802c359114000408002770b1d5c8006171af8003cd798e000740805245000ad8802833b11800060804b4900eb14806203ec080054cb5af001725fc22c004405fbcc06f42f394c000e08003b30caf008010080f8d7000960808c08005ad003f9880460800c9d9714cc8002,
  0x8000b3080016f0cdf45003288cb58004608378bf0000e4809805f6d400180800301019f84806608043cf0003708084085b8c1000058806c38e1900004080025912d90880320c83cc006a08006c51b783083b003e57004680e17c000100663600018093e1000060800083023694801e0803f650007c88048097e7800c024f37801280a2dd800781908c8007e08012bf00247480100802849044304800c231624000242bfe0000a080109d1ea14c800808025e10047fc80160807079006210800e03e57c00520800095029e508018080005302e32080f6a2777c0002080085f00565080120f9efc002a080e40b000178800c0b4a60002805e1d0001e0801387004854806008016eb13743c821e08003fb00969880ca080123700162c80180806c59000a2c86fe051058000408009250020708038080591b000e208010028200001808003ad0353d0800e081744f0000c48048,
  0x8e2b01000028811208004d5013374805408020ef0af47c802a03a09800200828991000128800a0226ec000c0804be500642c804a7e33e8003c08000bf065840800a0701c4003208015110087f8801602d1a400440801b730cbb1c80e8100006b47deac81fe08000fb7862e8806e080010108001510187050036080094d0b5a00803612b624002a08000a745fec080120806d31000f34804c0800e59473b44809e12f3e8002a2ce07c002e08a048012c080038f06c0c083180d38f00062069dac010610d1c0004e663ec4000208001613b67208030084771700014080222dfbc400a4025fcc00060252e800582ee73800082d8e5800460800955013344800802f10400664f0d8000b808a3c2b000030802c08016070044d8802a0800c312be6348018bfed24003608023ef02b3e880e20805e27010884801a6f77f0002a099999900001c800606ea700022,
  0x8006cd0057a081480801ba700717081d008024d9003c708030052e50013c0800b47002118803c080cec9007f208048080013759e110800e0536fc001008001990277a4801e0807c4900e17880080810a2d00014880ca085da9100021c828e726858008008019a913b96880300801f0107019880340800b112f72108078080d34b004aa08008080015d080016101dfb1003408003550dfd288002b569e4007c4d8ddc000608025810097208032080136d00886485081d73fc010e0801349007950805c080157d000f588028d560a80008b96a98006a081933100054c801e080208900f228800c11b110008cc28dc8000c080010d08001cf0543e1009408000c74c84988008080dcd5003fb8800c080d7b10007d0801e01a414000c29e0c400300800191166174805808028ed00417c80c006a644016a991708001c0b20200066080bf87000504802a1fd70000442beec80024080790100193081f00800c7741985083bc,
  0x80363504958c809c0804a2303325c819208029e300ec20810c0801bd7001ba88078080096b083928800c080015b012540805a08084a90015e4802008250090000ac8046080065b0066c080124fa1e400027834d8009c8151a0001e252fec0004073134005a058ed80036080060704a85c800e08d2f0700002080dc804f780050031c2800280832f930000a8800c08028670016e0805a0fc11401ac081c1ef001ab4802411bd74007812d984006652427000341c4c5800621c11640282,
]

theorem S0 : RSFrame.seg 52065047000000 52065047997410 0x410400000110500114000114100000414410014410504104110500114004114104104414514014410104514000400514014110004104000514414500104510010500504014114514510004514414504504504410114514514514514514104500514514500510515145414100541500554414454514511455451555545455450554554555451455555451555554511515155555555555555454455555515515555551555555555554554555554455551555555515555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065046991808 0x0 D0 7673 = true := by decide +kernel

theorem F : RSFrame.finOK 52065047000000 52065048000000 52065047997410 0x410400000110500114000114100000414410014410504104110500114004114104104414514014410104514000400514014110004104000514414500104510010500504014114514510004514414504504504410114514514514514514104500514514500510515145414100541500554414454514511455451555545455450554554555451455555451555554511515155555555555555454455555515515555551555555555554554555554455551555555515555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065047 * 1000000 ≤ n → n < 52065048 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065047000000 52065046991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065047 <= b) (hhi : b < 52065048) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065047 52065048 RSData.cov b hb hlo hhi
