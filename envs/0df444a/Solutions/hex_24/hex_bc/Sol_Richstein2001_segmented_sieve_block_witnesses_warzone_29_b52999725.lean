-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999725
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:26.173306+00:00
-- url     : https://prove2.me/submissions/2c57ab65-866b-45c7-9edd-15f654825c06

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999725. Every even n in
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
  0x80155f02bf508018080125300bd008096080385f00d5b480386d01a4001002a33c000e082ca130007d8801c22f770005a0e769c00b4080b269000174800c0802c170238a480120800e950014b8802a0db0e4002608000ad03bfa8804c01c56000740315f80058087ddd30000a8807e3a81ec00a438be1401aa6e0dd0063c2c2958001c080f69b000180803c0518e8004e080065300675c802c64f93c007806f904002e0800259075eb8800c8b1df0003e26e754009c73666c005e0800ce5025a4080086d1cf0001006b310003c09d908002c3614c0001c08004e10a5078800c0800bdd036bd0803c08013c30f8e98802009c6fe1000008800a5cc0940036080098f002bc8804808329800200ab45150000088012080263b064ba4802208003b9156180801808000bf08e0b080723600b4002408004a900431480d4080010d0178cc9582,
  0x2b1700006025a9400020cdf4000460800f950061748066072af8006008032c902992880180800c412d6a388008114fc8009626e0540010084e82300018c801a080094f078e78802e080095f00bd2480660801fff0123c08014080076102bc88803a080098902268c802a01ddf00014080026903911880ac0801d4b01bcf080129ea924005c08400310004f482920ff1b000c8080013702da40803c09c04090000088316332e2c01a608013690802908072188104002808000a77803548042021fd800140800b990085f0802808000e5039960801808003b3019cb0805a0800d130187bc800c080013d41634c803e05b4680042080b795000e2c80100801f4b03363c805a020190001808020c30059a0806e10d20c00a2080a6cf00398081020b03e4050a1ff5580174049480003a071f1c000208008e982ff2880640800511026ac08084080357b013c98802408083510015308060,
  0xa7930003c10bd1800281b9618038c01c1f0015684c85c00240800c41002a4480120802c090908d8801006bcb80012080ab890002dc80200800eb901c634801c08009a3518e2c801208045af0009d8805a1ab8b4002a063930002005c2300046cb4e94011cc64c1c02520822a1b000238814a08001cd07aee4803a0792c0000e430dec021c61ea64002e0801139006f90807a1742cc00060511700010084cacb0000308018555540005a0800ec33d65cc801a099b98003608014e70113d480fa0433980018080156b0be278802a13a7fc003c080064107794c801e0800709307d40804208005d14ef5ac802a080015100b058810e080033d08004ff0079ed008ca43aa4016e077e8802080d4ad80188098336b00002881bc408ec001500873edf0000a080480920581000010802a080040f594e9c802808673ff0000e480b40852d8d00024c805a,
  0x800a3154f54c800801d384007c0801b8300177c853a1421700008085a0000668512cc01cc08001b70435e48036080120d00561080aa08000d308000e50a258d000608001b108003a1013ab1004e080353b003b2c801815b614004835ba44008a3b9860007808276df0006b0802a081012d0007dc801e08008a5c254608004030d08002a03ae6c003c0aed4400a8475d04005a0800175089f88803c08069e300b550805c5a30e8011a080a8fd00019c8006080078b5ca548804605859c04e608239270006c081f40fd808006a522954002008005fb002d648022080560f000600802628465c0042b321f0004c080042d18e6b880080802b6f08c7c8802a0800e9b0028ac801041ed1c006208000a308000c10d15f10010090a585000030807424ace801fc080065b1d2fb0800e080979300181c803a01fa40003208007d30666ac805809dadc0048113b2c024e08000ad64d4808018,
  0x8001fd2e815080eadd303400120838bf1000048800c08013af0037808024080055d0073c88054b69c1000b0193f70003486446800020839f610005fc801808005cf0055848066023438004808008bf084368801008006a101c758800e08005a700d9cc801608005bf02e830800e08019a902a9bc804c8e4de4035c712fac0090b07f8c00400374dc00c807c87c01d4069dfc039608001df019a60800c5c6728003a14208c000e0804bf10049b8803a80a8f40002157940000a6d020c000c083267d0008c48036082fab5000408802a08010a50061bc803e0805c050265a880100800335006918800c0800949330ae08020049d60001cd1c298005401bd80001402aec8009c0a56e0001cb4385800840809c97005820805a0d18bc008c1a30ec00e83f657c003c99c45c007808075fb00a6748060080bea90073ec8048,
  0xbc80cc01a2086755b0000488014080af750001a08040061b60001211f3dc001e08002590cdc80802608009f7001ef4819c0800199084e0480260801d7b01fc90805208000e508004c103e725002a080c7630007388056328acc00100801499024894801a01ee38001c026880003808019990012b080720c82e6d000004808e087374d0000f0803e08052eb00c8248064080e71f0036cc80620835dfb000118824c0800095080066502de91004808000d3080023301b7610028080003b0a9650805a0800a970bcafc8068ac94cc002e0800fef266b50808c0800da30028288028021d6800840f8040007e080135d02006480ba32a0300050080017b0191f084780801c0903bac0801a08600bb000134803c0807c8b00083c8010082466b00030c8026140948000c08007eb0cd370803c08015170a368880340800bb70a4cd08006080132d003fe4800c61e93c00d4080464500050c804208002f908008e900536100ac0800d4f0027d8821201d11400a008361c014a,
  0x801741006a3880b408001fd01aa00800e085e68100004c81380e1f64003aabed0000027763fc0016081aa8f000090802a0a3e9a900000c8024080402b0003fc803c080010d080074f00f4ed002c1d8e1c00940800de500252c801a08f5c81000068806408107a100234080660802cb309de54801e08000c1039468800801e908006a08070330047dc80b408ef5eb0000248030080009d08002830282fd00da798d5800640813f0d00069080686422c0007c01a11802529f0294020008021c700073c804208006b93f9760801c0806343000498800c081742f0004b0803e379f84003a026520000e08013df01117480f4201d44000c0524f4000832f20c002a080ea4d006220800c0ebfa800340800be101926080381a6e90003a080098904218c80de080154300924080b6080006b08000ef279a9502580816fa9002b5481d808180af0002c48024045024001408178bb0006a4805a7868b000ca10cf4400f8,
  0x8011d10041c0801e0e4c1c001e0203f8006608003f503abec806408008c3001dc4811c077e04001e9fd240001e02201c0090081b3d900157480780a3a44001603eb980098080067f0188d881060814ca7000c0c804a08077ef0005d880820800d7947903480020800f7f002cb0806ca546b800d81461b801aa07010c027008011c307544c82ec08000ad0800265072835004204e82800320c1814005e08272b90001088008080004f3b4f98c016081f37b00066c8020083f5cb00011c8064082d46100087c80324056b0002e0800d87001194802a08efe0001e2e478400320539c00028a913d0003c020478004408032cb026390801e080d829004aec805a021700001c0800d0f00508880c008005512893f8801e08002d701584c8098100033b00cf8c80960809cd700d4b08244095a67900001881d6080829300af4c840e537be0000a0800cfb006054806c2dfe640006,
  0xc612c000806e89c003c080978700febc8030bb9f040016080044305ee90817022a33000302659700010080eb6300021080782786400012080051b0699e4803c24c8dc001a0565700250080035b089df08138080006503072080f202a884006a0efe980104037460007601b7a4001e08105cd001098804a080b5e700929c80a208000d3015aa083ac025ba800500800a9301a3988036080085d201ac48070080001708000593dc5fd000c080060d6eedc4804408000d308779480583d1d54002008091330002e4800a080d4dd000348806e09765a300001480460800419013fb0811c057998006a8a17f4000208002650061c080a0082680001e7ef17400b49d1db400322f04c8013616b6b4018608000671d0d0082c4080d033000168817a099b6400240800bcb0055a4806e057520003cd7a728001c024870002a08349bb0000cc800e,
  0x2dbd4000c34264c0010dc044c001e08017b901ee888008ddfca800100347b80024150810002a08003f100b4fc80441bd9240108080268f0b1a2482340800b5700e0b480e813d904008008740c001003837c0036080008b031f808056060544005e1b7ba8015008118cf000498825808000bf146538806e2effc40040080022300cccc804208007c902fdd88068080187f00998880662ef234002a08000df0155388012746f6c00ae979558000408007f75ef71080c0112470003008001af057c9080ae0800209080023300753d00620865b750000508036199f8402340c74e400dc0880ec00aa7b8cb00010080023905cd90807e0800a9301269c80a2080316d002b50800208002c500b0fc8292070158008a08003b304016480aa0800c8361fee080700800ab5002ac0803c08005d5c4ef48803008002a100aa28800e0800f5b0d8eec8010080128f0877448144,
  0x8045ef000dbc800698a378005c08013af013b10801694407c001eb1e68800b0080076d0318f880662c1f04053a080037108007e100606900400802033027b8880180801feb0042788056565bec0006080560b014f008004080009d08002510d9ab900186e6868003208042d301abb480240802fa5001fac8010ae7a040012263628000c0800bcb0f8ac080188993d00060080016f08ceb08030a9d7900042082d731000084801208d94150000188134082a0a70000a0817a06103400405d4e9c000808002870bf57c800c0824dcf00014c81360ca278004e17567400da0805d95003538823a02fefc000c080317301214c80544c622c001c08003f508003fb00786d001208000a743f3c8808a080189d08607c803c081d41f00009c802a0800335010c98805a94c4c40072080020b08002a1061201003c080564b0006d881ac051a3001a408079390004a882e02d751800180800f4f0608e8805c3e86c00012,
  0x8172a900020480360801f3900cc18800603903c003608ec50002a08008c303cbac800620000056fb49080f008000d308004cf01653100142ec4f8000a2cf1b4002c231adc003c080170f003e0c800a0885505000090804e08004fd223c148006080ab0b0002b8805408016db062fa080d4080025f01c55882ca1177c4009a9083d000da45aeac045401f8fc002c72c8a400161a541000382bf660003408007cd003a0880200b51e3b000008807213e424004808043a9034774803423a09c0012080035f041028808a0262ec001a08013f900223080120804c4b0014e48058044034003208027c50156088004089738500003080420e53bc02ba073b38016289763400de0800905008a68809a08002d701fc8c82ea081cd930000b0802808005951eefa080122b4b2c001e2ecb00000820a6700028080153d2590e0800e0805c5100041c80046949440024,
  0x393fc000808007bb007d14805e080028300ee3880180814237002928800e045be40058027aec003608020c5070bf080440800623071d58810608035d500939c802608317fb00011080460b415c00600835df7000054806008034970038ac80560800cbb084f58821603f9ac01fc08271a3000114801a088715d000040800a52248c00c86c8ffc001697fef0001202cacc007e0806ee9000510804a084269d000544802a246ff800b28526b4002a08001af3563d0815c08002e3095028800c0801c270014a0808c08006d9027bc8803608024cb00b044805408053950003ec80720800869157330814208030a9000a7480e611540001080804a1d004a3080160890fc70000b484e238e0000070289860003e1100840028b3e2cc00cc06fd5c007208003e5025c68807a08001b7085d84801e0f59c80076080037700f7ec803808d8481000034813c081851700255c800814eb040088,
  0x7119ac000a0803b81002aa8805a06c4bc00180800b2360dc8c804203d4a00008080205f0a3030801608013c3009204803e0801e25000cb882620354cc0494080009508000df121365015a08009430225d8812608004bd1407cc80446e38840010080037100744c803e097527f000028801c9abc60005c0394b800180f28a800240801e8f16a35080340246d8005c080082901141080220804d5100cfcc806e0800b110231b08046c2ed4c0042023ee00012083006d0004a48008045b3c006608001d301cf6080701ba14000260807d09000a4c802e980208005609d9e4002401b314001c14cab400e064ddc402a608005270092e08396b8a474011e08055c900bd188272080102519bf7c8028127dac000801b1cc00520a8b1000441c6888000a08007514a768480902bb1d4001208004fd003cf0803c080044f009c188008080163316f8088022,
  0x2086000c408a70800381d3be8001205ce4c00ac12fffc0014197a44000a8ba5b0001808003472ae280804a0348ec00f408007e10af2cc80322e732000f6080da0b00587c838e69cc1801c4081ab4f0004108016080a6d500addc8062086bac50000a0803a0469140108216b04019a0577e8001602d93c004e633de0001408012b305edc8802e080417702c70c811003a214005e054840001e080221b082efc800608038e1001ab8800e02c4bc001e09633790000208010080001f080002918d081001e08000b537ca9480080d568c0022080215b007b9080f2825e0c023408098b100a15c823e080669500220881e2080402500a68481860800745078e68800a4911cc001e0801241001a5880aa080753b0002848042080405d0005f0801610911c0044677744004004c29c005a1c1bf8001e80c01c001a04c928001e,
  0x80159701279080fa0803b4500063c8090019f2c0002080010d01d94880040807357002a90804e0800bb9650fc4807e080004f080013d07d74900062a70a40134080f2b10006c4821c08067850183ec8024080bc3b0004cc80d6934cf8004e081454500380482e2072ac800f20803541089f6c804608039010052f8800808062fb0085b880963dd15c000406c924001a4647d0000a0f6e0400783e2d4c0018174234005608172670001f0801e081731100064480605bceec004008004cd0267fc80020800dbd0236908022040a1c000808004a3005614807e08002bd0fa160804c9875e8006c043410010a71577402b608058df0250b080a208007370032f480b0080206301138c80483305e400420671680018080b3e30008d880300801f750a33b880e408068990086e0810808003b9008ff081180273600014b2be08004c459ae0000c080139f0018d880e4080080f002a008050,
  0x1ced7800041ebcd000c20815ddb0001dc802e08017a50e3730803839b0c0017a0805c7500ecd481140800191dd4454833c080a1ed005194824c0800d1f01d95c8012050fb00006a3fbd4003a080023b0091b0801e8a372c0042a01d30008c080088300ee7880ae080062b20507c801c0c419400aa0c8f50004608009d900b9dc800c1a55e40102034008003009feeb3000018802a0cf15c00a253a690001e085f1d70000848060176064003e06cb38004e02374c00162193f0005a0800e7100137480780801acf0ce2d481d00806887016d9c81e408008db0041f4819a08002a5081770800a0801e2505f964803e564c8001720800f59030444803e0754600042c1004c002e0801357011040801a080016703037c821c03dc0c00cc06150400300db08c00be0800829009120803012b100005402e8a8000808184e70005a8800c,
  0x803eef00c8fc83e42cc584000a0801d8900d6f8801e09358b900000c80020f4cb8002208006cd00426c801a0800fd341cf30800a086d47b0001a480a808008290038c4806808086ef0009ac817209a00800bc3c596000287b77d000260800af30b0a44802a08004d50070308022506bec000608000a70aabe08048080e22b0012f0804e0804de10008ac801408006a367602480522e72380048084e415000198810e073e0c002c02b2d4005227b64000023c9ff4008e3502200068080441701963081aa0800ceb01f6c4836408137e100158480080803b11043c9c8012387d00009a0800515029cf48026db7b80026a08b553d00001c81f60800f5b3546c0805408011830680288014c0ab10002208026c9000a448066080016fbaac208050cc9340001608008f91ae4ac8024080fbe3004df4806633db0000082925d0003c080013300daf8808491e4700004080062b008b088128,
  0x80016f00f4f48198a47eb4003a0800067080010f1b9b29002c71876000f6b0407c02d008009e3006b74802e080187d004728800e080091d32b81c805a06b0d80078081eac7000f3880fc0805dad0161c08004080a373009198801e3e418c001213f7e8001e080277f007b548026080065b092f90803c08046b1021638802208007d335589c8008080085f0359a48064140c4c00142dc08c002e0825fc90003a8807208382af000174813e080042d61dc588072081dc4100009c81320a6ef0018608006a100756c81d419b90c011a080b6b300322882301c9328004e07e6ac00ea0800c110019d8801e03049c001e0801ba70020608012328f0c0040080023b2816f48014b4aa2c004601a7d8006c080244d004ad0808c081125d0041d8807e080018d08001f705726d00520353b8006e08040b7017854804008006b9070ca48008395f3c002408016190047b4804c02f4840072080003b08001190f14b900c2,
  0x25e09000aa06ac3402e20805dfd000268802e1a913c00180800ddb00969c803c0259ec002c080cb090021c480fc080f9e900010c801c0810f7300147c803c033e940026bd46d8008a08005fb3cf8a481aa2c686000640801633007d88801e01a79c00900804f67000abc8072243cd8003c0841b7f00012080c80803e2f00475080120920a40070444dec004208148ff0005e8802c1223900012080018d0356248054114f640276740b78007c08006cd003180801e55cac400a213470001c40803cf103b228808e01eabc006c0800989001cec80440800251498b44803a08029650085c880181f012800601cc45800a40c2d700070080085d0024f0805a080438d002b148140080078b0c7e1480240800199010324800c50746c006a0800b7b00bcb88048718428002a0ac3bc000c1a1e940018118b84003808130910008cc8288,
  0x804fdb0003fc800c09894e500000c80420804d5900793880500da5d8000c2c98900028081cb0d0001e0802c0816b83000f88801c08011fb171390801e16985400ba6497a0000e0801597000dc480b208016ed005460827e4ae81c009005fb94002e082998f0003a88050080021d00734880ae08aa24001c15e1540030049d34002a08000591e9d80805c0ccc2804de01ba8c015e0803b4500d3d0802e0800d8d1466f480120805ddd0072308038080030101ada080060818d690000a480060a3048001604e7a400140878b1700004c815c082550500062c801e2b610000a8083a3b7000170804008180730001b0804e3de03c004808007cd0320ac80020800469d0900080400801ca3000d80803c04d9e800723d71b4014a080013302f6d082060801105000d34808a09cb90006408001df0655f88038080799100fd58803011eac801741087d000fa080d141003bac8006,
  0x774bc001e1954300036143fcc011a0865fd700007080040800b1b172218800c080e791001950802004c330000a08014b100537c80c81fd0440078904ed400b408016b5001c648030080010d39fd3c80c008005653e49ac819808072430113b4803401b654005c0800cb5223664804c0800b9916d1cc803c08008bd00c7ec821e080c9530002388148080446501e7f88104331b2000fa0835b4900030c8032299528009491ea20002a02df3c0030162324001a0801d090cef488036082d9950007fc80a008019a30050348060ae60fc007208011d100a3c88104024ce00042105a640310082c8d900014480380f722c004c08003df0300fc80260967880048080055d017098805e0800e7d0086ac802633a67002aa01aa24033e0800c5f007880800402cfb8001808c8a43000018803c0802b55008130802407c5a800560801a5101f45c8012aca068003a,
  0x80b80f000344810c09dd35900000c803e08097eb0002c0807e08037a3022f9c82da0800c2f0069f08102686de402fc0c8cb4000c08076b7004cc48018623df4000a0816a1b002e38800c02d1e00020082fd850005e0804808614d50001d0804e69254c00460801c13023f888026081b8db0001cc8082159f78002a08006c529940c80f808011812c3a94801603e868000804d5a800541b94700022067bcc000e0801db3006b508042d09a74001810d644007002465400080b6b24005208001f704e07880621c7c0c00343653dc04d40806d0f01b06c83ea0801ec5001020802054f260000609607630000148012080023b08e870800a05810400500800209058724800cc68b1c00040b3d2400080803761000cf480d208021f1000f68802a475f640006080022300e3a8800c0f35f0001e75dabc00165bd688000608263e100012c8008,
  0x2a5f0001608b3440048126fb4010a080074f00d00082c239779400080814ffb0011fc81600837ca900044481160807dbd003880804c0801a17002cb8802c02f15000a80803071004240802804083002460817eaf00017480840439ec0026080166f1d3e10804c080060d006cd8801408181430026508024080678100d29880900849ef1000388805e08004431260b4804e08000fb080013705f911000e0309c4001e08008a5004288809c0800841516800801808004c11bdc90800608003290d735c80460800053198a98815c07fc80035c08059f500155880ca08049b501f89c801208017090009f08084080e16d001248801e0556a4002c6226b4000a0800b3f00246081460800b890056a48138080377f00181480123947c0001261be0c0036b6fc9000a861daa0008e0c4a6400c80800b6f08f9ec800a0803d4300d4a08012170214005a0cbd18000e08607510000ec80c408024430189fc8068,
  0x80074f07e6488014080232f01bd1080ba32debc0034080269f0007d4802008017090ef1d4803c0357ec001008176a70004748078080961f00396c80c608096fd002fa08096080694300e07c843402e55c002404930400367baee8002e049f5c005a0802f6f000708822402db8001d20c026400140802c810863d4807e08001bb0ab338800462865000568a9814001208005957872e0808408012af007f58801608012291b459c802608009ef680ba0808a081631b001a24805208055970018d88008723bf8000408007eb05df90801205535c01220800137017188810604ec84029a082e3cf0000a880740800fad004a00809a04ef6c01ce0800511005eb0817609f64c00ea0ef1d00010080341902bfb0802c09af18005e0ce0dc009e0bc200007c08001bb96fd3880381a99d8003a080016f033894803e0800f31245518801c01a190002006e2300030,
  0x8040450023b881eea862d401743eec1c001c080a69100027c803c264d5c0012330810006c1b76680018025a8800780589c8003e5896c40030080321500b6748052081842b0028088030021168003e08001b1a368f480a62870d002000de07001c89b4fa000ca08007e12befe4804802828400320cd648002a08012970ca9c480d802c7a40418080064903f99c8006080d0ab005178801e081b2e90001148012112db800240804357006c3080243283380026080dc850008a480100314dc008c606dac0036033d48000c080ae9b00076080240958c65000028800c0805aa101ab408052080413505b22480b4080550d01cfa480c2022c7002166e600c024409da22100000c81a008007eb05048c8048a7ec84001608002a5059b808024107dd8001802e668002a0800883130584801891bbac00020638800004,
  0xace9800160e1b04000e01e0d0001829c8a00034035c28000e080f8b30054a48076063990000c0802db300d5a88168021af8018201d27c037e080030508005bf005ea9004e0804625004cfc803c0813753002794805a698240000a0800517009ec4800605c1600098080289f0095b080525d749400422721d80050080743f00992880187b8e18002848ba78001e080be8d0005ac801e0801349012ff080080804d950019a081800800f5b5bd260825c02bb18001808010c902d7988002d7d2440030d47554001e0801c8b004aa8807008024cb0f433880240800ce309baf0802a64ed740032448088002e0802ab900d52480540dbe04006c0801ef701188c803e0800755019420806c0800469004b2880a228412c016008000df01032c801208000890277208048080b1b3006ed0806006d0b0009608644b100003c814008001cf46ea4c813e080668900072880a0,
  0x800a6304bc50800a0801fb5091e8480380c88fc002a16b968009c0801e25000920807e12184c000408018e5002064805c081f30300017c800a106710003c0801aad131d48802c0801f7b023ec080060959c89000014807608030e5011dd8801e99647400863550000082080095f07ebf4817c0801d5d02a52c801008007db1af184803e01dd08000a081495f0000b4804407eefc0006347d40008a080268f002edc80161ca280000602583c001808004ff00b8bc806c3fdac4009e031e7004b40808dd30092588072080d4e7006984807e08012c105bb78801801e768003c08001152d90c080500803d1b003c2080060876ec000a11ec80001a080064147cc14808a6d632800460969fc0002080262701bb98803623fad400b81ea3a4003c08003e501c7f482040800265220aac80060800419014dc080b602020c0030080021d19b61c8030755884001e,
  0x313e80196081072900021c804e0801a05004cb0802a0802429025e54804e106560000c08013430191b8802c0803ee7014dd08018080044501a6c0801e08032b30005ec802440af54007e08141b900014082501efc60034e085915b00026480740854e7b0000bc80400801bef00246c803607b27000300801a6b0d9ad080140803533001e288018c9bbd80018081fc97000158800a08003a110cf8c800208001d339841080ae08019b101ff848054027b0c00d80bec24011e0800d13003fc0804e080585b01aa6c802c3a17d4001c080032901b95481c4349ccc004808111df000a3480284daad4002c0800d2b001f4c803405472c000e3184700028080dabd001500809217a0d40106160b90000c9c2a1804a4080026bcf32708078081c139000180805c4c6a980054080008b08000b50cfc21002aa2524c000a0805149009678800808407f3000058805a038c9c0172072a500290,
  0x82662d0001fc8012080380500ffb0801c0c86b800489428580012609d5c001208154ab0013e080060800dc70089dc804e08050ef001008807808099530026b8807a080470500103c8076088f46100004880120800b2d3fcce4809602d7f8009810000255519f880822fec8c00d4080f67f0002fc80600dad0400b8080c499007e3c8206a7bd0001665dc3fc0084080028301d21482ea08130c1000c28806a618d14001401ea7c00761ae890003808090000360804283041ac480340800da301cfbc8180080708d004014800209251800dc08010030013b080487a81a0001a08004fd05e7e4802e08000df0f5010802608174d1000674801c0804eaf01433480440800b3f1d201c8010083c26300005480140800419047a34807e0e2400010265ccd403400a6f2c0122045628014817bb18000608001b7064c2c818e08002230437808006022e7c00ac082d0610001a480c2,
  0x813a57000cf480240adf0c000c080871700dea480120805d6d009088803418f030013807b78000ba08004b16fd86c80081827f4000603b110001c080a18d00262880200800abd008a588004872430003808030a9022900803a4e9174000c080cfcd006bf4808a0802cb7015420808008000650e5f6082c8dc2e7005421a7464003601ade0003c08013c3088e388010230178003611e29c002422aa6c005442489c00320267e8004808034010196588060db2e2800c00800da3038c08803a080017f00c3b4808007ad340010098d1dd00000c802609e02c30000088010080071f0cac9880320a0984009095ab9c00100802a9701ccec801847643c0066080015b2acf48806c08080bd00054080c6044bec00620800493040fd0817404c88803880807a7d0002e881e80831bc1000098817408038e3064fc08024067228001c08200950006c08056,
  0x80018d08001b70669e1001208001cf01672c80180800a613b15748060080beb500235c800a080a35100da8880140a9db0000a080011b200b8c807a080368b0552f880be080753b00756c80f223c4f804245ce6e0002008038210024208030080094f0043c082f81a9c70006203299c00460805815008e808008080001d080002f0fec3100282272e00006092fdc100000c803003549c004e08020ab00877880325893dc00b808002bd08e23c803c080132d00987c805a078d6800685eb508000a6ba8f4000c08009f5002bd4801e080da0b0001e080080800aab5096b08060080243d0815508064357cd8004e08001850094a48020d6b634004c0800c5f31c824801808001c1009324806e080013304f7f880729b7494000a968eb00032080065347db5c86d6080012508002cf079441002008047cb0011808004080cbe9000468807208032f9001c2c808c0802e03004fdc81000800907aeed248026047a50000c01ab28001e,
  0x34e9000900800d8502ba10807e08007d30042cc8032080007f484bd08036080bf5d0002cc804c08010f10b589c806208009a3003a58802808000fb73a568806856622801740808077016c00827c080010700f0c881a827ec5800240a5c300302020bfc001c08c22c0098888a2400460a5438001208321f10002c4804a0800d3d0050c080641a9a48004e033f5400180800233080025f00c355009e08003fd016bb0802a07ec74001208052db0019b8802e0800ae50054548006156e10001401f4d80010080c41f0009d880d45e1860012404aef80488050f08002e1a27dc00322f93d80070081ce650004c880a8080ba65000bb882e208004ff121af480360800293147f7880780803d790003a8800208000971059ac80301c1794002408003770a04bc802208006bb04bdf88020180878000609841c50000148034081cc5b00054c801e0810f690028088042080148d02bd94807a,
  0x80017b0fb25c80020803af300b8b88016080089f008784808a5afa08009c08000b30178b080c008004e100717080e609b08c012643cd68001c8dd9e0000c08005290466c8800e0825bcb00016c80881367dc0038080033b6e9d448012d0cb5801c2031e94002e080004920c6e8805a2f29bc000e0801b2500a5f8807ca2e5200066ae3cfc000608bebf500007880b43476a00036081ac150003b4801e080a289000678802608c3ea700001c803a08002e3087ac880500802d43002288800c1be6c0006402e2d800620801c450018c481f20710b0004c08006230207488306b0094c025e080029301e8d08024082cc0b0009d880680802fe7000e7880060cf5bc00b43abb14002a04e6700066080669700ffd48012490e2000d207fb7c015a08185cb0005e8800c2b3950008a2e8534001e080096b0c70e0800e080436900122c802ad046300010,
  0x85799b00008c805804200c001420285c00f0080013322e53c814208129d30028c8803c5ca120006608006d900720c801a04e3a0001e08046b100072481c60801e9500bbc882cc080107b13f280800603a2ec003c0f8efc004c27df44004808594e50001d480060802011025548802a766524000e07650800421a0a2c0054080883700571483be10000133bba708006071964003e0801327000d4880049c2d600038635e7001d8020700006661a04c0014080026917d1848006080040700820080220994d400365f6370007a11cd44007c025b240032311900007e08f5bc3000014801c08009772dd65c801408005c903b4148004080025900b0dc806e08005e73211c080280800e95001dd0808c0803dbb0047c8800608064210019cc80820800c5f0060488132040d7c008604bf3800d80322e801fe0791d402b8080025708006c50099d50028,
  0x44113c000a12ae30006209ec5400160800409078b4080440800cbb007298822c08001f701a16081f40801a0300407883e4080020b53791081fe02f5e400522be630000c080236b001848801a080491f0252ec8066080045d0490888016080058123d7a48030680f340008021d7c00340800da30036fc800808337400041398e400723a42680036080187d007644800608002932df60080320800d3d06d12c804801ccb400a0080032900c86480020800b1b0045c8801c0800d4f09d170816a09bf6c0076081267f0000f0816850cd00002c08000ef0158788054027800002a08010030019dc803a08082df0003a881be02794403fa081650100085880020800c5f35f8248030085839d000074801c08003f101d9ac801829c274001e0800115a1b7408050080329900b6e0804208000c50547cc803a0800d872a9078801a026b84017223b53001160800257011464804614cec80062,
  0x2927403d808022e500f98480380803d7900b03c801e08028d900112080062f54bc00640800d2d002b748026086ec1b0000408046650ea4004851e5a40024080337f001b6c800808009fd99323c800c080152909202c80181e65b4002827975c0014032224001e08064f90006b080762adb6c00029690a0001c0800c1125a2688050080db11000218801e63b324002408002770082f4805203426001bc02ab28045060c1080002136dd401ea081e38f000690806e025abc00fc080015d080022303d88d001e08008ad09a9a080120821c830009c4802a081e9110002c8802408000970e42608010597f00006e2a953c00040800709072b4c800e030e00007e0800397015bd4800408f0a4f000024802493c2940042029b5000120800239bcbcbc807e0608d0008c0801cc90b8798805408028610527f08012080092b001fcc8040063594000813a62c006c,
  0x800d8b02b8c8801c49b8a0004408004cd2f6728803a153c3c006eb31fe800d608205af000324840e01c98000260a0c3c005402cbcc00100d1a54003e080010d01b49080460800b7b00650480020519e0002e094b4cb000024805609bea29000008802208014b700975c80540e4384043a026d08000408009a90209d0801a1b4714000414645400240800d1317d774805616db4000163177e4002608005b3131ac8800c37d350004e080d5310058fc80520801f7b09747080380800a63009f808016100000d0800083bec045408a080118100c8408056035a4c00a88d1ce400de08167110001e881202c9bb8011e1327140024af2b94000e3147680004144ae0003e19decc00425574e000b423e49800820800fa300191480020802bcd013690804c086bc870000488072dbd464000c08014e3003d7481e808b472d0000948088,
  0x9454bc00cc1377540024080000d0800029a8b575030208001b1048418803a09464f10000248336080013955c1e88008164818002408d2ead0000708096080751f0058548006080078d00db88804608000e5080018d062995000e0800185080170801c053718003c08060df00084080601f0800002c18032801069d1cf4000e080020900778080640800bc3024f78823c08001fd0800277008d41001602391c008c0a9c6c001e0802b33010dc0801c0800cf10020588062080047f00b4bc805a080037308003d10070110078080614b0009e0804c08204bb001548808a352dc4000ca38fb40006764fd00062224fa4005e0b63d0008c525a18017808022a301144881e60800265018ec48024690d5c002602f6d8003c04df90000c01a018003607a2dc0144228a040072c4240000be03eafc004408005d100399480c6059ad001420800ac110bc24804403f25c0006,
  0x803c530019a483080801de1001694808e0800823005328806c0801981005be08020084d3a10001a08024c1709800ac02db40002c0800c5b156848800a52d274000e01c8f800d8080b309007e988028248a18028e08000b317b9ec8068034ff4001c01bb34012ed95748000c08010b114822080946a3de800a2597cb400060809f95002148800808979e500003880540fa01000c60a24d5500001480d6081ec47000858815c080025136ea0080920b6a8c000a0805aa10003788050065df803c0046be800f00801669013b88802e080103901311c8044097ea1100001c802808007b50020dc80022e01f0001c024ca800300876261000078800e0800745005a1c80fa2a7398003208006a30b93b480760805ae5002ce8804e0801367058764804810001e71a892c80200806d0f0017ec81c219cd080040080018d0806b8801a0558f4004608000b50511c8807408000e904a380800a,
  0x8294110000c081400812e6900044085fe01a42400660800209c60048800c080006d08000ad14b92100660800fd100561c800608032a70008e88018076e1800600b641800300800eed0012d8803c6423c0000e1c1a5c00ded7ccc800121261540028080043f003d5c801a0fbec0002408060bf000568805408085cd00ba10808808005770f60c080240801f3900bbf88068180cf8002822b648001a08000d35fa67c80540819f7f0004fc808a643808002e064434000e08001df04a4b0808808032f301ede0807a02caec0298080154301c17c808c0803e6300a0cc809c08019b1039a9481c008003cb07eccc81b208003130164c88124080ac3700a5c080146e87d8003a3865ec0012080163901770080540800737005aa8804e02e3a40038080094d03718c80ea09269800280800f0b017538800608138cd000204806e171340000408e55b300001880146a811000600831f130005908196,
  0x8023ef0016448020532a84003a0800b8d00eb50800c08001bba57bd8801271daa40008086d0b70001dc801e3dd0680040080079d7849f88008080001f7943988030ad3308000608111d30011148036080079f0033a080480c69d0001e080080f00323c80160bb1580002055ef4003a080aa150060f080020806d5d0004dc802851a8b4006e03004000c60804d6b03644c813e080127900188881b60bcb2f900000482ee0800e210389b0801610006d9002454804e01ef480014ce0c00004c0800b030016688012021fb40066080038f006b2880ec08198830000a08028080f3d1000690802a0800283052e9c80980800a810029bc801c714ec4006608000658f8668801a080291109a754808401ac54000a080062f005088803c134400007a088636900005c800a080440900037880081a1178013873af3800040801e49119f10805a02a264002a02ec98004e08008ad23f6dc8006,
  0x1f734006c02ec74007245b2680012080042d00b0f4809e424018004235ac9400460800dd500a6c8805a05e6bc003608000f112fe888006080e351001b9c808c0641bc001208013931168a080120b7304001208245c3000b98807008001df17e78881083b5848019e0804b3b0025d4813202f4d800060801ac9007314802c30379400b8080748900d98c82b42448d4014e115230000e0808ce300023c8024586acc0010026a84002a2fa858008c1181c0003a080553d000a8c803634e120004204e8f4005c080cce500029c800a08003f504c5f080262ca13c0066080051b246688802e08005e70813fc808c08007cf2198d481505604c4000a08016ed0057f082e8080a58b000480800c1ffab8000202eda40010096c23500000c8270080010701104c8314080021d0227a48078080297500319c802208000ad043278802c02e9700016,
  0x10dd1c00780803a4b00a064800467cd7c001818fc3c00660801b050163c88036b912f400a40800b93354584800408003e5003eac8012080040f3df428807a0800e8f6a647480067fa03800340801b65001e008008355b50003c0800f0d02ebe8802218828c001408033d3000f7c80240e0e240070080092b52dc1c8008080083f01678480221c8990009e01a89c002a08000b3070600806a08000fb08003fb01fb55010408010e700a6e48004080038b03da1c80501b848c002e081dcab000ba08002080038f02380c8112592878000e4ccdec002a0816bd30001b8808e02ff7c00121dc298001408000e50800199019961000a08686cf00003c804e77b83000ec0802803001898812a08025d9000cfc800c136a1c004a084c7b3000148800a7a1d74000cb7447c00ae086d68b0001b0806008030b90059108044080016708002330403e9010e0801a4d0020d4828e0842fad000070824c08196bb0001188082,
  0x8004c7605f148052080078d01bc60802a084fb4004208019ab0aaa18800609bdcb100000c8012335f28001e0800a81131bec8014038ecc00060803173004cd8807c080110b001650806e022c0c010e082250500036880160808b1300105c807493c95c003608001eb0800257007b0900120805053021ab484847aa114032c01d86c003a1d6c40000613eedc0014080135d001b34806a04882800360800049036804801e3b121000560745cc00300daaec00100345b4001a0801591029bd08040080dd390001b0803602b44c000e08281e1000068802a22bfac00880ced24005a08006110546f0808a07f1f4005698ebb000580ac56001700801bf705b54081920561c406c0080ed5b0003ac804e0860800010080002f080013345c1210012412ac40008080063d453db4801206f2380010dda4f8002c0816b77000a90800a03a38c0020,
  0x4963c40004080051501c074803808021350279f4807c7b45cc0006080008b2a7fc8804e6babdc0078080922100a64482d2080ae61001ac880b20800b5d00597c801a08001c9080027706c411004c087678004208022b701a07c802a0c81c0002608006851f7264802808039a7005604800e7d2408002202190c011a01c2f004221e0304004c088f44000608004cf323958800201d74400481350f4000a330f00006c0800449071628803008052bb0019c880203e13980042038d7c000c05c6fc00460800985019e60802a08427c007403fde401540803161020514812206d558002a0803e29030fac800c080d0cd000b9c81b044c29c00b208008e9004968806601c7f4026c080021d0c0b9c81fe0a3007500000880286f1cf800089ce6f8008a080188f01895c81200850ae500005c800a182b2000420800a974dffc48006085bf6f0000f08026,
  0x1408b40030080044318bdbc806603099800880236b80008080025700aec8800ca07210001211d68c006008193a500067480ea0800989005f38826e4083b4001808041cb00a3ec80121a9238000c0806e17011790803008477e900027080140800aab0b6df8804c08004c701449080420ed80400380b44c4004849269401d226c0b802a808009f5332af8807e080d4050004b4802e7ac8800018503370001ab6d0dc00520800503488178818e0800ae50960dc807c0801f97001ddc82720800fb526d6808012080085900bce4803408009ad6c4e54804e01cd2800063b49b400380801a17001e8c80842276fc000c1b2ec400040801951002c9480360800e3b004188803c0a0950006e0818587000184813c0826bc007e08020b9055380817c0802e7903bb4882a607235c00f6080008b080044301d2d1001e0462ec00340800fa100378c803c03c38400e0,
  0x2f1c0001403bc68003a27b5bc002c02e30c001cbba724001808000972f46b4804e3e2068002604d13400ae080a5110001a0801c0803565009f188012080097702a60c80e0a0fffc002e080004924010881400a502800cc0346f001b6082156f000b84803a0801acf1b96308242077404000a0806fbb0084d880600802f83047e98802c08000bf2210808040049b0000260816333000794824c1a8e1401ba01a568000e823a7400042567ac001e080065b114348800c0800f0b05b770801408001010800161041619000414e200009e08001b10fba34802808136c700018c80320800a630777b0805a0809b2f00113c80642edf340290080ebc100083c802e08005a74c432880b40800fd9000e70807e030b4c002624ee480004080103d008b2080260800f0d000f14807608036050009a8801877fe0805b213ecb4004a080373f0757008046080058f026cc48050,
  0x2ff6400f80800b1b024ca4805203aff80074077e70001808003e5007360804e033efc0016270b88000e08033a30061dc801008006df03b73c8006080047f022830800e59362400040813c1b0007a48018080277302a36c800c1619ac0078084a1dd0002c480aa08019ab008ea0805a080867500235c801c080083f058a04844a08000951c92608086be7c440042080fb0f000910804e0857e5700002c80842c782400045d171c0018080a295007ee4802c02b814004e085f8e500014080043594a8003c02424000060800265080038b01854d001e082e1ff0009d8804a09547400180812cbf002354805404226c00760b09a00068080acf7004d90803a0800a6100900c8290034144028c474d5c007a0806ac90018d08012082c14300006480362763a000c6c8e8c403b4081aef10009c4804008133690035c4801e080334104c2f0805a080484702ddec805a0802d43021e888024,
  0x8004bd0aa5c88012cd0d4c001408008e10befe480461a8e0000320800655003334805407ed0c00060d0d0800060801c3308367480060801cc908fe308076080120d003c24802c0802c2f007dec80780d607c002e08006110a4f40803808779000960771bc03ee0800c61018768803e463ed402320800b3f88a86881d00850d130000b8805e4a03f40074080b2c3000afc8078080042503cd1c802e080969d000858808c0800acf031e408024080006d0e22e880228f3574009c0802e07000d5c802a0806415000b58806e080007f5f9554800606dac000221d07240020083cba100005c80940801aab001944802a08003df100ec080544b07c8003c09ae6001080803fbf01e750800808006411ae000803408004eb008238817008036ad00ce1881d47d29d0002806fe40007e080010d08003fb02784d00aa080813b001d308010080074f15b2b0802a08010f1085b84806c08012fd03e094848608182470010c88006,
  0x69a70002a0801cb706cd04807c39434400900800293142dac8038081f2290009bc81260909225000038802a080033d037bf487000800139022644807e5182c8003c080085f2b8b408038031670000a49ded4005a08013af01f7b88068080175d000dd88010080017f13b888805a04d73c00240456b40044080556f000344800608437210000b8807208001b108002bd00c1cd00041ae554001208004430699d8803c0bce8000180802c09000bd0801a080aae900053c801608002ef4b237080080800b9b0064a0805e4c10f400260815f230016b8803008016d303c0c8804608b70400365f9280002c14cab80054080259302d580802806e0d00050080127917b0d0808203ee74005c0800ae701d824811e0800e356400c8834203183c03c803f07400762c8d28003c08002d7032460800201bf4c00100801f85000894802413a91c006e0831ead0005f88010080015100e26880f0,
  0x82ef0f00024c8006080c8f9000ac8808c08003d700f32080040808447012d988008080297503d1c8802a083e3f30000ec80060801bbf015f68802a01ebec00066a7b580010024d08002c0847cef000110802a0b0234000c08071ad0030ec804e02087800280807eeb0124f880029e548c003c0e5f54003c0c76dfb000004800c69b0d4002408297cd000244808e1be20800060803b0300057c807a0765e8002808003a187c64880e64c7e1c001208073c1003e78808408007c3048080806601d1ac002a54ade0014a86f464017201fa880170bed978011a08016ed00156483be2c9268001e0800c73003b7c801202122800260800f6701ea9c800c08006f7584d8c801cbbc8fc002a025968002cb93a1000220800cb90c08f48020080548f000ba480580801c8b05d84c80140c5734004c080025100933c803604e270001808021e50013e08038,
  0x26794017e080146f000f00805c5bce2800840806139011240804caf6d88005412240000260806f0d003b6c801220e450000409547800240da3400012358f44001a02a158004e27a87c00160800c89076da0800e034504005e93a36800de08002ef1047cc80620c7408012c0222b005820a966c015004e7f400040750fc0026080139d020788802202639400380801b4f002fe48016081635b0000a8800c0bcb8000124cde14007a08007d30223e8801c2286f0001e080092b5d84fc80141bcff400120802f0b006248801c08025d900549080420dbe1c015008b8d1b0000b48030cd82f400cc0793a400240c1fbc0018080078bd324ec802611a67000cc0804fa5000d58800a081227b0023f4805a080009d047070804a083c53b00019c8042330908046018313803120820e610007bc8018,
  0x92095b0000208076080008b07b54c8002080de610002f0802e3c056400183ea924010208002b3bb176080620945d290000148030377ccc007e080003d106b4080ee081fab700072c8182793960000a08003fd15ce64800608022ed0276c0802618f7240238080005308000ad1842b5000e08028130005f8800a0811fcf00027c805a0808ce300066080ae0800c9500258c802c08008cb02b33c805207126800fe08098cf00018480be082308f000e70812208047fb002564804c08016751d9fc481e808000e5048664801e0992f8000c4652b000769f4e840012080005908001392d0b41002008007611435008034080207701414880320b68ac00460de5b800360a5425b00000c806e0801b73012fa081aa6887bc047803b964005c64fab4006c0af61c00460800b154bd800803660957c00060807f7900a3f8801e035e5c0036080635f001da0803e15ae1c00100c71dc0078320c1c01ac,
  0xdb3b5c004608011d10153d880507a30c80078039148007640146c000e0802fcf0a23d0805a196e7c000c2f373400540801279000e6c816c080045d028b6c830204ac600030080843b003200801213aa94001825de1c000a08003c7018a98803808168c5000148802408000e91ece20806a08000df079824802008111eb0008448010080201d00195c81320813aad00022880540834e7f000060806e06631c004264f7c000040800f0b001cc880500a337800ae45fff40084080838f00025c82260801f75004638803608000b50275f4804839fabc003e05e7f0000a10d244002005911c0024080001f077efc809a08010c13f0d20801e0805c050009e48074083a29d0004c4820a080c803000218822c08016d300c4b081a4080014bbca528805c7d00f00028080299b0012c0802c05ebb800586514c801167ffb5c01ae0800623011c10803e108884002a,
  0xab90d90000088060c92828009c080085f01d1a08040080015d0a1a60800e1094d400100806ebd00e964805a0592500072080098f199e54801801bb7c00fc08004cd1015d4808a04e03003440c06b800420806ee900353c83a208577cd0000408132080009d367d9c801802563c0004ae9fe4001e9dfb78002a0800a9902961c8014080016732029480400d4fc4007802f7fc0024082ae6f0001a480140803bff000974802a674e280058080077338b4b880180dbfa800120481ec003220c05000e80800581551d00802c0831d230002d882320805dad00074481160801b3b00fd88800c1a5400004e0802ce3000b5c804cdcbccc003208098c900182880584391b8004e08001070800407020f1d0080065f44019002298c01e60ddf700168436260002408010f30a237880300806731005568807aa643fc002a08020b10027708028046b600026,
  0x7c561c005e0801a2f018a20803899dff00006080040901741c8034082a87500005480bc9dabac00ae0a5e08018c01f9f0037008004cf141f9081e202387c006c1314ec004653b218002a5fcd5400440800f472ecc648022169e48005a027f54002c0801931001da480365747f0002808000e30dd8e0802006b5a000ae0800e5d001b1480060ed598002209b16c0014079e3400482e0d24004008009ef1ba0d4801a032c08001828920800540802c87024e308010168e700012080c6f100798c808408024d700084c8146063178055e2d7ff4028608001df0b60d08020978230003408a65790000488038094cbf3000028802217c394000608004190062e8800e0800e7500aa44803a2b8318001408002092c59f08058080063d003c00808a10c4dc0038080094f0c910c801c08006bb003eac801a02b0f0003c,
  0x1bdb9800100800829317b98801208312c50007148008142a4400042301240050080312708345c80a6080539500168080ea0306fc0086080048b090520806417236801d6085647900002c81a808000ad08000c1017c4d01140800ffd001584809202f7d000c621b60c001608033fd0399d8803008055d9001b48800237ee74004c08b1ac300003c8104080f37300044c81927a155000de0ae83c00180830a990003bc809a08003e502199080140803847001d48802e08011c509c8ac8066080016f203dc08012d883dc007e0800095080073702a7e1006e0800e8f002d5c813c080165500218483e6109d00000a0801f0d005964801a080b687001e988076ad1b7c001e0398d00048080010f02b500805401eb88000c0800b039ecdc0800208002410c91b4800a0800e210029e8800647a60c00020824ffd00039880be0800b6f3f609c801e400920002616d1dc0112080217d00909080a203131400c8,
  0x8014b702ecc0807c080e0450051a880240803481001e008018080287500063080c20804efb03a33c804624624000f605ee6c01dc1cde3c00a0080538f02e20c802a0803c850028388050080375d00b16880060808fb90007348004085092300033c801401fea4002808002bd00d64480c608007cd014cd080e0080588d00743080240801085005de880a208007eb03f8fc801c0800665002b5c804e0e4510016e04691402340800dc900948c80560800b3f149d40808201f77c0032080b6b1008788834e155af40018358aec004223c468005e0804c0d000ffc80124328e8004e08001b104581c80965087a0000c2c2128000c3a5bd0004e0844aa30000e480120802975000690804401d1f800d22cf65400162c84b8008c08001a31bda0080340a300800aa05de3c00a805ea7400160d4b68003c1ba0b0007ea8b2740132069bd00194,
  0x80df730020c080d8086474d00005080400ade500006083203b00065481261573c8004a3fdfac002e0800b290270a880601c47d8002a081dc890000cc800206d630003a1512cc006ccc539400020811eed00022080160802d070005f4801408006df00821c800608394850005008058080017b08002e305247100ce0ce654000a2360a00108db2910001405a838002a080018d1f12c4800a02580000120800a85043d04805a0809cbf000a9880020800a3115aedc801e01ede800463dd2a4005a08000a337e49881084be5c8010a0906e2500001482aa09591000c008002513dd5508044d018d8002a02abb4001e0b48af3000008801008085e1005c58808c08022b7032320817a08b14550000bc80a205750801ec08575a100007080660813e0d00010c804c19c0bc001202f4a800140869577000160802a0eb7e4009008046d5005524804008007d302219480b6,
  0x82c96f000234804e1a1600011612776c017208001a3b48f70820088c6f00060086c35500013080060ba394003616b8c8007c08006b900e7c08020064e80002808001d33a6e90806c0801ca30022088012080f5fb00675c804a0834f9f00026080242d0758001c0800089080076d02d061004808008ddb7ac50817c08000a308000c101961902703ef098003c4ddac000460322ec0072b573d0007208000b508000c7786355001e08003df245610801a02524400de18fec0042604fd9c0052080035f712b30801e9bb83c003008000e9028464803008004810b23a4803202b390001c0801a7d0103c88006149dcc0008022cac001c2bbeac000c0800aed4eaa64803208002e3084338801c080087100735080800803623054850800a17772c0050281fb4006a0806d2700c6d8801223f844001a081b1630000d080a208002ef026b2481203ec05400c40fdb540302,
  0x80205f0ddae4805c709c1c009601f420027c080024b008b88828208044fb0006ec80960fad08000ac0decc009c0803a87016f5c802a65641800de080715d00069c817065a7fc004e08001993d52608006080c8a100029c806a080057701d880806c0807a1b0009488074366f40004c089f5800a84a632800188f8ae80008dceda80066080010108001eb0158a5001c08028df0a7a6c80360800cc704ba3880a808022e100e9888074080139301337081080830d3f0000e080ac083ff590000d8801e080c15b003d448036080013708005cf0179a10024028bd8004e36e8bc00b605fef000360833433000164802818a2fc004208001cd12e97080fe0800cb90a9b7480340365c40066080094f001ce080ec08001df01383883b80800bc317581880680a17301000008805a045584001e414f9800120800d0300f49480288c3c7c000208001f30ff160803c030118002e1fa2d40018,
  0x25ac000a0080016f080026906048100cc32abe802b20f07ec00140f8254007808005950070fc804c0804dcf027c9c805032d1b400cc0888c3f00002c832816830c0008080040f00a0ac800c026944000c080014b08001d3011eb5017a080007f080033d04a769004001a5080050060278003641726c007e111d10002839cb40005a08030d7000ef4806c5221bc0038116e7c000607007800b20800653069444804806a05c003808001eb0230148052080019199231080200e879002760803b450071cc819e84728800220c6c6c00fc021e7c007e050910001e0800d6900a104801208008ef019a10804808039dd012a208066019e3c003c931e9c001201f33800181fbdf800240800049032dc080c60800e8f001764803208005bf106e508018080034708009ef0047610016080a64b00059480a40819331000b5c803c03b6cc0070080033b0156e48048,
  0x82094b000324802a08002690064f880260893b8d00001c80f018e35c063c087fc5700013c82320804289009c90805c180000b850e28802802a948003e18fb74005808012df0025d48030080061722a13c801e0800137016f808012063ffc001401fe44004803749c002285f1a000500afc40003a15e45400120befc8008a123bac0056084c5df000058801c24e07000b404a2980030080013d03cd98807a026e9c002a080078bbbee608018081b5290000d08066080074500cea4839a57fb1001f4089cb63000038801209881c100001480160f2bc80002556634006c03cb840076080d405002670831a2e0564006408008413778ec80aa08002330095e0804016bea0003c032e68000c161bb000903edcf00024dc66080068080063d2418f8801e0b7e3d9000004803608001bb5f7af0802808000f102ad20c0200800a67014d208030,
  0x80089b1b16c4864208005173d5b50801c133a580084342db0007a9832f400240808867000c94800ad0494000c0084bee1000240801222a8bc002c03da14003a0800c9d6898508030025e90005013cbd000040801025230838801804e0a8000e0800e9b35ff9c804873a72c00281100dc007801cecc0078082344d00123c80c2038f78002e08024f7000a44803208004631f1f188010023b68008a04373400ce0801db3009388809602d2d4035208000df097098810a0806785001e8c827a08019810263d0800808005a700364080280800089080028103b731001e0802d1f0250ec805a0847e81000300803e01ebd4000604e2c800521521fc000208003ad010f70803008011150739708078025b80000a080106905eee48060080152b0049a480380a853c001edcb100002e083e1470003fc8084049ecc001e08008db0037e0800c080363b008b68804e,
  0x8006cd2a891c80960801f91006000801ac2f524001e0800115025f3080521ea6ec001e28b570007802a24000060800acf02a294803c037c5c00660806d3900e3d0800c01a688000801e578008a08959bd00002c8004080006d021c6c80202ccd5c00246a0c0c006408003cbaebba480d4235ff40016859c0800740801d4b0015e0832e08006b90a34f48198080aa8d00cccc807e12d30800020800139032a8c804e08005d5003b48803c08443e3000080806a847ecc003208016af00621880881aa3d800e00515080130103a58012619d904001a0801c4b184e98801608006a1003bc480265183e000361d813c001e080ab0b004168801043de98004202be0c001ed1c988004a2a5084002808018ad02dfcc802a01d6a0002c0cd3b800180864c800341bf3f00020295f70022208003ad631004800c,
  0x802ab9000564809003d584001a035db8001cc7cc80001a080187d068bfc80361076e0003c024f58001004f2480032062524004208005950b12608072071134045a0ec688002408000b3728e80801206b214004408001cd08002930454fd00482fcf5c00760802a25036d08801226dbc400980808e7300150480ac080103d01266c808c0ac6f40034083777500045c800e0801f4900b9908066400dbc0004034fec001a1cc258001814c608024c080035901f640818c4a17780052088ec4900003c804e081563d0033788006b36934003c451c5c004201ed200050080018504394080a264ab2401c823510c023a189a5800ea504944005816a01c00c6080023b021798800c0cb250001408000c702b7c8805853f6b800680886d5b00008880640800581429ea0807e45b07c00720801ec102b080802a,
  0x80189d002e8c809801c00c017e08004550d5090800c2a0138001a06ce44003a080a1b70030f0806008003df0168308014080022d23d5f8806a1597bc00480fcaa4002a01ec9001b203eedc023408000b30240d48070446b74008a1c0a1000140801f85016318803008f8263000028811808032770354a8800814cd38002208028490031d4800208005bf4a9c608030080725500ac40835e01dacc00bc0800b4702d0ec800c0818365000b3c805a0805a9d0011c080040800b578e2af8800c0807a050001e080128ffd84001e0fd8c000d205aabc00140800185080019900eabd0112080006d08003470b6371011a15f30c02d80354ec00060884065000020807c0675d8008409246000080802e5b002e30808408087c5010b98803c08005cb052d90800408000432b9de88002080067f07e004801e08112b70019288064080d9510030c0801201d0640042081cbcd00067880da0800593037b9482ec,
  0xa8474000843d8dc00127abd18006c0800fad0c4690804208000e908c1148004b3193c00360800a490196f880480bb27800260808a4f00cbec801e2ad9c0003008012af3ba6a0801808000e3031930802808032ad001560801e0812227000594813e36c3a8009e04f9ac01ae08062510002d08086080028755978482ac30ceb4002e080412100171080084c60c00052cbcb740068080f035006a24829a08005db0203f8807e080597500148c806408015f70dd61c80200fc4fc003a0d4ee00012186204001847bcbc003002afe4004e08002951939b080060785940038080015d2de95c801c0acd50b00000c8048080254f001f2c80540800dbd0a1c94803008003c71315bc802a080531d01ce908116028234031802f6ec008201eb10001e080131906209480300278340012bfabd0003e082e3df00023c800608095270097788040080123141ca788006,
  0x278670000207eddc001c08113db002db4803608018d1017538801205631c002a0329d0004a17155c0052b9fb68004a0801ff3001bc48006527c6801240833d030008d08066bc8c2c007e080007108000bf1f0159016a0805dd30005bc83ee08009c71d5ae880a42ba7d000580e010000a203cd2c022808004cf0585b480141970cc00887533fc003204abf000280800cf1019c80800810cc900022030234004207f0680108080bf870031f8801208000670266c4803605b578000e2c9bf400180813b0b003a04800608006a356c1d08004080d2a70013f88008392fd80048074f08008a12db44002a082a5ab0000e0803a08037df001a7c80541bbb14001a08175850025308018037f60013e083a7650001c481fc0350ac004e08001f303a230839856d3a000ca0800df35b5f54817a080326b001968805a08004190050348024,
  0x4658c00820802a89009a388014080417700037080340802be7002928800832b10800220984d2f00000c805008184a900013c807e08006d3004b28820aa640ec02e22b6e2001182110b001880801e6d002f608052080179f2054c4809208040b1010478803abf400c00421055a000560520e4007c08016d30b2704801a08000a714b4c880480802195006698804608000d308007e1013bfd001203e508003208038570029a4801e268888001c0800ffb054690801889c640000609d6ec002a080004308004eb056d61000202ecf400b4080b9a100467c801608002ab016db8801e080534500315c80560800e17001ea0801808010bb0019108004082a2c50000a8804a08003ad00c34c802a080808d00544080b808010c1002c7080ec08074dd0018c883880802cdb0009a8821208002cf558e8c81ce2eae780168c158680058080078d07f188801436c280001e01df3c005208013df0342608048080017f25e2d08030,
  0x80cc1d0001a080ba2fd31c047a821de800b40811407000130806408005cb0028388116613afc004208342f70000f8802e080489700d71c803c0805dfd007d04801e14b0f80078082d455000408801e81645c00360800407029070804201a8a4001a080075500ce6880720cb8fc00061a51f800226379440018080016f2e800c8036080035f21a428801203267c007a08006f110285080ac0832ef700010880241d29500012080164f0601ec80200a3da400527f54f8000c15a1700056336364048a031b30004e0a6284002a080594d000ae0806c0864cbb000078808c080025106707080e4084629b0000588190b27c28000c085240f0000f0802a0804ec1004a64801216fd28000c0d0920006c08000430502f88026080015b01daf480244dc1bc003a03c9c001a00e2f000024a18e08001e08003b30cf46c801c08c97c0044,
  0x8000c708003fb03dae90042080016f37853480cc05efbc00240f2184032c08594c0138080011b0c91ac804c08000f12fa6fc803c0800c83008ebc803e0803d3300743080162028fc006812d024000a1210e0007e061fd4004e1508b800c6082cec30003fc80200c420400962a5650000c134a580004ce1930000c08002cf0333d88054080e83300027080320483f401a23e773800060801b7f012b1c800608001010dbf3080b0470f9001f208bdb8f00007c833a020c2801a008026350014c880220818055000d2c808c0814e49000824807e0bf0e0000a08008f9001e3c800808006830114bc801001f92c004e080dd150009c0800806e9b0000a08007270e4e1c8086136c70005a080010107d6e4810e20f14000e208022db0258b4802a08026ef0187388008dd87680034cc09f00026c79444002808089c3009bdc800c0803029002e5c806e,
  0x8012bf00a8fc81341d211402a008003e58aab4c828e080163d01f1d8806a04491c0008080269f0794ec801608051f7010f688032080007f0cb9bc809a09633000308e8210006611edf4000856fddc003a0936c0012c080044f07366880020803d7300311c807e08017ff0018b8800a01fb0c005c0857b4005e080195b1e0de08018027e100072afc1dc04200800f0d09d4ac800e080649f0030d080c4172ea800320800d0300271c809a075f9000ec03b878007e1556ec00300800313007d8482ce07d2800032083ca6f00008c801e0800ad93bd7608082080001d0e8d64800802af340064081088b004c8c8002080004f08001af2cb001014218a50c00082853ac0028102264007208002c501996880140206f0006407a6b800e6080983b00db1c829a2022b8004e0800bb900d36c80a00800c310c92048014080095501058c80041a3e44002a,
  0x801c2b013750802892b8c0048e087d2cd00008c800417e20c0006047310002008001190fea70804808a641b000040800417a288019e025b6c003e080286105db8080240801a8900f1b8814e196344009e03e3e0001c08005e7190488803c0800655088d10800c389a18032c080275f002a40801808000a708000df0bd311001e4bdde4003c9696740006082536d000130806a080015b3103448096080010d185f10802a080244300d53c803803725c002408040bd04fae4802e4633680014080001f2c1140817a080e98f00111483ca08008f945fcd8801408004e104ebf0805408000a708001850161d90094080015d080026507fbc100780235500036080a3d5000b64803608098b1006468803c79a1000006085a97100009c8012080139d000e7080202b1d10001ed9a30c0006021818001e080064700736480340ece440020080074f0d549c802208001b104b4208036064914004e057cd8001e,
  0x41929000b40825c670001188046081b6470001a480180806e29008e8c80860722800034b074f8003e41652400240804859016394800c0801b3104f6b4807c08000df1dccc4803008aef4d0000848096636fa8005608000c7080064d01d0850006081400007e57e11c00464ff998003c08016a92c2e008020240140007e0800959004ce4808408043f9039ea4808a081897d0011c88028080003bc18768802c0800c6d046600804e08000b301e1048046080024108004190074b900c208007c3a3399480f608ac667000028839c0800d1f0466108022cf111c002a080a649000438813a0847cf3000184801c0256ec0182080061f7e7a188006428aac0118086696100011480f00805f27003ec480868df740003c08090e900a1088028053b6800180493f8001408013070050e0820a080214108caa48004080079f11b0ec800208000d30c5080810c17698800020828ba700044c800a0813e9b0002d080b603f554002a,
  0x1ec2cc0042225ad8002a05b984001229ab30001c738528003608004e159ec2c806c080134907874480a2081e99b000090813408006d90385188034463bc000080fc17000640aefd8035608006cda1ef4c817a080036d0107a880c608004a303a46c8004b0bca400a8080012519f85480300800fbb0f9984801408000bf3c0a64803c08000e3080010d02509500fc7d767c003008011391bf56c800c5524dc002a021220000a0800fef4c905c80300f932400140802e85001154802802625c000294dad0004c08003590800427007c390078080024b00f52881260a8069d00000c8060080351d00632481ec080366b00186c838a08029a1004590827c0803275000ee8805403d2f0001408046130198b8805203ca8c006822dec4003c08012b9002aec804e01f8e0001c08016f904ef4880440aada0007008000350a71c0802c080069d88ee0880420fa7bc003c08061390155cc801e,
  0x1ba8003660c3b7c00840810ed90024b4803e09db1ed000010801206d43c001608000e90157e080f00800683823800810808000e51143308132033ccc00064ed6800032080820700184c80123d37c8006006aca800121df7d4010c08002f51bb034800803d99400100801387003fe480440800e4b00832480960814e0d000328802a57988c00400808d790001bc8068080986b0061348048081f7c004e2ce11800420d9afc0036080e73d006b6880120812961000ba4804e1502a800a20800db731513c802a8f0800017e08126490009fc804a08058270004d0802e04233c00240847d6700012c80680402c403bead9280012201aa8c010070a2bc025a0825a750004d8800a0801733004b3c8032459d90008e10769400020800281012ef08042b0ea8c000c08df7a700002c803a2c5920002c6028a80010080011b095bc8800e,
  0x280c800080807267004148800a080545f02037c800619bcd8000e3af61c00840806ee30046b4807c07d454000808266f30000a4808408010f101d11c803a080020925f6e0802a0586bc00620801505005288802401d30000525eafc4007a0317a800480800a6f014278800a08006ad01d604807ec8be78003008fc88004221731400ba292c50004808039bb0055e0806220d0dc004e0941800180082a997000080829a1aa9c40252151d3802ce080051103d5548002033548002e08020ef15d7ac8038080a7e30012a480040887dc0036274e78000c0a4910002408001378e2588801e080134f0275c48008080021d0b96bc800608003f101d4d0807808026ef009260801c0810489002c58805a09ef08b00000c806649d868002c91f5b0000a0b4a74000208e298b000028810601e7d4008a08147650008e88030080011b08002ab02611900fc,
  0x827c2b000320802a2d40dc006a0f0fd80006158ea4001e080279d00baf0800608002870133bc80300808d9b0002c4804a0675500010130cb000023f756400280224ac000e080655700f020801e08058bd000ecc81c803693402ce08040bd0021d881a60800653061f1c8030192d8400406a155c0050080894d000284803c0814da300172c80ca08158050001208162127c8c00b6081b803000af0802801c7a0003e6dd734002408e479300004480cc08015bb0146fc80b2322620001806d3b0003c08019b1000be8804208b2ed90000b4804808065e30002f4807a080219700089082c248b8a40026080069d0749208046060564003618aff800562f3b6c00160802c5700a5f08018056160000e01c06c00180800da32f1e3c806008cc2c001610e9d80080080e08f000ef8802e03f6fc000e0800ae701033082400800a61007250831c,
  0x4390f801e61c1e4400680258d400840805579010dcc80420804dc900532080280800b5d0249f0801e08000716a467c816a01e70000760813649002f1c81200800bc300462c81b82906d4004c08000bf08001f7128fc500503c199400be031cb00038080005308a5c08106080033b026b14815208001d308ca50801208019790a9ce480ac0805fbd00047480320800acf14c170802808009050565e0800e0832f390000748022080000d66fc0080b60800097041104803008028490eb54c802e0801de1000b2880300385c800320802acd0006ac80060a969ab000008806a084ca5d00005481160da7e801541d4960029c080972b00ec6881200800ae5bef4688028db06480042081ca7b00024c808c08000590ec09c801808012bf040a54802a083f5330001b8803a01b8f4008c080009502e86480f6072e00021008d843f000020806a01ac7c003c08002770d9d048006080baa3003cd88024092040000c08007e18a17588044,
  0x8334390001cc80b20800eb1494cd080200801bd9052670808a14f11c0018080d3eb000574804e0806ccb0064f0804003b4f00044080e327000808803a288c3c011a17b86005580800dd3002670800c6cc5e800320803055003254805a0800bfb003c4080c408007b55e05a8818c0800067812b20801812fe1000861966fc006c0800a810f8b9c801e0c7b50001208113ad001444804238fd08000a08005b302757c80080858f190000ac80240802975007754804c08183970000cc805a0fc8d0004a9198dc002406e054004e050498001c0805921003fc08030034ce0005461f72800140837a9500017083ea605e7c01e6080040900d3908012c714040004080b80f00786c801a0800df3670270805a1d91d401ec08f2bc9000014804008004eb081a14803ca01bec000e080356f008470804c0831fbd000588801202b164001a183b8000400e9d00003c,
  0x21f80003a3b282400bc207cbc000c80ab7400ac080169300488482f608029a1001dd881fc2af9c0002a08001e7010644802603dee0003c0518f8002e244aac007e030570009608000d307092c80bc0800b6f30ae8c820808000530800097030f3d010a02c87800040801471351900801408194950005188016ca04f4001408000ef08002e702c2cd001208001cd0188e0800c3a21b80054cf2960001e17554c004608050a1002d488090080018500db18800c498720008c0805689000ed8802804c158001e23e59c000e08023e30129a0804608000bf080079f01c735002419ba2c0048200a8400f2061ef800c408006d9349b3082ee08001070301ec83aa080645d00eaa080069ed614007c08d714100005480060212100032080a0f300040c80540807ded0007c480280805c7700fc0c80740800d5503ea1480460807b37004e008036089d6ff0000548002080521f0009b0801e,
  0x738ac00181231fc0094081a54300059480a808000611383b480c2080a3e7000308837608003cb0800593006e65024803f064008a020db8011401ea60000c08039b3000938803405a120004279ef9c0020080ae2b00071c801208010c12a3bf88018080121d011a6880580505c8013a5bfcb400580351840042080403f001fb0802008001610a6a90800a2a7f7400086622e4006a080115f03cdc88006029d2400620800a130354b8806a080253d00393c80606bc7cc00660800a5701702883c6080043f010e0c82840813d8300190c805268859000900802501039f90801e25926c003259fe1000540b102d300000880061443ec00480b467c00d608005e7734fa08080082a52d00016080062c3edc00160801697007788808002cb1800a00817ec3000288800c0b0130003e02aafc001001bb1c009214ecd000a008000fb04f5908008,
  0x80018db1bef480120800c9d6134e0803ab66124000e3f3af00012a6fc6400160800d010040808056080013302452c800c3c2dec001c180f24005c0438740030b3bdd4001e7a8cd00378080004908004c7051dc1002a0800851312b4480040ee53c00540800c830809dc802008003a900fd0c8030080074f00cb7480100e9664000608001a50800209078c3100208491900064165048009c08002392d6390810a080015100b88480e40b50c4003a14082000660802405009294846a1adac0001208002a50106e480660809acf006dd0800a0829521000cb4803c080047f00453c8056c119f800285f06880036081b01f001ee480060c35d000060db12c005a089d16f000030801808b3e37000060803e0824fe3000cbc802a0801a8701dd1080882bed80007e07923c00f808002dd009944801e460c2800060801d210effbc8028080ea11000e7c8036080f7430003f08026,
  0x501a2c015218a4600060080157f023b608022080064d3b6f9480201690cc003c3b9944005408024d701a3e48004024a14007e0819787000a3880c60ac1a1300000c819245dd58006c08003550299d0801442fb48001c0800aab069c30800e080067f034d44805a0800133029f00800408004ff34e46880480800dc700b748800e080f6350006bc801e0809f43001a5080244e284800c608028d905861c82aa363cd8020608cc7400a008032c900a644806e35edc000d613f9bc0134080015b08001b1012ebd001e08003ad004f10801208148e700010c8042080317f000638802209b40c0020082b373000ab480120802afb03a46080fc0379d80004197ca000148162d80024470630008208310a50004ec80500a0eec0064111a5c011a0264f0004808004e10559808042080001f090dbc80329b80e8003c0805a1f028d2080ca02aa5c02040800755091d4c8380,
  0x936c97000018801208015910060cc801e080e9b900016880502cbbb8022008002812187d8815804c328007eb7a3fc008808064f700882c81260800fa10074d080f0080006dd28910802645b44400a0080010f153c2481521144a000ee080722500fd44808c0801d4b0014fc80062812a0001e2470b4002208079b7000f6080660802e79045c54808463ba24002405f934003ea2b188010e0757c4028c038bec006c28dfac00680809e2d002c2c805e08017bf02b770815808010bb01e94082c8080040902f3708018490c80001e0801319001b24801808003c700894c80802b046c000c1785c4004c05bf8c000608004bd00616880140247d000283a1be000500803b1b027340804c0802d3b0224e8802c0800a1f002a50803008021b3097190821c27651802146b66d0004e394bb400380819ee50001ac801608003b906a15880864336c400c4,
  0x800f0b1122f8800a0985cf3000024803808002a586ec9c80a008028750032c4807a0352f0019808001330189e0829a07c70c000a08008cb0191588014097d30001c5367d800480800a39004788800641ba7c00e4080753b008bbc81a608016e1000a7882e8080013d00e968804605bb0c00500890a5500005c804009e199300000c800cb91f54001e0800611005988800c0801159027ae0802a08023950026dc801a0802b3f02f8288004d082d0000610c2b400140800f6b00503c804e080062f006e80805e08002f501fc2c80300801de10cde2480b4babcc400120800097080031d0238f9002008bd2230000288034080074b004d70805026d67002da13c83c014058db64004608002cf054f30812e2d1d4400780986e4006a08011c5061530803c080b50f000ca8808613dc54006c080094f089494800a8ee6c0009c4e7c98005608d295f00001c809031772c000c08e3eed0000148016,
  0xe80cc008e08cb7c50000488012080061102627480140805a9d0031ac80287fce5400020581c80036ca0f7c002a08096cb00fed880ee0386ac023608000b3080010d099f4100fa08000b5141f0c80680800cf704ba6c801608008ad01b030806c0826eab0008888038080123700137880ba094c4fd00001482469147e8003c03f1f0001c0803659002058807209dc51f00000c82480803a63049774803c4a842400188a5474001e080016f00ef00800c080013308001cd0cf8d90010134598004e08003ad080062b0048b50006080130d121f20801a0813ab70026d4800a080612d00679880300800b650037f880541b17d001280800137109d80837c080016f0237a880122397e4005a1bed9000140818aa30001e880040841d7300048080141b9538002808002bd02bab880080802065017f48807c0836959000300832008001b1aa3b40800a080027720e404805608002930a0a0080180801c550036d0801c080c8db000eb880aaac4c6c001e,
  0x8011c50c7c58803c080187100e0e0804c0800b15017e08809802f338020e02e7c402e80802aeb0373a480380800409007604801e08335e7000200808e082ee61000a8c80980800bb900aa548226067d58008a3172d4001e030e58000e0800b0303ed5c805a81f868003c08015d700137081ae08033250008f48008296d34003008004cd0041b480720800239012fa0805e0800a6f4991c48038080cf0b00298c80044b114c001808199190003548008225f4c002208001b100a5a8803c056b5000420aec5400265d9fe00060080cca7001d20803008002c5020000801e19abc4007e080035500bd58802a0804e850026fc80a8080011558372c80048e08cc0026298ab0002808000bf53688081ac03902802be080184d19913c82440804fb7000654803c2f5044001208011f5001188803608001c108002570801fd000808677c000c089242f0000d4804812601400280804d830329f48008,
  0xc1f30800ce080c8d500118c804608045d90394b080cc0800aab0038e8800e05d794010205007800c608001a30538ac8006a889200088080213508ecb080120800e27107e5c803c5ccb5c00780fddc40054081b91f0001bc805a080443f01315880060800bb700188480020804ded007238801c08019790035a080241d61d80030256a88000c0810747000de0804e0800c8303846c805605b958001e71c32c005a080060d0e4de88022ceddec009e080100f001658800a6913ec002a080003d05f10080125edd3c006c02fb2c03420800d21165d8081380803103001e908452080263b053c3c8016161940001e0803bf501995c803211c6e000120807925017804801808000bf080010d085ec50030059bf400a00d440c002a04b91800060800a75003e1c80322863d8001608002d708004a90089dd001404fc1c0024080f661002f0c802208009ad02f8088012bf7da40086,
  0x9873b7000028801c098eb0000e091234000a08005090dadc0804208043cf0004d4801e08001070800133013201011c0800445004d788268080348b03a608800c08010695263e0809e080539f00dd9c804c71c9dc005a0801d39019d888218104a2803220803b7b0553ec803008004272ea87480020811269005380806020dac000280802a01001110802a080189b01082480300802e9301599c808c080481900ef44802208003b902d7e0803008050830186008062080141b000d4c801e08023630a3100800439ad58002008063410120f88018031dd8004c08019c70343b080260aa614001008006b94db0a48006081002d0001c88024080b2f9000690800e0579340022072570001a081e5cf0004048028080876b0004a480c26b040800700800029080049d097f690062576b8c011e094898100001881be0259cc03b4080efe9001244804c08008ad00423c80240800a491fa07c802a0a44f00038081039100062080520803e4102fdb48012,
  0x805fe3000610801003d470003808092ad000460805a0802e0d00e2048018080a58500266c8024080619100035c8034077094008a082ca9500016880684b332800d808053db0015b880520828ced000984800c0fb8440032081ee890001d881961533e405d208007571f2b388064080002f250440801813ae50001208996fd0000fc80145ed79400249e4b5400de080064d0c094080be0ebadc00360800047080006b59cb6900e003b0f80006038344000433cc84001e202e78001e08603a900011480780805a1f0043148020080051b02ea54804008000a70532d4800e8b5340007208005036359b4804e6afcc0001808005d1019df080040800df3044cb8823606f224039c0827e170000f4800c080487900062c80464c4dc000a208304430002dc82600801ae301615c8004080a87d006e94801e01bb2800741cec1000180826657000160803c081d2fd0004b8805e08003fd87e5bc8002,
  0x8004c7024ca0802e08294c70001a4800e08006c501095880647ae560000e786a6400c0339154001e08005c9003598805808005b315eef880e00bdb38031e03d1e4000a080006b080006d03bad9000e080094d0c5e84804c19b05400360a0308000608382090003fc80660ccff0006609576c003808003054a32248096080005908001a30d0d690018080067f02f25880640800bb71107f08032dc5a94019e06373000040800ffb38aa988042074a0c0036528eb800620803b2101714c80041668b40026080015d00e300804c06d0c8004208006f7087354805a080374f0036f082fc5289b80084029d100022080052701824c804e0770d0005a081dd77000d44800c0801fe10269c480e406404400060801b6b037290823608035c3000964800408065c5003b94800c191d9c004a3d0a50004e08366890000a4804630ff1801320c0a8c001821b2ec0092,
  0x8080cb00076080482a5030002808000a3042900802c07a8b8003c08000c75832d0808a0800043080013307897d001e0256a0001c0805b870017e88072080152b002bec804e083f6610005b8800c7283700096080384b00aa7c80360804b1300ca6880020800469080082700481d004e0802a65013048802e0801ad5002064803610ddf0001e3821ac021e080009d11dcf880340693300050087ce73000110801c0442c8002a0800443014d9c8006080183720d2e8800c03d0e0001e032b2c004805718c001e0923ddb0000488050021b68022603bea4024e0806367000c10800a59a75c006e08136fd001120804c159198001a08b33c00580658a400420805dfd001aa080180800eb95d7950806208009fd3c74a480c625a0e0002808000b31f041082b44f20b8014e09ea92100000c803208006556f52d88088574d880066089f3400067e33c0007a04955c0036,
  0xb603c001c08031d5002544804a080015119de0080040300d800860654a4002e0803f670010b08002080958900ae4c80160c1aa0002a1f3c5c00240587640012080034701a8208048033810002c080138100c4a8802808013ff055158802c08210dd000310805a080003b08004cf0db0054168080214f057bcc805e08006a1005430819803d8600012080001f1042a4800280d3880022064bb4006008001cd025ddc802a063d20050073006000a2477a6400762cdf90004e0800d3f022e0c80200800fad019b94804c08181f700075c8036af281000b01e967000060800853b6953c8006080059300be78804e027ebc001608003a1009e70803608013bb00291c801e02035800320805a2901055c804e08023c502fd6880a802613802be08007456b2714800a08026b3002358803cafc5f0002ac676d4001e08000b5080023b066541010208017ff01b89480bc0800be9007a4481f2,
  0x80457700052c8172080043f004e60808a080155f003354800e08005cf0030b0802208000b30f9bac8020080b1a90001f480046c8c04004a080a10f002a70806627cd2400189d40e40022080a8fd0043b0800c08001d307a50880800558c8004006aed80014b3d370006acaf44c00f20804459002dc880ea08009f5002cbc80364279d8006405bcb001aa08057c500ac2c830613abb00138080018d080033d027601003c08006b9672ca880780804c99024d38802008002c5024db8801c08030bf006720804402039800280509e8003c080320900a890800e0801e711906e480c00e3f5c001e0f3668010001fe78017c0801ac900140080780800043080006b0480d100360840bcb00016480066d4cc8002a08003d1007a74800c086c64f000094801c09af9f300000c80800c90a4010845038c038802f9ac010e080ac09003bb8806e0800a13003c04802808645400aa0a1359b0000088036,
  0x146ccc00420803c850520b880060817c5900017c8012080031d04e48880060805aef009bcc801e7a0f50004e0f4e1c003c0801d5d000aac801ece8d60000c075d8800b4080142f0149e0801c08002870dbf78807a086605b0000ac8012080019120e1f08042082920f00085480040803d0300342c8146111d2800a60844c1700042c801e080094d00a7108026080b94700055c801e354c98000c0b5510001209006e1000034807e1224d000481541e0008208033cb001824804808009eb0181a4816e3182d0003e08c12c00701cd40c005c0817153002744802807251c00360831009000120804a07ce6400ee038310003e080139f00a4cc80120800773003430808208014e317aad4806e0802d6103f2f0801618f57c00bcb66e6c01620812ae700333883d0086177500007880bc0e92d0001017fdf0007808040670229e0801208015bb0018fc809c02cd3c00e0,
  0x80503500d7b880ec15e50000043d77d8031a080564b028f3480700800aab4b882c8032080003d08001c906ba81003426edb800301689d800020816403000674814208002e33b823080260b5c9402ce080092b05935880bc080100f00611080f4080077303ded8801a0804417002adc80165fd4f8000c0867c8d0000308008080159b0073a0801e09071ef0000148084027bd4000a24ded8004299222c002408367eb00014480ce0800af39eeb20801e08250370000dc801208011272593408036663454021a08008db1d4a2082de446a1400283ffcfc001e080122900b7d8803808004eb0199d8801608bde8f00006c834808b6d1f000084803eb47630003620ea240042080107b000ec080040800e2169b088803e0fa3fc000c290b7c001e02769800160800edb001c8c800608142db0000f08008081fe00028082189300075081ec080002b1a155880483d69f80390083d625000048800e,
  0x8023630349dc80420800b9907e860803c08258770001188102a4332c024a08000e94ec7508108237c000024c009780012028df4001408028bb0098d4802a0c86d8006a080191503dd4c800e204a58003a0ca554001208054fd015f90803c0807211001ba88516080015d080016108388d003271858800101eaf68006009d9080038080020b017228815608020ef06c794800a02ffb8002005d218002e08008ad002f948020080821f0021bc81500a45840216080279500af10806a080698900a314805008012b521be4c800608010f1002470802801e300003008003f50c74a080e63bc89403c608002e3503888808408298e50001408022080bed90068348018129ce400a4073414000c08002b345efb4800408008c3004404800c080060700ee5c80021f887800c40f8c40002410d1180036080afd50073bc80845204f4006e71d6f80156080d2c70003048052,
  0x6672f4007c080004f42942c801808001671465bc800608037f7029fd0801a03ebac0012081cfb50000b8805a51d7d40010ab9bac005a08000d3080010d1a3731006e081aa070007cc807c080326306392480860800d1f001af0825669f29400ae08001b790d48880cc286f50000e08059b302170480120858fff0000508144644018025e08092f300157c801c08004b10079d4803820a64c000a0805e31000330801e08005095c229c80bac90540002c0813391000b78801215409c0226080015b5a55988048080118304cf38804408028d5000b60802e08001fd080021d0243e500360685f8002a0800a3922f38c806c080015101e9cc800801b04400ca075a3802cc08056ff020750802a0364fc000432b5840014a989440010071dcc000e140530002ec60444005408019ab001d648042093468003c0564f0003c08017090e1bb8808c0541a001903bc7c0000e,
  0xbfe8c002a0912cc3000030800203e2fc005408288d30000c480360807b3700180880fa08075eb011ebc806608016af01b1c88018024708005a037bb4006e04e1b8005410e590000c1d3f680082080032b301854817c174a8401c6242fd003ba08001af08001eb054fb5006297b4b800220826239000ef4806210000652b1ef0806c0697a8000a8dfe64009e10000251fc2b8807c774510003208031b10008bc801208032cf000d48801c086abe3000210805a080a021000174800e08001191ded00803c0c94880028080276b0339a880380801d530038c88054248e60004808018c100095080469f82a4001a08057a9013f1080d004de5001b20aef940010067c4400180aacf4000208923390000888042080109d22c5a4802a0970743000020802801c05000c8043b40002e09461401d0165f5c024a08000b312e0708084080036d0284888032,
  0x8001993252d8806c16e0900012055c8c003e080018500df708004d130b80006089755b00003c80a81b74dc005608022db082e20801c091456900001880020f293c00c4080010f0129e480e6515ef00046101ea4000805074c004608005d18edef8805c0801541000f50822e080028d006a0c82e80928ac022208050530016c08034d34e38001e080387d0022ec800e08010690a240080282de490001808089db00048080860804a0f020dc4800a080018508004bd01452100849638880026112e7c000c0b9dbc002e16ac88005a08001af09432c800cc6c9540008082c423000064804008027d10db1d480ae2f06a0000e0cda917000004803038a52c005208041ef0096c0809608003d102e704803008000a7080015144972501b2379d5001780800fa1003de0808613dcb401502feedc01448465b4007605574000249f9be8001e0ab81c000c,
  0x7b7f0000a0800025080017508f0ad037e0cea00021c08e953d000018800e080646700118c80360294400048042cb0007e08016af00100480120242b0000408b673b0000a880260e12e40012080b5df0012288042080080f0940c4801e0a569090000088004417870018808173110010408034082f0800f20804a8f00bcbc800426ba64002a0831ee5000168806235ab8c000a35f040000c08000471d35f881b208811ed00001c81fc080004913bda4806008121f7001704800c0800ce3059844803e087e09b0000b8803c174e8000121435fc002a1a1c58009c2eb3b004b6460cf40046080018508003290193f900140800b030034708004080052900391880d80801931006fa88018a56cd8000e0800d690184c480649d1a6c003e0d6748002e08008ef001be4804408004a900ed34802a721a500246063eec004c0231b40054b233bc0006c022080018,
  0x80018d1626e480a40800641091034800408030cb00306c80326f80300006080fd7b005464803c07af8c002a0f7cd8001caa3c4000840802ac501b0a88248080ac5b0046e8807c080023307317080060805eaf0003cc8024080092302538c800e0cf7c0005408001a3028eb8800c08004933fb38080b85736f0000e08041f300f43c826808000970583448006da8158018e4fce2c005208003fd73633881582ef3480030029138001e0807dd500255480ba080835100510881620a6034008208016d9008c10803014c2b000980800c11150c408150818b60006008075970116608058080416b003d50802a0800293014ebc8024080016101098c8018080083f07a424804e06c67800c8080b5ff00024881660215ac02700455dc0006747480000e060dfc0036080c81d000bc8800601e7f4003a091f93f0000188042080004708000c51a718d005008003fb007f3c806a0801993096a808038,
  0x80004708000611757c100600a2280003c01a19804e05de51800b20812c8f000564803608007730803e880060800241236a5480202a4c540042080a87d0015f880100802b4f00e418801e85b2340006080cb290021c0802a035a54008a080059f047a18801208005a7032e14802a080275506b760802c56b2c80028530898007e08000b3033fcc804808009d90e2df480740806dc300361c80e8c967ec01e2afd3f0000622966400284b1c2c004208008c311b350804a05e954004843e00405a408001070123b48018029bd4003208013812940108016c783b4000c117ce4002a08004ff0497e8800808005e740e6f880460502d4000c0802c17068124801a0a5050001808095e9000a608022155b2c005c0801dd70387d4801208004d54d0000803c95462800420801ae310d3148060053674010205aa40005a1beec400c00800e5d00db748004,
  0x80004f43a1c080480800a931226d0824e02788401ae334f98004e08233b3000384803201a9c801080804be5001a988022d2cc54000c0800c6d1a16fc80140805eb7013de4805e080d5130005b8801ea40eec000608016b5001860811008022e50a6a8080160831c790007a480da0809feb000c2080240800a970022b880b448bf50016208001cf1355fc800c080125f157c348028079df400060801b6b007c38804a0800e3b015e0c800a021690003c080006d1c0fc8801a0ac01c00e8caba14026a080003d08008230468c102240805a85015b3882aa08001331bd17c803e0ec6480028057888000c0800287147cc08018111630006608175db0004ec80840800d1f003c8480140801cf900745c80481cc4fc013208001f310b9e0800c080141b004b688034080033519e3608012b0ad5c0006149c10001a08909c100001c80120a439410000088006bee3a4003c082882b000284805408007cf006b1482d6,
  0x806403008980803a080fe410001d480180da84403e63d9870000441eab800140e89a000041dc418003e09cb89f00001480a0080080500eb1482a02568b401500801bc5073f7481440800bf5029064803057b46c002c6c5aec004217f318000a3b991c003608600a10000d880bc08003b300638080240a671c90000088036080181300188c800c080062b3fe39c8054080189d005d14802a08007c3003c288012238e8c000c08009ef3cfc94805832d89400960515a0030ed2422c012c04de7c00ae023d1000c608073f3001084816e0800cb9001178800408449c9000060802a089f505000084801a08000c708001bb01e89900160802add00129c806208005950101a88036080037300b944802e08198f5000d20801221e67c0014080048b03a334802208004a907b8d080b00804e3d000970808408004cd03db5881c0080022d0c3798801808004490c3888803008076630026e880f00830c77000528803c,
  0x8dd0c002e0080035f146100812617595c002a080015b0259e0800e2b2694001208024d90018a0805a0807589009284806402733c006208030cb0033e0805a08018ad008534809a080092f010908835c5ac340001c08d528000c08000e924141080060d12a400a40ece7c000a08016a90011e8804a0808423000f748040291a8c005a08030c70014408056274bf4002808001b701abec806e0ff1a8003605039c00120802a97093c8880785cfdc80018080326f0107a881fe080160f184edc84560800e7500ac7080042e1b08003e3e61ec0022148b4800300800ae5262f98806c081ab2d0000f0804e0802813002d9c801a612f40007608009430182ac807a080019100a8e0801c080a3fd0005e88012080035b0055148002080136d014980808808006c5131df0810833fa200062c132d4005a0870c6d000028802808000df02f328804e238ac4000e0506600030,
  0xa136f100000c8008072d6c019c09408c00969847500014078868000c0800c0b06aeb080240800577003ef880400802fe70392b880680353a801600800e2f00a488826617c5ac00960800e5700740080220801639001f74800608034e101fa70800818000116543e080e40801e010ae8f880122f584c00340806593003da480360800097442da080120800ce300117c81160807e790106d080b4080038b37854881c2080364f05bdec81260804e1701bc2880240331d00004080c24d001ed8802c08001391682f0802e02748c004208000250800053153ab1006c08002dd288c4880b031cf4800a0080025f122b9880ae088014002a08001b11878d8801408077ad002a8080585cb3500060d01a30001a0230b400dc08019cf0082148014761f9c00a0ab06e4002608002a1483310805e914c1c003c08121eb00414c801e0801475016e00807e09c966300000c80208ab90c005e433d8800a4,
  0x800f31001d788022080042d004aac8038081c339000a8480180836dbb0000ac80400803f67029c64807e080062bb28c78802c1a0e70000a035de400bc0801319002314814e07dce8002608091f100022c81423bbc6801806899b803ba080815f00d5cc806e029638007608000c709eafc803e0802dd3007a6080940800e7500ebc88020569bd8002808006f1076c98803c25bbd000504e30d0000607ca54004601ae380032080280309880480b40801d7b0016fc8034116afc003248e36000180801c270adfb0806a084e71f00003c80a4080082700572c81f00a8714007a33364000780a2a90022803ce0001a80800ce53e343080b61236bc00340803761000a5c801a05028800880805413009a08803049e5e8004e08003c7b133fc80c8080004f02d7e48018080153d083f848022080023304ba38801e080036d006384807804af940054080bf5f0043a481e0,
  0x8038a7000570800c08000bf013b48802613465c01e0020144026a08009ad2555088004080139d2ad1d0804e0803e570280bc807a081f20004c080b755001ba88134080025f0f2aa0807c080024b02b248802a03e7fc010a0800089037b40823a0800347dd1a6c81cc080214900cf6c800e0801f49002668800a0818289000a2c800e606178007008001010551b880140e47a000160b30dc003004f1dc003603f8e8001415c4c0000a080130d01f044801a08004fd00c5a8807c0813c930018008024082c13b00007880e6080015b02407c80ea141e98007c0806a3701fb6080500800101080012501a98100363c32cc00160802c41001698801e0ef8d4016e0809d0011a11befc00b609d04cb000010828008121a50003f0818c0800d3f46570880266b6e3c003c080017501595c800a0800265376ec080d408000650800067d41c2900963ea814012cc718fc0064db441c0044086864700019c807e,
  0x838e7b0004b480660802ecd001360801e44d0f40016080082977773880120801183003264802a749700002a08005db0b42f4801e225b700012080097185397480260802bbd00dc008046080051b087c6c805a0800925402540800828ae30000441aee8003208003a103fe0c80060800373006b388010098f78d00001881583cf928004672993c002a27c888005c593cf0006c025dc80378080894d00216885bea7eec400160800bcf008ca0801e080142111ac24800e266af8000408004cd006600803607fd34002a080002f080008320cac1001e0823cb9000084802608014b1001dc8801e080319f000754803a13e048002c2a3df000422a9194000401d85c0006080068312f9a88054080009702aed080e638df1c000a08005f30566708036a9fbe4005a080602f002af081880803923001ae0801232983c003408000e3016314809808015cd17d3bc80ee4312c8000c,
  0x20890006a7ba98c015e2d9f20001039c48000ae080179b11663480b6080224f0087c8801208001eb009b8480e8029ff400c801d7f4000a08002f905bc2080ae0802ba5002a24801a08000171193b0800a080442904cb6c809e3ca7c0000c224f98001202564c00a2080143b1264c0805a0899a4014202e5a8030e0801c19003004800a080002f0800503074d79000e57aedc003c080057732aed480220809161003180804208984df000084803c080460300258c81d60801855002f7882260808d2300020480de4452f0000c29dd3800307c1a78002008009c706c788806a084317b0001d48002080476f00eec0801208032ad0013ac809008188cf00158c803c0804eb5003a3c8024641594000406cb94004e35ce3800a41e2b1000d86b9c20003c061eb8007c6b9430004408040a9008d3883000800bcb548af884c2080103f1445e4801608326990000788026,
  0x7f294000a080f3c1000150801408a41df000098804c5c8e30001a02e6b40006081e583000550800cd72c1800ee081e4450001a4802c0801b31000844801c08000bf08000e30a41cd0062080013d01e4d8804e046d14005a05d628028205558c02d0080e95f0001cc834208011270184f0801c080052f0074288012083020300021c80180262a400420804e35001680805c0803b1b0621e88088081bbd50000a8800c08007610023a0802c0c1168008208011a7016c5c80620806209003280801008006a10f3ae0802a083378b00012c800808dd34003408000c1134fac800803b08400220800f590156c080327c588c02560cf210001e3aeef400267a7d1801121140b4010a314330004c07eac800600615a800860805449029f9c807c082ef3300018c829a296460010a080adf5009c7c80c045fdac00340499d400720802681015c00803e08000ad15b0e4802a,
  0x80eb0000b03d17e0001c7253e8005c081061f001bb085829c30bc023415686c00ca0800eef0865b080669f4fec000884902c0046080f2ed000d98800208000e3015f5c8016027078006c0333c00078057e7000060800043080065506830500420804fa5000840801e08008c31346ac80060804d2f00fac88044080055d017dd0800c08013ed002a0880280803a0300a758801808005b3004368800e1b9adc0066080025102fb708084080051b012298801c505b90002a03495c001208004e11173a880260cdc34002a080017f3e4928805e080050b0268bc8038080bcd100026c800a08e455d00007881e04b48a800121b41f4070e258dc80024080406d000690800c185058002a09c71400b00800b3f161c3c8004af24440008084ed4004874672c002408025ab083d4c806454abb4002abbc488006c08057050014a0802c089e880012,
  0x33be0002808060d9006f3080023b701c004208ffa9f0000288040083ffa10000488030083945b00022881e649bc2400ec108c14003c08004090230fc809c6425bc002a057680020e26a384012208003c72001a0809a0385d40014956324001c08007bb0602ac80140800151080023900bc0d00b40800d132ed2548040080044503bcdc803209a56800a6db0ccc006c081191b00027c8006050dd800b48ee780010a07e20c014a080bdcd000b68858c0fa1400086080c98f000b248022123570002c08058a9024358807608009eb00648c80200237c4001c080013900f7bc800e039fb800280809e470002e88012083d1f9000084807e0801df5005328809c08001c900d650800808077210012a0800c08005e700b588803a2b2ffc003c08140830003e4801a02efd80034080166f00a8c080682b82b00058a87bc00038080025943ebb080220800d55057b7c8006,
  0x80020b5414c48012064b48005a089a31f000024802a082ff7d0000f0804e09abcff00000c80360800a49006fd880321b249400064262c800c408002870a6a1083780800b2d01aa60802061cc60000608090370001f4800a08024f5000780800808008db0d3cd080cc0223e8000c08011fb001e4080400810001002340831808004550125708108842d000086080236b019a9c80240801a2f000c74801c080151107c47c803e0801faf032368800a091b0c0036071628000c08007cf02ca60800c0801837096138801408036310012e080120369ac009a08054a90149b8823608013f302c4ac80661c303000300800653008cf0801c3014880002080127300143c809a080139f0231c0809608122750000cc80cc14e3d4064a038b18001602f904004a067888000a1e6114001408bbf4f00007480180801ab900127c80220800c5f6727388050087621d000158801608002390481bc801e080044f0044108008,
  0x9e0b040022080014b0178508042138a5c003609672000366d9a04004408030010184ac801608000710a0800819208002cf00579c81bc8da2b401b8034264018a0804aef000360801a07f8ac000491a5a4002008045d900a3dc80e4046e8c0030284d1c01660804c33001110811c2aeb8800241bd490001e0d59dc002e3a0a8800240a7670009e6b8ff4002408010f3001a8c80181b22ac0016080046300d890800202038400120802f45001978804608007130b610c800808f0e4000431692c00b430f51c00c80802a97000d6481860d6ca003a2083c6430001fc813c0819dff0011c4802a91b0900080080015d2be95080660d46fc000a080fe630028508012043fd4003208001e70800655010f59005208ad88700003c800c01a304001a32a458001602862c00125cf0e8012c06af50002a,
  0x5dd1400f8080059909ae8c82f802334c02f00827a730000c4800a08002e701bde0802608105e30008148034020c94000e080177701f3d08010080a943000c90802c08096a10010a8800a0a07dc001a3acb50001008013eb000c30800c0801ae305fef88026932b3c007678cae00042103a1c007e08283a30001e080140819063000c5880ea080dd23000134803c07eae402ca3a0cb80024795410004c080d5c10025f8800c193920001e080dc31000b4c805608001a52227d8804008016e5004f68807e08396970000548014080321700901c83ea080023900dac080484108f0018624e584001c23d4bc0066ca5ea0009c08134830003a8800c080016f08a750800c31e768005c1a210000580804a5d004050802aba0bac01dc5a8a3400840804ffd01531c80280846caf00015c803207229800b4080305902eb20801008a300003c08062a50066d8801a,
  0x2028c0014354ebc00522ba7000020080a213001b40805a0802c23000c34801208038a7003818807808052b10010b8803a08031ed01182c8054080193100555c805c02863400a00822d41000264809c32c01c01cadae6880048080280d001108801208015670013dc80463e28d8003208c3a0d0000948042080006b042b908024080013303635881360802bf3004254802c0804faf0005d480063734a800160800e7521015c80a20505f8002408009a90625208168081e697000a508428083f000018081956b0000d080222001cc005c08057a100905c80280ebee4001802ce140038174a0c00180800b650257cc803c0e6b0c003c08006fd1012b4803c08055510316ac80ba02d47800060803ba701fc34801c0a39a3500000c800208000b50bfdb0803c0805d19004ad8803408046f90345f080b4034128030275895400580809881002f94801439d9c4000408000830212c48078,
  0x80062b00d16c804008026dd027b048054233ab40062083ef2d00055083f4080103f0018a8801224f57c006c09abdb100000c802cc6b96c001212827000043600a80030080651101765880de88a19c02ea69fa780226080433300a79480080f400c002e08004c1016aa0802c0542a8002a081cc8b0015a4800a08000fb90d62080020386ec003c06c4cc000c05875c004208082d5001298803c097a90005202a384011a08001c1053e688030293ec8005c085a60000a04a2d400260800269020240800a0816cc700033c804e080038f01f950803e80ac4400120cf2b0003c08217bb0001188048080748d012f388096080134f00bcb4808a02d4d800480864a5900005880c4080121d09fed08294080e851000888841008015d711cdb880062dc43c001c5a2844000207bb000024a14b180040307518001e69bf640018,
  0x80ac09000200804c0803761029ec8807808005034e6ee8808408007db0027f080c622fd1c00500800b291cbde480c68be5d8007c21864000500802597006aa080582429d0002653361400b8082c2930002f4826c36fa54001e080335f03dfa080be080121f006fe4824028329c021c08035dd00815480c00218f4006e396610002a1abb0400106f7be40032080032b00a3d8800c08dfe0003608025430b7f74801c08004cd00a83c8012538158009847de38006a086fdc003e1a23180016124f8c001286e908009e0800d2b044a7480480803925002f6c804608003970c639081580806647000e8080ae08003b3020164826406640401f2082f3a1000838819e23890c000a026478001e01fe5400560806ff10086c08010028f2000261225040016202e18007e35e134002a080a4c50058c8803006b7d8000e,
  0x31604001208001c900979080280800dbd016080819a01e01400520800329b43ac880068922b4007a0803b59006bf880400a7cb80108285a68020468175001d655e79400105841840032080082751662080542888d800040801723006d5080840b0ec8005a0800c6121708c800e08002e301a16881e4080c289001d7080140802b6901c858808808053e900dd888044bacbf000d808031ff004720801e05f47c00a2080014b028820801c0809ba100c7c8804822d328003c0803bb9003a2080aa0812509000ba4803608c9d4b00002080d047fd0000a8080089bb80dd080f8080403105084084d20801517007a6480200821cdd0003048024087e74009a080077326bda0801208011e72addc4803c087b9d900018c801208000e508000e905dde1001208007cf1deb6c804a08397690005d8806c1065d0002808000ef0198c0806608a95df00002480240802b7b0029c48018081a1c50004bc801a080018d00dd788024,
  0x5ee3800ae0432ac008219f248001830f58800020c1c68f00000480100929e4b00003c8012024e400018081bfb50006f08008040880000cd7639800160801fa504e7ec805a080259f0a081884980810c4f001c9880360816ceb0005048074080ce6500060480ae03698800060812175003b2481123d36f803bc139c00009408007d3004d88801408007b500c5908018090c800024117238005e08f7b790000248002a671e8004c16ba20000e3871f4005483918c00102205b400380800a1300535c801616abe002360804b13001eac837c228594000c467604000c2d948c000608020891656c08008061ab000240806305003ce8804c0800d03042bd0801e080025f5b6b8480120872e5100009080a20800c2f696c0c80d4080020b13b9bc81181321ec005690b0f80174bb5bc0005408000c10800107347ed9000a033f3c0008,
  0x3efb400240800c6d002abc8046080933b00cd50806242c974003423b91400d40414ac00301d4944006c0802ce90454dc8066080038b01673880dc08000c70d5fc0806608014590917dc808002caec00301880d4006a08009e30fe640802c082f55b00050880280d5be8002408002e32dae90809e05a02c014201abb0016e0800ceb02bd7c80660805c7d001398805008000950c6f5880240648800066213c34005a3800002080006d8654c1400a08009070057e480cc07e6b4000e03a0d803243825b001c00806c7d000c30804427606801180860917000048809208008ad099f4c800a04bd80001201baec001e01e660003e0fbfec009408008bf001c44807a261ce800460800e1700270c8026080665b00125080120801a21023ec4803c080836f001ff482440841b85000564808c0801835068d9481620815695000770807e0805a17002b3480ca083d0fd00012081c4,
  0x8000897813808020080480b002e4080120806c97003a4c800418492c001a0801a1702b060802e03015c0068044594000c08002b30077748012080beb7006a8880460800061148adc802c0429740058261e3400142d0c4400844f9ae400888953a400180adc4c01ca0800c073223a084fe0800853034cfc8022029a600042080072700ae84801e080730d001ce0802a310bb400980dc09400de08010fd011420804e17f704002418157400064b0770003a080041b021dec803c0a716c001e08055a901999880380813b61001d988016080051148e5a480a2080074500c2e8808a5bb594002a01dac0003208003730069d480164303b001f81cfa4000200282800040b0010000360a199400240803d0301fd048050b266840022080049d90b9b8819206804c01b2283ee002d4085179700019880f04e6a08001a,
  0x8015c5003494805e8e2cd80018028f38004808019c70f8688806805d4480022083094100026480240322d40024080195b002544800c085313b00011480d408059ed0292dc82d4465bc4017c14f3b4003408116b30031748054080ab730001ec803201aab0021a10533c003c08017b9000c0c8008074b6c0076080021d016548812e08015410017fc80846c9a4c0138083b4af00007c80a63c08e8000208005fb01b8bc800a080240b0008d0802a0811f4b003edc800e1175e0006a0802c9f000e048006080031d0800377007bc1003608029750006e4808c048584001e08000c5816b80800a0808f8d003f2481620800d2b64fd88845c1b95d00006080224f00f6cc80a4035c7400040809527000c54801e08040eb00a248808c4c4fc00018080003d080008903bb31000c0800761004408803c06208000ee05a8c400080d0714004e1c4098006a080086900207c82400808b910033548012,
  0x80127d003704800663b1b8001c0845a8500009080544aa2e8004e080217d00189c80180823e2d0001ec8068080c8e700253480f0080018529923482020800f1703c2b88084080850d004bc08026080017b011bb4801602fe98003029a258008008024170016a8803008e588000a8ed31c008408b13fd0000b480900804a45001584815c7a7c9c000604a8980036080233513041c80020486080024463f7000360e963c000602a9b8005e020a0c003615d4d0000204b80c00480c6e737000004807004380c0036080070905ee9081f4080e14f0005d8818c08030e504615080304e34100262184074038c08003a900e434800407bd740026084efef00004080460801591000a5c801a0800f9521df0080062c773c000a080d837004020806e05bf0c004c0472d4000e080a64b00067080a60800f43001be480140800593339c94800a081a7850001688032,
  0x408fec0028080100f00e244801e03b910006e53f7bc001602fe6800dedcc07400060807f33000ae080b4048e280050080766901c14887aa080035f08003e50097f500a00800b11002814804e276cd8006019d0b80026219d24001c08247310005dc800e08025cd058aa880c40b8380000808012290d17b0800a7580ac00180807ca3003d44807804d94c003c0838737000084809c08060650002648038080068500a4a4800408015d70048cc805644e7f800302077a800700a7a4800421876440012080fda9003780801e316224003cbd597c00060801f750c7440809e0803b110099948012080193301676080402c50e0001e7b03fc00783e2b0c011c08ca440070084716500003c813e03012000982c96b0001e082d78700008c80220804bbf01869080364680540048088bc3700003c8008dccf4c01683665e40330,
  0x80f0170007c080a291756c003608000a3080026b155871001008005a7cdd070800c09ce580060080335f00b9b8800c1d6280000c2980c8000805c558002a03787c00fa082450b00021080480814e0d000180800e07e944004c04a70c0008080077303055480600800abd00bd6480107efa4400bc080032b0093f4800608016090474f8800408073e50019b0805c030938007c1cd160000c080089f289f3880201f69e8008a080b201000154838408005fb0057448516080035908fb00801c08378a9000258800c1f3530002a0a47e4003008001b70bea0480780495b4002608012b5004c408048080aea7000170805808009c741118080323a7d5c001c09273df000024800608022db006ca880420800161017994804e0808ce900a9c880060804969000bdc80300d36ec00063cd14000320805c2f001a44801e0974ff10000208040080033505fa60807459c7b800180802813000d588006,
  0x82663b0003b4807e02f4c00188080062302305080de080157f068d04809433a554011a045b88000c2c2380003840b910016808036590358408022080751f009d1480900802a970b61e482769884d0001e0800fd3004d648068032aac000ad9bab00014080002908000ad9d96b9003c0800049985930804272d5ac001608000e90bec8080a2040f2c00022aaef8005eaf86cc04281c670c00be080003b08004eb055291001a28946c0006088ed6500011080244a486800640804819009f60800c03a5a8006e0800139024bec806c0800641080084100305d01200800943812c9c80e8080048b1af2d4802a025fb001be9a4c9c003604f0e8001c0802ea500195080c008659db0000308044553e5800180611c8004c1269c000180811659000270801a1b301400040800d2d002d6c800e3075e8002a08093730039bc80a8080a4ad00b6a48106080028700e26885e4,
  0x8001017eb94080480800b1b00dcb08050178b7000120800755392b3c801e0850c650000508012080570b001bc480100fb3ac003808144950001cc8084082933900034c80060866e2f0000b880dc080094d01b69080140800bcf13c468800c0e4070001c0537d80068778fe8000c0e7cb0048c4af7c80066080f13d00616c8016019ec000060800de70e34b4802008029a100aec4803a091f80009808059e9004f1080820511bc008c01e97400de05eb68011a08000590b29dc80960804fbb00df188040082bcb5000c48801e05cdfc005a080031300a008800e0917b4004c08100c1004314806e0e8c1800a208016d302b304800aad28c0004a068f2c00880876ba300003c800c08004494195a4806008005a72af4ec801e0810693003e28801e08007ed652ca4805008009fd02d224800408077f9003bf4800c02418c000608033fd04dd008066080b90300266480060808c17002a488036,
  0x8009ad011004801808046a90016ec80140802965009e2c800414a354000c080a5e9001224801840299c003c08024fb11bd4c800cc969cc00da0dfe10000a1c770c000e67bd000084031708004c081af690001e0807a080073705c2b481180884bd7000054808492fb740170080260b0801a480a80800e7d3c52e485160808c27006358812008004b108005950032c900dc0a33e0001201ec3c001802b89c001408112a500011c80060807e2b00d9188004028b30000c08068bd0005e88056081089d000104800a080e01d0043f8804408078bf0056f0802201eaec0012080036d1dc748803008490a3000228806808c5880006088654001605d2a0008a294684001a441ef8009c0810729000be080dc0bd3a80138257b9800a8080017508dd38822e841794019408047dd000f4c81c802caac00340c7ca4007a1bda080070091d41b000018818c,
  0x802fcf0098b4801c0814ad300033c803008018370035ac8020080037302724480160a6ea800260e2ccc005214cf8800420800137080032b02d3850002080044f006b608426082b0e50001dc801c08004a90272648050080079f009454801c0810d3f0003fc800e2f1ab80040080010f554fe8801805f868000c080e917003060801e08245e100044480183f89ac004a0790600070292e00000eaa500c000a08005b30596d08020185c90000a0804fa502f97c8048080bb0900045c807e080e951003f90800208001a3009434800408b914003808128a5000154800a080000d39ada0801206233400540804459003954806001f5e40024281c9400a814ac3c002a08025f703e2088092080233500c72483ba740a10025224ec54002a01baa800a204b98c026a080207d04eac0800a082496500021c809014ac240024389eec000e08001910c1be8801067e3780036,
  0x80044f0244c4803c081d84b0004cc802e08004ff020d00800208002ef007c84800a240ee8002a08003050066fc807220d150005403d12800601628b8001a1e586c00040812761004494806648d140000e0806b89010c64802208622000901f0740005010000e30aa1208168080c013009350804e0801c2b006cd48438073f64023408019810038bc801808003e519717c8034080008b080010f049c8d004e16b82800180a61b8006e0409b4002e08007270213c0800c08000c7075288800c01e99000262ecdcc003a08005bf005850802a0800f072c6dfc802a036be8009c080023b1263f0803c0cc91800840548d0004a08006790201f4808809c48c007808008230434f480ae10000491488008008afc31000be0800377930aec80380c67aa900000481ea0bb3b000e60fba6400a008004a3013c448002085445d0000a0808442fd18013208001fd03a81c818c,
  0x84c2590001bc80140a5844002808000ad019a7c80140828a090007cc800669a240002e1be244008a08001bba406d08302080021d0a0a6c80060801871015d40802a08011c5013cf4800a08000ad080028310777900360800f29124a04801e080232f000d508018139380003808031b1002a50801c5a0d0800bc0804c21003ca083540810073002b5883a80801db7001768800a2e6c8c00742f2144005e0795f0001808002e7080041900b581005c080222500e188801c08007e1003870802a347f04000e080118315b1a0803608040bd00a70c800c080399100bef4804c0800cf7523884804a037e50000a080179500b544802c0242a400f60800f5b002e58806a080147101b774800e080b62f0072c8805e08e3b3700002480480809e51000654800c080157d001e6c8062028f000004022f98018c25bde0008602b33c00180801b0501571c80dc085eb8300011481ce080cfc5000870836e0f7e64014a53b2200006,
  0x32c9000ee08000a30a0dac8018080316d058e9c800e16f5b80034732120002c08086b3000268804c2ea8b0015e0803899004a748120043edc037c0804357013d1c83020800a6707f828803a01ee0400920346a000601dc36000282ddc50002cb7acb8000408fec170000308018bb59c00032382984000a08001df018e8880200804d950024388004080002b080014b603901002a0800a6321e88c804809a019700000c80380800c6123401480047cc044003cd802640002080158300171880ae079ae40048085139b0000dc8124d2dc7400d408076550011cc80a60800025080008b119401006e3b4e4400280463d400fc08051df007674821e0872c050001a081003593a00098080018d098d10806a08018b30031148006121e90016e0800d2b04b294807a11a7c000a808795790000508018080387100124080c40800bfb12793880200ab43d1000008801210da4c0034,
  0x80092500351080368fb88400021170e0003c07a6d800460fb1840014627f74000a1e252000680800e2f093b90802a19a6a4000c08025cd02fe94800acf9cf000440aee48001202868400360801003006818800620428c005e0800fad01a01080384330c0007c5cd64800740246a000429348d4005a117578024c08020ef00d81080e8023940004a083bcc021c7cc2740262080036d0f52508048080038f027ba0803008002cf00bc40802c08011ab0a0238801e080184900131c80940273e4003e08001bb1c1bb8808e2908a4001a08001fd02505880520803059000984817c080943f00094481d80ab548b00000c80d808021b501ef3c80020800281008a88802a0223540006080c49d004c18800408006bb040230802c080478900063880707ea8d800260815115001cc480285b90d40060080ef95000fe4801e0800fa31efa808008,
  0x7c0e30002a0882c1300003c8008080173315aae4809a08001a30134b880300804b6d005e38800c0ca32000089d625000960801c2d00b9b480160816c910000a8800202debc004606406801fa080b1f500c29c837041cd3c012208015b50018b080480800cbb0ee1c08064080077902d58880120800e0900a9ec804e08018d7017d4880364f90140002080096b9aae58802808007d301d0e881640804555000410807276b1f4003608047fb000d6080cc08024670050f88010134658003608001c167128c803c5738f4003c08006177d316c802008010b1001e9480040800abd008cc48054091056d000054806608002bd06fff080540805b67005928805008c30d1000038806402d900007a42fcd401541c03a4086a08005c90178b0802c0801307002668801008ea37700001880300802ba9000648801e080019908001f7015e95000608051a70005d0803208097f70002cc803608031db0055608006067c9c0070080006d0addcc8012,
  0xb4a80001e080032b862584802008021590011a480040800b1b0075cc801ea1e2c0001e080283f001b0c80249eecd400120805d6700169882ae6711440034085525500003c802008000d3105f64811a080025905f620819008005510036c081940800fd90748e880102c59f80036080076d3a290c8038c5eabc00220800c115680f8800c08095cf00b7c080980813265000fb08012080008308000a30de6ad0058866934002a22e3180012a58784000293cc400084080b9ef0001e880dc08003fd54000080c80801a7d2028b080fa0800b1501793481fa08029ab00105881260e073403640dcadc00140816a770000dc800a08011d1018b28806c0760e000382c41d00054057778005e05a33c00060802195001980801a041d44001007164c0050114af40046080019994e3008068080b119000950806c063c58013608006d30287dc8008082f28b0001f4803a01ac88003c,
  0x12a690001c0a66f8000843053800c4080d03d001f8080f0084ff2d000060819a080244d003b3c8024080111500b84c805e044178000e06ea9400100808acd00141c80060800191012660805c18a3e800942ebe40013434aed801780801c731a3aa8801e6baf540006080036d0655e0800208019db08ea548046039ab002d00803599003a50812e0800de700158c801008cdf8100003c800e0800f25019c28808a080018504f1cc8010c3c00c000288eaa000b808257530000908030662af00008081aa8f000dc080c0080017b080080500ed410186080042d00f04c80ba0804603000f4081f008014cb0105608014080017f030788801027ce28002a08aa78900008480847f9014000e0808f9900aba080161d9dcc00aa0800e952e5fe081300830d610000c080380800bcb0300708046176664002609ad38000c08086e9003160809024394003602b19000016130614002a,
  0x8021a100adc8800c0803a150223008010080306701f4a0803c0840e7100007880260c468f700000480be08f3a00068034e1003161ae92c00800210d401488e368c002a7a7240004e080006704fb6c801a42af70006a48c27c0008080050b147cdc81e608007132927c081ae081ce6500017480264441d800103bcd18005c08001df07b340800409b39df0000188024080031d029c7080c81deca000ac022b180038081e5270006988186081d18f00019c82b6080177b0482a0824e081cf8d0018bc8030189b24000c0f1e1c000a0873373000198802a0a7a3c000608005815cf8c8805c08004630793a080a0adb86000f0080233300084080b0080336702e5208118084685500015080020dff34000408003d1006abc8044089d08d0000ac805a0810f61000728804e08022e100634c80a803bc8c006430a3ec007adcbf40003c05c0080028c1f18800d4,
  0x81f693000bb4802808002a5034be4804a08677cf0001e8807c3df44001140807bd3001578806608001190335f482661ed00000d00953a000260801b2500157c83640800aedb3880c800e03a970005a082b67b00007480280363cc0008080242900067c80a008001010880a4801e0800f59003de08012966d2c0002080d177000208808e0ae8f4003808002e30175dc803c190b64008e682608003e5ccfe4003008003fb085da4803006230c002862dbf400140fe99c00160fee980044080a4ef00061080c408001d31a3a7883d80806467001878800e080d62d001514802e080008308ff40803803a91000b2085c0830001ec807e0d3d70043207395c001e196f500050099c8f7000010804601bc3c00620801fff00a82080ae54d7b40042080023b0082008036080157d0091c480100801b9105a03c80080806e1700098c800c0c20240046080062b0b004080d4,
  0x14048c02ec08000531c947c801203231000140800d8104cc78805e08000ad080025703e1b5001a080366d018818800a2a96fc000c08025ab00e22c80300805e1b0002ac804a0d9c78010c08003b3a552808282080460102dffc800c0801afb002874800608001c1080020b014f29004808005db0088988008080e3ff007508801208b7ec007e0804bbb011c788010034d28008c3a5520005a504164007008001fd5ae2d480600800683010ecc801e01cb900002080011502b4e4802810ad2401588a2edc00040801de1013944800208001cf11fe4080b408036e30004888154080061f007cb081760fae040094083ccb90002c48308080b43d0007cc80dc1bde0c019e045c4800200f4f28004208008511be37480181519840024080079d01b2ec80700693b400060839d000480800025080010f99c5a100360a2dd4009208de50000c0f16e800d8080201d0011d880600cea380096,
  0x1b3e0004008004b10040208008080045d9e2190801608000a7025eb4808030baec001208f49db000040811e0800c9d029b74806028583400c8080ac390003d480482a53bc0034080336b042ce4807202a5e800360301bc00de08056e702217080aa081b0b30006648040180f54010a080721900713880ee0408b4002608023f90626608028080015d04b0f0801808021f10541e080140801acf0022a8801c080003b080005305d3c1400c08002bd2c37a880440222a0051408010fd090258801e080075700c21c815c080003d27063c802c08051a3006c1c80243948ec0078080a7950002bc8126080ede50065488004080024b049920812608001afdc79dc808016736c0030080124100244480060c7eb80064040fe000120454a4009e08000131de84080a008045ad002d00804a08026270c6d0c803c080026b2a0754800a109da00018080127d0010b080506c535000480808465000280814e08059210007ec838c,
  0xddc840070080b4bf0001d4800208002b325ef5880300803d73000628801e0815adf000124804e0800e1d001b8080540a6097d000008801c080358d047a60801220b14c003c08003fd05391c800c0bdd140020080028701ce5c80105e2b94005a08a22800d408000b3298ed0842c418ef800580810b95001b18804207bd5c001e080123707bf188030080599901ba98803001ab080032033ff4000ad485f0002a0852c9300018c80fc0800e713a278c809201f54000a21873e401740d4f24002e0804f85019cf880a80896157000018802a0ab9b4001808005e7006024801408004430059e4808208740e70001c88030081f97b0007688002319cfc005a488f20002e080005308002ef05049d002601a78800840816127000eb081080805d5b00062080eeb0619c002a074bb00018183900010e0802a9d0175148084080033d023ab481ac33295402a0d31cec0012,
  0xa3d1000d806fae0002a08001f70c353480c8082122f00009480962f6690001234277c0040026ab40026080016108006a100a8e1000a1f69440042b5ad7800c205d49c007003e25c001e15a098006e05cefc001c62496c0002080aeb9009b30804e08004b16bb66c80120ca030005408017a5004c788198080ba7d0042f880d02f6d18037e4ccb0c026c08060f500057480424eb3800048363410000605516c0040d2bed40032028700002a08050ed00073c80280800943002ab4804e26db40001a061da4000a0840fff000048806809f983500000880240800443488fe0809008000d30a52c08034024348001208039bb00129c804e08000ef0800293065dd9005c2eeb60013602ec2c0204034fd4005008004c706614c84f80894a40046080109d07431080140465c8009a0801d7d01d9dc805605c6480096,
  0x804717000568800425f950002408007db006048802a080062303852c804edc1cb8007208007cf1dcf3480020946d37000010801c0802eeb00e0b8801a08021e90020ec805208001f3c28bc0801e083aa810001a48048618a2c00c0080b1050020dc804e04cf3800504863280028080298f0684d8806c41d570009608096cb000744802a0804ce701719081a0080030126fab080180c7ae000280898897000030803008000e33fcff080322447e4009a08086d1007de880cc058740002a02178c003008012fd07d9648048080060d442974837a080457f024c9880ae05b5d4001c080016108002e3056305006e07a038000a8158a40014080144d127db4803c0803f0d000814803a0d863000841457b8001208004490128f480140810187000884800a100004f26185880020803cdd00110c800608009ad0226e88010194e38014a0801ad700150c857215e2a000b8019ef0002641c65c018a,
  0xa8bcac02344544f4016e0803b0302afd8800e08007570315348046080144d003d508014080049303eb28804813f94800480800aa92fbf28800a17f6ac005c03ebb4001808062e90122fc801608026b305b860802cce5f480028080009dce7dc8800802d088003a0843e8500003c804a0806ac901336080d20500bc00f60801b4f0165d081ba0805da90110c4805c080006d044fa4800409327c007e0800151022aa0800e080c1030002b481ce080043f080049d00525900a81320c803a608028ed001a3481100bd591700000480101e551400020800c0b113d68801c47b170006c08c658f0000188024080026500d59080360801e4917f18480020ec2c0004e0803cf10216f4802808010fd0026f480682e9cf400dc0800097080067901ae2d00a8080413500e40c80140528dc007c10aae4001aca0a0802bc08000b50c5fd080625b75dc00a2085ca070000c880c065b4d8042602426c0072,
  0x80090501823480180804d810107f4805c5ec46c003a063cc00012080191b0fd3a481d6080038b03e03082aa080017b08001bb02856d003e05966000040e0238005a08004ffd581b48042080085301c4a0802451ec58003e14e35400061b9170000a3fb814003e0f2080002808000c14ca8b080300853b0000e4130b4002a195020027008002e700628081da0906f870000348034039654001e08056ad0005e880601a69b8007208001f71850dc801e08006d96f48d8803c08005fb040530808a19f05c008c0c17043000004821c08008050f3ba48262080092b00955880440830e000400802a2f0acaa0801a0800da3458e5480180813df90002d4801ca002fc000815ccdc000a080033b0569a0807208002ef080037300ffcd005402e32c00200cc59c005810000c7333ef4803c0a3b3c001428db940250083ffe900012c82c4081dd610000fc80e01d54440070,
  0x8026f50050c48026046e38000c0a421770000108048083f5530001c0812c080063d443258806a0d70640050097344300001480760202f800181a4ee800440802b8d00271083a66dd34c0126b52fa8003c0801837013bc0802c08127bd0011c8803cd9ff900010080309502037080320800a3101835c806a06b0880474080153d00d29080b45cc9b800080801ca31861a8801c0802141000f00801408000d30d013880160837f75000084801a9bd338001699c12c00321c9af80022080e44900393c802408136f9000bf480260800089080014b043c9100183e7fa0001208a411300008c800c66d90c0058080061f00c59480201758c40012083652f000050801e9f66f400126dbf700162071c2c01cc4b2e7400024b6f50000608010c1014b5481905409fc019a2929d00064841188003c080280303e67080080961461000020802a03f1c40058,
  0x816eaf000d1480320806187000b7880102c1198001a022244002411f42c00aec2ae60007c6026e8001e01fa9401e26466a8002893aff8000801bf6800ba080357d000e54811808042b500135c84020800f0702a120829cb918180018080fe030001a88084100001d452ed0802e080048b06e58c807a468ee0000c08131990004288012080091d3fb3fc800a2b0d100002082d8b700031c804002e7f400920898a8010008362c300016880303c9ac80060080b435000318802c080490d0302b0804c080087124fee880080801951009698802a1b5444001c08002a1021ef4813846ed8c034404d15c01364bca08002c080119b00c8808112120294002c1a9344002e08077410158288038086929b000128800a08006fb00d5b480080800e5d013bd48006080018d0cc608804808003d7080058f008ae90022070aac0212af66f000c414bd88002a,
  0x80010f159f008048058fb0035c0806601003068800a08027170045fc804e01c81800260800fa700e30c8016080003504b6908008081580002808048ef002190806890a660007029b380000e06100c00241eb3d401aab936380052080c55100059480440800a6300c5e4808e080073700c780802a3c513c000e033df0010e70de7c008850d68400f00383f4005603a04805620810799000b94802c4d4b0c001208021e5002fa8800a08000f102c934801e08009c7002418803c0816a2d00177080260800f4d1024f48004,
]

theorem S0 : RSFrame.seg 52999725000000 52999725997444 0x410400000110500114410514100110514514014514104104414410114414114104104000514004010004514000504404010114514100400414410510104500010110510514114510410104500414114510510414504414104500100410004404504510000010104404514510100110104014414114114510115515515154501555514514554514554555555155515555554555555555555555155555515555555515555555155514555555515555555555555155545555555555555555515555555515555555555515555555554155555114555555555555555515555545555555515555155555555555555555515555555555555555555555555555155555555555555555555555555555555555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999724991808 0x0 D0 7528 = true := by decide +kernel

theorem F : RSFrame.finOK 52999725000000 52999726000000 52999725997444 0x410400000110500114410514100110514514014514104104414410114414114104104000514004010004514000504404010114514100400414410510104500010110510514114510410104500414114510510414504414104500100410004404504510000010104404514510100110104014414114114510115515515154501555514514554514554555555155515555554555555555555555155555515555555515555555155514555555515555555555555155545555555555555555515555555515555555555515555555554155555114555555555555555515555545555555515555155555555555555555515555555555555555555555555555155555555555555555555555555555555555555554555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999725 * 1000000 ≤ n → n < 52999726 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999725000000 52999724991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999725 <= b) (hhi : b < 52999726) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999725 52999726 RSData.cov b hb hlo hhi
