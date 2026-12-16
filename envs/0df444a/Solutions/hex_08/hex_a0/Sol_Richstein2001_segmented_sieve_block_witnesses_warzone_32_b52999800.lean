-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999800
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:00:38.545088+00:00
-- url     : https://prove2.me/submissions/7f26e8f6-7ca4-49db-a226-9e8b61356bb9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999800. Every even n in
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
  0x8000a3046ec4800c0800f950011ec8082043c5000120801b9d0070bc806e19cf30001808003a9018aa080120f203c000c080101f001804803c08010a501830480060290e0003a0807b8b00039c80540b2f8c000c08063f501c164802408589c7000294805c081b17900032c80120b8718005e0d725c02360802635002260800a0800ab500567c803609dfe0000602b674000e741668009608081df008bcc801e0fbab000300a2078f00001080460aa7cc02a8080011908004cd012e3d02fe082296f0001f880ea15738c0002081f295000100800608014b7394c848046c39768004e0800a130029648006080002909bac080860802795000ecc8006080556f01e42880760802f27004f8c80c61b23d0000c08003a90ebf388012100000d5efefc800208093b3000e3080462a075c001a08002ef008d50800c08e1383000028801250d4340028a07c34000e0d020801b6020c241492,
  0x80015d011c90816e17f0d401cc080044906f57c801208009f71d7348800c7bd0e00054080007f0ecf28803802613800760800a8b5930ac80680804d8d0005e4801606c9600014080559700afd8801e08343c1000214801e03e600002803bcd0006c081c9f70000d880d20807ce50057b480e4080490d008b74821e08eb5b500001083a201ac24003a08000ef0235c8805c08c5f77000040802a0802fc302da9c8064020a0c00120800c73065280800c080095942faf8801e0e57c4008608163f700052080a65e8f2400a41f491400660800137080018d00f1410064080281b004998806202dfec000c0801381005bcc80165728b000380802f0500788080221a765400020801d5d000d888006080060d0105a4803a0800293013f08800c080036d05532080ae08017bf0064d481f208001cd19986080302c6a0006e0081b34f001540801c4ada98000c066b7000a2b422d4005c08069710026548024,
  0x31a74003a096af800960b19e4002003758c001c077c340038068b1c0240112f4c005255d190000c0800095470d78801e0801bef0425ac80ce080048b1165c080220803e1d00866480260800e9b0018d0800c100001d7d8b68805e083639b00009c808c080083f016c0c8082905ac000024dbe94001808004cda2748c806a0f9858004e08004930030e4805407d13c001e38af4801700800133080021d00c50900d032e5a802ae08002c5080033d017955006a571728002099ad38000c33767000c6080035b0064ac803a13f290007208007370043748006034bc000b608ab3d700002c805204fe3001ac0800a3104a0a880282adb7800120800b6f0c3ec4805a08003370881d0800808022e10eeae08024135ae8004228da340016897eb80140a3e358024a08003011db6ec81a60d1d0800120ed764017e1162c8002c,
  0x823065000104800a080041b0083b8803e0800ab5001a148100081a47900033c807809d14c0042080079d002e088024023460000e08029ed0017bc8022080013dad544080380806c7d01e8308040080034700459080065b90a40006087b36b000078801eb02b24003eda7080005a01b64c006acbac480050037fa800fa081eff700024c838006901c0064080132d40c4f4806c080052900dbcc803208030010026e0806c080075501448880e40805683000d40804208006d300f854812a080156b0581b880b601f1d4015a04c608003c08001d3014cd0803c080300d0a2918803e01b3740016087d593000030802408000c5092fb8806e0905e1100001480460804937011580807a84543400b40b9bdc002e8999880098080103f0020f8801619ea14006e0640700184080005908000650e440900b608025010007c483fa08002f5a4b2a88054080007f08898080540815151000678803c080f0a30002a08002,
  0x75c6dc004608000e301b12080963ed03c000e08005d500c848802409151ef000050804e0813ddd00109c811e2b10e802a60800bfb00134480144562cc003a08004d500af50805a0804b25004e84805008007270baaf4805e080269b0110408026080961f00a5ac804808020b1043c04801e080444b001cd880be1d14140032081f6330012f8807e0865aeb0000dc80f0080013d01bb0c819c0806a3d002bec80de1022e8002608049e500198480ba0803d3f0030b880040800419037350807ed2c924000e08f8a8004c496680001a0800d8701186c801c0800dc7073b2480020c2b3000360910e7500003480060af24990000088004561630002a0800047080005340e69d00a4080065bc7e70c81bc08320402d404655400440b51e4002a080da9f0052e8800c080157d0012e0825c2bbd98007a0800b3f47525c803a08000170c99c0c02a0815805000d5c801e080016f00f2d08080097ec9f000010803c0252280066,
  0x3e454003e08c9a802320800641009c9c805679a4c8007808015370067e8803c0800de705bb8080281ab710000208001b703913c801c0800e3b1299cc801e897d0801b80f83180016111a740044d4a65c005e0807b3b000f1880d208002b300525c80900804b59032d5484b223fc30000a4fcaf4000c0804a8f030bdc802a106e300008080364f003e60801c327eb8002c08000c5710db080301d2330002e0802629019cec8098081af7b00008c8028080026b0199ec802c080e61b002c84801ead1ac00042024c34004e0a01600154087e9110000488050b456a8000445f3f00002046b94005ab9e408004c080064700b400805a08018d90f94d480b66a45600048020cf0001e08008530021ec805a0350e0001008003b31433408084080038b0099d880b60801ad700a79c80040eebfc003c0807c31001014837e080186700d8f08152,
  0x805e1b004cdc80060802149000b08801808001511f67488012080df5b00026c80481d9c54002a08001c10115c080040800251007f68800e08038ff00109c803a08001a502ed88806273ca8c00a008081590084b484a008033cb069e2c80e4081315700292c81920803ab7000628804e0300ac00220801915009ac8802c0800af317f24080522146d4001ec1f3e000123de534000c08025f9000a1480260811771000ae8809c080a9b10009a080540801a51023d58801e0923727000034803c080826f003d1c802e0804bb300493880c842e3f80064024150006e0800ed50f21bc804c08004810066e480080800083028b8c803408003978d5a5480960800fbb0124f880200ff0b806520b4d5c00487749240008080045d7a641c803a04cb00002a0804025049584802c0800f31002384805a080240500ce20801c0cb898003008002651987c880321e904c00a00800761225aec8044080010f080011b01c595000a0848eed000228802a,
  0x845a0002a01d27400780228fc002c217cdc00a286e840006608008efac8944800608000f1a1ccd880b8080063d2f4fa8800208008f900406c813e1e47f801060ca88400080e3234002a0801b4f01b4d8802262f5ec0078081181b0000fc811a080698900096082780c7450000a12461400740801f850055cc805e343db80312080153707107c80480800fef39ba0c805c04ae9c001e50911000580385e0008008001d3b93360806a01b75c01b60803bd1000ba08006bc691c002c0803d730014cc801e1268c000480704300024080094f003a48806608005ad00349c802a080007f0811a8808a4e2d94001c080044502a7748044185c6c002a022f60004026a420004e14a41400b6081a30f00014880a60800bb9a345bc831423f5fc004c14f36400f6080047f014820811a080072720adec814a1052b800aa,
  0x7ffb0004e08020270e1b0481ee2ab308006c01ca8000dc040de8009c01cb90000e080040f43aca4800c3e60ec00a806d594003404689c00060800b5d0efad8804a0cb20400280998ac004a081bb810014e0808e08f304001404946c00520800c250dd6e8802602329401da08005ad0705288024026c50004606e94c05ea080397d00a4f0807e0800a4939c86c803408031db0089c48020081857b0018d48046080018565da20805008000d3013dc0800a080061f00dc5c80060811db50023a08020074aa00024080c173000b78809a0804c930271d48006023bc80038021bf80060080004f08001332af149000404bae0001e4322ac000e0806db100603880040800067080021d0d1dc100fc56fef8004e082b111000084800608008bd0e56e080c80800a7b0b6bd0804208050a1003e5483600800e3b0010e4809008b2ded00003480160823e55000480800e080017b19898c8022,
  0x808c27000a50801408015f70010b88052029214004e0800cf789b3688134080050301a660804208043070018bc8004087b15d0000cc800ec2813800120800c6d001784801c025f5c002c24f1cc000c12950c00a608002cf01e1e08020080036d4ab7e080a63fa9a40020080877100058c80722bc390000a0e43e405a0080032b12605480e00802ba50031fc800a01d8c800180799380092269b7c002e03bb68006c5a6c0001e82b56b000962b36940016080009501ff38807a0223cc009408a327100009c80440800a21312874802aa3882000162f32ec000809094c0006080033d00e28880420800239007354804205401000280802135001a40802025660000340b3c5800fe04906c00ac08010a301046480f80802e97008f6c804008001fd03495c8074111e54000408120df00015c81ce05191803247683000018,
  0x8b9440026080396b0004d8805812e8980038080326f000e08832a0e64bc02b82d9e5c00d220a850008208092cb00083480120800a1f010cc88086082b51300020c803a0812ed7002aa8805408092ab001f8080ba0803b2300056480140328fc001c09f564004a092e6bd00003880700f6a080036080115f3058bc80240802b1300e4e4809e117488001e081a9ab000254803a57dcf8001208000a7286d0480541d79fc006e1ab9100010332a30002c0800755345fb8802a087bcdf00009480060264f80058080b75500013880360802ff903bf1c803808000d3028454805496d144005807d58c011011e8dc005808001b709f72c84c8080f9b9001764828808002ef01fddc803e080e203005158801e080ec5d0045bc80101e2f9400b60801b3b0f2d80800c08013d508e8b88024b56120001e0801eef18c734803008018370027bc80240800139b9354c80061e875000a0,
  0x8003fd27aca4860e0800b5106506882c808247090004f8806c0800209014190802003e650003408009550298c880bc07c370000c08276bf00014880460db5640014502754003a0800bdd001ad0802a16e3b40008080078d97485480c008040f9024a9c80040a6956d00000c807e092da800680803469004bb880046a8cf000120814629003264805c7311dc000c2545b4003a12ebc8009808027730008c8807233355c015a0802e8504992085b49206d800424e49cc003a080006d08001c103654100a20802e6f02f4cc80320800269014708803c080b0e90056e0801c08019b50099d8802c28cd90000a08084a900e634801e0806fe30123c080080800d81001a908064025f0800180810f190023b880269135a40052080a82b00d6f8807e8c60f40096080008354bfa0801293c00c017c040c34002e0800a6100b59880080825a0f000e68804c14a600006808008050028908046,
  0xd4bcd4008a080060d0c4a4082ee08096cb00b87480620855057000220811208338cf00014482d608023c5031050802c0ad3d8001ed63a84004c97f56c00062ab6b800440805c5100b7d080243cf388002e0803f7d002cf480aa0800313085568808a09208c900001c800c69de2c00e20dad18001414780000365914ac00b20819b2f00015080500802fc300067081b434252800ec01f03000040800dff00bc58800205cc9c007008001519a35cc8062364de000be0401dc004e080e4af0015d880843bbc8004c208005ab017f1c8050c93994000a0804451000eb880020572240052080281f00b2e0807e08044ad025a4c8036080be5d003918806e04778c0016080a5f7006690801a085d6a7000154801e080804b001f4080280c0f30006806ac6000120807219003fc4802e050160000e02afec007808007c30551fc808436bbe4004c,
  0x12e58c0098081a95d001abc804c0805cbf00d1c4803e2035c0003c0802be70006c880420806e4500b8e480040800295085524807e08000b53b9dc080900458a0001a10c3b4005e0902ab700003080ba080476f000a44815808488e70000f480ee0800fd937f050800832fce0001e080808f00295c817e4b5e380048080010d08003c70104e900020800065025f2480121c11d0002a4fd6ec000a6b9778001a0801c330f2c24802a0811c170007c081205949800112397a1c0030043b6c023a02b1e8023c080009d020c90802e1bba8400440801b7f14561c8010753b3400260800329020ec0821408024f701072881403d65e801181e6dc8006e08002ef13ceec803c081890d00052480040800bb70047ac80060800511004c8080301fa8e0003808072430013f080460801529345fb4803203d6c0000a0800595085c2c81a077677c009c0943cef000014801e2247c80052,
  0x8016b5078be0805808008ad00dcb0801e8748240128080413b004bec80400200dc005a08018eb000ab080920bf98c90000048004080159b00537c800caabf2c008a0801c45007a2881260801393002c04800201d2280010080010f08002690117d901080801f1b02cfe882ae082a68b00008c800a098328001e080078b84786c803e297670003a2d2d3c0026406c9002ac0806811000658805a08013d5256334803c02048c013e0801b41001f90808201c6ec007a0810a0f000448804c08042dd003ba08006036b94001808000610de14480543841bc002a08005951146788042043ddc0078067674015208003970c889080b40803cb5002858807008010510ab798801411bde0001826b8100004080008901b88880a207a18400b608074150004e88064080033701ec9080080392600172080093500201c831e080048b101ac0806e0802cb7006ca4806003a564009a6fd3b00036,
  0x8018c1007dd88010041b3800180800469315d6881442a2b80000c0825efb000738801208008bf001bcc802a08000612f79f08006080008b13bfb4801e08004d5b7694882d201cc340070020b14003c425f640012080f4c3001308800282f45c000a6f4ad00054080068300b208803c1813b00060080056505c1f0832028ca90002408007e151cd188022023844001a1bba70001c0800d852e1e98816e0274ec021608041330114308002d4abd40004337c2c00320805a2f02eca08024080204d011378800c0bfc80001c0804ec1001c9881040801349000dc080a008000a308000d3518101020cacda8800101360c8000e08003a17058cc80426ee448002a089d6b500001c804c08024170027548024080137b0036cc806e080416b011308818c100008904ab0080722624b400f60800a6f006e5080be080164f0a49ac81e20800ef94bb7b0803c08054d10062088034080031312b9d08038,
  0x1b432801180464580018085353f00004881b8080332f000f588064cc12c0000c5f3a4800203678080010d6f668008c26ad30000c08188270001b8800a0580d4004802dc0c001e08002a500fb28830e0802d890aa35481aa084cd630001b881f80b6be73000008817a0835ee500004c8052080a0e5004bc080d2081726300168c8054080722f015864803808002f50149e4804e0b4418005a5e68940028763a340024042834005c081fba70000dc801c08021d7101fdc80843b0c04000ed975a800104298e8003608000ef01671c8024080130d019c4480a2259bf0008a68559c00a80800e57303894802408001b100f2f480080803d97005aec8010080091d47a09c800e6ce858003c27ff8003c0080263b005e00820419472800220800ceb778d94806c080070900d14c80e03f56a400e408012df000cf4800c7c0f54005e17a7800014,
  0x5d7ec000e08001a3123280802808002a5087d5080b428d9e8019aa9093c003c0af77400280803d9d010d9480240801139038a0c80620ed4c0006a08003b902badc80600800ae5004fa480ec08001335c11c4800a080469d00a140800e08003010053bc801064f08c001e0801105004b788098080394d0099f881f22c851c02a0c6c50c02440328ec003e080096b0062b0801e08b33cf00002c800a100001f0ac5608072185b44000612db90000682896c00183896ac0030341244000808056330022c480fa08051c100591080cc090b2b100001880c20a746400520800a3d7fbcf080fc01a35800980a067fd000008803608b51c002e168c60004a0815719002054809a081028f0002b88008035ae8003c080085d06653080ac0809929009ca880e66aa3a4024c0807ea70004c481e4080226701061480863d4e00005405eec8001e08001d301581480a2,
  0xbc968000a080157f00282c8024092b5cd00003c8002081744f000178801208005090ff85c800a09240000020807f31003c44804c267cfc009808072a300076c80e852cd4c0006080019108001b1020ad900500800d2b004c588118080240b0e8ed8825e5b7964007e08001e708003c700e79105b208016390569348096ce214000181fa07000020805dc70023548018d4b01c00180802795003184802a087c6d5000058802e081297d003bc48014080205f00bfa480480c6b3c00280800815002004801a0802263009bc0802e01fecc00141fffe40024080856300634c8052100002910a2b081f208024a10010a4803c080010f1634c480623e4a70000c0db08800480800c5f01bb6881020809cf10009748016080006d08000a702e789008a0813c930024548044080b91500622c809056252c00d8757e1c00ae0c27b000240807a1500032884c8036688001c0833557000780802008000c1031e4080280800185018090802a,
  0x3a244000608000ad1af230800c080161b000f288034110d30004405c3c8005a05f924001c080041b00444c801818b6dc005c17f73400ae2f0c4800e80807ded00d278803208002a100931c80520809023000240800204e04c000608002390800355008891005a080124111a814806450baf4033c03803400c003b84400440800e3500617c80b80800b8d0a8144828208179e10000c080f06ddca001445f1a38002a0801709000ec4804804409400200bd736500000480240801931000a64803c08001d307123c801638d138003808001610241d88024080876b005210804e080405d009afc802a050fe000760809cd700027c80140a5944004808004c7afcb8c809608083e70016708006054f4c003a1a325003180695a002c008053e902d220828e0800c2f1301d4807e0800581043798802848c708001e08172e500018c800e021b200022080a2830041348002,
  0xc8161c001e709f90008481ad98001601e8c400380f6d4c0022465b280032083802100037c80400800445034974800c021da400182300f400b408044fb04ae14809c080110b008dcc8032080014b089be8805a08d30f7000014808a0260b0001016e210037a0547c400460800fa7002b5080420811645002bd4815e080ae230005f08070864bd00002080671f00478c80040947f8900000c800205992000360867d23000034802e0825c6d000d98805401a0d000500801f010033508136085877b00009c802c08000b3080010f692ead0054450fac00a6080618b00db18815007117801320800223269f1c822e08008291616e8800c0800269079860802c080008b082be8801e01b86c001e08033c102a5f080180801813072220800408004d58530f88008080c2a7000de880360806fcd000df48058080007f3daa6c818e2a701001bab1d31400600823afd00096c800e08012230e3c0080d2,
  0x1d8880024080038b01f1e0801e09b06c00be0800371015fd881faad4c74002a9758e0001e11147c0010080102125d274804a08003f10750b081686c4660001008056f3002400803801ad5000c6080787900052c8204080518900034c81aa2a88a80018080041b1c8da880be0800a572ff37c8146080008b10f670803a4bb97c000826f0fc004620000036311e080020801a2110341480460848b99000090800c080142f03f4988018ca750800060506c400240808e250047f480201803a4002e08f9bab00001880c001c818006802c39800ee08006cd0039b483da03012800240803d85002a5083ee124e54000c0dc7f400440804a45002044805e080b687000c48800604cdc400aa080119b0368a880400fa8180024300000355fe10800e1cf1fc00300804207000b74803a0805a7f000d20802c08546bf0000688018080028103d3b8805a033e6c000c,
  0x80009701abfc800a22db80003c080021d0ec898804208012410075fc8006080337f00085880420801349002db4803c0336e4001e08001c9433140802a09aeb0500000c8042100001f166308c0140800cb9001c40802a08007c307419480041e1adc0090032cc4002a0800053080007fd568d100c0243db0003808009890fa18080f408002a1018e288186080052f011694806c0896ac001208004d5278370801a04d5f4007829f63c011e08007bb002fd08126c17e440044084c7830001c480241c4d44000a02ca0005040832e810000d88008119ba800a23d06fc0030be3a0c001808616db000214806401a40c00420800f2906aba8800808ce47f000088800c03caa0004e856f6c000c08009a933da9c801e0cf3500030544490003607e164007e0800a8b02ae7880040834c270008a081020802e8501683c80120809ac300022880600800313049b48801a1186f4004e,
  0x80010138046c80c806feec00becfe1f000d206f4bc003657a1a0000208174ef0000c4800a0806ffd000468802646fae4004e080009708000ef081e21001208006df007f048006080628d0021508012941e3c0132080a4b90005d8802a0803bb70012d480760812e1b0039d8807e0804729004cd4840e08002e77a0790812e213b1400100802ddf00ed6c80261b65a8002e08108c10001ec824008016a92349fc80b408007550437c4803208b21e90000a0802a770b54000608009350101c080100802a650665a0804431bd280012048e54001c14e0bc00140804135029e0c80be354e28007843e8b80002072efc0012080062b05be8080400ad40000e624baac00c0082242d00041c801c04637401a03b8fb401c2080ef9300042882dc0800b9302e40080d2200d64019e08cd1830000208040080025108002ef0106210020239ce0000a0800f475d8b44800e081e5b3000dd0804e,
  0x43e304003008065ff00363480a606dd4000d4080686b003728800a08000fb08004c7030175006c08001a50091ec802a0800a99004038803008170e1000408801808022a3001038800c0bc3700072080003d08493c80780b58cc002408001e70783cc80180c06e4003e095bbe7000028803c0802e3900055080dc080055d1dd0a880180269e800440800713011500801608010a30fbfdc803008002930072fc8014080010f00f56c804801a40400c40218f403a2085df8b0000f080840806601000a3882b839c31802340800aed00c270800c0801615008a78801a08044f900067c8012080a3310003a0800c08069e5005cf8801c0800737dac310800e080177b2b40cc801e080c827000cb880a20807e0500b834806c0a1d5c004e08000e3d6c0408046080d84d00120c802a01d0a0003e081b1cd00043c80ae083ed9d0001d880104fcdb8004a08007f701227480360d98b800780805c47000bc880ac08026b30ee0e0801a0260d40058,
  0xe915000242673b8000a080062300ca2c800e0810223000218801c0d458000f21a762c02260bffd0004e080a11100b694800e08016b5006508802225d3dc00ea08007797eee8080304a0e20001e0800ab5005a3c806e087758000408002a5062d00801a3ef83c005226cfe8001a0471ec004c080138100711c8036080085fc12db08042080e0b9000414802470c434003008b88f70000848014080034700a8148070cbb8e4002a08aee9f000018804e080136d1d6a3c803e080b37d00047080a86d4c00011802a030003c08003712e18c880121405bc00f6080327707c1e8811408001a3012de080800803a790057208150080a6b5003c80805808008ef0cc93082ea08010fd00167c8022080065517f058800c0803eef0056a080124cc2cc00420800f5b01717880501e95f80216293bcc0198080080f34aa1c803c96c6d4003608011e7016958806a080009d02bd7c802c,
  0x869090001630ef1c0014080189b2404b4805408002576afe7c803a08225d900018080c80800fd3044b90848608003734e8b6c80166245880024080015d242130807e0800d8b0041f480067e6918000c08003130064b080ec2a6ab800461eb8bc0036080001f08000bf13cf81004408001070398788136080021d00b61c804401c064004030bf04007803e91c003006e1cc013a082aaed0007c080600d930000ea0801ba7004d0c80067acf6000527c40040032080021d0cd3d8803408001eb080025906a8f10054063618002a07047c00d277f1f0004a02e49c003a08008bf05b638805c0861829000070806c0ba00800880fec58003c080044504cbf0801e03f95401280802a830009bc807e5fb2e802a6080b1190008148336080269f0045b0801c0805d17000798800c08008213feee0802a0800503389afc80060800ad90045008014080388f0008c8801e0381340036,
  0x53050002a1cf96c00720800aa9004dc8801208129310003bc80a0109eb400aa859900007e141d0401140c6ba4021a08009d9188b08802a89f3f4000e082888f000178809a0800b2d37f50c8006081e137001938804804b438000c08001754c9dd08024080018500c408804202e434001a0800c61057e9080120813ea100054480101748ac0006080001f080002b078001006608015d700c93c8224abdccc000a01e258000c0803f3b057b40801a080546b00dc6c802a15fe7800be0800d69450d44812e1ce3e002be0804f6700086c801208005addc0940803a0803e4102798480540607bc010408021d701badc802e08008db054240806202d3940022080028300cd08807437525000420801aab001444803c08001c90164e4800a08004cd0069c0805a443dfc002403a674002c3d0aec00d608150350000c08060081e17b000a80803c08007d3016f9880bc0696b00150,
  0x80079d2ea550802a08000953364a480e06ea034000a024858009e8d912400ac081ac5d00200480c6092088014054c458011a12626c00ae082b1a700005881bc01cee000661cfdec000a08080f5000540801297b804008a810678002c08005e7005530804e08541a300011c8076224c28033c2ef7100020080595d009790807608033410022bc802a082835d0000f0801207c734003e08d8cfd00005080363af2f40184bc14ec002a026538004201ffa4000c080031d70701c818e08001610800251016f31000a080024b00a17c801808044c9000f9c8032744ae80082ce22cc006808005d533716c802a03034000660ea37c00a2080541300077080760850fad0000e4802636d738005431f91003120803bc300b28481d409070c001007b1d4001212f240000c08458a70000a88054260580001808011e72044b080b0,
  0x20000c003c08286930002ec8016080bde30010808032085bb0700005c8036080035f141910800a08000970f6624803e08033d306a220801e08002ab0cf01c8036025018003a080161300a824805c0811a7300016c80120805a3b005a08808a0801da700503c805e08312b90001088036057a5c016e0828f430009f080380801459001220805a080fadf00187480761ffb00001808001cf00a8908026080247f00213480480801da500734c804808015050080ec806a080051b2d80708002080005308000ad05aefd000c0804bb50006ac806c01c31c0064050bec00785027ac018e080052702ae6881a2330eac00680814fab00235c801e031e88001e08004fd00a4a4807e080013908001e7011ec100c00800a67297340819e05b9ac00dc080299b04f76482de08004430110f0801e08005570daf9c802229caf0006206cafc000a08020c3010ab8800c080098900e4608050a9af00001c0802669014a788018155a78003c0e80200018,
  0x80153d00177c8012045d20003c39487800960815e1b00015c80020801795002e88803a42b0dc00140ea87400ee0c288000b4c941b800c08eada8004406ec30000c98f3f8002808cce8007e03036c00140800c2504ba0c807836c6a40064084615300033c801e0800e5d002af0801408005cf74d1e8802a0800b23039d64804e080db430004e8807e080828101015481a4a7b05400dc080007f080008904e12d050008024a10007ac80360eb7f0005e080006b0644dc802a08005270054008006941d6c000808012370120a48004080aac50060b48006080099b00bd90802c128ff8004608002830c8dcc802408000e336e97c800617e1280030091190700001880320804fbb02c3cc800c0958b4004e0920d67000020811a05b6c4016c0a1a8401b80b9a5fb0000048054081b9f700081480be8e4e80026403ac9800a80813ddd000828806643682400bc,
  0x85e23d0000d8804e10f20c00620d0f180010080371b01171880240800059031a10803e0800b1b002a7c804212277000ac07816800fc0800c890013e083ea08000a31c63a4818008016d300c384808608008c3136d80802a03ddbc001e080e44900083080900867c070000b08046046df4000e0800e3b006a788084184fa00012051f1c000c05aecc0010080210d002094802c0d873c004e0800dc70112f0802a0b6eac005a0a389800a6080004f24cf0c8048080061f249084805608025cf0013c0806624eb7c00a208018d7002f5081240b79480024080073710f4a0805c10e3b8000c08038b7002770800ab95df4004e2bab20002466ff7800140800d010625d0802a01ca840036084a8c900013082b8cb188000a808071e10004d08060080258100b6b0838808003f12acea08164158a9800280800f2503ebc880720801ba701a8bc806e4b420800e2,
  0x459204015e054c3801980805a85000578802204cb3c00bc243dfc029e0251a0002a095903b00002480182523fc0014958cac00360802ff501a618801609ef64005403b4e4005c080c7cf004934805a080856f0041c8801c03b850006e471064020e0803b45015e58812008403cf0002b8803208007e100540480108766cc00d41783240046080010f08004c1025621002a02b5b40032277558004208000b307fd2c8036cfe4e800940725100002080305b0020b480e21b1c38001e088af79000024801408002390072a4810e0801e4d0096b8825008003df015018817c0531b0001c07f5d8003c0800455456840800e0ad8ac002a0800eb91469b081440800cf1067d7884000800af100cac8803c04f05000020802eb1043ad4801c1db95c002008056b1010b14805a08023f9005f2080400800b6f001920800608009850019d4803808f1ec50000148016,
  0x7e5a90000e0801b4100982480b401b26c003c0804ac3001b7c802808000b501b8ac80aa0800dd32e9f1080643ffdc8014088d70800a83743d800460b01cc00a80800fb33e001c803238a518001e0801c4b0123f48028080319f0071ac80a8123ec4001425ac8400461fcf38001a275954023e47113801ce275e5c004802cc9400b6059f2000720caad610000048214086774500003c801433afcc00482e626400640322ec0042080006d08002ab0f39910072240c24006e666df0003c5e5398000c08007d307ff008120a884400024131be8000a080345700423c802a073b90008013b97000ac4f7568031a0221fc0022080c5fb000240800e0b0ecc001608000b508001013aa299000803f2980030124dc800160801a350a5e64804208109f7000288800e080187d0594bc800c0272d400d0,
  0x52cc20008a08010c900dfd4802c080a18d0002d4807855354c002e0800b3f6ea7f8802a0201cc003e0804783008ee8802e0814b85001374801408008ad44870c804e07e778000c08003cb0123e0804018f36000aa1531c4009a44b96802cc0800283011600817808000b30cb07083e60802e0103dfdc8054080095f03b014808408051f7020f0c80580800da300ff9c803803780400060879d5f000058801808022f700b25880100800d0f0013688072737214006001f254001e8d730800060800047905d6c800208010f1026218806c3303100004080025f0d34588018092a11d00001880245274900032082bded00029c82e00810dc50009248170080042701130c80e20800d3d0112c8803c092209f0000308012099b96700000c8014be7c44001224b260000c080b713001ca8800a08001eb00ebbc80425058900302081a6b3001e04825208064ab006f98808203e394001a0800b475989f08070,
  0x8144250005cc800a131340002487814800a408001c932ce7080309652d000760804db101d45480480800935011bd4808c0801b55006644808ecca0200320371620001649233c00800800ac1244dec812403c024006208001a500f328805806e9880134315af0003c39e66801260ce9bc002a0fc448007608007bb076134804892c1fc00360800943391230801e3bfd3c001e08054370047e8803604de8c00443c8fd401da0237100058080665b00c240803015bee00090080013902de408096080159b311f7c8014080c2bd0016ac81b6a4d38004980811ccb0002b0801e08068170016548016080b3870045d880320db524003408014e727525c802a080044963d158802612ec6c01360800edb0f4b3080300807393000a5081164e4f4c0028080008b33e3948024080067f0384fc802608004cf004ea0801602d0e4001809b5b0300000c8072,
  0x85512d000170800c080236b0150b8800a7569e4009636ab78005c72836000162dff0c0032090264d0000108022051a7400b00800f2506f37c80129826a80084450d00006004c04000580800641066a5080180800eb946f7a0806008026c3006a20800c08008a501e528801208649570000fc807a07a7b0053408009891bfea8806a4fe36c010a080655700026082d008000e9042380802e02b05c00120800d8b1b2400801a0806191000c34800a08006d9008fb88014080158334bd30802e080201d175b9c802a08099f1000ea08002080599f004714802203f3a80018663be8003c0880afb0000308002040f6c008a024218004c08435070000c08018aad03000a80801e710012c0800c080018500bb98802608000a782ca6c80340807ef700582c8006179718005408316f1000240804e080548f0040ec804822c8b400383320a400ca0804e790004b08158079a2000c6,
  0x80115f00478c802e080402b05c6a0806e18b1140112080061102e7a0800c32c9b80020080009702c33880120800a3d45289c800a08004eb23ea10806208024c5041ac480340482c400fc3da7b4009635eec0000cb682480018080107b028908806604a9ac00542d0da400fe125ca8003602dcdc02740800a9902522480120801051087ab0802438fa7800060800ac1014fdc8008080124100c99480361d7d40005209dd1e700000c803c08465cb000054809608013eb00a638806808012bf001c58802e09005400240800445009bdc81bc0806d2b000a44830c02fd54006208003f53afd5080060803b2d06268c80400804115000a74803c08001cd009804800208018c706cbf880220802113073c7480240a8dd400740ea4fc005402c13400420a1068002808005ad01bdc882d80fc72800c408fd0000fe5f609c002406c08c0112980ad80014,
  0x80fb2d00012c801e01b120000e080095f02347c800608003ad02c7b88036080db6b0007b480be1e06f0001a08088910021ac847e080994700f1e081ac1662e80042080881f0079c4802e338ad80062b4d94c00466d43e80006080f175000b3480361948e0000e9b04640082080006708001330804c1000208029d500d8bc80120813a6b00014880ac9c7a400024080276b00160880e013a758010808359b9000098807e08558050002b4802408066cd00fe24806608012df01ba18806402cbb0006c0800eb7005118803c080022301ab80800208007ed3127cc8064080b8bd000d2c802a08000a3080015d1dd5a10078819030005408003d700478882160800043080010739552d00500800ffd003454807008005f302e3a4802c080c1c300067480280800b2d0015e4804a4253200100083760000c08ab6f1000078806e2e976c05ac08222a300149c804803d10c0018642fc4002e080fd9f0001f880e60802a6d0005e48018,
  0x80d9910002b4805e0803be104ec488086080877f000a9c801e08001610308c0806a086a11b000024804808009c70068c485f40803b9b0031bc815008004a301aa54800202b3d0001e080364d07e08c80420a19b2d000010802e08053f300bea48036a79ef800140801997005260800c0b31c8004e07aadc005e08001fd08004ff00e911006203f8540142080020941f83880140800509693dc0801201fe8c004608016cf0818d0800208049df00e38c811e0c86d0004208046090005048026047780010e08035c3009dcc8024080011520e2ec804cb876dc002408001bb04f0ec8002081411f000238868e08006f10842c4803e376f600016080017b38b884801208017ff25e690800608033cb0129548002081d5d500014080460801567002094802a083746900006080140803e5701c3e880dc16848000ba080d1d70001148050076a6c00c0c78bd4005a0902b35000028806c199d6000d606be8c0042079f50002a,
  0x8a039100003c811a08000975bb750807a0d900c00100806bbf01b7ec806e08002dd0f2800804e08032f303e65480340800047038e8c808c08000c7035c3c826a08071690012108070bca1b003ea08d7a40014cd4774001c0240cc007a0b0ce8700000880460800727094d6480620800a633814188076a0482c001a039b18001e080501d01a074815a08007e13a9d2880fc08003c7005d3080446f213800580a771800c2135fd40052031d70012ca6b6a800080800f2503d05880060802e6f00148480180802353027ff4805208000493fba7880da0827e23000c14800c0800e5900149c80ae080b65f0017e083e20649a400140802e3f006f64801208008230a8f70800431c9f8000808008bf009748800c0812deb00092080100800f4302e680801808001a501ba50801e0800599043284807e048558003246bf0400b81a259c00060803f5f00061880080800b89014cc8809008018b3016cb880a2,
  0x8004d50031b880060832cef0004f4803a08002b30c93a8804408010a33ee810800a557814001808155d7000dec8024080029307cc2c8008049ae4001608007d30038b880020809841002194800608016130072e88022aa1984001e0810cd3000b28807a08001df08002e301847d018a09315b100003081aa0830ff100006c8008081324100313c803ad7098800481fc0080060080108736ead880480390a8039608002bd03150c82c0451b14003c08016e500560c8028080c72d001764803808143470009d4802a080015b2141208034086b809000048801e7ddedc00140f8ca400120800137080033d01a451000a1bfa44003012435c005a032388005a0d3704008453dc0c000808110c5002fb4808408003a905e6dc80e408092990007dc805e08056ad0012908200040fd000d8c54b8000d20801fbb0624bc800a0a1bf8002a031fbc0002c028f0003a08018d700cb4c804803af140024,
  0x2a5a3001ac0205780004743850001e2fb02c002008014d51ec4c4803608017f501a43880060352e400120b8ac800340943b31000030802408006fd7a4a68802009add8000c0669b00144033b38039408008412a36c0827008b25eb000060802a0800fad5b6a1c800e7a7e3000220580bc0014081449d0000ec80880800db7009954809c6f7df401b201ba88014808028070111788030083572b00043880080833bdb0007188018080094f01b208801e0816a9f0001ac802a040bb8001e0802f0b00281c800a08020ff0172f8802c05cc300016bc0c64002a060a50005c0b5d18004603903c0026080166f00b6208024082b43900009880240800859a2bb70806a4d3c94005c52f1a4001c06b1fc0062085925b0000888004080007f0228c081ca08054fd01601c8066080032b0ce9e0847404b8a8003442ea3000380244a001d4,
  0x807eb9008be88052082279900111c803208000c1119e00801e08000a706a07c80408522ac0072543de000cc2da908029a080018511e134801a034fa000120853eaf00002c801208011833b22e8800a080004f0457a480180824a250002dc800e08003fd012d78801601cd7c00d40803cf70641fc804e0800b23001b08846c4a373000020801c131da794804c042c84002c08000c701682c803008097a500052c800c01f75401a202f7c0005c085e28002e41490c003c0440ac005c212ac4001c1b82bc000819ef8c000408032cb04e8348032081e26f000728802ac18cdc002208016970015f0803201be0c015a081e62b0001f8801e0850f030000848026080486b01861080582b476003180801343006870815008016bd1a3d90804808fe800012229644004aacac18015a080074f01e5c4808601bec8003c01efb0009c029c680034,
  0x5285b80032080097713823c816c0801655004134801236373800140875b2d0000a0801808007f7057830801008016af01aa90811c08022850035a8806008058c1004f888048080202d03d1488078080028d178b8880c608001c90dc03c8106080011902640080960fed3c00b06f9674001008001df147c548468088b8400c6205878000e2d865c007c02ace4004a08068990005b0800a081aa40062080052fb3cc98806679474c0006080585d0006a0803c1b39f8002e021b1c0042080d5670023288026085b43f0000ac80461957500068080096b104a2080a0080187f1c2f608026081d8bb000fdc80f008001510139ac80120801b6b09c79080accd552800200252c8012c0804369019160802a0e45ec0028080940900678c806c080db3b00063c80ba189c90002a0807e05000474859412351c01220803bff00341080220801aab0012548014195b0c003a1661100044,
  0x5dd080024080753b018db080140260a8006037dc4800100800b2d0018d8800c180000b66177080309235b00030daca900074080204d000f58805e0800607036804810e0803db50030f0800640b44400720800047080007f0b76c1006e3e4fbc023421763c029e080089b040a40802008006f717c480801808004bd0ad9b08478081d9ab000120800808003a904e0708018080933b000620802e0800fb5001914801e080145924c6d8803c0867f5b0000f0801408888c100002880041010a000120802d8900c65480081638d4004008057a9001134801e0a44f0004a0803d97001774802208214e1000138800802af0800dc080ed8b0013b0801e08026c9102da4802c0804a810012dc82d003fd6400c40800cb3006e64814405d3e40056080003508000ad06aea14076080becf000684804a08002f502cfe083de080029302e5dc802e0800f67481ab880240801a8900558080180804ed103a7d080547f39080044080927d000820801c,
  0x80637101280c803a080a41d00214880180800115024ca8807e080005308000ad0ae6b5002a01c038001e12f56400da3ae5f80082080006104950c806c0a050c020002aae4032e037f80005a05cc94004408052c300050c80dc08006532f5854807a0a4cd800187a274801500802e3900119880360804205028b7480241733b4007c02d15c00540806aa3000eac804402eb940034080024b045294803c08001512d710480262344c0000a0803ba7000654801208006b93ceb98800e02ac2c002e080103f00db30800e46414c000c08128d70002d482447c131c01ac0e066c067c39030c000608fcd07000018801e8435c400204d3744005215c7f80044080003b7e7930801803a9600018d34810002a0802b3f00878c8004a8d314004a08001997e7000804c2855b8001808000c55dd2788024022110006808bde00004,
  0xaf9c40004d52d6c00d2038c40001230e0dc023c033fd4016e08005e70131c88252237b8c029a0802a250041f08016054cfc003c7272cc003254b2d8003408001a54c9800806c08139310003d880020813f25000124801c1b77940030080109315299480200802add0009148010083235300051c80320802a6d0b89b88022093ebf300000c8020025bc4005e0a0d58004a085eca30000a4812aaaa96000180803c8500b1f080180800b6501b540802c02cb58002807c1b8011a080b9150043a480d2434ac0014a251f040104080908b00091c81c008005577eaaac80ce081f5d300162881860c9f4401c210abb8000a08274310002ac802a3d9b90002c0807b5f000b988088080155f066a08804a085a99b00016c8012080612d000fb0803a0812eb100111c803e080132d00250080e4071278014e08011a70021cc801e21fba0003201c3240030,
  0x804337001e548008c05d440012080153d255bc0802208324370005f480ba085ecb1000168805a01a96401040851e3900035c804002f22c00c608210850006c0804208006850800935002965003608038cf02bb9080300800137049110802a0800db700fc0c8038129a9c00460c32a00014080049d004ce880e84ff4e800324e8c0c000c08009ad60274480580800b5d00cb3481b20805a670003c882b20804c57029fbc81da0800ce502068080c019fa00015c4888780066080006508001c103677d00340952bc001a73dae0000a024d2c002a080410b026fe880540382b0004a080007f051a4c8022d1d258003208006cd00514c80347dd6cc01320236b800eab201ac00120801e8f05727080060836da5000084802c08052bb000344805208034bb0103f8804e044e74005a0983743000018804eb0e35c0014080b5ff00175c80700805399000684803008006fb1c1de4800e08235c70001e880f6,
  0x793ff000ac0df158005a7b68f4011c175414047e05c3d0005c39c62800be0800af135cd0c81940908740090ca04b400880b7a8c00140806c55014894804e08012b505024080780800455142e50800a0809ac70014f480480800dc712bb74800e0ceff000180800425003fe0801c08000ef0551b8801e8eb69c0020080059900925c801c07515c00a20801c99039ab08188088e66f0000e080580867c93000030805a0802881069edc802a02b7b800f6080f07700099c80027cce98002e08002a102229c803c0800269549bdc800203d5e0001c080247f001e1880ea4f835400d40ae33402e20802b31034bc881d4afd4800184848e680032223c040016080003d08000fb080fe9000eae2834002e0814b49000c3080080815e0300022080460800175069eac803e0803acd0023c88094054e10020c08c66a70000588028294be8001a0d0f7c0010,
  0xa06a4009608006530090d88030080259d035ad8800201a2840054707b3400ba080261500d4f88136080151f15d95c80d20802afb00ccd880e60803c4f00175c81c253cfc80184080b2a90001b0800c08000352a7038803c080002908002933645c100ea0800f4300599480060800f17002b20809008002ab28c740805408000d308001c90169f900320333f4000a08003f529b3e08014080a5dd002678800a03425400869f899800120410b400364cc858011e03bb14009608031a90041a0802c0a3358010811a6b801420800655092f0482960805135000aa88030299848001c02ef5000380802bcd0070c08096091906b00004c81960380b800086037e8000a08000ef0800115104c65004a080474b00157081d4093494b0000288022141084000e0800907d21c88802808416b700022880420802327009e1c80080801a2f01b05c8066080029500f9088094087ca59000030801e08128e1000d7480920a98500090,
  0x80170f077ea88130083784700010880563e5eec005a0802417009a58804c08032b7000ff080e602b444019e09b7c801480800dff001f088024dac490012c0800611021d38802008039830004d8808a08068590002248006abeeb8008208016f9007a648116067b2800460a8fef500000c807405e74400600801f9d0135a4817208013f9002250804a060e740064085eb1100008480c20800c31a07ed081067b4f5c002408196d5000ec480125f05980006080820701569c8054082d8170003cc803808012df001b4c8042080046300d570802209a581100000c80aa0e9648030008041f3051d588318085d38005e080201d017b8c805010ae840046a1a6c000de112254007a0803c970021d08076508f5c002c08253670002848012b7b7f80046081295b001fbc804e080011b027d80803608020c500e07c801e08008e1105fd8801a0810e8f0001cc80040580a4003008235cf001314806c,
  0x90fc0c004e023d480014032d70001c022878000606d35c00060814549003840800e995cbc005a08004430115708040080060705f6d0802a08052db00731480301161fc006e08014990054e0803c1300b80034080011997248080020802a9701d8c4803a080040f01e7f8804814c628003c0800dc7027000807a08f80c00dc09f05d700000c800e080147536b128800401b570003c08009710092e88344080a3ff0015b0829a11efac001c05c82c00029c92c0004608076b50072cc80ea1d8860002c080f01700018880b408002ef006fa0810e08001b152ae0c80dc080283d01a2748014084a3bf000034808e0435d8002408044db01be40818e08001d308003b30245e50016080010708001a309d4b90012b955cc000c120bc4003201cb380022080130d0048b4801237da30006c108fd801bc6acda000ec080069d52e1588016022764004462ec4c0036,
  0x800ce31e88988002c654bc000408052ab000b64803608f8b0002c0801297007d08807658023c0078080878f0124bc8098084b94f0000a4800c080100f010bd480103ef6ac0018080010700e94c801408002e70095548058080671901662c805008007b5081acc80aca4b20c004e0800137012d088038145b08002a0805cd1003a34806c07889c048a080011b04a088802a2855c4006c08ab4c004a3dbea8039c08011811af0508054cebd08001c080844f011a30802a080277f01077c803e080040f02a980806a08032a70004ec8002080fb47000e7880100226f80072113a840044081fec000a100001708000b52621b900027264dc002401c21c002208001fd08005ab00d2d9002ac7184400246814ec008405d5c4003c2c0dcc000608005fb01f530800203fbec006c0808c0b0082cc80ca080051b032be082d2082434f00070c844a0803f590010b8828203cb5c0028,
  0x806949001de8802408032cb0035d080682d332000968b78e4026808018d100122481acc3e93c00166fab60001e0801f67024b4c8008d6047400ac080099b036f84801808205390010bc800c14bfa4000c4d96c400380cc2d5500000480160800cb90936c080020802c2300091c80600cb7a40034080ef630004ec8002a5fe90001c080006704b708807a08021b300289c8066080222501d1988400080232f0d4778806e096584000c01bb8400b808370e500026480360924d80006080075500932480260a32b0001c080c031000438807219095c007e08c591b000078800c0528c0008a080b31d0001a480020943a8001208019fd14972c80122b8fa000180818197000bb080be080399b00357c804808002dd0945cc81040806b23000b14828608000a3022470803e0802bf3024bec80783533bc009c08896c01960807d770098408176d1f51c01f802f5fc002e,
  0x3159803d80802629097a08806608469400543b3e4c00700800287008a0c8080039f74009c08032b700108480960800107015500812028f34000160842a67000174802c080085301126c800602d67000581a1d8000080803fcd01865080400804a1d000330803008006b9005970802a06b0dc000e0800c73361f6080160800b6f01f2fc810810b87c016208008ad124320811a0801271008034853408008f90a980c80380802c0f005f5c805a07a2a0002a0800679234c7c80ee109bf000480a15e0003e0787fc000a08002870299708044394568000c721ab0001ec7459400c60800d1303a2c880043b6ee00026052ed4001e0800277147928801e08212a100049480067f83d00048080020b0076c080163ca4340008080022d0b368c80360800b57001cd88078d194b800d02f31a800c608343c01922126880170080007f08001cf02fd2901c0,
  0x801237009618824802ff980028080008908000bf04bb59002008030b90448b88004080035f232f508006a954d40032035b60007c08cfc61000048801808013910bc4d88066080065b02ad8c801408003cb015acc8058080f93b0008dc802c5146c4007e080709100e18080be080eee10055ec804a08345f70004d082a60800a21a5d9e480d0259b2400183719c4002608001152b61c880220801d7b0089dc800e07d60800340800185116ac08048080130d0592b0800208018c10083d48018858b9c021c7e148c02ac080107300b56480240833aa3000904802e080265900bb38801a0c3d0c00360b1d6dd000008800408520bb0003608024089fdcf00004880aa06a03400220bb8c0005a0801051000e948156080059f14b0e081163d432c00220812509000210805a0f1df400f0c5e8cc0012080cc19000168800e25eb2c007c080049300b2148018080236300afa4804e081673900025880500882e4d00002880a8,
  0x6cc1e000860e192c00120395500060116e1000420ef4a401540800095058d1c8026411e18001e365b84007608009f500357080080457c0000408006c51ca5c8803216f67c004208127250018d080180803af30049a08042080309100a69c801008c16c0012062d7800600804e5300bd78800c0800f2909d80080723a8d44021027d23c035014a5b40028080397d00102c80d4080468d00702483dc080023966a92c802a080006508aac8803839bee800422e06fc0024af3f34001c0747cc00420d4220002608000c70725e48058764274001808afe40032034ab0004208012b326e2c4801e080b03f006590800a083442f00021c804408202a500078480401b3c3c005a0800d130834c081a6998d8c01960800137062fe881340800a7b01d0208174025c88007005e9380042081452b0002648128082373d0000bc8046,
  0x28966c00049a7fdc00140801b83000c34802e095299500003080180390c0002436b268002a1e47f400d208007bb08d1808018080026900a290804208000710285b48098830114019808174a100042480a20923f8005201e444001a07b6b0001c16e1c800900ff7c80042031f2c00140cd3d1f00000480400854c97000174802408593b100009c802a01e690006c4a9ec80114080179f001bf080c80801e4907b6e0809a0800b5105d93c80360803923006c00807808a08fd000030802444fc580018081b5d70003a8805047db380042080033d6c505480d640e2e8012c079dd0005638bf84002e08000e308002cf07ad1900620fdc2400340800b3f7f6be480e60800d5500c9508006080006d08000e51b36f5009408f51400862ec27003f40802c23068c28820c02ad1000481d2ae000301672c000100810e8b0001208012192a2c004e,
  0x1abd58004236dc7400d2080d32b0004b082281311600096046b84013808000c504260c802c50644c007208006a10057e88052080017b08002a5022be5021c0800a9307aab480b010c0fc0004080082300dfbc8014033ca40054080277f0c625c80960805617004a78802408029e3017c80806a07533c002008007bb016d84806a14b008000c0801ecb02f580802608006f10b3c14800a163920002a0318e400080808963001e2c800659d2f0004e03eeac002e080368b02f9e880742d733002160800a8b029f0c800a0871af1000030843408013930010d8805e09fbb8100000c812e08001b70320f0800a08000b52fe46480120801f0f110298801a03242c004e080152b1665688030080008901f2e88052081b905000ccc8006024fd8001aa1eff40006080151f0e95e8804808000b5022b38804c0821c47000810801e58689c007808003ad00f864807208003b9067380811a082aa190000cc8068,
  0x802513114ca880420887a4500002481aad3089001440c8bc800b408016a9106b60809805fb900018080098f6cf280808a180002526cc84804603b220003808004fd00eff0809ad4b17c02f498b68c00fc03b0c4012008005150076ec8002080493700f938800a08024cb033c0c80500803e6303dc8480120805afb0019c080483d8b500028180000b4ba6e080080984d0003c0f73a800180808cdd001d08800615991c000c01ab1c00c608001bb00900880540800737005dd081b4473a4801220800b7b001ef4800c543c7400d20cae68008e08001c9008d6c800c08005270896f481040839293000094800608000290bbc60807812b51000285eb5a000de02460c00260802e37000d4880a80f7168012634766c004e2701a0008a08005999bd544803430ca1400120800059160380803e08013270c4cac808e0800a6700cd98801e0800b23001ddc802a,
  0x80ab5b00189880d8057998004608066890031a48042072fd800320579f40058ab873c003e025738000a11b41c000c084c93d0002ac800208081b30002c88036be57dc00182ea80c01cc08042dd00069c83a402f2fc03ba08002e3114de880ca104d0c0012080e53700318080540eb158000601e39c002a2acd08003c0800a3100c3008018030210000e33db94004808010a3001e8c805e080064d568a5880140f5d400036080b40b0018a4800c08007b5017444802802e734005a080016f0bea2880861d8f540022d73568003c08013d91bb3d0803c1bc5280036080f70900045c8032372ed8004c08ba7a30000908060831c30001e083006500057c8060080fc6d0052bc80142ce4440054025b64000a5915d000060c1674004e08013f90022f8800208009a301ae648028032d0c001e0800397dddb288048,
  0x186f0c000e180890003402950800aa0800bfb32912c803a08041770446a080e422927800da080008308001910540dd03f608018c100a4c880ded05dac00360eebd0002808020e3001740802a0e59d403b0418f240006080001f1cc28080720800517b78b4c801c1aabdc004808090410054548006080295d027498802a0c6c54001a2a0f4000c002a1c0000a6f8ed400540873e4002404923c003008018b90017648066046230005a080028100d674800c3651cc004e34a9b80032084129100010481240800b7b019d94819826dcfc021224a108005a465cbc001608067510009a880140814afb0004a0801c0807af9000438807808002b30056b8801e2464a4000e5844a000220805efd0264b4801e08001cd374220831209332eb00000c8056466bd0004e08005c9008374804c080345506783c804e9abd8000c80833a2d0000b08024,
  0xb4a4f8004602363404ee08088a500304080a60814f53000654804a0921e000180200b000340808c8f0006188068033c5800180804e5f03d5f8807e04981c000403e5ec00140800af10c3f4c802e493140001821e070004aa62c3400460804067000930801e08001b7029f1c801e2a8a4800060800061080013d16782d007e01a1900018850bc000929299e40072080178d0ac16880dc54108000240468d8001e0800305007764803008007370767ac801e05dae0003008000a308001d306ae0100b4100009703ed78806c08001c908002b30303c104b0080467f002a60805c0804c7301b328803a0806c5901995c82d208008f57558f0800c2cecb8005828c1e8000e02aa0c001e01b65000240808d370106a8805a085fc930001f4805a0323c0005e0800d3f0056ac8008066e6c003a0805585023280803604632c003808007db4929ec800a0269d00012,
  0x80013900b7d8805408000ad01eba0800c08008db01e108800e08019db05519c8006081caf9000220800a08af56b00009c801a08004eb006388800c0801591001780804e080383500161c80160803b5300a368809c0c7080002a30521400a449b8ec00c62117f8005808006c5472188800c080970001e020c3400020800be926b210804c24d12800662727240008080a9c10001cc81420331380042080075700dac48360081fcd30000cc80200800265025fc48028080012500c26480062f6a48002c08002c50057e080be080105104b89480382ef9b4005e08056710003a8812608012af029de480d4095520d000014801e0917080016080006d0b91fc802608000713e693080467e705c00086a43bc001e632f78002e46284c007803c0cc006e08011ab000f10802811838000180819cc30001b0800609354e700000c80d20800935002520801a08062270010f482160800a972a5d40824c,
  0x80025121a428801830250800180808675003df880322633e40006080038f08005b300a5f9003c0812cf7000380803c0802e250015f8800a0808b910088d48098080156b0054748022080022d040980850a08000b5079aac80ae087e0fd000030815608001012fa6fc80488c7c0c008405a84c0086032d400040a95fc00014080022d007b6880600802353010088801808005d50108e880127179ec00720803e0f0043a0811e9c0d7400c65aad88002a06b9040020080bbf9000b5c806c080109d00b1bc800c41b33c000c03476c00540a9d54002e1000047080007104b97900260804bb500770c8006073220000c080003b080078b04e689001ea315c4001208039950040a880a6085cee1000084806215ffe8012c0803afd038c8080a00240c0027e25993c001e0809d270011f8801e0800bf5052454800403e94c0018080279d031284806608019fd0057a882c601a48c00180957d40022,
  0x80018d0800515024d090006080de9d00167480b40808e6900399c8014ac123400f60800827008480800a08002ef015aa480660801079006c60807e02238c030608009a31a6d48854c025200006635190c0008067a6c001013461c00060800cbb0038b8803e080024100803c803a08051110028c8800808adb030000888018236f78004609d835700000c808c082b0630000d4800c01a8b4000608005cb003200807016f9200044a8c848000c948580003a094e6c003208065f300cf08807248e5e40018081c3df0000ac8004709d640044989a7c001ed07de8006c12037002280800067080010d3949a104140807cdb0039c8833a0800de7404a0c801e080153d219288802a05648400020801b8300fc7080060649c4001289a7400040080019100f540802a0efc94004e035970001ac6c47c001608001c100dc508008978da00004081a0e7000a688048,
  0x8004cd014eb0811c0802273042aa8808808001d301fc9880021a626c05260828d1d000ac880440803cdf035810808810e90000301201e000800800943055be0801c0800a39004bd880060800295008274801232590800420809373000a74813a032840014a0801475000c7481380db0340046080120d0082b0803c0632e8000e0800223018fdc80060aa8d000b401a7c80004080004905a12080661489bc005471733c0030bd5364000208003b3010ef8800408000b5845340805008061f100a660804657bc4c00c20801afb05af70821408014b1003b5884ca08023ad049f3480ae0cdee8018c080302305ee20803608001cf080080f00a24d001008001b70887ac801e0863107000078808a10a94c000208001190b9000800c0802eeb02d2188052041b5c0056080de0b006a188046080266f01c9bc80120986280054080058f0036c080020d3a3c000a080356f0153a8804a0801d9f0008548046,
  0x8025310041a080800803401003c20802e6ecd9c002409d31400ae9e02e00050088636b00008080180800199080078b00be71402e08002cfb79f2480ecbe00b4000c04e704007e08008c33f0cb8805a08009e316cd148088082ab6f00078c8014080023b033fac802e08000ad09e34080a208000a708003010383dd00260806415000af08064080038b011b98808617b744021c08187ab000ae4839608001010412d8826a0808461000c94801c0800aed4343ac800e080060d018250800a1edbfc00a80801ea105b82480660801f7501a6a0805008011fb002200800608009590035cc804602494800480811cff000168800ca5bdc000e408084af00025880621d650c009609caf8d0000088004047100002a080089bb1624c800608000f1080077901356100140800aa95a1d38800a179a6c00540854fc100024c807e0800425056f40808409ef88018809bea5300000880060ca1d400287d7e7c006c084a51b0001d480060800623003cd8809c,
  0x4c1c8004811f19800480803d1b004378802a59b6dc005a0800f1700ab2080ea0e239400165a97e0002a0273b40060092454025298cce8017ab77d3401fe0800b6f004d5882be172bb4000c08038ff066384800e0821137000598803c0809a2500103080ae080d549000184804e080007f4252488004084ecc5000090806e0832ff900050c803c080259f00106c80120800137080025f018a49000a435834003e230fd80030c533a8013e0e935400b80b7234000e06fb2000d2080b9ef0002d4802a08000d303c5788064080242905226081080f1230013e08006ad1483d4803208026150153d0801208043cf0012348022740f58001e080083316f2548056217fa0000a080055d0ac1ac806601e180007a949a8402807bf83401be1191d0012a0800e7d3f0b7c80ae01b1e0001a04393c005a07ebc8001e0cadc67000004808e,
  0x5b67c000a08bcc9900004880360804a890082ec821236fc3805dc9617e0005209167d300003c8030035acc002a0800115432c188002080149f0133dc802e080011b080017f265c69001408027e3014b0080240802d890018f88004080f4ed000150804803e7600012086cdc002a080a1b70007f8800c0910eab000030800c080052f0897a88042080006508003350d6ca500ae08060ad003d38805a0800e2f34e8f48006267618006e08bcff500008c80580815ed10003548002bf4988000c080022d08002a100c591007008001cf02cfd080080c4dc000120800043524234808208033d302c9e8806c08001d30879c0804a68341c011e108db00078080010f00e580825808f7fab000030839c01ada8002602bda40072822548001008077ef008e08801e080694f0029f4804a082a72500029881f00816889000528804408001193a465081300d67d00012080082702c9ac8002114f9800120800b1500b57c801c1b15b40032,
  0x860a84007a31d59000c408000d307771880da085bd450001348330159d5400880803119005d84800e08822af0000388030080468b007a78801603ddf400060800089080020b157a710036080055d109ee480d80849d3f0000b4802c0812fe50043ac803a4f69f8000c0800f3100411080b0080b3a50016d08004080029308002f9006829000812ce98001c081857d0012c0803e0818d8b000cd4806405f19c0078080006108000bf029cf5014008280c7000344851c0845ef50004c4835e2879580006080188f00150c804208407c50001c880440800c89803800801608307ab00008480442a9ed400120800b470167d8800c080222501a290802a1f817c00220818eb70000d880022324cc005a19064000160e18f4001207afd0002c080017f080069d009cc9003c080637f0041e0808808015250e41b0807208005ab01a64c801808147b30002dc80480800f7f01e29480120804e3501d4a8802c08004ff01f03080100278100014080051701827880f6,
  0x8000a7041e8081ee49009403e80809e530007148036080033500adb8807a8aa21c00543e0f0c00e2022cf8001e0812c8f0034a4802c0821e4002a0800f4d0a186080281684b0001e6d6e9c003c365a9c00323c1b58001c06dc80007a0800b8d00580c80840818f05000314805808006c500f03c8002080457f00049080a6172e8400660800445012a988066081e241000eac8014047884004c08099f1001d048074154cb401da1470700180080260f001b7083a00847b0009802e2a0031e080078d020bfc804003c5c400420c7ce000180800653012c30801a0800b9b02cccc800408269a100024c800e080a4ad0064d880044c8810001e0848e9b00033c80201d76c4001057d014004e0800d2d0027a88066080019103cbf480140c1c64001202780000404bc180009c2deec800200953f8003c626bf002e6,
  0x8008f500355c802a03ede800707f36380014080037128e8608012080070902cffc80340dddcc001208005d1181b3080200809c5f0006d0802e1f179c00180812c250005f4801490fcc4001004464c004a081dce10001a880243c41000004292e18001e15b4e4001a080184300e58880463a3af4000808010390db28c80100802a6500716480125135e8000c081e107000bd0800ea3864c003c08044bd00b07480100804ded000a4480780801a4d00357c80a8080230900617480440800d21004f2482acb28b2401509ef6ec020801b15c022807a94c00020807beb000db880280819bb9001728802602abb40042080003b08000830cf9e900161d9bec00c2080017508006c500dad900240880a5f0000a0809608065ff000334812a2c7c6000185518500024081e58003601d604002403e1b400420c8c70002c238418001e0c17ec002e,
  0x8031db0004d8806608065c0010080006704f05c803e0800115080035904c131002208c45401dc080010d080021d00e11500660f63f8002a08101c007c0802d4001a03ec6800b8083138b0001c88036a80f5400aa0bdc58019c081a305000cc084a608003ad0174ac8024080025702c11480341b963c000c082159b000c0c80561b0080006408002f98095f880120801c13005f94803e080958f007be8800c08002ab575b00805808004090b8fb0801e0800bf51181f4812609cb60100001880aa01d19400402bd6c40002045dd0001c080291103e0e8801a080658d00043c805a080041b01ee50803608001cd080023905a6dd0088299bd4002424302400140770ec002808000e501be04800e0801b73028bf8807e08040b1002bfc804e01b560005208017092b3dc480800c35fc002a55769800340800017080040f0c438100262734f4000a080156b0884a0869c08a2d6700001882a60800139080018d02646d0050,
  0x517fa000e2047e8c01920804819000558822408006cd01667080a8080037700c020802aafd8cc001c080b48b0003e4808c08081af00838c80280e3ba4011a080348b0033188032052f6c0036d3d6980072080065302636c80640800751004dc481405fc1f400a208054a900480880225ac75c00080802867004234800a03d5f0017a76fd04000e080062f0543408028142f5000606f8010005409f25290000188072a3809c005a0803ec50014d08020303d1000180800d4f100000802812ddd0002608018df0523ac80822f1ba001680800bfb0257d081c428ef2800720809f910010dc82d4111eac025a080260b000f0880180806c650020488006080063d008294802208194a7000108803c0bb1d0002008002830075d080640800a99408738805c08004c7011db0805808003e509d260804e0800eb9006f6c803e0a2a580030080f8350038788016da02140032,
  0x3852040010080159100162c801e08036d10017a080064340ac001a521b60003a08001eb01932c80240800119080050b01e93d006855406c004008009255321dc803c718a1c004e0d0d40003e03076c00a2080319f00340080303baf2000240800c950024c880041a7c9000780a1ca000480801615324b10801224f87c009c081e07f000c5480540802e3f06d554800c08d4519000024801804b0fc001e6acff800380894867000038801c080025700fea08030d0a34000a4074d980010080009d10beb880a817113801800d30f8039e0800d8d00b44c80700dc10400c20803509008858805e1bc564005c080310900071c80820800061066d50800c08011450036188038080010708002570176c9006a052824000e30737800540833b0b0002f0807604d81400a20804c0d00cea0816e073254003e08008db003a48800c0800b2d002690803c03e498000c,
  0xd14cc0320031c9c005292c7f000620800fb5000f048024039154002e0800c73122988802a6533c40138080051502550c8008080b16500019c800c0801d71030bb480240802b5503c5148036080179f02fed880ea084a3ff00004c800c5551f40004080009504bf0c802c1e154400600816c8b000efc802808003b30cfa2c84b60816249001a408030080058fb284e08096080903b00345c8042194af00062087426900005c800c084bb4b00038c8006ba18c8003c0801ac906a8b0806602e15c0100080e76b001404801a099da0d000010803008109930004308034083e5970000a881285dbc68000a08016a90024cc8068d2acfc0024080c88d00058c80040560c4001a08005cf092b308028080014b02580080621298ec0072080039708005c9005d690012083a8e90001048070d641fc00924e6710003408000fb08001b7010249000c0800ce53eae708048080986b0019e080080804e8b0004d083542203480576,
  0x522d80008058538005422acf0004c080ab11001cc88086080095f29115480f608011f501084083ee0807d590004d48030caaa9c000801e44c005a6dfc40008e0688140014696434004c0800ae700d65c807e059838001808003cb1ed8a8803608287f500072c800c4a925c001e0824a99000a0880360a7934006608ebc000c8d41f7001c2368c240028027b64002608004270d25b0802a034bd4009008032e900b63c80b2081d453000738801e49c50c001208008bd00d278806e0bc49400460a7670000865cce0008208040a30011dc804808003356ebbe4808008001a3019ed4805e085f8e10002108024081dff30013c8803c12003000560546ec00041c6b6c001a71b13800760800d69058b8483f253ce1800100800815027a9880061085940006080035532712080120800e8705288480723135180132,
  0x2c274008c081348d0001dc801e15a5c8000a080139300123c803607af28005008067e50083a8802e08017bf009f84800e060580003a08001f708003e5016ecd0066080003d3c9e4080564d77e400a01f19ac0056081fe490008a88022c6282c007e071238006e34e1c400580dbc24001446109c00840807dcb00610c80d007dd3c00c854ed940346080007f0d42b0840808019db001260800c0807e6700ffa880380800e87034738801e0804a0f0003d48028248574003c02c394006c092e21900000c802a08015f7097608800e32e9f400360800841132f20801e0b8f641000004805a0218b000402ab85000320f0b2400120801c2b002288801c01bab0001e0c95ac004a08007e121616080580802c87045ab0803caef3a800080216b800180800277201d48805a08b23790000bc804e0801b4112d88880a8955b8802ac136c40001c,
  0x80a0f300602480620803a79002a708006069a24002a0803fd301829081ae080c8b7000fb482b208001a5080031d00af51002608180730020fc8088080061f080077900458500567ac2b80022080004f08000ef144ded00180889c0500009c805408000c705315483fc0800c2534323c8066632e9800bc0801a870010108012080076d06b044803001ebec0082080229103fbb880060800053648d8c80320b4568001e21e644003021cc2c004e08009052db0e08052a33d64003e0805c75001000801801ea3000240804d05000308800408009ad0b95808086089707b00004c801e40943800ac0801fd3001da080bc4dc24800785a65f8001c2a4a400008a5d01000181000025080002b20360100960803e0f00079c8012085b71d000230800a080085d0460148002ddf588002e7c0d4c00ec245dac006448578403ec03a30c02e00470ac003008016690b385c8006086988007a216cf4001c,
  0x562980006220934400542935f400420af930000c77ce2800460800511035bec801e08002b3050cd080f8459640003c40860800043417c0001e080e34d0065dc800802db2c004603e238006e0800a39006c348016a53720002a0807aa1018bf4800608002a1010e008080080610900770080101207e00026020a640030080c37f0006a480460b2bd8003e01fa0c001c0800223259dc480026133d00016027f6c007e0cded800980dcc8800760800c61013a4c81ac0c3074076803153400540f46f40024080011501a884804008775c002c4536a400280f4b6c000c0800989015f3c8012080018d08001cf089e51006008004e1007c5080060805323001ee48024080f1af002cc480360800679002bb0801408082090004488064080ac1b0002408008109810002e05b38c000e3640b8004639ea24000c,
  0x81b331000090802a08543290000e4803008005271791cc80480808851004a64805608021b5111b60800a0800b938edc9480960673e0004a9bb714003a51b4480078043ea8001405f200007601a43c00f80415f4008273d220000e0805afb00043c8076080944f003d68841c8d8b60038263d74c00020803d21004568800c0800b5d11cb4080125e83a4002a0805d31003b68800a0800e1d2fc58c806202aa1000120800e9b16bafc80400800cf1201ef4809c0800871011f1c805408012790088d4802c6623fc007008009fd02e7ac800c080314b000594801e0808131000360806608012290e8fa480062799a8009e081fd210002a48054091dcc003408324a7000084802c87bddc002e08003d718fe888024080a6c100474080aa080007f04eb7482e20806929000478802e080dd5300024c84c208004b10415688006656334002a08020ef010ab88020065a88002e08001510180e48066,
  0x1b248001003c6a80020074978005208000971ed194801294d9a0004404b86800a00a4e6800747bc35002200806b41001c5080f0080020b013710856a01c5cc004201fd88005a0b91cc0002514ac00042080107b01e7b48054190bac000c080478700271c801030c03c001420650c00d00800f17024e048006081de1f00010880181007b80066a6d13c00186c06e400140800185203e7c80060800059080015b0aae8900486f2108002a0524b40006080031d05ec18801202cc74002a08000d308000f135a341002a08071db00290c801e074e900006080eb810008bc8016080f86f000708801e08004c1007cec8050080ec6900049c8108081d9ab0000c480820801e49000ee8842808007e10259e8838a08007c90020b480100597cc002021d78c000c0252140030608a5c0006514c400040080025f08004c701aac1005c0f7298001c,
  0x80004305801480065a6ac800b408003fd010b60814c1619a80124081e8b90018c081fa080044311fcb484ce080036d004f90806a194f64001403edbc0024082c93b000ab480160803e09004d4080a2053e5c001808165b3000414804808024d90026ac80020aadb8002e0803b8901d01c800c08006fd166674800206f1c0004e08047390011448022080017f00c5a080180801aa71e9f90802c0801d89006f0881ce080a4cb0001e48036081250005405300802a0080141b0036e880a0b0af78001208011c500f444803c02aec4000607a70000ba080064d005a248006080166d002580801e08169990007bc803208052150037a0808208738670000b480120809f05001bd880660d68e4014c11657c01e6ba5ac8005e08b38c00121a308800321279c4003a080403f001f50800c3679c800a8c167580054080387d00c3c080bc08019330516f88028080068307fc388098,
  0x83a2a7000150801e0800fb332e5b4801a08364ab000460801c08006bb02d3d8811c0807c190001d083365aeb5400a6080038b00d728802a092c10f00000c803e2b9768024c080f2770009d081785873a000180800b932c4690800608019db0605ac801e08005811f7928807e08030ef002874800e0802ddf018430802e0955a55000024804a0802173000b608004095988001a080220900432480160800047080040706c8b90068080bacb00a3b88088080015b06be68804a141b54016e01ec0800dc0fc3f0003c05e038001e080008901cdf4807a4246d8007e3632a4041a0fd798022c0802fab036fc0808a0800833179f3480200bd8a4001c0800a1f002664806208005d513939080180270400024086e1eb0000c8800a080006103b9348066097308000208016e50248fc80040801d9504d4fc800603a08000540be1e8002a17505c00fca25fac001a08010bb03efc880061da214001c,
  0x8486cb000040800c0c99e8001008002573f4ff8801e08028490017ac802c0808f65000bd4802e02cad8000208313c30003dc80780800cb5034d6c804e057d7800360849fe10000ec8012044a28001c026ac000b669cc8c002808349cf00044481d47bb22c010204e648022808018070056b880840ba0000050701860001208000e3032b7c8018ac2cbc0036c3f5600276080006703a184827608043b5000a58802aa8e6d4000a080001f08000f12b1e21001401b1480034080146b02e6b080265c8e4c0004080060756ff648126134b50000e1310bc00341eca14004401f904002a080024b080029301403100f44317480176080d141000ecc808a080587b004b28800421bee0000622b474005008000b5751cdc804e078b38001805ba380100993558004808003cb65182880840846bb9000090801e080045d12bea4808403adc4001e,
  0x11ab1c001a33b638007c08005293fb52082ea0887dab00002c807c1e522c010a08075d9002180817806621000120804cf1000414821204b778002a047b94001604144800200e8df8001c0829b870009308026081d4b900015480ac080006538094c805a0b71c8001408491f90002b08048045ac0000a2f570400080800eed2646c4819204b4a8003a0803199000eac800c0800283b0826c80a40800c8300177481c80800d85001a6c800647fc48002213164c0024080085f00783c8084080db25006e3480f60d492801fe0800d0f001e9c803608007c93154e0802604243c001e060c98001e7496cc00363adb90002819fc200012080022d0345b48308080402502806c805e0808be100021080120800647050c1c801808005e702b6148258080013700f714817a08004eb3fd2a880747759f000600803a5b000bb08010080079d2607f0805a0805975000564803e,
  0x800a7f00e64c80141dafdc002401a044007e0480800016080026906a3bc801408da70b000074803408670190000fc803c08151c006c080011501cc5c8014084200700018480120803833007288801e0341d4004808007e11a42148060088a2db0000448340194c040008080276d06f65c80640800b6517ccf4802a080066500b1308048080018db59ce0800816b7f0001c043218005a080299b01d1e4800c080d5b5000834800209e9b8f00000884e0080041b0156f880de0b5994002e080a44d00597080c03c627000180800301010740804e080393d006354803e3d9bc8000608046390008d4805e0800cc77bf5a0804233453c00080800b7b03e294801010d94c004208578c9000168800c099a500006091e3a90000248006d7b1b8003c02f10000380800eb9003e3080280800043053ac0803008001d30737a0807a05c38c00dc0804327000ce481a45464ec00020802fed0714c8802e,
  0x8005e700bd54809210e020000610550c0004024654001e0804253000b108002083433d000064810608009a32bdd0080420802221072ef480140800e8700169c809608001af01fd0880180720f8001c08002cf1d844080660803c430008dc8002d9e2f0007808001a514c900800402da6800d40800f47064690834c080099b160398814005e898003601bed400603fd60c01300a1a2402e8082727500006c804e0909c0003e0813d2f00034480480809ded0095bc8004080016f06ab54800e08083ed000490805a08765050000748042021328000ad171140048c586a400020802303001c308024084d92f00003880f4083b3e3000300801404ade8006a21b58c003c080060d04359c802c080121f020e84803a128f4002a607a64c014608027c50038c880100800ed101d8f88014080443f000be0808a084848700037480708a97ec035003d384018a07d1480006,
  0x8001a31eb2fc803602b5e0008208173ed00057c808008065530188cc80be08003f101092080620800b5700238c807c02ee8400c6080058101fde880c6081ffcf000924801e08001016e5230802c080dbcd0001a8802203d5fc000e08000d308002331798d9000c08000b3c1b980802e08033a105184c801408011a10b2e94805a080a033009bc88162080300d004694828e15ff58053408000adb31a00806408008db014f2880440800aab022f908022052944004e08000250d8270803e297af40046080016f50fe98802408002f9205c80800c03eb98000c21bdf0004801ee400054080028d43c8d8801417bcf000489c2020001c47daf8004214c8a4000818da5c0012150770001208042e30007b4821608011450327e08562080854f002ae48002100001d080006767290900100801a2f074f2880905d5d78003c076920000608114010003b480420828c13000270808a03e2a4001e0c0fc0001e,
  0x1480b0005604ca2c007808008c33eb87c805a0890aff0000a080d008000fb086dc08072c478d40008080217d00b57c802a080138b02b16880a0731148017052b458005a080357d0009c480220800e7105b6e080f805351000de04c544001c09b61c00660f3810001eab618c001449850c000a285d6800440800fa102b21080700800edb173b5080c608005a7005d3c8140620c8403ac1d5a94000c0813643002694801e08001190dab68808c0800a754a6f808076080181d0011ac801a0d79e0007e656aa4008283a660007e1ea71c001e080bf390071e8801808088cf000588800852bd48003c08039bb033a3080886d6f20006044dba0000e57d81c001608016d3010f68803c08000b30a60e08020189320035e279e04000e08652790000388046080283d00e6ac81560800685461130808a08043cf004d4c803e08002e7910000805a,
  0x123950005808001b708001f302ba410006080015b00d4c48030ca746c001e5d406800123a5534004808001cd09cb64809e08005db818c3880180803991058a1880241eec90002a675c1c00880e1d4400b02ad30401da12db8801ce0806607001504809a3dfdb8008a080a49b001fd480740800463b3c96c80369f1700003a08000e908000fb01863d0008076aec00640337ec00061ceb880068080d2fd000f6880480548f800ee080dd5f006024800c080035900632480bc080145901830480c42bd10c0042080025712fed0803c080023941f6b8805002e6a8001c08021c7000a8080a435a2a800e208003cb04fe24800c3197dc00261590b0012408017e1000ca880d208007b50071ac80144f908400720806a6700c17880a808004cf2defa881de0800d130e48f4803e8723b002b8843f20011227e27400065b2a50001e08afcc0042,
  0x65e400036028364002a080045d09a600807c0fda28008610a4ac00960343900348080021d090d40852ca49148002603ef44003a5986f80006080002595bee48036b74830002c312ea80046080006108b74c804e0805f77000ff0803008001f700ba30800e21a9f4001c0810229000294800e080029539bf6080a608072250005dc8002080026b549d30808e0ac20c00060800bcb03b9e880200a4afd9000008800a081495d000804805c0818c170002fc80280627e400260819c87000c40800c080358100d7a8808a21f40c012a0800e7d0120c0811c08019a3088f7880549c15200040085e133000060803008018431a8b00803608022e5041a9c801209d2f0000808006a38de5a080121f4c2c002ad40dc8003644f80c003c0803e8702da5481ae45dea8009e0804c2d00031c80424b158800721452ec040c0800935061c5c8032080b417000298800c,
  0xa47d8007e05b9440006080650b0010e0803e080326f0042c4807808013df0619ac803c080097700a81c803a0800097121b78803c08007c900fa5080304149f000020800083026b9c80346e949c007e148668005098072800360800481028bac80be081212100030080320800b9b0455a480960809bbd0001d08028052320001ed3f1f4001a0800a6f38387080043dd898001e08078770003cc802408000ad01968c801e1cc1e800360a3eb400600804c0d003744836614e9b0052a01ee74004e0bad00001e1027f40042520840003a08e2963000054802017351c0028081e2c900015c8012044fb8006c4c4dc00012063dd4003601d1900008065ea000520f30cc0012139908002a080018d080019113f5e5005a819f90006208012790b1094801c0802d4309c42c804a0800b15357f408024080017b0109d88024045f700078,
  0x82258b0003d4806c052c0c005a03f8300040080c01300033080e6828fbc00820803821001da080320f731c00840800a81001d5482f2084e9a900003083025a4c0c0112080dfb5000be8810e08078610010ec80380801fe70046cc800a0805e2b001f38801a7b066400120f7c30001e0802d3b028cb48034083e0650005c4800ea146d000103efeb0003c084b9a30000d8801a01cc640004080d567000c9c80541967dc000c080982f00864c807a080064113f47880d0080244d10d80880800804091000658804c0800167a72b30804e08004d5068c648002080c9bf004c3084980805eb7000320837e01a41c0036dd4a8801546ea390000c2d4f38002a08005d1835d34801405b4a40006080254b00247080b80801c1300444080140eb858000a08151970011f480320800cb30adae080589e3130003c4ff218004e0800c5b0cf63c800c817be4000208001bb07f240804c,
  0x159318000608182e1000144802a080026500e718804ea8d4c4002408001b12f829c803608025130130c88020057aa800de663c04027625243004de0b1204000c53c85c001e0803b5f008340803c0800c3135fa48808008054f7000598800c2f6e30001e08093ef00187480224839f000080806f61000f20802e08c70d500006c80242324c4001a080170f030a488070080496300307880a20807b5f00384c803888870400220525900032a2efec00060800edb022600803a03fd5c007823a9fc00060fdcb0002c039dd8007e13d0cc01260805125003b9080ac08000b30bca488120080788500e5988114080002f05805080180cc300009c0514980080036dd801fc080035f23a6908158081808b0003a081540800de70023b880420800d1f05715c8066270f180002869104000608038a702f788803ac389dc004808004bd34a904808c,
  0x800a7b00dde080cc08461b70000688004080030505160080360800443022e9c801a0800a8b00dbe0801803c8f0000608062410004e4805a51e150001e080132d005314806a2d6a20007e08018fd22895480e60800281006c9880120807d4500298c805e08aa29f0000188024080051b2b1a30801e0589a400486d53e4023a0800f4d007cb0826a0805ea500788481500a359c002608eb79500001083783ef080001e0805f330011bc805808673c0020080690d0002bc80300801e07018e2c800603f838001283c7ac004288a74000040803be1001668800c02fbe0002c1b58180016081656500099c800203e39800060801c1305fe5480360838f050002e0804824871000182532a0000a049104002c214e94008428ee240028081fba70009b4803808080030058fc802856ad7400a80defb4000690a680011c0806e9300315880f610ce74003a,
  0x36ccfc001e0399900032bc7c44000a06c4f8003208100fd00517c80220801529015c908026b92bc4007e2baaf800341c34a000c233d2c4011e0e646000aa036d1c001608020290024608084080103900c258810808f760100001882123361540054081624f001b048012080040f1381e881064712dc0044080076d00bd748046080013703dc98800e0998bc005408093110077e4804c09ccfab00000c816e028c8000a20801dd700eb4480c6080049d0110d0800208005c90033d4804208098a7000d58809004fd38002a47d88c002439ebe4000c0801eef005234803c080009d02a16c8012080027708003cb011eb9001c0800d3f53d7808048080052f080064900339100e0047cb0001c080288100ae78809e0800aab00256c80be080b88500384083fc08006f7015798821608000b30392ac80180806a2b001944802c3e012c00ac40e21c0074082068d0008d48058080017f08006a100df750002,
  0x8001b1080020906988904aa0558e40002055a200006b323240022080007f0800139054b11005006aff000b80800101010800805408021dd000918801a0800409003af4805a08152950003b0803457bfe8000c080015d011250801e0800da3012d5c806e05aa180034080efc3000990802607877c0060081ae9d0000ac801e0ad1133000008807c08000d324e970800c2018580074080146b0ee9d081a80801c7301b72080080800709179ab080d2bef90c00280cb67c0074081a0e7000c2c80f606456804740808867002ba080880800dff01bf30802a0800ddb011a0c801260b418006615cdd4002a08083ff00277880060801511002cc48002080052f2542588046080046902c1548042080d315002028804a0804d05003644802436ad74005208004c7237288802608005adabf85c80220802665027d9880740803ba7000da08004d9f39800320954d1700001c808e08001150126488248080035b0046b8801034fd58007e,
  0x800b8d007db4805856f5d4005a02604000f0080021d58dee08360080326300cde08030080d8e9006cc0830008004cd148740801aae9be40046080fda900018080a80803373072db080300b17b00014080060700e308802a0944d1500002c8012080033508ac50803411b84800320800a7b0051dc806c0807c3700094c801808028f7074a3480060a6c70000412a21800320800a8b0078348012080635f002ec080300a0d200040082830f0000608068084cf2d000250804608001df00afd481460805723018de884ba08004d50037ec80302cf54400300805a9d001a0480022425400042080026b053c24801e0807db7000400807805d170002e080109d355c5c80a4051dcc000408a0d0f0000248048080020b88b9b4800e01fb9800100812c1d000e28801a0963229000014803419c2540002087be830000b880b2113994002a080adf5005040802c0de7b8004801a798005408014bd00fdd0807c,
  0xd9f80000cc1659d800180800e8f005058800602136c0012080079f0458e880060a0c52700000c80061df070002c047eb8001608005d57bf00c802608003f50453208004080016710c48880120802b4f000b0480140a8cdc0046073140009e810a6c058c02c0dc00060803f3700cea080240be93800266fa6cc007008001df019b54802a2b9ea80038080085d003aa880420804a39000bd480a6037de801e21a242c00c60800c770030e8800c029470003c038db8004251c6d4001608118c900124880300808ca7001578801e080094f024d4480d20475980050b3dc0800480800f432760c8804809b968008a080013700f2bc800a0800be1063ba0809e0f799c0070080a3af003e1c802a08008592365508044080063d050de88052131634000225bf80000608004cd53ea6c80fa0800a990dea808008080684b002050804008006550aeff08026,
  0x571ec0030086b1e9000024800807042c001c08b2bc100006c802008036cd0090ec801c01c91400020800b1100d2c8805808017c90cc708804a03b95400060800a990025e8800a080b807000204806e08010513b4ed8809008226b7000ff880760800af100443481fe595bf003660800d81001be4808a0800239056910800208000431b191c80ee027750003c080af4f001878809c0800b47004320800e081b7af0006948018080023b00dd5c806c086c5dd0000648058080040701509c8086043a00006606ab040028080083f005484803202608000180800955008770800a08014b7007e84806e311120002a03ab74003c4a92dc02526071f0002e47ac0c005a08000d3080015b01d2e1000e081756d00138484a408014e71dfd5c80420802b3d004bb8806440d010000c08252e50005288012080c1e1001404802007a4f4024c080006d0285bc801e32a260001804e5f000160812940042,
  0xb4b27b000008809013ead8001e0801efd0034fc801608000bf08001a309b64100260807c31016f84802a08156610006e0807c02b87800ec42167000e408004250061b88504080229f036a00801c09607800480801a11001b488096c54c9c0012021b880014080bc41002e40806c0805ca7000928802408026d50121a08018b1bd70002ecd0c74005a32736000300820155000900806208018430012ac8064080006d0800425027aed000c2512d4001e08001af1f7d60803004b3c0000e081fd4b0000d4812a033510008c080074f03638880a80808131000938800410b9600006080001310f5cc805a080574d00b9a0803e08006410a7dd4805a08013f9001fd0881c108b380034b1bbb0001e08001a5079a7c80120804513019bf0805004039000541000017ba3208816e14e1ec001008010792f889c8018080029500d8248006084487f00021080360ddbec000e33abc8001008001df0186188006,
  0x85c2d900007881ee01f8a406400800a810179ac800e080008308002cf01bac10004060918001a0807dbd00221c800ac270f0001408005db00266880160fa44c001e08018c70d7be0802c081c1d10001e88060080003522ef98802211d6e4004208010b101ef0080543b8458002c444a00002abad894003001b11c00caa25d78000c08032990007e080200800d79015520801e485b4c004c04176c001e08022ed000690803c13eb880048081ad1300013880120800a9700bb44803e2c56180012080d7570001f4800408000e90800185024ffd001e0837bd3000240806808001a5080021d01201100420800a7506f83c80880803dbb013e8482526db0d803b40837ffd0006f080f21f8764009a02ad9800200809a610025a8800a08009e3ad22e480480805035014c0481a60608f8000608000e310efdc803608012b5001af080dc08060f500a63880900800c0702dc188002305d04002808109c000e,
  0x12d86c009c04533c02660800c072c839080dc01c24801520800347364354801e08156070007a8800c08000e57a3cc0800c081ddd70000988046083421d000504802408bdd6f00003c803609b6ac10000188050080012500d808c046987e7c006e081fcd300016080420240a400582e4fc4005008003a1008b54806a08008e9093498819a080035504016c824a7976100036100016101356c801a084a70b00005080d0080240b00189080380802a1d074bc080180804e0b000a30805202b3a402c40861b1700011481e208004ff0114e080182c1010007c12d938001a05741c005423a45400660280f00034080085300e5f880500d12d8000a0800b470018b4804408003ad4d2bdc800a0829d07000078803008011e700ea788098291238004608004c77414a4807207ff38006c08000c508001c10141c100b00816d39000160804006d6e0001a166ff4004808001c908cdac80841d740c00ee,
  0x312bc4001e187f8000fe080d0690005cc830c08016bd001fb48066080074f16ada0802a2d083c00849cd3040058a099a400ba60b460001e080161b03e6c4832612ebb8009402b29000240de4c800fc08003ad2f0fd0807808001b7b994c080080806191003410801e08088ed005fcc80900802b1300479c8024a5c33400180800ec31c0c9c802a0538a8001e080a3970024648028080011b7b09fc803c03e91c00ec08000d32967ec836608008710f9a6080b4097659300002880640801f990013b0802c0801fd3017ac8800a01a40c00ae0ee66800680c13a8006a0804ea10003248032928520009c0807e6b000268804c0800b23004bf082a60800ddb007164800e44e2c800821f248c00560352e8000ca2d4600018080094d02f2f0801c08016e101cf3880d209ed7c900000c802a080040f01dd0080307f75e0005016ea00000a080578900093c803c,
  0x81846f0014dc8062a3b19001fe083143b0000d48360d120940016081d3870000a8803808001cf016a088064080028301b5d08096080019900d2b4802c21c7f400460800053080041b0e8501004a0674a400fc3cd96c01a408047bf00114480be0c34b0002c4e5348001c88dbe00084080443b0010f8800808004ff706628801e06f9f400101231d4001e080a129000510802a0800e4b2e7a0c806c084137b000174805408011c3014ff4802005d0bc003c0a2bb404722ba40002961a1f740094059544000c080955700018c801208002e72c96d0809802fb400022080eae50019d480383ba734001cb832cc002a080002908001f71c7d010026080c541000e5480881cacc4003c0807195000444801a08011ab01ef38807276cdcc006608000591587b88022080026501a3f4807208003a1018ae080240437b8001206639c002a0801e8909552080b008008e90424008022,
  0x800d21001af8805e08059db022f2c8140081e9ef00034c80820806cf500a4b88084080064102c5b0800e080097700de2c801c7b6354006c08bca4000807f7a40018056f3c001208006230085c0801c02a1c800540b8da00042087648d000084800608009ad0b28f0800e0811d4f001094800c16fbac004e08000c70f20008018beaef0078c0800fa7088fa88006080bb9700116c80900438ac00182087a4002204c848013408000610cf710802a0c930df00000480121429b800160802abb00db6c80a20804be900ca6880620b153c008e0562f80014034f40001008015bb15fea0802a08076c3001d34802a01dd18006002a19800360800355066f2480180801931168e64807a0879c5d000028800a0e577c008408489fb00014480442c077c008210000251e690080184c5cf00008088b7cb000040806a0802dc70006b480480800d3f0017ac802a1b04c8008a,
  0x800f6b00222c802c17657c00580dc014006808048010121cc80180800511009be480060da8300024c09e780030d720280004057fc0004408005092e9988807c08003734c5840800804441000240803be3004a98800a080243d093eac801415c9a40010080089f004374801e0834753000090800e0800d2d48ff64800609caddd000008801c1f2c9001aa0800301172d4c816459944c0018080010f08001cd1277fd00522d708000020d39ac00f60819f39001ff080ba7117c4004e0cd58001b01f8fe002103adb0000e40824e330002f8800a08802c0018081c93d000aa480904098240024080eb01002eec80060811a1300078080300808945002460804808030910006908036030eac000e08015cd005a88807808008cb0024088028080259f021078800602a69c004e080021d080044f00b3a1000c0483d80038081386b0031d8818a082ef750002dc81140801645003cb482a2,
  0x1cac400320800ce501507080540803d6f00ccf8804654771c00d208000251e41b880020c312400cc1fee440034080042d08005c90089950026080229d0a3d3880b40800c6104cba08060080033b3c10a0801e080a04f00ba448178175df4001e7ff4b800480803541001cc88050080040f01efb8802a0815b3300043c803008024410032cc8046080224f091db8832a08004b1781ac4810e080028d015618805c541ea0003608001a50106b4800608001673d40d880240804a45006c2080d2080006b1ff1bc80220802ce1006948802c6ee46000220908e35000024808007b034001803d03c004e066b500030033b30004e23ce2400162f668800da0cf11c00360450f800060800fbb03403480464bb790000eb20ec4001c0807e67002cc4800e08025f70c2a8080a0080051124fb40884609c1ec00080809497001cfc801e080015b02ad78801ccebd7000740801d390011688022,
  0x1097f40060080a35100059480140838dc500004c80180813a03003ddc802e197ca0006008055c9015720801802d330006c0a61b80038082eb13000088800a9ca4340014080157d02d4dc8024081006f00025c800a02d8d000ce11e96400d6080098500ad88814008065110003b880584f3338018e08062ad0003ac804608068990022b08018266ac000504d50a0047862b4100258080215b01620080020800a81002594800c2f2cfc001e0801aff001c28802408004a3a4e7e08016331f44002a080017b011e20803808003ad00f650800c0800907043af8803c08000590bf3608054080467b000338801cb57d0000c00801c55027780808a0801843003b7c8092917d6800cc7d80f000ee08026050ec52c82a2be14b0006008048310081b0805a0801cc9002a448082085b85f00007880120812275000abc8024080754001a0f2d2800d6431ff4036007c5b4003c,
  0x80037300c450801a1f4eac002e08001bb09924080c2080cd5b004e0480f00803f8b01cc04802224ed180026080035b36c9dc80280849baf0003fc81a6080009708000df1138f101722d1e9c005a02ac18001a0800f4f031edc801054273c003022a64c00740800f0703d3e480d80800b6506f5fc80760802e37001620838008003a908003fb005ba10010402b400018080001d08000592ee1b10020069f5000460800b7b01674c80360800d553f619880560800853125a34800a080050b41d4f880540800101080076d01a4310018080653f007ec080cc080b15b000498808408013f30020a0800808084ef0004d08006080166f0b4eb4801806f77c002440b41c001e0814ecf0006b0817e0828d5d00038480628248f0028c08001d3547068820c080031d0af760802808023030b94f0801209524400140804fff00149c802e57b838021e034ef401ae165f300008080a175009bc0802e080052900410480803bbf6c00580801051199bb48030,
  0x800a3d0051c8813c08005f301347081d00800ab5176050804218527c005a109ca8009408522350000908014080654b0041a880960308e4003408fd04b00003c80180801a6900420c801808e1413000024803c028ddc006812ce440082080059f0114a8804e72aca40248080109d03a504822c080069d020a6c815c08005c9ad6124826c02239c0010121764009e0801d5d0061488058080093506100880300815f970003a8805a080074f047454802a04362000841fbca8000c080b56f009e40803c066318001a02074c002208010a53c8cd080060802b27013f74808c0f21ac00486ebb4c002408003d101577c80109c324c006208003f5185210802a01f5ec00300819f7b00055480a852dc44000c0805f650061fc807003d26c00180804fa9002664800c0800fd100164480a207c48800da080011b2b8d24809608008511ef1b8818a080206504818c800601ab08000c,
  0x808c17004758800e080984100064c803c082d34100041c802e080116908020880ea07e3840014a3bbec000c080058f31d40480a081e19c002a0800e27184440801e068424007e080336b03ba7880b41895a002c0081a8b70002e0802e0801d9f0027e48482154f4000241917b8000670f2f4001002925c0032031e98010c080199901e6f080140a4c3d7000008804c0800af3b8e33080e4d71618000c68ca30007408009f50057f8818a080012595a6fc813a01d440001ebbbd3c000a0800d0101d37080aa07700c0022080ea2f0069188048080035f3473e8800e080098f11b5f4800c0800b99002e54802a08fc109000040807002b4a0001408003a901a6c88010080044500ecb8801e08031670004ec82060834159000850841e080493d0142a480068c21880002080016701219c806610e8c800c606f964001cd061ac002a08012471cb420801e6690cc000e,
  0x801f91000a908004080183705473880b4081122500042080f007818000380dd830003008017ff005bf0802ecd38fc000e0813a59001e88803408025cf0810f0807e080017b047964821e52520801ae080486d00366c81be08065530003408006080cc590007cc80120801a210f07f0804c080214f023d18802408010931b8a908060080036d02ed1080960813b250004ec800208000975f6440801ea48324005a18bfb0000a7fbcfc00de0800a49051300817c08005b300602881a2823f2c00067b1638002a04851c0032839000004e080315d00aed4800408246bf00006c80240bc8440038080026b0a1c44805e02419800380800a93004208807c0568800182080118300325c84b6080017508001cd05da71001c080063d3f0f18802a11d5dc00122d34200092080a943001fc4800608040a30018b0800c085b97b000038800a0804d410364448002050e000076158c94006e2e51280070,
  0x800e87223c98806202d29c001e0b5358002408000e301057080880800c83001380801a08006f100238c81ec878a94008e0805a0d01e288808a51fc24000808836bf00010480d6080013d278fe8800e080011b08001f7015d3d003c08006ad7e8264800a080059905e020806608042d3009dbc80320b09f000660800ed1001274800a080fbb10008d080200a2b0dd00001080b408005c900401880225b1b44006805a70c008a08001fd00dc00803a22565401c208019331737a8801e080211302eb54801a7a0fc800540803635004f3080a6043c5c010a0fa870040008017d5059a9080601800003ccc270802a13f644003e08000bf03c200801e080857b00d4fc806c085ea1d00002c80344b531c0008080a3870059a4800a0807079003f608020083e561000260806a78fd5c008c047554018ab396a0026c08041590014688006a856740012a60bc800040800ddb286dd08006028554001a,
  0xbf43000727cb63c002a084e1490000a880440a5f7000600800fd3002590801608000c108004c1015fcd000813102400664c92f8005e08001d3011a3c801a042298001e135484003a0800e4b0232688038080296f0013e8801c080006b18db008002145cac011212d3f800a40800061269db08328a9344003fe026f3c00b4306b5c00761a40f0000808174fb0000e0800c01c6d800040800115021e408090081933100012080840801c27038478803680d984008c671d2c00105b647c0012a89c9000480dee40002603b31400180805d670114ec80100e52b400c8080df3d00136480240a1b9c0022090a08013808000ef0645788018080010d55b258801208132eb00018c805c0237c40006080013708001f700be01000408014b7000e28801e0800c7321981c80c608001b10763508062082536300008c835208007d362ba88815809c31b900000880a0,
  0x818613001310803c0e4fe8000a08000bf08004bd02718d02f640c8f800640858009000090800c08003a902c178800c0800e9b0148e08044027bc80046080005908001c102916d035c08079f700079482567b7a88003c08046d30027308002080d28300242c803008004252c2f6c800a080356f00a188805001cac800160c141c002c08091f900be54806a0800aed5af000804403cbf800722f6924004e0a32c8001c47c1c00038080154300547080225b9df400240802a13031dac8006080204d003f4880d2087161d00003c80c845644c001c229eb40050080759d001e1c8040080075500414c808c5ba384037cc6cd1400ce70e680022648cd4400f20612700184b564b8020c0803fe9007a50801c09343800200549f800360d4a7c001608001cd1417208002080051b0283e48010be46c4001e3093c0001e07f3ec003e082692f000898801c,
  0x4f1cc02820800aa90084f8800469ace0001e081d18f000084805634f6e80186080201100ad0c800a08080a5000348804808003f101b88880480800eb10016988078987d98001e597d5c003036f57c00920805a8500300880640803bcb00054080ba2cd7bc00440242bc001e08001df00954880160320ac00a8094100500000c805a0800d7902164880300801f0f002d78807a493f4c0006b568e8006408002a55e93b0803c0800a8505b2188018230a48000c095e5ed000030802c64e0f800fa3d92b4002a080147101d5b0800c0800599003198802a3ef9ac003c857364029c0807d1d0038b482a4080422f0051b4810a0a3798001e0f59e4006a086258700007880140a1ea0001208e4bd700005c8084080016146625c80360800d2d04f70880100801159003048800808026f500870880220801d091a00348006c13368002a086a56100003c8018081d02f0000fc801a,
  0x14c19c001e0816c870001f8800e0801fff019b5c801e080074f00e5c080581cb150003e531eb400160712f80032c3fdb4015c14e5f400240800a7b035b5480046b59bc001208003fb1bda28800208004eb0354f4801e0800dab0f2848807e03fd34009c024c7c023a057050013c080008ba8ee688018c457680008080016f2aaad8807002c6b80074080316d001130805a07e8ec00120986d8013607d1240290080102b00d72480b825bd8c0078c2f16c001e0800425d5e5508138080006d04a88080480e5d1000504c5a300006188324006a080026b0392d0809208001d300907480d2b53ad8006608004190036d4813e3214a002a008003131a4d60800a08002f903288c801a0802c090051988028622308002401f440001209ae19b00000c81106735440010080002b064b548008381af4002a080056500552880c6,
  0x80bf0b00608c80ae0b7130001e080011913fef4801608013f300fca880260801a21000db480100803a1f009c6c801a080165512ba38801808097b1000878801806279800040d42e000420843649000084807803ca74009008016931e696c800215c998009cb57cf000dc080010703e238801408337f10000508046080013d571e6c802a11abd000660814999003114818e084e18b0000f883ca08015c1007d4c806e55ddc8001611fc04000e08007cf003830808408000890931e882c40800c2f00a520816202bdec0028080015b00f5c4802a080130d03ca98801a080154903fb9c8082993900001808039eb03bbb0808a094457500000c802664d2f000a80800bdd002de0800a08203db00009c803c4941e4000c080114705fba480302d94bc002a607bd800140800a130c27e0803608001b70800503021455000408024af00134485d608014cb001f8081ec0803c170229f8802c083e7f50003d0809c080281f00b6988022,
  0x3e49140052080062b01e10880aa021d6c002805483400565a788800100803c0102c598803012ca08005a080783500f7d4809c080b9b700093c8032050db8000418729000480e208003080343f003420813f3f0005e480be0800167452eb0801a2dbb6c0094044ab400020800d1f018b5080120c53743000004813608002cf863280801a0843d40024cfd244000a0919b000203749f000420d9e8c001e03b57000100804135002e508032082a2c0036080281b09da0080640820b6900010880e60cf8a400400261e400121f8678005008000b308002ab016419006408002bd0113a080444e0a580064080006708000c7024ff1001402b238002e0800aabd459d4801208322070005e8803ecdb5d400d60800851005f408066080001f080031d083f7d03f60800de50031f883960800ed50023c4803807021400061695a00012b8274c0048,
  0x4361840040080033d0ba06c8038080006106ac1c80300803bf50003bc8034a017e4001e052e78001e01fadc004208013af02d708817008086b700c48880c008019c700854881f65d2094002a33f048017008207950005f88030080006107e068802a08610b100002c80881244ac00060807ba9000a38800608013d908a084805a080079f00340880da080283d00460c800c0803e8700224c840824b8540046080006508000d3452f710060095e3ab000030802c08015d7061ad8803a762ec400180800c6113e954801ed2d428003808046a900f5788028081af65000618802013ae7800340817eff000630800e07ed84001608004092a4d88800c84735000440b5a18000a0826ccf0000b480bc081fd9900160482a408035410130bc811608001c121f148800609cbec008e041fa000c608001af08e62c80de2c39b802d2b4e3fc003c080018d00c0ac80120806949007b98801c08186970007e08002,
  0x8001e700f33880160804643000834800208a14290000888010080a17d0008588072080098f1216bc8012080004303efd080140800065080011b04c979007c0800e170210f0802c458c9800a6080008308004cd01c71d002c0800407025e14808e080195b08dd3880360801df5000eac800e119230002a080187f00df0c812a0299e8014cc0d91002640802867057178821c021290002e0969f7900000c802427219c004208001fd01a748801e35730c004406095c000408003fd0800455008bbd001a01b75800463399e4004a1a49f8008a3faf3400160db1380060020fb8004a08002830091cc80b26a329000c808011d10046008106080cc2b00629483500800df301ff04800a080003508005650c33c100a41283980004024ab0000ea68fbc003408163d90000e4803c07067400063a4b980014081735f001f40808e0d908c02600800aab00251c800aaadcf0004405cca80006,
  0x8192130000b480c208156050033b0807222d86c0022034938001a08021730a754c8082082dba70001508002081714f00097480460800265080031d02d3c100623cc7dc01da080006108001c911888904380800641009818838a01bd04000c07da1400726c5008001008107470016f8804808017c9025188800c44f280000e0bb3e40010032afc0024080092501d22c802a5af1f8009610788c0020045764000404406400020212f000168f7b1c0012080003d05136080960800dd30010a480cc080075500759c805628073000126c379c00340835b2500030c804e08098f90008888108083f79900019886d4361190001c080346d002a7880240807fed00831080240800dab0025f8802c0800a1f2784508046100d1c000608000f1940818802008035bf0007d8801210e88400760fce58001a080ac630044ec809c7c85bc01260220d000300489700024,
  0x801a3f0b60c480b6080028d0166c080461a796c0026080977f000218802e080243d00897c8558061b24006c031c2c003c080410b001fa4800e08022ed001bb080400a51b0000e08043af000634804e0800af309ec78802a08033350036148006083596300005880848dbad0005a04dd1400a20801613001528803a08033410008ac80140efb64002a080251901ff78801c2555d000320443cc003c139e94008a080003d67c6c080d611b014000c4a48940074080007fd784bc806c064bec001e080020b009b80802801b9f000a208002f5085c148020d12c240028148524008a08010212412d880960801ec502045480b602123004ba025c5c002a080f8800144bf3400036080398b0004848018238bf4002408010c9029e848066080201d069cd08072353c2c004c082b53b00012c80180716340030084f89700009c8060080dfc0048,
  0x22c5e80030148b58008e080368f000c0c810403728c051c08014a100aaa481a2080d1bd000168801e01d2a4006c080065b00a74c8002080009508002d7103f61005a03df54000405a41400140813c0d0000d480960adb90001e01a084004208023330677f08028212dc0002c0800101036518804c040fb0004e08000471a5fd4803e080033b205aa8803405ff70003202dc2c0016080018d0800241066fc1004e1e3f54006604e0180054476af0001845b880003c0800b1100a338812e097b8c00f021a18c01fe0802e370b6b90842a0ca13400300800871003c9c80023738b800040800f4d03465080b40804b0d0007c88078080026501e1c8811c08000ad02488080220a1888100000c8014085768f00004c8010080d91b006bf4802002e004005a080e351000500802a08016c3005594802e08483c500015080060800923003cfc800e08047b1012b1880228ce02c009c,
  0x8004810044dc800c0821775000834800eafde40000402224800e008024670068f8802a080095f1f5334825208002f900b3008034543738000c080025f0e5980803815c8b000223888cc00060803ffd0018c08020084b91100028080d20806ebf01106c801c255ffc000c11c7cc004808595c300009c800639fe100020080221b00a910809a085a71f0001bc804e0800cb900f4e082540801645001f7881c80800dff0040b881d408001bb080024b013d0100ee4d475c000c0eba4c001a01b388000a08b3f5700002480247e141c0032081d843000328802808033a105596880625d65cc002e04c2a800420800fa135e86c80060800115025b48804a3b8fac007e0a80e8002a0865b1f00002c80941893cc011008094e10001fc801608018b9000fc0806008000350c300080620800649006d34800c05792c001623c088006c11ca6000500800101080025103548100ae080013d080032b01e1350096,
  0x18b1a00028056c10005cc5a298004e088b1db00007480240802581036a3c8010080064d8a8ed4802ca483ac0018323f44000a0804799026808801e08001610e8524810e1256a001688c3490001a0c3a999000004802404a87c00c4080031d01e65480f81ffde4008e0800067057300816208007cf883cec802608464e9000290800a0800293167b74803208117d100012880fc0800071179d8080dc0247f8001a080094f00204480ae0802c2300095881f208002ab86c24c80b408079ff00401c802a085db2f000278806a080028706b81480180284f401ca08003df029800803c030c0800c408004bd161a00800c080002f080048b0ca6990036080028d03f1d4803c2c7c9c001a080059904c6d0802208019811faab48090de1bb400862d3d600006080037301c54c800408002ef0c32c48030080815f000ce4800e080dbcb0001f08012c7b12400ee38cd9001b60800095054ec4815e081268b00018882da,
  0xdbd3800080801c81006568802808002c5460fc8802a080023b23360480500228f4001608000b3025db8804a08007cf0065fc80fa8685c00278083416f000050801e5f7364007c0814bc00380809f9500d3f48076b757c000cc080009d08000e3ac8fa90048118d88003608af2400320800a97093bf880360858235000044809408002ef9725ac8084080403f0006848014080a10b00b5848396049b380090080096b005eb8802e10a87400780266c4000ca4e56c0026095c4390000288012233c840042147560004608127fd000f5482d8080486b000664802e037f38003864062800220808ff9001614805401ccec0020035cbc020405f384000a0809f5300069080540800a8b02b998806e460eac003a5c191800120801709168dd480185197740006080009d080027703ee69003c0810a71002940806c0800a61409d8882280421080032080049d003fac802a,
  0x35bb78001208002dd080033701158d004208099310020a0808a080021d0f12b4802a08016d90113e8802408002835c571080180800665136680801a08427cd000064801c01fddc003e031538009a0853a190000e4810808006fd6bed0482ea01b9800006080415901a50480040802063001224804e0800dab01a85080120800071151404801e0af41000080801cc9007e20801e080713300054480ac080008b30a32c80b4141dec00de918078041c080025908004e1012591002e080024112555c80020873b7d0000d0804e58019c0082b8c3b000440808bff001ad8800a0800185066b7c80e60814e870008d880220805f57001efc8002170cc0002486b8e80004c355b000301ba770001a08000b302497c80f008015290011ec801e4c4fc0004622638c00140803c890040fc803484a29c00180ab471300000c8194cc807402821d3a080216bb984400ae080119b0b44c080160802db502538c8066,
  0x801e3d0308c0806656557c0226215c2802ba5d826c00400800dd50dc0ec808a8057a000480800529002eb0806201a0a4016c080085d26e824806204edd0001002e83000500803d0d03745080180e2c400028080059954aad0807e0800a490255cc801a080090500bfc080d2080bc3b0009ac801c0d1d8401ac09cb377000014802a0e4f880006dd191c00520809941005208801e0800065034b8480a408014e3001c7c80ba08002e308005810082f1045ad5e7e400244358dc000c07e3540012080465d000528802007f86801020800853027f74803a027ea0002c1d906800280800c6100d668818803a6e8006004940800123445dc000a08001d344943080480800a810929a0804e0801915126da48072080001f08002c5384de10050598c40010e0800bc362ba0c803a0804fa9000ff080f20802a5f0027f48120080f79f0003d4839c0851ef9000214801810b98c008e,
  0x16929c00567242b00004080094d00d878801a08010c907ad4c803a080657d0057c080320807a1b00158c817841cdcc004a02fd08001619bf840008029f84003a0801ecb000ac8806221355c00be32dca800ae080040976c554835008000650800115c5501d0046080010f012de0817608002650800269052895005808007cd70997480263919a80022080078b02dc3c80440800617142de4809c08001bb529724801e241348019c05e38000a4048a28005e0807b2b0036e4802c048344001e05f8a8002808033b9072a6880d808002e701c3c880660801fa511009480360803e8100765080860d509402b210a440018a605ed401f2082101d0000788086080e4eb001da4802219ac88003808014330360588006080dd35004a74801c08007c328089c8024d685dc00062d2df000320805abb000dfc803605ab2000fa37a18400260804c8d020ba08094088c15f00007880bc,
  0xe5ae8005c0806c2b0065e08106080022301bc8481b0080023b08003df02c5bd0026626f6800060800dd5014264809608001670f6cd0800c08000c701d2b880c608022ed0a367c806408019cf0012b48002080018504b1408082057f6c004a6384f8006c72c470005808011ef14cb20840841c01000f608012bf0023c4801a0ec510005a0800ddb040c3480d802a634001e08024cb07b4d0803640588400220800d2b6c8760800e080e1ad001a0c800c146a44001c088d94001a0804bdd021d008028021150001e08000650392ac802a17e260005408019a30e01488074116ed0000a080048b00e6dc80122bc3680048080044599757882c6080ac15000dac801208006fd035b48801e0c307c00660838155000190801e048b84009a3cafe00068155ab0022c0800373005358803c080160f01380081a0080020b05c6c081723c15cc0012706218005642922400b8,
  0x804b13000d40809638939c005e080091d008d78807208000d393ad948122081523b0001d0801208001bba716ec809008019151ffa8c80cc08043f900110c804808000532d3c1480d608007c901096880f0081210f001128813a080236300120481a833269401fa08002e700970080364f25ec00940981fc00680c5e015000004812a03b47800300800061080007f02bcc9005a05355c0018080116937653c8012082d7630000608030080047f0bec808020083ef650001c080280804b07000b108014094a18003007f9b800180820a010000e88078022c48009066fa180216080023946ffac803c081152700208483d60812f97000fd8826608f7d1b00002c802a0801c4b00ec68800408000c108001f70153f1007e11bb9c006c0801d7d0dc95c8024080438d04e6fc801802172c000c0800df300407480140611d4000a93bbb0005a08000fb024c84808c080949f000f64802208000bf018900802408d798002609800c000a,
  0x81aa29000340801e080c4b700160c803a080013902be30806827df4000300800e6b00f92080601ffba000482217d0001e080081508762c80a001d844004e01b31800c0080076d015108800251184403a0209b44007a22244001a2080799100201c80620800fd10436d8800614d044000a2fffe8004a080835701415c80420801115009c80809c08014e70ed8c8805e08007c3001ee4822a0803ec3058e288022cb9acc00420e46300078080800f013080807a0801feb00d624802204a5f80062080177b002e4c803c12fb3c00280802fd100ad1c803e08054d100c2c0800a0800fef0028a480181e82ec03fe0809ac700050081a80804205001ad0802408000a7080050b0323e9005a08021e502f2ec803208039b300181080180801a93000b208010198c00000806c73000540801b6b1e6998829208004e1509e5c813443d764000a0800293030b58801824bda8000c92cee00050,
  0x1266580034080cab5005af08066080568d006d44801232bc20006e0800dff0806ec808a77e5b0001e0824d7b0000948018080188f001994807808000a3082754813299053000340210480044bd0040002a35d5a4023408009851a787481960f3a9800447cda700394081744f0000d880060c5c4c000c68280c0020081251500032c80300f02cc000a0801bbf0092d080744465a8002817c088004208050930369cc808a0800107142980803c081faab000918801208004eb00326480680877e8100005c806402b164003008cc4c000601d3a000ae027ad4006205cbc0002a080025700774480f0d037e4008408033f10260b4825e08003a10c14f8809a03978c00c23373d0005224f7d4015608f1c00078080153d00a290825e08003d11e3114803c0800935124d7c80680948979000034800c0801d75003c4c81120800161080041902b1d10068,
  0x8270710000c4800a080336b008850808c080007f080028312aaf9015608030b900069480420800be91bf5a880226005dc003008225430004d4800614b75800782ec4e800a23295ec00860801f0f0026c8804008014a107204880200840f630002088064042630001e0807bef00155480261a6bd800220830c9700032480f808041bf02addc826208001f702cd30816a0802f83001ab4802408112130004e48010080076d0094a480120802c59018ff0802608000a3296d8c801c3068f400020800335008408801274caf402f80afee401a008029d500106c820204683000320815ef90005ec803c080ba2b0046fc8006084b8150001e8804c0843a3b0004b0801e04185c002a96b10000200801d690398c080fa6be2e400320801ddb0017c880e260651c009025773c009008047cb03b81480361d2fc8002655678400668c96e00070148e000026080267b0a42dc803c08077ad0174ec8042,
  0x805b2b000d5481ce0800565008fc8829203534c000877ac2c001616a0e800320800ef93138a480160800b9b0322688146081a797000154801e08030d700a780801254719c001046926c000608381430002d0800808045f5000f20805e0800fad092b1480844ef27c04a66c7490000a0800e3506c27c801208018c7022cf88024333690003e0823ced00024480822ed970008005803000ae5c3c2c000a0800455018c6080064113b400320812083000d9080ae05362c00d828a9cc005404d854007608011c5003ed0811008038b70007908084c601b800284286580030080871d0100c8801a080481900f9d4801008005d100dd94803002ae6400ec0800dfd04f29480821e445800140834d4d000800807c09ceee1000018803e03088400040800a8100285c804a08012b500199080fc0818341001cb885b00288480044080079f3f4510800a08005cb080075500375d002c,
  0x49cc14001208000d3015900800c02065800980813381001be880103fa548000e080569b00cc5c800a0808d79002fe8800608074dd002db48062080800b002818806a02451c01944ef6ac00e20827880438080cd81000cd880b005520801600803cdd0015d8800627672c00060801e2f0173108008080015d014560804c0346f8003c08004fd003090805678cd24000408075f5005ff4800c080047f4315d4801e080041b2e1b98808608001cf02030c80069af7900018526b40003c08029230272a880541f92e00226080036dc967d48020d426b40072080bd19005db0805e080edd900027c813a6287000078080ab050003b081240803d3f0283388380165aa8001c08012970870308042afec6c004e08002bd007f508038080009d251b00802e08007e1100ee4801e080062b007de88018080334701f3c880b035b0a8000a09b805700000c80ae08001b1176c88801a0801229000f948030,
  0xebdec004c578d8400a408169990000c48010080541900648c80a22b53a8014608af7c000c0405ec00162f00280008080d2470067e88058080025902ab58802c08298cd000740807008002d78854e0803013c380003c0800f7f2eec7880120801ea10f5424803c80a8f4001e232ad00048080002f08001cf9760e1002a29c2a404b85ecc7c02740800fd35bce6c801208007f700a0b080540800239079578800c0891f000320800ceb00320c801c3c9a2c0006369b280006080b755001a1c80300800373004224800c15e7fc001e080020b36cc18801a0800cb906485c80a8332c2c002a081df810002308082080003d85dd9c808a075b2800a4026c900048080006d0420208030080194905ff808076be1c3400020801a3f018950800c047fc800720801459003fc4802e0804c33020f888006608cf4000e08016930159d08004115f68003c0800a7b01eab08036,
  0x8005bf8434408046290ba400240801093001614802a080037702b368800c041880001430db38003a0801c2d004efc80120276c00042020dcc001208034e1023e988038080078d0024c880de82119400d22f951800ea0cb8ac003a20040000ba36f1d4000c080a021000b7c80540800a21108bc48018b633dc0048087122700012c811690d1e0040c080682d0080b880500af718004c080315d002fd0802a04785c00060802bfd00b190802c0813b6d000db8804633decc003e08228bb0002f080a0080048100ec70805005e250009c471c3800a208015910012dc80a00851f1900015c80da080006104448080e82a42300006303a8c0024279a7400f6080223900753080303b9670000e0839c9d00018480102313b4003208936530000708006087a10b000034805459853404ec3cb4440186080036d0043e8805408001251c1ed080a2,
  0x35160002a08019b10159e480260804c7f001b8081740801a871829a8803c08003d70063e080641e0f480006080ff850010ec801e08041bf000990800c08010b1012f48812e035fa402289ba3ec004008016e100ad7c8092082a7e1000068843e1881ac0028080294704149c80300802135012894801a08005d5002e28803008000e91622c8804c27def00060248610007859b1a0001a6b8bf4000a403788003e1261cc002a0800dc900620880642382c00042028f1402a0187cbc00480e7d14001a08024850034a8800408030c70705f08008080485b02d560804608001013d4b4480200f2bf4005e08003290b1a38807409e1d4b00001081ae093984005603644800be0809cf10005dc837a080052900bd88813e2442c4001040a07c00120800e3500f28880380b66e2d00000880c4080065506dc8080264e466c017a0800c6d40f2408066023d44005a,
  0x80cc61001de080a8a51010002e340f5c01b0080cde700083480440800ffd03e4ac806608150a7000140806c08008232a03f8813c0349b003d401b6b80058030c1800300800d79076728800c0800595541260801428bad8005808009eb012318804a0809809000bec802e01e078002667444400ba0809a7500704880a656b83c00c24129a800224251cc005a0802627000cf080b624868c0072080094f044080801c0850dfb0001f880c80812fe5000ba8800c0653e0000a401a0c00f00803d6f000984802608031c70117e0801229c62400483976f40052c349c8003808001e700fed8809073821802440800bfb00327081f408255790007b8821c080293f000cb0806c080560b019e68801c080089fbacfc080080800e7d1ae3f080180814c75000380802e08006c500ab3c803608003e501f6c8802408021e500255081040801ea1000ef8801e0ccc4c00ac080059f01b1d4805a,
  0x80002b080037305b7990094054c60000cc4dda8002a0292a400440800d015cc63c800a082a227000438802008b778001208009fd005d34808e2d17280012db24b400660800ef9001458803808040df008b58804602a6e400480a99d40026081c4a50010108054080031d1cb148804c07d5b0001e159c9c00780801ebb00bea480362cda38004808031b10055f880bc0801e8f000b50804697e144006002717400ce08009890b0618813e08001b1204314814808008e90a6b6c81d00c439510000048364080849100b48480780840d6b0002348024080043f0632dc81040800e1d0146448048091ab4000411a624001a392128001e08015c114fbcc801608000a307ae2080020271540004067bb40078c62724004213fb600014137ed800585ee6a801568399f4004e08000970348c0802608067cd006374809608032c90089088030081c93d0017f88024,
  0x5e6c40012d1489000300803aa5014e308064083ad11000558800c08001b70145508002080aa3500092c80960802ff50413e080de0ef44c001008000e9080014b01e3fd001408032ed0027c48030080184901720c800408001b100a83c807e0800a9704a028803801e8180544080002b0544808386080f827000704817a0801a2d005380802ea771740002080c767000e6080160805cbf000d8c8014080074f004a148016080041b0077a08060100001f2ede20800809c2f4d000010805208030df04c6bc802c022154000a08007db20cac0803008010510037e0804e080089b12a14c801e080038f0605b8800213457c003a080006702e95080080800955196000802a6a90dc0018080107b0036bc801208020ab004478807608002d700963c8062080074b0045b881ba08002837e48848062386dd0010093939000080b1e20062e0a9ee1300000c806e080439300c548802e04a57400140811d110028dc805a5bb71000521026cc0062,
  0x5a040001e0802e850044a480660615f800520a7d9c04b2080022302b8b0800a08daec00740800d8d0099d48004074d6c004208004a9016f0881040802dc7002260801c080008308000b324bf89000215688c00702fa1ec00740df33c0072080050902cdc880760803c5b00ae24800e080004908000590b59310004212c8800b40807b8b00114080027f5b0c000a0800751002c88800228e014002e08076df012c18803c08379000364cc4ac006c6bf79c00d20813f3f0009d8803c080094f2c8e9080080800b5d010160806008000fb0538a0801e08003fdb396e480280800ad900359480120800b2d003330802a0801583057c0c801e03a4a00012413e74000608005f32f0d3083424517340110080690d00068c844208006410024a8801e0808065000fe4806217ab78000632283400160564f0003c401b68006608295ff00084c80426fa6c80018080110b05cef88032,
  0x8022a311b53c80240801f490081e48006080013d00fdb080a40800265070fd880400802831001c388020212cd8000a0844d730000fc8044081813d00016480840804bcb00675481020806ffd0003e0817e08b6ec002608091c9005d88803c0594e00010080064701a280800e08078590010c48024080e4cd0003a480180809589001c0480300802065004d448012159b4800520866f6b0001a480201a56c40010080031d035de48054080187100bd84805a080089b00319880320802527006bcc806a080166d006cf080140828b970000f880600803d9700ba5882c4080a6f10050e0803a08001a302e3ec8426082a9470006608002067684001e08004631e1ba0803a5af8dc00320392a80070080285100aba880060b3a9c00180803d1f00246c801208001c920cd48800c08005ad032a30800ec773d400a20c1390009a0800e95119ae4800604ba50002c02cb4800188928380082080034700c38480cc618f540056,
  0x81f12d000088803008000e30800347045a5900a6354eac005416ded40038031d14003c06eee401fe0f229000f40800a8b0510d8806201c534001c08151ed002bbc8038080138101972c807604a0700006077cdc0002089c60003a080059900597c818008124b100093c8012020238001e1c785c00b60804ea10125e08030080009d080033d05b401003a19e2dc0002080199702ab9880520800557007c2c81648dff44034034344c0138080010f038de4811a032658001a7ebc74001c7dcdcc00181a8b540008080cd3f00076c801e61481000040801529045b888026a98e5c001c01a4b4000eb7b788003608012bf057b3c80544e671c00780dfe34002e2984b8017684aa8c004e1d6c800094a3a6580050c35f9800b808021b306f6d881560e5dc4004e02070002421e8444028c,
  0x262880114080230b1149b080100802f570a03b080f0060390001a28f47400220654a800360253a4001810ac4c0030067c8c00080acacc004c08000ad018b0480061c57c800480801615007a2881ac046dc0058008044f90135c0800c08000e3330978805a033a2c000892c47400160800d810221288032c3d37c0052065010001a081ae2700098c8048b764340012537148001093f348006c080dd35000150808c08008150034b8801208008db0065548106080006516d7d880c00805b8702e7b88086c3a3dc0018032a5c0048074794006a0822a71000708805a080154300102c801e3a504800086b5d3800068740cc004208001bb0142a8800c2efb40005804605000ea730614007801c35c009e0800599b3215082568e72a4004a0a38d00216080183b0672ec80520801073002580802c,
  0x155c5000ba0c5b340078025184007ccf438c00122b515000020816e4100059c80b840f0d40036080003d0adb508104080009d103c4881c2ad4164002402591c00ca153498000c094470004805430000123cf68400120c3ac8003c0800df32f9f40801208038ff059ae4807208027ef0275b8800c0800067054d208014024cb8000a5d876c00240859aad000294801e080109d0049208012086695f000024802a080e197000e88802a836d0c0024080366100405c81ce5390d00008054fe00024041ea8001c095ee00002422d34004c0801fe7000b0480360812d6f0002e8810a08001e708003e500b555048c081516300050c82ee08000592909b080600869425000050806402b45800141b68e00012051adc0034663a8c0012080008b080009d17fe5100320801fff001abc80169313e00014080013308008f900f5c900700803ebf0081188050,
  0x80282101677c809c080ddbf001a4c802608009ad0029488048080156b00215880060801f0d0168dc831801c0cc01cc09b34c004458071401c20807d630058e882dc080350905fb1080ba080065b0c2c3c80068c2190002e573c6c0018080136900ef7c80121137c000246795180018080c51b0014b88038080040908008db0041a9005e0809b9f001fbc8012082d56b00007880aa0804717003df4801202b4000010082a84d00036080608eeae0001e08cd84002c08039dd001bf482020801b2f022278802a0801d5308898c8086082286500041881445bb5e00054080580d000ec8801008004a9005b38800e0835f5d0000c48010030f24003c08002c508002cf015295005a0801aab04059083ae08000ad056acc801e0800b03008c28800c080040f014f40803204a7ec00461a7c30005c08016cf007bb880420801327000dac807c08008c328c77c805408005e7007cbc826c030004023a2030a80024080018d05a6a0c078,
  0x81262b00015c82be08000a314484080ea1659fc0020080577d00071c8036bf53c0009c08029a10007a88018081328f0017f8805e0d964400ae080033d357e4081500807dd5004da080143ac7180046080124100a89c8002021778001205ab44003c02535400108b72bc006e080017f9486b0801207472c0070080011b08002f9015bdd009208001e700f02880125193bc001808362c300004c80480802ab90025dc804e046478002808140fb0033a884ac6f250000fc0800241d349d8816c17f130000854f6e0004e38cf5c0030083281f0002a4804612b148006008009e309b178806008008e10065b88084081bded0012f0802a9aa0f400860781100090165370006416cc38006c0800eef001950805c080004f080092b02f33900301f3f88002a0820449000124802a04591000d0081b205000bd0802aa2b67c002c08006bb55bc7c80160800125029658804e,
  0x25e74006001cd3c007c0800c2f063c0c805c0804c73001b94806c0cbfa93000004802e08987d700004880542d66c000200803dc9010180802a08528d900004c80300ba2fc0016d5f8a00042243fcc001a0800c0b828968803a08004a308005cf004f2d00443a406c000c08297d10007dc80b20800a7500eb50804426b5e80786080122346226c806c0800c730116cc80289086f40012080077302229080780801e250049208012080038bc7b7748002085d3f1000028801608030fd000e94800265c2e801fe0800abd1374bc804e0bdeb000300e6ff0003a0801f39038f1c8018080f7e70001bc801a8597980004659070000c08009eb1539a880ba08004cd04b8ac80302fa4ec001e0800a311342688006080636d0011f4803053d78c00200803a2b0008ec80c64404b001c00800b156cdd10809812e720001008482090000c0801894f170009608051c1003dbc803009c75c0264,
  0x80020b0ef8f881a60a9cdc0028a817ac00120cbfe80026,
]

theorem S0 : RSFrame.seg 52999800000000 52999800997264 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104100010454550555404455154500115554155555555555554514555145555145445155545115155515545505555155555555555555554555555555555555555555555515555555555545555554555555555555555555555555555155155145555555554555555555555555555555555555555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555505555555555555555555555554555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999799991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52999800000000 52999801000000 52999800997264 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004104100010454550555404455154500115554155555555555554514555145555145445155545115155515545505555155555555555555554555555555555555555555555515555555555545555554555555555555555555555555555155155145555555554555555555555555555555555555555555555555555555555545555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555505555555555555555555555554555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999800 * 1000000 ≤ n → n < 52999801 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999800000000 52999799991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999800 <= b) (hhi : b < 52999801) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999800 52999801 RSData.cov b hb hlo hhi
