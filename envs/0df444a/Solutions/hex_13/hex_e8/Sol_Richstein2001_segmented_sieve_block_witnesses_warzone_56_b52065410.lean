-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065410
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:25.995565+00:00
-- url     : https://prove2.me/submissions/8a9065f5-13d1-43ef-a2f0-834266ce748f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065410. Every even n in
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
  0xa55b400583b39c40006080010708001a30285a900540802d610045c0800c08004cd010e78806206eecc0066080153d02636880122dcc34000a0805cd101abe0800e08006b902a16c800c08068870005fc803a08004072f9c8880600804f85025668800208001850090ec802828ef240072080061700ccc080a40802ba5008978804608000c706fdbc803c027f84000c080244d082a64806e66530000a80801aad0fc8b0800a08013bb0018548140764c54027c02c21c05aa0804f6d0006f081402006b00004080279d038538800c080543b000a5080080804ee9013760802412f988004c08001cd09ccc0805408ad4610000188012080be8d000324802a08010870a4be080080800557031a30804e046fb400340801ecb02802c8038080130d2aee1c802217845800240802e2d011250800e0800b9b577c9c80600436dc001e080026b008b58800a08dc9fd00002480203272740054080395b00a42c80827ac1481600,
  0x800c9d008a6080300800acf2f1480805008002ef258320800c0801391002498801e080048102d694801208109630001b8806c08005a7011410802e01a3340008127eac000c13105400420801e2b012b38801c080021d0109b080140803a3100e6f8806ac2517c004408008bf735f2c800a080010700e11880060800fa3009da4804a080480b01b188805a0800137029984828006f7a401c408035b705e99c81200c2a8c7000004840e0807d6301748080460800bdd0048e480080244fc003622e8a800640800a1f05e590804206774c001a0801f4b006f588058320c28001a36064400045cb914001208022db01df88805411f6400012080028701c86c80920802d1d00f328800c177be000461d130c00360d6e7800366152dc003c02795400c2095f8003d00800cb51e2be08338047ed001d80801ea100954080320801241000fa4800a7f0158007e08004bd004e0c8014,
  0x4bf524002a0800d03064fa0800444c148003c08005fb361b60809c0837ead000528803e08978710000bc805a0801aff003f68800c08006f761106080600245e0006408093970014288086c14e940058080025f3cf9e4800c08d48c9000084805408080030022bc801e030120002008029f30966e0802808109930004b080ea0801ef700fd14802c080062f01b67c81f8080013908001eb0c0935027c0800dbd0018a4819e080a89700310081aa0c0d0bf00000480f608033ad004b40801208315f700010c802808109b7002a9c801e08000e3080013d0f73b1014a080307d030f24801e0d644000260806857000d0c803408014e3008664804209d098004208342f70001d4801e05cbc8005402a2a0002a26684400141ccab4006c631d54002e0804627036690802408003cb028668802c08163610001308042345c4c00280871a4003208e0c8300002880220800065080011b02559d010e25ee8803120800151174b3483aa0800c2f5205408130,
  0x2e704000612904800142248f0000665ca1c019e03d31801a443c840048008001f300fdc080460807295004344800211a590001c23f02800b4c6b1f0006608071c90083c48006083c8690001388018080caed0028988066123954000ea1a7a0001008001f7487080807e080008b0cfe7c806608005ad1bd03880120800517009aec8044088cc4000a08002930148c8800608007ed04f02c80380815edd0000dc800403df7400301b2e14001ec65da8003207852c0058070f44000208035bd00694080701594e0002c0296d8002a080504502af94805a39e180010c080a9b100049880a40810217000560803a1000089272cac8198180000b275fac801a0803c53003c88810008041ef01ebb88224052c00004008169e1000180802408009c74bb058800c0394e0002a08129400aa0801da713c46880ca0800eef001df48308080035500fadc8030,
  0x81636d001b188002082aeed000094801c08dabc000c990dd4024005db4c00320802231000b908022397014003c084db8100009c817606059800be01eedc02fc163c340100080204d005a0c81e2abd6f00022080f06b0001ec8026080051b002ba0800608213c50000f4801658d47800140801597000c808052080a5a3000864804808557e300009c805008038ff000bec803a080281b0d9398800208021970ec92c80100800af30a20e4805a038d6000141ca4f80118080178d055b188086082da930001e482e808026dd025a8c808e9b84d000200807a0500133080be3d90d400840800d0f00225c804a056828024408006cdd731f0801808000fb08001015da80100f60800329059ea4806e1ad2a801424cd9ac001e080337300bbf8804e08000df29714480380801999002194803c080d321000c0480360800f170032a8811408000df1855a080100800fad008340803e0ff95c0058080119b2ed31c8048,
  0x3097f800080800133488668801806f758012a08001990219cc802a080008b08001b1023d91001208009f51cea8c84a6056420016640f0ec002c03d29400220800cf10016c8803e08006d900689c80162c1f30002608099cb001d24808e022c38001a0da8b4004008a3240026080e42b006b0880ae080575f006f5c800608000b308000df017201007806865000460800359004a4c8002024f80006c0866f01000028803c080003b08002510f221100580c70800002080789700e81c802808002f51873ec80c008000e3027264801e08073ab01c7d0807e080a42700015c803822203400d60800649015b88816408002dd00c4f0815c0513b804e45ad650006e164f74005801b57c0002082ca91000580802e08061ff000dd480860803a5b0576f8801008009710779e8802601f564000c01e2e4002808007550a00148032080fb930019a080160800059080008b0778a50012b04c30001e204b940066,
  0x800293007c50813ed39c2c004408007c90996ec803c08185d1001dec800c0808b91000ebc8012080033d2d1018804008036bb0050b8800e0800b1108d97c804808002cf00c29c818467a4cc018c18525c037a080161301de788054662cf0007008003adb1e8b0800808b6c00016493914004a08009f51a410080d002cca00102080018501889481400220c400184a1d640018080079dd7bae480700800083066f6c80024fbba8002e080a1b700027c807a0807a650016a880d64684ec009063f4ec005a08018770068b88014080629f0258e080360808483015b8c810014dc2400860668d80516080009708001cd0394e5000a0fb6b8002408050290010e0803608007cd00ed84803205c27001e408003fd005e9880140404e0005408000bf932ab8804e01af2c0046080042540e93080320438dc004e08ddd000840800d2d001b08804010513800920a733c0016,
  0x80009708000d3027345001c0847051000054801a0bb228001208036050014ec801e080c7bd00030880d00800bc30082c880cc080100f33b1308170080026b00f9d0849837ac0001920804997008b4c80220800c9d005ef880740bb5d0000474bd58001208005abae741c803e09d89c3000008803c0ac2d000401ba2f000060801d09000a7480180656f400ba36942000180811327000d50803208000bf08003fd01b1050034370104004e081230d000108805c04ec5000ca885c9c003e080006508003df030801000608147dd00355c8028081b7db0004ec80fe085dd67000068807801c44800c65a20d405620852b13000078804e292a7c001a0e598800420f4894002246461000d8080058128866080260803a4b00104c80221fbab000d80800e21007c2080381d4f500010100002b080008307d19100122be2dc008408000ef019b548002023c20006a080357d03549c8050080018500cb9c802e,
  0x80264b00c958802a180001341ae14802408b8a6b00006480280804465000d5c84da0808b070004c8805c080142106dd00817808013f90964b080085000002722b40c00a0962d4f000024802001f07c000c3dbbcc00fc088515d00004480ea080300d01b7e881d2021dec006008e6a3100003c804a396530004602e25400f677a6780026080033500ff44802a9c4438005a080069d00643c805408002ddacaeac805e0800469010b60805a080253d01a544800208002ef039b9880ee7e0b64003c025a3400a208002ab3c393081440836f850006a883c608175730000b4806808082f100031c81c60811cb3000c6080840800ae5039af88008080b1e50008d8800c019af0006c571f28002409d2d000420824ab5000104814a86c9c8000403d9b0005408021d7026d788066080021d020904806e08020510105e0800408007130202c880240800e0901d1f080b6b206b4001c0800e8f06534c80360800b8d0a73408056,
  0xb5c00002a02c3bc00e8352d7c001a93e938011a04c3c4004639f55801381f981801aa08006a3007eb480320802ec10a5f40805e0800bb76f842480440800859002d8c804814516c006a080501b00b088801e01e2dc0038111be4001008001374dc13c801e29c7f0000c0553f800505d1ac8003a381e7c000808173e3000c7c808409284c00a852d96c0108080a39f00052483ca08000b508002ef021739006c080014b013b008002088215700002c80960514300058080033d00f5a081d608003f10371a4825017187c000605a2e80038046378005808000e5023f58802a080084119b51c80180801fe10118a4802a01a13000620445540016080031d0ca9e0803c0807a23000528801808029f3009b888006080047f0968ac80080d04fc004608005c910cd1080148f9c78002a0800125080027701bf45008208010a538f4f080180481e00044,
  0x8011a51b0a38802ac1fb9c002c68366c00107cf7f4008a08000a308000df02e63900ce055e2c02c408730a900005c804808006f7016e94801c081a0b900204c801425e664006a03ef1000240803571000b28804a0f5534004644956800842585a0003c0800c6109ba78801e3f1efc001e038a90004e0d2b4c005608046c9000ea880280802fd10959888068081d98d001648814408000b3c2558082aa1ac814008a080568002a080658d00135c800608019a30014288008a67c98002835470800024cb2740220082d2bd00009c80cc11316c019e58a7c000b403b388006e047e94003a0827c41000078805a0b46cc002c0800f67002a14806c504cbc00280b727c001208000ef011c1080140800dd308234880400800a930018a88056224f840028080111549104c804408064210056fc819e0805f09000c288328084f03f00007880bc,
  0x80079f067e3480482ab8dc00120804c15018b68801c062610002008008bf2312f08006350ecc00640f8934004202e1b800120d080c0012100000ddc32f0c0a408e2763000038801c08002930a1850808a4cad9c002c01b13c0042080085d7f1980825215b984006408000df39765c804208002690f195080183acb60000608d41400180800f0d016cd480800eea9c003409a3a4d00000c801e08023090037808024a40bc801761daa54019008002e31ede5480e64f5aa00136d08a8c002408c4f8500003c803008002f90800329029ab50006273cc0000e080f26900037c806a080009709e4f080300800b1b077670801e0aceacb00000c801a082f5eb0008808066080ecdd00094c801c0dd6c40002125f98006408020c5000a5080260803c8500cfec82ca08000bf1168d081cc022788000608002a500f9cc800e0240d0008a05cb0c001e080991f0015408094,
  0x64208000c0832501000590803026fa70004808002a11e4700807e0800161248e9c800c080013305dc64802a3ca29800420cf97400280360e4006808265c70000ac801208010a3014a50800a2dede40002080016f1fb6588024096933900001080060800e5d00c884802e0806e4500052880c00802f270010f88030131f2801940e6e0001000800025080013d81240103720803b030006b4833202325800120ad8fc001810c03c006a01c1d0003201b6ec000a08012290023e8800608008590024b4805608339e9000820800c09f2145000008800a5030dc004e08015cd002d7880200800e7d006e388016080121d0037a480f80803ad5000c5c802a08071c9011e58803c0d5d10003a0809d970075b480067fe3f00002045b1401380801475000fec807001d4b400cc0929fef00000c834808c2c2f000024812e1500b8009602856402ca08003d77407388010329ad8003e,
  0x800059080006d0977d5002802169c00aa08018a70097b8804e08001191bcee48018520d5400667b295000040801391001038807a0863be900008c8012080260b0006b082f40862989000248800a08ba99d000054801a080121d01b26080b408008ad048e18804e0800283080030103c465004024a65c003c080095547240480ba09837000a208072e301a5a4803c1d8044003e080018d042c0880162601540326080124101ec8081360d0764000c072504019808005db23652c80480351cc000808009e30549d4802a6c060800164bacec008607a36000401136a000a2081c5d10000fc8074080118d003ebc8030080080526730480880804357013bcc800e080006d03bca88006080018d02e87c816e08001f79e4080801211eea400600801f390478cc84240800ab5001efc81da08011a10013e08018300450006208098f500f94c800a0800d030028c8805c0801549030e60801c08002bdaa764880200839ee70002d88030,
  0x818f610000b8834e080715d015d54801608000ef027240800e08bf64003a089e22b000030800657c3cc00380801acf012544801c1be8a40042080420500f0d8807233c66c00422c739000022bfa8400280817a4001e08008bf00348080120808fad00b7e48006080e5070068d080080800dd5067dc08028080089b002430802a0856140008252dac00460800d3f2fac00804e08032c900936c8018080312107da6c80500801f7b002b5480420801b5900451080460800b3f006f548020088173d000044803a080017f009330801e08007ed29b6d480d2080047f2c10f080844e145800da08008a531969c80ca0803a6d00066081e601cc74020a0800fd301eb40800e0807be900074c802470c4fc004608019ed00555080025ee26c002ad6e788002e081576d00012c82280807ead001c4482be5af270003602d6e4000e08001b1660958800c0198d000180802519006880800a0802b550043748020,
  0x8033d3064958803623b30401ba10000499dd778800848f6680172080076d153c6c829087a25c02ee0b92b80006080a5dd001fb480060803d750082f080780808f99004100803a080a99300d13480360848c2f0000608014022d78001c216240003c08137e7001068801e08f479900003c808a346cf8003808078bf0008f880042ed58001323fc96c0050030fec000608073030005f080180808867001dc081b427ae48036008006d300277884880a2ad9b000008803c01e8b00006493004004e0801073036a58800a09f6540006080007108000ad1943e90012169d640014081213f0001b480120800d815893788078062bd80012080d26500036480288c4234002c0801ac90096d48012076a48005a08001390472ac80820800bdd0e0c408054080085100ac9880300899f010000488020a22de800120fa64c000a08000b320a84080aa08231670001248006347360066c,
  0x8006850022508056080149f0031c4800401c8e4001e08073f30185a0809ea6bf6400120801ecb0008c0801e709c34001271fae0006a03f2f40018080ef2f0001bc805a0801a2300baa88048768b58002a08007db07a4fc803001e4ec008402993402a8081cd6f000e5c805808253c004408004a900473c80060261e8002408001c11e6400805208019a30426b480da080083f0587c88516af50740156bbd5100004081b01f0000a8801808003a901066880266f5b1c004e08001f3198530804c0246d80006080570700cb3480360816127000ea0801223556c000608005bf00303080ba0807f6d00c0fc80ba1343b80054080119b014d608006047c34003c024c0c001490a3940040082387b00018c802408018df06999c80020311d8003408001670dd100803808678290000508036262ebc00540800161071f2c802802372400244273440086,
  0x191ccc0010054a8c00446b692c004208cd50001e08003fb0056bc802a08002770b84c0801c0829b69000b28800c0800d69007530801408001af08001f700d409003a8304cc001a3cae20005a0802fb3000764814492e6fc0322080058f0063608158095881b00001080540e14b800060852d83000164802e07a7600030c68700005c0802f0500b068802848a788004832d6a8028a08006f7115b7c8030080f7e700251c809458f71c014a01e1f8003c085bc00006abb5a4003c18000114a8914801a108da800220800bb9003b34800e0299d80010080663b0002b8801a1315b4005e032e98005a082c29300011480b00865e330001548172080153d096960808a3f8a0c00240801247217404800e0803b03000d88800a23fe140098080a2d700044c80f094762c002a0813f6d0005b080120db8e4003608019810e4e60822e05176c039a,
  0x7971001107cec50000408073c1006ac8806019fa280026067f7c0072080591b000808801007db08000c08006d95d78c0806c0800e871a9b9883a85323080122080169f1d902c810008004d500f0b480842484b4031208036310045a8800224ad2400a808023451335a4802415595c00060800eb1001b80803c1dde1800580bf80800200804c7900110880365e24f40064183bc4004e081603d0000d8801a0828b2f0007b48084025cc40058081a863000684803c086c58f000024800208007c30114e0801608011630091a480082b7dd400a80802d61006adc801008016f90014f480360bf17800200802467005fc88036080595d0028e480640ffb1c008a08012710084c0800208030ef00a45484fc964bb400320804c4b0271a0841863fff0000c07c4e80018080da71006a988042080036d9add3c8036080092b00d008803c7de5000062080040715815c8060,
  0x8041650003d083fc7e359800a005bf980006080285102df0c801e0801c8d001e3080540800097080011b065ad900504a6a6800244f8340000c0802b8d0178b8804616f1ac02100800a81002f4c83c6092812500003080120300b4003c080071302121c8008086a7b300008c80180800f2500313c80220dc110004a088cba500004480240801d21114854801ec075c80016080136903d3ec800e6631f000b80800301028e00c20a080028d10ba448032080007f1981d8807808001a50411688034088797700015080120bf0f400860800265029f00824008007734706808348080064d0073f0819808fc7fd000040803608042b500a934800a0215400002c24ae400224f48f800240800727066f90806e05a994003008044bd04b1fc80c4524244005608005f308dec080880f7530003c0800cc70019c8801e14af3c00260986b1700001080282227e0001ad8ca1c004e02ed300100,
  0x1edd70006e03bee40316b45418007e0804e3d001a0480180809cc1000b4c801a081075d0014c880280800dc729f92881ce0817cf3002214822e39fe40004808009350055b080ba086bb9f000024802c5fda4c0046080010f012a088006083a217000234802037a35c001e080828100055080d60dfd4c0038088f22100006480120810631000c108078080002f0776608006087636900011c805a0813369000160801c043c0800420808db500441c80020800137080019905dca1002a08003350c0d2480300780640082083c01d00025880c00800af1001938812c02cc1000b0080259f0d777081a82caea000c64cbabc0428086f50500004c8064080010128884c805608019b50140f08004080058fa6edf8800e08012df00379c807070146c00b408205b5000a8c800808006a300c4ac802808006d31466048072c45120000cac2408001229382c002608003df187478803c440020003c0800305006c98800c,
  0x80df7300023c80821937b802ba03db4400cc2a064c01e0297014001c0802c9300e25c802a0800d01005610803c0802d6106a6c8804a308dd4003c07d174004608000970510c080480804b0b009150805c0808a7700b0388016080290500411c800e080025908003f500f6d1004208180730016dc809a102858002a6381fc002c080101f01139c81860800955056840802203033c01920207d80020080011bbe7f4880280801e6d010fc8804e0800641562854800c1a987400060800fd30080888018167d18002a13f83c00241a83bc0246c88d1001b608000c1080025701a70d00960800805a56888801408fc17b000050800c0469b800780bdef8008a080011b077164817442800c00fc03256c007e04ca6800cc1b71e0008a0800175012fec80643eaaec00bc092c1150000148034080246701a99480380a178c007008011e70060cc800c1495d40066,
  0x8013c300e8bc8012080e453000510803e0f161c006408000a70800101019b5500180800fe909bcc4802c080094d0d540480de0801b2f05afc8801802b0a8004e03fcf40232143e98001a01ea6400226678600054064ea8008408351eb0000f0805c085798012a080006703a23c8116025ce800101f348800e4080d9510076b084a4191ec80044080069d09a5408018acfc70006404c8a8001a08016970108f4802295dc30004408000b50339c8801812bc0800420233840090082c72b000bd480401babcc001a102ec0001c0800a670021d8806e01dddc0106080042d0728a0806208003e5080051b007a15002a255a18000608008cb04e1c4804e080491904372080ca080131923661c80620e75a80042092bac009a08e101d000030819e08106c700017481020924f0002002f5f0000c0ab98800760800dd30037bc8038c3ea2c0018,
  0x6d3bc003e064a8000520800a9702b6148008080060700a2148010cf82d4007a035ae800ee7e5a0c009c400df401021513e000122da62c008c08016390c3794801e38051800540807ead00b480802808009051c6890805412ea7800141e772000be0813f2500044484ec0807b01000a2c8114080045d048984801408016250025cc801c0801d630009e480260804d0500426880306547d80016b5548c003e09cea690000108042476084005401be5c00c0080732b002dc4802408001d302e66c800a51e3e8001808146cf000198804a0801d890084ac80186ccac400580800fa32e5aa4816a097d3000d266fde400be080d0cd00549081160802e25000f6480ca1b4e3000240800175456648837424512001ba0800c07a036a4805a098e7e300001881041abd90001808052970003408016025b0c00440805dc10007cc80660807aed0006408046,
  0x8000ef27fac4802808001cf00fd5c800e0806dcf00a6d0801c08316a3000138806e02b48c001c0668dc002c08185e100064c8006081d081000e6080a00800e5d2fa8a080c00800a930148e08020b441200004c9139800420802b970008f4802608969a700005880340801acf01a760805408000c7036f78800eb6801c01d8044a6c0044981614006a08000ad075c90805408001c905b548800802091800e4080085f0020b081180ad2e003a408032990005c880d208005fb03d66c8090080204d04b4fc80e208000290b9190804e080017f080018d03ee1500cc041844001a058d0800540822a09000b008024080bc5d001e588048080406d0004d8801c0803635003510800e080033709d5648016099848b000018801a08000970d8824813002f064003008024f700228c8014559dcc0070080094d04562480080c625c011408027770036648034080141b02556c82e40800511004fc481ce0819f03000328820e0800223080048100b6dd0048,
  0x84a32d00008c801208001fd051ce080d25efff40016da02500180084eeb30000308062080387100715480763c3660001e94bbdc001227a680001a08013c31b30bc805405cb04003c080160f0048c4800ac14f28003e073744007c0802065002b8c807e080052f031f3881ce08032ad0028bc802a0853c8055803922800560d3d8c002e080197900240080320802e6f086324803a3d67580012080aa3b00aadc800808c214900001c8064080006104a2bc805608016f70078808054080a5f70001a88078081f10f0000e8804608000c506cb1c8006080017f041c108014517be800300801003078f08800c08196490004d08004080115f000d3880566ac09c00180a3ab4000a0804d6b000408805c87730000300801565001760804833e4b0005411157800302810d803520800b2d002d6c8146a970d804d408004436a5410802e0803e7700120c801e130038006e,
  0x80835700d64c800403d04400607ab58403b608003a9a6eb90806605438c00240959c5500001c80100d2fcc0042080009705bd8880360803c0d00555c807408026b30019b480b808282a100042c80e0736c1c001e051e6801120d3674015e097d48005a0824c590001ac806a080a4b90057908036080062363c0e4803208023c90013c08024a059e800100801f970015a88006477e940008a4eb140036b2e3d000fa080050900b634801e0e2b600080c25420002235679c00b0100002b7222fc801c03ab6c00960c8688005a748c8c021e22b7a8005a0802e93000d0c809408013c004a02327803f40985b00032659da4001e0801529037bd0801802cc00007208173ff00047c801c0800e712740d480f008001af0318e4803c1294a4006c08000df03a3ec800208000d308001370282d1007c377808001808021af0039d88002,
  0x800527c32538807e080137b00356481760807a23006e80806a082422d000114803e08008bf00fd7081ba02a69c00f209edc800be09f0cc02ae061d0001860805395009de48040080041b061f14801410292c00420800841004448800c08017e1004a30804c092fe8007e08000a307e27c80421ba2d80020042fc8001c0842ec50001e0800c080e3770001f8803e08011ef00b9cc80360bb8e0007c2cd768001a0801f390fca648022029b5000140804fa5006c088084138880001c6fca38006c0800593062070834a3e5cac003cc34acc000a08092c5002550803c0801f510023888222080855d00026484081948bc000e081d0590005488040098823900001880320822f910005d480062ab738001e2ec11400540e60d40048b59b7c000c05e064002e34aeb0001a0800059033a1c80360bf8d0004c080c4eb0003a88006133a1c0014,
  0x80269f0113ac8030080403f00821480180800853001bcc806c07aacc001a08001751d14f0802e08003e50945b48060080038f03620480080ffed400820801619097ec080c80b0a10023a7d49740162080085f00af18803a087384002a0800c2500e7f0806c0800493004f388066917cac0006033a80000c08776e7000168800e0802ccf00697c803c30ff74001001f5540078231414004e080025f017e38802c080023b0180d084da082b8e30007ac800407428c003e0c81b80022080b8130001d48116022bb800a80801f85001f1880280800281046c08802608008dd021d0c800604b310000a024894001208008f901b5e88024080c6a1000ab080060a16b5d00000c802452b1ec00667c7a3000060801d350064ec800c8d1c74002a0818fd7000d08803e08075a10028ac800a09beae9000018809608127bb00017480a831b9cc00120499080078080e7e9002aa88048,
  0x373db400100801a2f0022ec8098138f2c017208008150800949001b79020008002a5824b488036600bfc0054080026904a0bc80607dc854000608134ef001eb8805a083474001e108748006c080138b0174a0809408046d500a2a88206064d44009a629628000c036de0000804a530004808058a900040080040802467019db8801e0800595012c9c805c0801c4b0b435c800c0aa6fc00a00800a8106daac80c00871ef10001d4801a0801a3f00a078800404161000ae345054001a0800e17080ea0805e08159c10000fc807410fde4003051829c005a0813b890009f8801608011e707ee0480681e3154002a08737c300002883fc080aef500302081682e531002a6244f7c000a08006df025770803646f644009c089f4ff000024800e0b28d000c4b067a8000c14ebf00002084a10b0001b48016093420004e0800a9709cd2c80120800017300de0802a,
  0x80017b187f80800c08001e74c0cf88122080bee70007b480460804429000798804a32f3bc001e038218000c1a653000540803ee10065488042093355500001481445f3d44002808002dd5e1664800e03c3b000100801ee30008d0809c0801421028cf880e40802ba9000cf083fe094046700001480220801d4b0010b08090080089b0028b080020800c0704b60480041a4cfc0062080191b1b11c0806008002b30230808028470a3000506b4c50001e0800751004d5480640802e250122c48018100004915bafc804e080055d133bc080c219069c00d0080064d04542c841662d7900090089570000c0806781004e8880120275cc004c086260500011480660220b002be059ab400440ec6bc002808258d9000744803e69d220016008021e9001da0807808002879cee508026080122b09fc6480640802be700276c8006073590001a0bf8ac001ec0a460004201e85c0090,
  0x15bb7800103ce208004e05697c0056552f4001a40801aa7000e1883064f6124000a08230f90003a8819a1afbb4021008027e30109dc80460831ee50001688030041d18001e1a811c0024080480700f86480060a86d8001408022a3000fa080220800593009324801e080109d0082e0803801a090000a101d3c00200800623018cc4803c01d3ec002e07a44800147c4c200016100001d96acbc807a082b319000100819008000fb08002830889e1003008005cf0061808072029dcc00320839cb90000b8804c083c9710005a081520808c8f00946c802e0806139007020803804231000a002dc30001e08004270a3b24802c0801247059374801c08004cf27c1748588080030500879c809c915c3c001e080067905eda0803201e46c0006080002f08000e5072831001c08001d308005f3011209008404d2b0001e265e6c0068082fb5500014c80605e7914000c060bec0046,
  0x800c89003d2480040c9ce4000c35f75400120811a250008a08014189208001c080560b0263408012080305b01cb548056080df5b00683081080823fc5000260801008001b7118bc0806008000c508000c75d9a810098080092f010df080101d0e50002408008ad00ec28800608032cb036114801e08026cb007260800208095e900abdc800aa05c1800620846b8500006481ec081e79300023c800a042fa8002a08005db13e0e4805405c04c0072080881f00316880240268b003e408b0b1b0000488182038dec0004080069dd5bc9480802100f4002e67ab80000c08001a520e068804a02ddc40076080245f0006d88078080103d135828803015db78004a081d9ab00055c816e08057af001ce8801c080032b0198f0800c0800a671c8b58800e0800aed1a0314800a0884a430000d880140801cb5014a80808a08005ad0e0dac8042c24c9800b8080badd000a98809208000fb1606f4804cd301dc0042080143b0021488008,
  0x800067066c748048036fbc000c58eebc00180bcf6c002e0800071035c5880123c3384002608235610001188066080b61b0001ac8016080ffd9000510800608001c90cb0ac800802cc8c007e0801e010009b880d6071ed402d605a120003808041e70018108012080c49d000b248006080690b0097c08018910130012c08134270032a8802e080092303f4a4812021120c01c2080047f01fcc88014080017b03709080600ae4d0003614f9fc003006b60c000a080005302a7b0800e0800f7f3e1b8c80360822159000ce8804c0801a7d0475b0801208006413c3b7c8014080026b08004a3008a4d0024104abc0082080049d285df8807e1a910c004403b2ac0060c0ff64016009009c001e0bad38002cce60000024082a4cf0000c880720804e3d00d6ac802408002cf0466f4879236c6c800840371e0001e080007f0800097039d65001c08005039db3b4807e08588850000308086,
  0x8003770a387880989c051800840800eb7001120800c080047f0bbfb880dc0256b0015e080d6a500232c812cdacd7c0600d9ca74000c08002a1167ec4801c085d03100003c800c0801b0505d0cc8012023af0001208b2699000024807a080097100773880281d53f800480800089080033b03ab1900060800a7540b48c8018082fb01000114801215f5b800080858459000038805408a25110000e080d00800281a06e0080200807d09010240801215d9ac000a0230280078089fabb0000788018080013343abf8805a081badb00054c80321d3050000a08873eb00006c805001b6c40046020310007801b3600104c08428007e08001613c1a548046080483100555081b081e130013209650f700000c85340801a89000c6c804a111ef000240848cfd0000c8803c0dae30001206145c000644eae00010200000541db4080621a257c000c3ec68c003a0806187002a908002,
  0x750a24030c081b1f3001de4816c0800fa70210cc819a139ea0001017a9c00018080fc61000150800c0811713002f2880389e19e800d608007b52f9394808c08002c50c94cc80e2080047f2ce20080320800c5f001f7c804057318c0014081c2830000ac8072780530000a04bc0c00200608ec0046949ad0008408005810dfb7880a827a998004e080465d00078c805440debc01161d99a80012080096b00256480280800ce3026d248014021eec00d20800a8b104b28820e034b9c042e08007090e9f908096085274006008000d3059a74800c14ef940052080a4c5002ad8803002a97800260800ddb031f24802824525c0026080009d2a1e408036080649f015e4480600809b6f001d0c80520806023000690800c85c308001208038d70195b4801248c0f0002a3568bc00440964fc00368a461800349f9d200056085305f00008c80ee,
  0x8000e3080014b010429008abe203c0024080b201000eac80420800e4b12d428800c081328f003690801a085779100002c8054084cac00243c4414005e7816b000060812a51000ef48098080250103613c803001f33c001014e74c003002ed34005008019a30dbc14801c080020b02ccf4813e0804f090235e0845c10612800680715580036101624000a082989d0004f880260803cdd00053c8052d3b1c804d40805bfd00138080140fcdb800180800259010f58800a051eac003208837a10000d080a208008ad00e6a4803015c62c003038dde4000a0807907000258801402b07000480800823120320800a028674006208002ef69ba688012080264b00068c80540812565000a7c8058274e6c001208000c70e18b880200800647050348803a406dc4003e08000d30e8d7880040819189000270801a080052700ce2c81261cfff0001201c52c01480800ed1008a0c80bc,
  0x800d3d0050088006081b2a70000bc8010128124001a080314b02cb7880160804c670053f480620801cf9009628800c01cb80000a080138701e5f4803008031030030fc8012859e48001e08012b9035d0c803c16b2ac000c080004789f2748020139d0c00106fc7bc0096080065b60093080481a31000098d9fcf000520801d950010bc8230081474f001ef483940806dc1004164826408045e3001dac80600803835043b24800c0800dab018d44800208023d5001c0080100802aeb011ca0802c080011b148bb88046080210d05ab9480840812d870001bc804201b5d0000e0801b73003ff4809603e338008a0801025001634803c0e11c400065adc1000181fb4a000061582ac000c080721900116c801208e6c89000038809c080146f0017e08396080bbb10012f480120800061151030803a08012d10de00c807408002812b57ac805a0800943031b80833c1ae28800761bfd8c004ecfa980000c,
  0x4e2094001408e41af00004c80840800edb00779c8036039e5001da06c26c01380802f4b003bec81cc080037103eae481d60800a13007418801e3f3ff4003a087f6850000a8800201bb5c001644c41800fc2fed70000808cbd4d00002080760801ad507a18480080803c4f0127cc80c008042d300132481bc0804855000ea4804008003f140f7948036020100003c0800aa90e05c8805c0803ec501b89080060802965006284801201bb60000a06d62c003c0800fa3015534803c03b7e400180948d9b00000c80a209a3773000018800863a34800700803577006d68801e0a935c00060802af10159f0804e77889c004208006d90158d080540801ac900d248802a18333c012e05567804440800dff003350834ed17dc401d488f3dc000c01ad4c0052080010708001df0ad851001e08000bf08001bb0252e5002a254b20005a0d36140024af5924003c082cb010000b48002,
  0xe3b1000048432b8000608000b50cb90480920801d63007828803c0801d2303dea0813808257710000b0810c08002dd0fd818818e08001df00a114800a080018509b7d880180f547800b60bf4ca90000048046ba51000008475730011408001a500eab880540811b670009a08042026bf400d801b96400d00800175012edc80120802d43018ee880840800cb9449fa08024afebe800681df878004e080032b00e72c836a3ffd9800300848211000048806005e0c803920892e1f000044800a08e140001e0815c130023f4802608010e7008d688054036e3000720827851000674804c08002ef18c35480140ba9db1000004801008001df21ba9c803e5dcb30004c08002a50800313013f0901b8081716d00023880a20801445181dd4803a080001d17abd0800e08003f100c4c4801c6a28f4001eb4ca80001e0805dad00279c8206aa3df8003485d6d0007a366f4c00460800115080025f03d7d10042,
  0x8018a701b0f08020080521f0102508094b0d5e8002603756400220803dc90005b881d601b52c00c6073a60001e081e44b000b14800a28be70001e2ed1cc000c021924006208032cf04d1f8802e08008270044dc80a2080170f000ac8805a0241bc018ec15ab8006a080040f080046900672d05420816d350007d0800a083e7ad00003c802086c12c000cd3d7dc00a8bf27bc0028080132700b754804e0800c5f0af2a88050c4fdd8003408005177464008024080097100307880660f353400440b9fe4001608001150e7978804e0800e2701a3ac802008010390543bc8040082db8d0002c481be080022d1cfca08190033cc00018c3efd0002c0804ed7006688809c08019db086480803a08e50c006262c8480040080479900670882224fcb6c03240825e1900009c80f60804bcb03ec10801808461cb00006080140285680018090118001e0800eed0046c4807e,
  0x15c414002409ab44100000c805a09568150000188008069aa800280800cf152eeb8800866b9f8001e0801a69002224801c0800617002f7c80920804177004ca080420801a87000dac80b8316e84002608005d1004d60814808000594f44308062194cd402583751dc0108080083f00349c84da080c301002a88809a04080c0038080d8670002fc801c064b3c003c5a423c001e089370f000018800286991400220809d01002280802408068870003d880420800599486ffc80480808d29000354800808030cb0276148046080044f03b8f880321b05e400a80d54cc005e5f959800445b08b00136080014b00bff48068195664004c080ed41004ca48066031b9000560a0edc003408178cd000b7c8536052330012602468c00be0800833008d4880029d736c002a080013d229bd0800a08281ab0001ec8014152a44002e218148003636906c001e,
  0x1d623000160803c8900054c803e24cc6800420800a616e995c80480807b01014464803a2ce3e00054080009d01ba38800602efa400140803a0301aaf48012080b8130015a0801862f450004208c2cc009c0bb30400540fbf3c003c0802029004c1c836a545340011a0806faf00165c818008039cd037d4c817c38b31c005e0315a800ba6b33f4010e0647e8001408008e90dece0802408003d10aee1880300800b470030f8802e0f5d9c00240865411000054808a08001f310ddc0806e082c159000124807608005290061f8800e0ae884001e0800493009b60801e93ef14000a0850f8f000030801a01cf3400280800cb9061ddc800e0807b190002b080120cd9ce9000004846c080046343521c831a080023900f38080d80be09000b260f87c00ba08017cb01aaa8801a08f837100001c801c01b024003c080183b16f35c8060095a9c100000c80360800a810198d88042,
  0x31a16000381ebdb0002808001c10800373045061020c08000a7080079d01f959003c42bbf0027a08b7ce30000848048080387d07065c8008085ae810001dc803c0881ab100003480342d3d2c004a08929a70000b8805a08007db03143c805e07e4680024079a7000300809f05008c108014083f6ef0005a8802e082d65b0002dc8002080017f03f72880400393d8001e2ab184010a08000e308002f9010109010c132c00023a0815c9500048c80660802ce30210c0805008000350590608004080ebd5000138801a08000130d30f4c01e0802a01001748801e0800aab00823c809a146208014a08027c501587c8284c50c54002a0821d910002a880640800139231180802c4976d8001e08087710151cc8054088bdc30000bc8010356814003601ad48002c292b200096182584006a027ae0010e0587340266080e63f00035880280f88c800140b78000016080049d057e648180080c3bf000eac8002,
  0x690c04002e081a2510003488036110b44006e192c7000420814ebb00125c804605e920000e08001850130fc80d20c496000220813753000114802008011ef00fdfc80120800fef002018800c5ba860003441dfa80060080018d041cb880921737ec004208112cf000af083780807151013ee082b246d0b40126d869b0001001e2700048080006b034800801e108ccc001808008c306a7dc8044096d2af00002c804817cb0c0022103e1800140800f7f005cf0802415228800100800ed501a568806e02ba840030081fca30000ac800a131958003c081e30d000ea0806666c9fc00546c132c0060080531d003804804a0c7f28001e08003374af02c80760801567005bb080200807f43000310805e08c5a400900800de72dde9c80120829ff500087080680801e890171a08058042870003e080033d0118ac805e53ce68018208095890038ec800a,
  0x610298005e08039a101b0b480660800047223da0802008001070d5a60804808017cb043430803c081ad43001318800a08551a7000174802cc75ff4001e1d8e5000b40813d9300018880c40800c5b0024c0805008142db000160866c1519e800e2081365b001524800e09bfdd3000008809c094d3e9000010802e081c62100030c801208069d3017370803e01a0a4000a0839a0000cb856480026030a0c004803edbc003a0b8c6800020820f0b0004f4805208016f900e3108030aa1c30001408000c70800617028a09002e0803e41008a548056080044300fd00803048f9a000ee0824ed5000294801e08005cf02eab880200801145002a288066a9e17c00580818467000b948020031594012a0c061802ae13339c0202121338016a0810b9b001ba4801031437c0012080016f0320408042080020943203c81525aeab8000a23bb54004e09e0e8003c080083322f830800e,
  0xc5d550001603e07c003c08eeb400120fa0c8000c08019a300a1d0800c0801fff0a8498800e080316d01157c8070080137b39a56c80900a533c00360e18d000780306000024453798001408007370021d0804609913e300002480120399600098022f30019e0802c6906221c80a6db568801fe0278640074087101700008c800c10ac2c001011d48c00180801241002bec80060800ceb270f30803c4f5318003208005575f942c80460801115036d6880aa0954ba700002c805216bcf004d00800b1b07d350801e1a3c3c000c05e544000602a350002a0eefc4000a40c4e8003c01f530002608045bb0071d480360801f01001bc8823e0801bc512330c8108080927d000d8c81384ae34400240800ddb05319c8054b1744c0018080028d02f154801408004bd0093f4802e080684b002628804401db90001e08009fd0f4e748066,
  0x3d28800048266e000260805d47004f9c804813007c00240ffaac000c55a5b4000a080025f0676b080080800107080035f0210810124081d6e700025880aa08000f1413444801e080040907154880fa44cc1c002006c1040076081202b000258808408000350dc38080120936fc07ac19948c000a0813b3d002f10800e0807eeb00329c8024080562f02c974802e0d1010001814430000542a0b28000202bcb4000c1c3384000a03e2f8001e0802359001f5c80600803b1b0074648014080283f00221c80040a3a36700000c803283fb78001c08005c9002760803603bc1c00c213fb1000460800b9b002d54805a2b7f70002c0802f290009f8816e080e85100034c808808001d351c42c848e0800d81755710813807e6a0002e0804eb300492c800e0801c3d00c89881921c8fbc004208021b5000dc08030080fb3f00026080640800a75016d888090087830b0001388044,
  0x800095086c40804e02f93400600820ec00aa0804e8500ce3081664f1d2400b6636778004608229790001bc80060800355be53c0801408001e7008368801c080085d003d20801e063ffc00480809e27009f24800e0812ed10006c8800a0800175080019108ba95404e080051b006a088032273754003a08028510cd7d0807a08f1bd3000044805808122350001a4801e080463d001b30803c62b5d8006e1af57c00162a94b0000608003710171e48048084b78b000294802a628920000609c084005a0818f2f00012080140803b390005388190573468002408013f3007dd08036080e6b70015b48048080d03d00245480443052540066080005319c580804608005090064148144080d265004c44806c0cab24001e080418017a080051500954c83fe4a32b800a6080064002c0ea7ac000c16c86400642a7674001450a7fc00be080012501fd40800e077f6c001e,
  0x203c88001a08004b108e214800a080a603001f50800801b2000076080038b0058d4807808007c92bfee48012080064904e000802a474d5c015804b194007c094efc003c9dc3ec05de301f100046088a47900003c800e0800e570025e8809699079c004627b0100006791ea40026081610b000db880520407f4003e0ef7c800580802c230abc488014080a457000aa0808a0801e2501ec4c802e08002f50053d080180800f290b1d8080360800f430afd9480740519a40042036e68001e08002cf03208482860800f6b0032a0801807cb900006080363b008f3480260800829007268802e0800d8b02a81c805a0800dff0041b8801e08049550087fc80560817ef90004608012a030240042360b4800d6080017b02e62c807a080268107ab48811a09389c001e179a68022e08210050000dc83600351ac003c085728700002c801c08013eb001e54804208058f90023b8800c,
  0x8011ef335f34801208004931a1558802004245800285caa38003801f9d800240aa4a000063f96ac0052232fb0001e073c8c002a586da0000e08d1f400409d66d400243dce24006e080132d01a660800408011ab00cf788038bf465800544094c0000604cb74002a0800b51001720807c08588d30001c8803004a1480098080817f001ca8808a083aadd0001b480940804091001af4801208003e5007d8880140be2b00136080cd63002f6480060800be19c4ba881f408011810092f0800609a8bad0000148084080161500124c803a1905780014179440059a56a6a4000a080004f06c3d880060d51ec004eba3f30005002629000460801c09000a5c802a080010d0dc7d0805c0801bef064eb880640800611008fd08012080030500558c806289f3980016080013701145480440800f9500181c80fc01ed84001602f370009c,
  0x9b42800a608002a100b4b4801808003df02b26c8060366b7c001e08027190353408036172c5c0018080fda90029648036092868001a6809bc001e082e3a300053880780800443019cb8806608006df00355c808e0804faf00df50803211eccc001008005e701428c803819505c000a08002e700b4a881044e4f6001d4080c5db004c488378081cb801b6083105d00005c800652f9d000100802d1f025530800c14a918008a08115f90017348026238e8800400801df9002e98800c0872f8f000060806e21887c003c999de4001e080099b08a910804e0800d3f0010fc806a0408600038080151109e3f0802806d0e0001e162b040018021684002a08000a35f00a08048081068b0019b080620cd47400160784e0004e01dc7c000c04eeac007407d7a4000a080acf1007c508054080fde5001038805c2045f006d60800fa70209dc824c,
  0x8051c1006ad080b23398c4002a080326f000be8804a15df640004d9c64400386a459400400801a3f04d3c480b00800dab00be4c80160800959c3ec40802a0926be300000c8006080013d080015d0e3be10054080071f1a40188080081480f0001188160bf0a780032081756d000344804618d098034a02952403d20683900006da17940082db33c0006608007c3026afc8008123f8c0006080064d0d418880820297cc00307135440078086ac2d0000548030084761d00012c805c0864baf00016c80ac08018fd10ac6480060800d13001158806c0800c31028fb08054551cb8000c08000ad04c8f08006415f140008a05634006a08000e502040080b442b0e8004e1801a4001a082f7b3000058800405db40000c0c4b78002688db1c000c08015cd024db480060ef4e8000a0800277a39b84802c0c5dd4003c0801349002b3c816cbe90d40362,
  0x8091990081e480420800dc70025808050081d49b0000a0801e548bac002208036e904f0e080240800dab07c7b8800c08005779a20008024022ff800ba21a53c01fa08000f101793080286252000066080006504d2bc807e080314b0098e880aa76acec029e0801d41022938806e06e1dc0004084eea1000084805c08024d700217481120800c7757577881144107c0001a8d250c003c55517c002a129dc000820801343000f8480620800295011be880ae15f1340010bae2440026080003d05ae908016080073700fa8c802607a60801da0562f401fc01de5c003c0818f370010a4802a08005e700c840800c0815bab000198801a19e22c001601ec18008002d2a801fe080503f00341c83ba0f93b800f6080a86d002a1c803424c57c000608009f7033dc8800e0fe1bc00100d92cc001a2a6e6800040800371016c80802a0ed684000e,
  0x3d2bc400b408064270088a4801e023118002a0801a2d1b70d48062080017f0ca58080640800c6d760ea8802a7d90dc005c0da024000a0201a8004409c0393000010804608003c700663c80de020988074a0801edd005514803614f32800081eaef8001c080002f0d7280806e0edae40012080016f0800377032181001e0806c6500214c802808025cf015b7c800e092a819000038804203517c0042080006d362d708040028710000208154d500067c80043ce5d4005408004eb07845c8032026f3800340834b650000f0804a0804fa900047c805a082b907000458800626b22c003c0802f7d001c0c8012080d28b00392080163c5d0c0026080de83003ba881141100c00040080854f00d74082ae080035945fe24806c0bc873b00000484da0801aff0029d88006ccc0040012081027900422880480801ea10079b8805a0812e0b001a54801602d04800960616ec0002084ad80082,
  0x8003a104b640802204971c005673d890000a18036c003608017b9001710808008002d70800493011091003c1ae358052e080266f01a41c83ae1304200016c75144006e080023b00b9088102110abc0036080095f0030c880280737e800060800c5f18c32480fc08006550037bc8006080221b002448800e43a89c001c2cbdac0048bcd9fc001209aec0000c047bc80020081012f0040b8804052dda8000c080007f6e0190802c080a18d0017f8802e080013d19689c8020091e7d70000348034c8fb5c006c1b5ff4000608000891dcd308018080312d003c6080968347140272b0017004e6080a8c7001e4c810e02a5c80030080042d004a3880340802beb08e020800c0860580014a57460006408001bb13cb48801241313c007407ec2c0022080b6e30014e8800c08008e101263080428e704c001460c50c00580803a1f0085a4800c,
  0x1f16b8000208012291206ec8064080022d5cf3dc8206080167506082081ba37b93c000e0801f1b002ed0803c080015d080050b00ff89000608005bf037924801608416ed000120801e0cf00c02e4110e3c01d89077f4003c105abc00386466e4001c103eb4000203d5b80034020d6001ce09f7a8300000c803208027c101ffa080101ff6800002081c79f00040c800a0808341008d78801e080655300d68c803e0800bdd0578b080180800e9b04a9808028088600500003080020392ec009612b6000034aec07800380809bcf0001a8811e0f72cc001a080673f00048887300800757087348802605d47c000603a400006c01ef08001e080c433000bfc801c0807ded000294802c0800a7b00a10c80460801583008a9080a8080df4b00288080080800de527d67080540800f5b0035f88046080029508757c80b062f354001608006490117908030036330007a02dbbc004e,
  0x18213c00440775240036080bae300098080400800859b8e900811ca503c800d8680398005e01c4c4010e0800065080009776cbc105ac0fe328003807f648007269190c002208016390051f08020251ed000040801f51006af880140198e0000a080085f00a734800801cabc002e0819dff0007e08018252d5000300801a21000870802c082556d00015880605109c800a208003b318e20c803c080508301badc802808313b50002c4801a6f0f8800460800283022d648002a94228003c110f30007c2fdb88003008000fb1b92b8807408052c7002ab083c60801bbf0983ec806408024bb004be482900807a2d00d82c80648a393c006608003ad3b42e8808c080079f1593508060087cc8500007081bc080159106e8888042062d940004046b6c00423776b8002a080477d01f374802a08005a702baa080120803e29000bf4804a080b32d000508807c0800f4d011d30803c,
  0xf9efc007215c5d801260b0534000c54469c06720800db701f270800a08002d75411f4801ea602c0006e08012bf002cec801c080131900645c800204c5b8003a0808885005f4c811a0801f9d000f008008081b9eb0000b0804008002a14598d0804eaba4dc001e080c18d000258801e1f5054000c02130c00b008017ff01aeac801002f31c00740850ef70000648016080007108bd10806c071fe8005c0f9fa0005a33c1fc0078081819900047c803c08043a90025348046a2d188000c6193e0037e1c847403de0807321011a788174d1ed40002608006c500334c80220800bc300d650803e0802fdd02d64c801c2fc7b4003208003292d9f988012080018508001fd010b1d001e03e4b800820816c2d00099c800e24cba8002e080e4e900021c80a208003d7006468801a13b764000c08001c9010964806c477fa40040080003d08001df16c32d00bc0814c110001048034,
  0x80317f004d0483a408c0e40004080040900bd54802a0800ae500f61880140800259203aa0805210ea5c00380c49ac70000048036ccd520005881e0700012050ea4002418111c0054050b74002c11aa2400580e649c002a08000fb08d9c0806608048590025148050080035b00799c8006080a469004bc88036a755ec00040801d1b00ed9c80d208015650c82b08042050694000e98573001f8c8e0a00352080206300d3ec80ce0806d93003c2082f80803ed702f7908104a66ee800340800581013b00800c076f0800020800139032f2c800a0807735009930802608361d900004c802e0800161aae4b880a2080766f00eb8c80629018a000360801517000b5c802a087bd1b0000208046368d8400120217b000120801d750e8d64801e7ca790000c1cd0580026174544000a57b1d800860802e0d00090480122a3b4801960803d910393cc8020,
  0x80a3e700dc38803608000d306a56c831e0801cf900ac80803c4782180002023f84006c0802b6900161c80300801d23000f4c8042080001f08002e716d999000603dd9c004e08014e7001420804c01a6b8001408a0027000020803c01ec280046710814029c0809bbd0008b48196080008308000df02632900140890f000340801f67047fb88084089160007a020af40060080051100dfac808a08035990049188016960744005a3dfe780386080013d04d61480dc0c2454001a8da4c0000c08027d10496d8800a0800d1f0017ac801803cf9c001e080b309000e28800e080142f00252480100800f6b269b8c80420800925023d48803652f53c00120394f8003004fd58003208a9741000064807008100a30058a4805a01da0000a8080016f00c3f0803e334c3c00a2d81370001c08004cf02dfd88056681bec004808003a108003d7012b25006602221000f6082043d0004cc834c,
  0x20c40003208005fb2fb364800608005ab02d73080040360a8009c1963b00066080037121ef4c80660f5808000808000e308001a50256b9010e8a9934003a081002d00016880366a569c002408029d5006fcc80c2080c01300a7e08004b4a7e8000c080302901d100804a08060f50002cc8064ca98b400060802be7013308804808fa3c3000018800646b954000e046b20000c1972e80036080eaad000284809a0cd9c8006e08022f707318480be080296500a770809673f77c0042080469d006a208038080efc500239080286962a0006c46528801e21665bc00101abb0c0002058ba000944032d800780800ab515f6a881b2082f3400be07d83801b2080062f055954801601cae80032060c340030083010900034c803c08094b500028c8078085214700004c80a0a73934010e0800cb5019590800ed64224002e037ba80078,
  0x8002d70393548020083e3c0004080141b012a44801a08002a500714880124631a4000a10b0c00084080377f0434b8804415e530005408077ef000878806008c450b000038800417f04000240800b1501be88804a08033c107e904806a0b22900038ba9ca0036a080015b292ecc838a0800529d99fc8808c08025970a77e0802e080ed55000f3c80440811ef3000674804230899800043bedd00042080010d619e0c8038081556f000104801e447a0000220535a4001401b1cc003010a884002e08081050003188014082d91d0003d080062640c400c40800061341034800208054370005388096082c0bd000344802e5e45b0003e090c7bf00001480f008002a1011314800a0806e29001860804a08000713fd804802e5e1550000c213948003c20a960002608002697968dc808a08011d1001340877a080042d0a8bfc808e0800c1100135080300800a7b0c303080300822300018,
  0x8034c9004bc080140801bf70039e8800c08009f71f45008018172850001c1aa0d80002609224007e080160701d998801c0d0320005408089db0026b8803089a828003208000c5311b048126080035b0101788478080d60f001bd881ee1f8d0400f00800257021c2c80168004f0001e02ce14001e08005d1080062b004a2900560644740070b1108c0074080060d0b1464800cd8a2ac0030080222501724c802e0800359010a708054080002b08000c5086e69001e080017b1debfc800208000fb68bb688028080135d0070f880184358b800240d21e0006601ee340008087d00b0000dc805a084bc010000508016080074f0039cc80d808035bf012f548054080326b0033b48008019e7400e8041a0c00065b4220006e08240fd000454800c08000e90157fc8570080173321d5ec80520e8db801040806593020ce0813608008cb5f7a5c81324294b00008080006d080018506ce01000a13620c003c,
  0x8010e70380948050080025f00e5848330082b883000adc8390cb51a4001e91ecb00070127fb000080804561000700801e03ee4c016808001d302516c80b40368fc000a08033a1001c08803e0803d3700e684804c0807a11001af4800c05799c0066080a63d002e80804408242b3000298807e0199dc001653ee900014addb08003a0802c930022bc80060808c39000228801e08002c5091614801805a1bc002a085cc8000e4181d40010089e3a100003c80300800de703c174800c08003d1020724803c08009431264d4800e08010f3079460800a0801b590061d480721199b8000c0863f050000f0808a0bfe440036b8f7d000b4082850d000288811a080472f009e94832a99afe00030085440007e1ac4fc00320808365000260809c03b668009006fdb802400807edf000b38801e0800d8d1e824c80882afe0400ea08015910067c880120accd40042,
  0x8002a50efa3080300800c0b4957b0800c080884300721880560800b93024c5c803a08c7b650000188110ba263801b0047bd8004c087ee5900012080182380b0001208d09bd00003c801e08000f1080029301d011005c08016c30dbc28805202d59400120800e1d00777080380802f7d005a20803c080205f008c9880e2472c2c000e10563800346322200002083871d00040480846dac840022031c50003608014b7019344801e45ffa800508f7128007608021f50aa6f481bc0802beb00b22c803683299805b40801f39148450800408008f500b11880e483928000020807d1d00031c8028081013b00042c8048aadf9c002c08009e304a5ac80480809f2f00323c80660ee718000c1061f000b29e92a400d40717c40012cc5c600016a84f14006808b8eb500003480060a54e9300000880a6080078d00cbac80c007e7bc00140800f95001e5c803c02e3040070,
  0x83392900006c809008010a32d1854803008009352387dc8012080ac93008f58807e09a17c00da0c98a8005a0804a03001c7c80160800dab01e49880900800089080021d021979016e080009726001c80ce08002d703101080a80263c000a265afa4003c0802ce9000b2c80b8080913d0047c485b403a6540078022e4c004060a5fc002a080203300d3688002080e6150008bc802402aa64004c08204eb0007d48038083aa4004608041f3000ac8800c080009705da50804208421270000fc802a080158325636881f408005990034d080040800053838e18c06c02c91000f20805c7700151c805e08022e50014d080e60458cc00163f13f800200d88c8001260b60c00280800257682464801832859c004a1463c0000c0700a8003a0a88fad00000c8048080026901c1c4820c01a6ec0402d0d798001804ad68000608005d5003584802a080049d015e98801c023dc00018,
  0x675dc004282a7b8003408001a5061080803602a7a40018187254004a096906f00001080100802c8700255080060802f57003cfc803008091c10111b4806224e000003a09687c010a0800d1f002bd88022811fec0060080e53700018c803ca489140014081f27900010c80280f8a9c0014310ef400a0080249b00a20c829003ad2c003a04135800de2cf1b40096080006d0800071436f21003ed7ac740058080236b0074f4842e0806bff00a1688022160d940120086a77100009c8012075d500026084a84005a080010109aa908042090335500001c8004080265901e5c4801a08007f7783cd0802808002f9050e208068080136d000e50800a07c7c400021a5b08000c3726e00088390b10007e0795e40006088c6570000788086083e31b0001e482ee1f4da0016627c9fc000603db18003808031db007bc88028080001d080002b16bb590036,
  0x80398b04490080603235c000341d0e0800a2080222500ea0c8018080003b04479c805a08043e1000630804a0822951000ee4807608000490485d08044080d9450008188060080bff300056880040829299000120802008004452789e08054080b9d1003038812c08002090800407011ae1004608003f50541ec8030058794001a080a00100068086c614cffc006003295c0016080011b099b88804a13177c002e0800e2f0551b8804a08029470015ac80400808c470037ec802a1c9710007808001cd08001df013ec1002a080013d041c648006080048b185be080140805cc30006e8800abb7e7400060712f800541841d0005a0807ce50002c480240800959001e24810e080b11f0063a8804e282f240062caded800363c929c007c3dbad40038081b9c1000a9c801810e6bc014208005d50d2e10832c0800727017708831e08006c523e72c8022084dfed000048800e0801afb0014d4808e0295e0003209430b30000148048,
  0x124c4800280801a21002088806c02c970019a01ccb40234080273500086c809c0805d1900986c80b4081ad4900008c8004080018d08001e7017e75004e0800eb10d1370806e138754002e08aa3210000a880180ac518005c081186d0048b0811e0817ae50000b480da065b6002e80805639000c1080280803a5b0057008002080055d005b9c805e080035f1956c0800c0799c8002006710802f41b5c00000635f5e4000a08067510209a080080800fd301eb5080a0080aee30016b081028b185c002a03eb0800600801bd7008d48802a0e7cfc0012033300002a0824d610001a4803008043a900a4ac800c088c6ed00003c8026080903b003218802a0800aab50f3d4802a30e5c00064080026508008710068e9003c080b885000c00803c4fc848033e08540ad00016c801c080311900af8c8018080063d01203c802602984802b80396080034081d8001520e90ec01602e5144000e,
  0x8002a1029d44802e08000fb03be808024080008b0225d8801e083f6250001a48014080155f002d14814a038540000a080010101a004800e0823da10000d080d2085f6a5000074819e0803feb006a70825c0801bd1004ae8800666228c00740ce5ac006a1ce5d0001e08001e731c824800c0829c290001bc80aa2b7a680046080ea85002d6c81e20aacc8002208071590060fc8002080051505f8708046c83cdc00c208033f1035420802e08001df07a1fc8002080092504db00801c080826100ac088020080249b037838806c080050908165082aa04271400b0080a8fd0002248016100028101905080e40801741089178808472ba000008225ad0004808010514c95a08004080095f535248805a0cd95c002608003d7176a58801e0801c4b0ca80481060805d41007650809008027170035d0828403380800480800293230138808a0ac1bc009609f9f6f0000088094030750000e01ef740036082a3a90006988018,
  0x80871f0027f0807e05361c002408019cf003dbc8042089d6bd000078800c33519000960801a870054fc808a07fad0005416b918001e07b30c001801d27400062180d0001e099b7e1000024800e08064f100dfd88010080f9a3000228803c080055d0180c0804a089c11f00001c810608029470050a0800208afb89000094804608000b511f61080069b225400140ed41c00340800047080050b0a0f8d00084d4184011aa354d000400918f004b8255f400118080031d0074d0801a08021e502d13c804c080021d007fd480145b505c004c08008cb002724808a053eb00014719068005e1d38bc001a0801625001228804c0800e7101b24080540800fbb07b768804a080094f00275c80a208059b3003740800a0a57a40176083eba3000040803408001611b8f28806e080b8b7007ef480361000053080008b05e7b1003c136cb8000a086b8490000248044080051b3a8fec80ac6719dc00a4,
  0x98143f00000c801a080042d0fd58080040716e8001208017b900648c8096100002538dfd8811c08001bb53ecd08022080018d08002f503471d007e10fdd0008001d710006a08074a70005c4817c08002b3124294842a080050300bf1081080800f0d001f80805008010c905a260801801ef10006c080080500a6b8808e08177b500015c801a4ddea800a214c33c004008011e743e2f4802c04459400040804fd90002c48008035fd4004e272b88006a0801dd700a344803008005bf022c5c801e136878000c08020b107293080300849a87000030806c08001330bfbf88062080017f028dbc80d60803c4f068658801a08045f5000b3c800c221564001e08020ff06e50080160518dc00120800a6123ea108002080009d080049302a825000a2e9638001e0bf1240062080399b0139e8806608033cb00084480b4089ccc1000034812008005650116d4816249fd20031e66c5d4008a23389002460835e87000194800a,
  0x8007c3041618801272b9b400de01b14800480d8a880012080abfb000244800a080007108003a9066211003608010c9001f5c800e08d501d0000588036019bd400120801a690012988030075628000cad67e000361d7404005e0802681000eb88072080976f000d7482360801ef700684881082370b8001c0dc320001808015f70370b080363dc92c006608007eb0245b880e0146a88017a080973900e7448016064248042c0a608000060801faf0026dc805c0ce8c40046080010708001b100e5b1001e08000d39513fc80080c068c00220807d450007208038060490000a01b4d4002a01e618001403a660009a08094690008f4801404a85402da086ebdf00009080860ed8cc02640801bd10d0dcc806c0812eed0013048016221d48008c08123370006e08036081b2ed0003bc804608a4c8003008004634e6ac880f803f598003481dd10001e,
  0x8006d300b0c0801c080001f284a48800208017f50064ac800a0805b970004508140080f121001010800402572800743bef000018035050005a03a75c0006083283d0000d0806023f7d00298c83ee000aa1354cc01d402da7c019808027af003e4480460808a5f000f78801e2dd41c00360800e170264c0800e57692c001602e6f800a404c1b00028696ba000920bd22c004070a2a4006008032ad00297c8102467bf8002a080276b006d7480fe06b8a8000608060df000dfc801647c49000080800043050aa080340800cb3006b88804e080230b0396fc8002081e77f0008a8806c08021c701ae008040080031d00f4808104080127d1f473881480800c950099a8814ac76a7c001e080038f028f3884f8080c1ff0002888042080089b00c33c8020082538b000544801e092f98017e0814140042080008308006530255a90090083a487000678802608007e107c3dc8012,
  0x80014b01d5d88078080010d08001e7077b7900fa081fba700021c801e080d0c100052880da0479fc00880801763004194819a087a6000782e1ed0003a080ee6700057c804e059e20021c0800139010d8880bc08016d300ba108004075048000c080044955da30802c0804283043c58804602730c00140c59bc005408013452e2a6c8012033a18000408c070013a01b994005201c368001861f15800bc080328d027e90815418790800aa0e7e8400f6080170900207881680a18580186081dff30002148022047da800200800b893739d8801c093ff00024080de3b0015d88054022a4004ac3fc998002e81d02c00423cfd98001408214970003208028080008335a750802a080595d00039c802a0801cb702b6f880420d2d5c0020085a09500016c80660866469000058808801ef78002a069e1c005a100006b2496c081f4279418000c,
  0x8098830004688008080221b00afb8800ac2cbec00ec0800815046f3480060db850004e088b2c003a431160003c01df8800c0044b08022e04502400260801e01002b0081e0abfc40000c08003b9089fa8801608022b70f91ec806e080ce7b003ee0803008002f5006a408016080a7650001ec803808020b915a664807008001f300acbc822405ce3c00282a5d0c00a44a9d9400660a454e900000880a6052ddc02780810f5b0048348016682530002c080011b3dc3e880c4023310000608040f90008ac80660806e17002dd8802a35c97c0024297c3c008a087b637000048802c03a510006c0873673000118801208523a300003480601139440028217704009e13c1180064080020b023760817003958000120800e7504cb1480a00f974400200800139045cf481300acca4007825a21401220b5a780184081154f0015c08044,
  0x15e258005e0286bc0050080766f009d0c80a808001fd02230c801ea866b0004e08011e7014c6c8058080429d0050c4800608000fb062a1880327c8d6c01a865370c0272080013d02f7a082b8d513d00094068388004a08e2c19000034800c34bb84000a08009eb14b8488038080800f000208801c080082303906080840276780030080014bc13218801e0801633004b548084683db4000c0b141401f209d1e8005a16f8b4001806abb4001e080004342c558802c37a540005e7637c400200800da307064c802808000c50dd4cc801a3000005cbc9c0c06615796400280254dc00261d7658004e01fc9c00060801db700d6f08276071aa400d208021dd00c0a0816e08000a305fa8c803a080025101c230803662916c01ce1a51e80086081952b000c4c812408000b30800199051d7500cc02da440044080691700347c8070056d84001e,
  0x80340f004268802805a7f800d231eb4c005008f7ad7000014804608005951c7208836008021c10021d88162181fd4007e08095b1009828801408009775e348080040801b73001b18802008023a706efc8804e093188500001c807208001a30800359008709002a080141b000db480900800eb900181c800a455af0003c0803ba5003648809208001cd016694804045b364003808bc351000074807801e58401440801f9902e1a480100808bd5000b9480323f57f8001e0801e070ff34c806408001990a34c4809eb905e80078080008b022318801c0801c3d001a4080441ae738002a0802c93008624812001f174000c274c640028080009702a15c804e080008b08002f9026b2100d20d5894033e0800a6300b600817e08f54c700003c80d20aafa0000e0801387036e74800a03399000e008add8300007080ac9c010800b4080316100267080020b0ca400520805701001b78806c080929900ff30802a4eeb8c0092,
  0x272cb4004603e430000234231c00a229ef480064ced4800006a2813c0014177cdc007821dae4000cb1cc04003c0238fc00580807bfd00f594800202a6e800480806d3900050880663594740018080109302c23c8048080385f024cd4803c08044a100ee0c80820801231007f80803e78ceb4020802d7d400f01b38f4037a08003d70304a0802a08528350000c48004102c6c0042af9bc0000e56102c000a080016f04f6b0803828aea0002470b2c800180804b590004288004101a6000787fb6f00006086154003208027d10031c0804001f5c002aec0c41c0006080067f4cec0880a008000350eb938803202a6d4000c047adc00060801dc502cf508070080266906801080aa03c26c00280801525074d9c802ad0f008005c0801c33036280802e055d340026aaf7e80048,
  0x800d2d02dd58803408001612916c0808632bb8c011e08d31f50000788212080201102d94c804008034d300054c801e08075d9002cb88006080049d00bf048008361f9400700802a130295a4806e07a6c005020809e5100348c8008081a0fb001234804e0f427000a6253d4c0008104c2c00520801279002730801e0802395003594803c09dd75700000c80140a8784006a25eea00030080072724ee80807408014d504d858800a0885feb00002480260803dc9005698804e08000d3080036d09112d00340800be9055fec800209e81000401c56900074036d280088080b2bd00340880140800cbb096190803a080673700276c807e3bee60000804ba9000580800edb001fe08026080a5970005cc82682024640150080181d001f2c802c083de670000ac80ba0680d8001c0afda00096082028100008480ba0804a5700060080ae082712100017482fc03e1bc0070080008b02b0ec810208031c7001d288056,
  0x51aa4002008c711d0000448070667374000e59f500002208003a915c24c80246c6954004a0802507015920801e08130cf003d6c80069c69e8001e085876300002c8024241fc4001208070bb0003b080481b496000060800dff3a53a48028264c24002c165b24005408277d9000a6c80ca08006cd0345308018080003b080003d0a65c1009c0806fcb014f2880083b07f800180884c2b0000b8800602cb0c0006abd1900028080be750038a0801a2ccfcc00587f82ac00f0076e8404a61d7c1001a868f40000120628a4000204ed58002408059ff001a30801602b1c40002080029354cfa080120800dc70290a4807808033a301e2bc801819db7c0054080587300028480340813f6100137480140812e39002134805e3c652800385a7e68006408001750ebd7081561091dc0078085693b0000548002080205f001430800a08b788f000024804a,
  0x80151701c6ec801e08000df018d808086084bb210000bc8012081a957001bb082680800ddb1117808072080010f5f40e4808405523c005a080107b082020800e08009491a407c80420800abd01ec40805a0290d400420c06e8001e3950bc000c08013d5022d0c800624c008009a1a1f54000c0b754c009c0807b0100353480360801ab9008328805a17ed0403500c40340006991a7800223fe8bc00020801d53001210804c08296db000078800e0e27a4001213c8b800600801795002068807c0804efb015480814cd5db68000681be9c0004d585d400422fde10013402fa88002a30677c0016151668003c0800427007590810ec1e324005614dc9800d6d272cc00b00800b7b4fba2480ac0ce7fc0008a18ec400a20800a31003430807c03bdd804b6133ddc012271a098001601f5fc0030,
  0x82d4bb00042480520800a13002fb8806208835ed000104805e08c9691000048804a03af6c00240800f670012c4805a08012d1001288800a080014b015cb48024080059f059b8c8012080028103eef8800208146c500355c802a02ed800006080103f00250c80060802da1000d18804e081d59f0003c4800c08a6340024080243d122f14853408073c10005e481860804c7f033368800c0800bf5019a2080820800c95004014801a08025d9001c488028080102b03c8e8807a0800b47037234804c08002d71fca64802c578504001cb40654008a1529e8002c0808a6d002810800c08242b70000b88010080020b081b2880780216d8001408001b7785c808004080006d3c9708804a3f457400340801c2700317480020807207003e78803008191110001b880a008308cb0007f8805437bcf0000608140f300047480c292a0a00022080006d080069d024925005a0809c110004c880a2054f2404a00225d4015a0813427000870800808009858c9b608052,
  0x80151101a8808030080580f000ea0801a0822e6500016c80220654a800f208200dd0001248012082f5a50000e0801c0800c2f12649880c008001f30ba6188056204c7401da01d578004e0a675c00c601fa6000060516740004031cec001a0f0db8059408002a5006eb080e40800ae7044ae8801603efc4005a080152500883880840802a1d0177c0802c1561a80022c0870c0008080c8dd0077ec80d66bb428002408006d91d42a0803c08010bb45544880720804639008a54803c08017950027548024237594001e0807385003a988002332f54001e098528006a080134f001a94801e02530800c008005e704a5388008266fc8007c1f227000260255bc001208001eb0a2700806008297e500094080360802f0b00de5c81b408048e5016cd481860abc60010e07680c0056080362300764881cc0800067080032b044701026a81e34c010e034dd00002,
  0x80041b008160800c080d7a700157880260d6aec001c08ed2e3000054801e080007108003fb033619006008000a7880008805632161c007808017270046b48018080db17002d44809604ce700072b9a1b4000a0810963003678801a0800209098384806008465b500024480c00800dfd0030bc81f208000492b71408142080019903e1e480c0102d8c013a07c598007e1bf974011208016970f00d8828a0800dab001754803c083eabb00043c81185010e4001a9a3f8800420939f400340802d710020f4801208003ad0b23688020a06a380028d2bf28001208ba96500003c808608001bb014c4880040800685025aa0803608004a308b20c803208002f9004c308102080010700e02480b20802b6900310882940800527011b8084280803a030005b0804604652400267fbae800040800d850018f08042080e71700021c8066080078d328800803e0803d73000874803003ddd4001e28ae78002841fe08000c,
  0x806c3500074082921f1e44012212c12800160800409006fe4801208e855f0000188006bd966c005c01b79c00e8019a94007408040f905913481060805e7300a500805c5459a8006a0b2e3c00ce080541300d268803c080059f0033a0800415b9e800b0032a6800100800067489c488050080383500048880d607b114016e080001f268d1080481e3ae0000ca49328000e08002e7080062b00847d006608017c9043ee080a2081636100104c83f003bb64003c39bfd40016080108718c52880608c7c480032080128f00130c801008055a900132c801813800c00380803dbb0014cc80b4038c240004080033bdad9e4801808003d103efac80420818ceb000810803c0841c8001a080135704a9ec801245d180009c0ba5d80406a5beec000608514f10000308042080020900c9cc80660800097229860800208632ff00022c805808d03c036608003e50118208120,
  0x866bf500009c819a037318008e0800043080024105537500380825f33000974805e0337e0006008001cf034620803c08003df02d528800c1bf39000080815daf001cc0802a2160f4004c0808233000804804808002ab07982480b408002f9010914809e080560b000ca083fc027b0801ec080359b001130805208000b3026004802601afe000166fa80c00d20209d0003217422c001208025cf0015b8802825c5d8000ca5e820001208002230112ec80502832640016080005304b1b0809608015d700570c81520800101080013d027561003008005810838008004081bb800300805551018ee88054080061701719080080800d2d01562080660802bf900ca24804c0802f6f004c2c8020080187f0029e480100800347026e8c800c03609c0048082197d000f8480561bfb38012410000610d638082dc08004ff002ce880ba38997c001808b21f300002480309bc10c00082d2a7c0006082cb070001e880b4,
  0x81779d00053c801e08062dd013b50805a024a5400720802e19042898805890e718018608009c70672cc802008022e109023c80062140d00004079c68003c1e53d00008080148d034180801e02b90c001c080025106741c805a080094d4bfac882ba0807b2b00b9a4804608065c5000288809c08000651fa6a0800823e07000820800f170072b481d4080147101046482347384ec0068767abc005e08724e7000030803212a60c0048080302900287c805401bca40066080072706c278803a02e2b40194b07c7400d008002e708008050053ad00020801b051e6ff8800c08003d10773f08010080864d0004b080d408017f301bb38824407b9600008484bd0006c0805e070029c880060ae244000401f52400020823c510000a080ac080083308c59880ce14579c013c08172bb0007d4804e69cd6801e2080e951000e3c804e3a23f8004201f3e40082080088306dd7080ea,
  0x800c91029c4c8032082d5d50003b0806008004a3948d1081a8810e40013408020fb10bd18802abe815401f8a8b7dc001008002e702abc4804e080a5c5006228809c08007db009960800c080001f088f6880180804faf00de188096080010705790c8056080018d017480800c16ffd8000a082b14b00006c804e08005ad003b88803c08000e508000e96b814100501db9600018092930013e081641b0027a4805808001852b2b04808c0832bc3000424803404593c0032081460000a08004b100543c80260802b4f00730080ac080b8a5000c48806c0800ec3001770808a080416b002f7c803e07e2c000a802a2f0022c0803ed703c4f8817c0800b6f064ae080220803635022b5480200803c43028334804002f694001e0800283009360802406baa8003c08003d7530ca0803202083c0028019dac0014093fc9900001480b2080258d00972080b408071fb000a08815e9037b40034a34f9401ca338140002a,
  0x8009d901ae98804201b5dc002a080007f0648c08012080026b37d0c4801809856ad00000c800c04926c000e080004708005030385e90034081997f000ff0805c08005c9c87f688186102b8c003a08008696cdd88802aaf97c4000825194400360815703000b388022040374009008001e7371a9c807a1c7b10003a0800107034f2c8062381d78001c7eac80005a0802e3301637480060309c00018bc7cf000b64539f40082560d6002e808003ad006e7080240802f7507e6a880e6162ac4005208001cf1248d880980801bbf01db58813060b0280234172f200132080e4f50018b480027ca858000c7d3aa0001c8efe18001409d6c000300800b0303f260801e080116300e144802e08063ef0008b8801a7d6dc4000c01c9dc0012083d88004e080da7d0003a4800a080217d0014888098085c7b9000028803008024b50d5b6883a6435fcc000c,
  0x8003b39cff7080c604715c00340815fd300240c80241d8ddc002008007f7003cec801004a70c006008054f700039c80300806b2700117c8032047ab00010080028d131c1080240803e0900067880240800bc3026520806808017bf027a30800a0fd4dc005426a48c001a080074f0540a080d008013ff190380821c133368059c5c3830001809bce00030033b8000ee080268f098a84800e149368002808008efc4342880242a6210005608000650800463055a5d001e08195d10003f880901136c8001808008c316f258804211176c006a267a20007808088850023708050080157f0053b08012cdd9a4001e0805c050016f0803408000c50a15988006080586f0022ec80142248f40004082fe55000444809c080398300585c803c4c48d400080adc6c005403496c01061ba21801a002c218003c13c9a00486080063d14892481c8080085f01fa148076,
  0x85580b0001448038080042503299c80121e8e600010080049d00ab00805a0800295005874804e0e60d00026129544007008472a300005480d801b6cc023a1eeb20016a0fc01c001850bf6403780802b8d001db4800a080346d0185e8804e08002590173f48050063bb40004510f84003c113e14008630ee300088080006508004fd087d81005a0800e9520f3ac8006080002bace540800201c39c003c02491c000605c5e80048080015b0d356880e8ae4c980014acc55000060802c59019f1c8034080acf10001a4804a0abb78008808001a303ce88801e0801a11042a2c80182cbaf40062080170f0213f8804c65d030002a0800eed0e71bc811602a65000700509100158023d40028801b190003a9e5aac004a0801369007ee8807c080202d001170802a0995ac0104080164f001c8480b404e6c400d2080529d00156880cc,
  0x80049305d3c4802a0802d6100551880ba07745c00ca0800ce30011a080f22570a40418032f7c004e08194e30004b0800808019b506476080060462ec01da12ed20004608002590800955006595000603b50800240639c000180eb83000540233b8002a080cdf700189c802008001eb0179ec800a158dc0004408004b1008db8805a0800751002c2481c64eb898005607d5b400401b14c4002608000e31c300080240801073002de880160a422c003eda54f00076080137b001e3c801211a60000c8080183507987080ba08b1ab100001c84020958dfb000028805e080048b7dca84804a02f09800a00801ec10045488084080e8690005a080de0800b8d01aed48006080006b02ce6880740923b930000108018059a800046081e9bb000b34800c0802867000bf482e40801e07055a8c801802d184000408112a9002b14805008000a735df4c80400869b0b000174801a054368006a,
  0x959eb0000208d356700005c80100804dcf003e1c80020808f53001ac8800a0583740002942c10001e09c9bc007896bffc003a308610008a080e6830001a4800e804a40005a0833a2500004c80580804b49004af48078080d96d006a1480145d34240012199e2000040b2c08002608000e5010c4c8034bc922c001e09d28e3000018805608001518e2e5c801e08000470800059062d4100e4070298002eba186c0030080015d0606cc80ec0803b1b0032a480060886101000068812a08380e100006c81040800af1aab57480dc74804403980824209001154803008005a700cd6480040802bcd009a5c804e080034708003b3005a91001a08004a901abdc80280866581000234800615138000360802ce103cf84802c080125f010d0c803a082264500007881ec0800ed50241b08062080169f00968c809a080043f00c768801a0875b400a8bbf3240006a0eaa800400c7428000c08001cd0e8cb0816a,
  0x1aaa000600792e0000a086f295000144805a08009c7017ec880020800223039cc480549f57bc009c0812e69000eec8040131c3400560800acf001b088016cca44c003e07306000548d6668007c0800d1312630080e620640400660800a97006358818403a4a0018c06aff8005c081d3e7000230837c946fc800260802aeb0191a480400e9eec0006290f4000181ea2f00044604a4800300800b0301ac488036a4062c00dc17c31c00720800287009ea080b0152e4000120800cb9004d54800c4ccf7c0024d9e734006c0a78f4000c0875c7700008c808a0d70980028c674b8002a080451100ae2480cc35301c00360809da50002708126108624001a08002b300c550802e01f0d4000e099038000608000b503211c8024c01e9400a2080015d05a68087d208003ad15c45c80ba0802a5f086268800c,
  0x8029d700a5b482160d4bb0034408003ad11c0d880400800d3d5684b8800e080041900505c803c182fb4000a088248100006080684af570001e08007eb00556c802e0904aa7000018806e6e0d8c00280d13dc010a069b9800e401aa5000fa1a43cc002a0955543000018802608006d90dd03c8028086329b00002480f20802f09001538802e024dec0068666424003c673e94005a53213000a808008210ac54083540819c8d000d7880102a6b8800540e8f5000080800b9b0548c0807e31b03400280a3464000608020c3000cd88036080094f18945c802a08305dd000078816808004bd060888837a4331a4001c0800b6500243c800e08002874b15d0800666b7c4006a08000f1023c70801201af64007808014b109927c80320800b93022f288012080ac7f008854805208013af00111081a4080103905d2588204a052a0008622120c004c767a0c000e,
  0x29508002408000c10130b080960c204c00120e8f20003c080012505b968803c0800859001c508018772bc000127a36f4001822e5dc001a08016150115a880d008e2f69000018802a084d4f700003c806c06a07400320db098003c0820cb70001308028080003553d24080500800c5f8145e0809008015c50ba200815c4fc108002808062a50255a885fc080059f002b00803007a8a000300f9ac000460806a690006b4800201c39000162740bc006008000c50178bc80207ffe040052132d20000c511248004e6d584c00de0800125080055d021ab10036430d340036209f88001a0a8cd400ac03d02c002a080055700fa08805a0843ced00006c803c0800b99006b7c802a0cd5a80008026828000a08394bb000054801204263000444375e8003c2c99f0000a026cc400662d62700062bc074c00e8,
  0x823b490002ac803e33c75800188f3998001608000b308000d312717d003201e6b8000a0805a9d000744801225e8a0010880f49000b0045d1005e6087e89300015c808616043800060800407be016c8022369e880020340ee800900800bcf0855888028080097708e608807e08050ef01cbe4802c51b18c00220801105005f4080505e82e0007008001b704ddc0800808037f70060b0800611d9ac008803918c000e03bd88001004cc08001408005a7429a30802e078474001481fe5c002208012c1001e18801e2c50440044080219502c6bc80160cd998006c08030230035a080960c30e4003008028d90a242c815c0801d350ba95480c2260708000c0907743000040807c163e1802001c6c1802ac0803ffd001f30806a080144d1cdf7c80b6080721700daf080a208007c300f7348064115df4001a080042505cb708040080052f0071d0803c,
  0x80b04b00b040804e104c34000602c898000e0806887000b6c805a080dc2700017881d2080064d013bfc833e028b9802ca02e67c0028066354001808002f500aaac80aa1ee44000467ce81c00121b43b00068b95940004e02333c008e080cd630001c88054100e600050080006b270f4080160800133080015b00e5ed001208169490003f080900293d0003808000ef080013703c7610016855084002c17d65c00360803821007bb08004080230b003b58802405862001440802c39014838804408a1cb9000050801e9fd684002a194480009408000f1346ea880b40672f000b6079a3c037008000c7080052f011fdd026470cbcc00da0803419002de880520802f0b008c948030080463d02118c803c01a6f4004242c678000201e9ec001e0dd6a80036080793f001e7c801e0801f9d001340808a080ff070050bc803c08000b5ba3be481660331f8002a,
  0x80467b011344801c08002bd080042700a4c5004e080092b01935080a4437788000a4806cc00242d51e400360800329007200805c080085f0db068800616975c007226933802a6097afc010207064800160800257080026502ab65004e08003c70459c080ae01fe6c000608010fd0b3628804808007cd3f0d388122047e7c0012080035b0258a0813069a080008608019cf023a5c800a080152901bea08018bfe350003c0af548001208002ab0800305006d75004a08000530bf3008004091998006809d1bf500000880880f337800843d635002a80801ca3004c40805e0810fb5000114805008009a3080294833c19f54c025e08005cf2884f080060805bb100761c8010080543b001194800207d200008808b3b9f000030812e071c1400340802a830b71d480300800503015edc80500800f0d139da4801c080010702a8c4803208008cb0028d080240846c610000988030d184c8001c080003d6e6c708078,
  0x800737002d508012074d2c001623ba400578080238f08bc90822e080036d0081bc8016cbec3800146a90a0008e084eac900033c807a0848f59000070801c08335800060805a5b000bc4801a030b18001e081393100352c80460805eb7018d50804e080018d4b54e4801a0800a3d07b800809a020124000202e08800f00e0908000a2c47a400d80808e7900146480301bdc2c003c08006d304146c80c0259dc40026080266f008c8080221e5e5c00380e965c002e4aef50004207f224005430f3e400e661fe38001e8331d4000a0e17380044080384102b0a0827c078c68014234be94020009aad4022e0801c3d044138801e402ff40070080040702909480300805399002bd48050069334000a03bf88008c1989800156080f04300065c801609304800360800a211cfcd4802a08023c90025f88002,
  0x8002e32c3220821008008cb15b1c08008082e237000070802a046fdc000a080010d43852880080447e8000a379284001e6fab48002c0800f0b007430801c27a1280008080042d035f1880b85995f80026080061f62b90c805a3c23c8001202c38400ca08008bd007da0803005b440001a3b795c003a4b6d0800300800f470a88b8800205f2cc00be08078d900bd4880268709740216150dc001ea2c115c027c2d93e402a061a7fc0038190c240010081dd0500032480566261c8003c0800971002f8080340800ceb036198800c08000670800611042c01003808700eb000050805808018d10541208038375dd0002808040db0031e080440801003028cd8800c088d8000060800d1f22f18c805e05e6f800129568a40002a206d00076080abf50001bc80204a1824007205af80001e0800fef0493c480e208001154f96808038,
  0x20ea4000c025a3401a68d4858009c08002651b20b08136082e79f0000b48014080dd5300017c80e40800f47000e8c804208000e907f91080821f974c001208067e50002e88042083befd00005480f00800b8900fe7c801a080011508002bd020831002e025314015e047518004e0807907004924801608014d50ece5080120805003011dfc802012893c02d44a772c01f208002570129c081aa08005270070ec801408003b3016c8480180800ac1001894803a080008b0eb6e0802607aa34000a08016ed0213c0804299837c004e0801a7b0037e080840821e83000468800e4dd6ac001e05a5c0007c080035f58b1088056080068500a55c81320802b31000e9880e408016550070f08070080038b0051f0804403bcf8000c0823a67000110809408007370636a88092b21e4c003c080c8ef00023c800a08001df0c2a78802a09a0ec005010ef8c001603d098000844f638026a0802813043664845a,
  0x294dec049e08005570365108048080035b025e60801208001d308002dd007f4500180c1d1c002c0330ac00a20801b310754908040031b90001408010f30a7e58806c2e91f0000a0c9b7c000841dc640040080086900a344801a080106900908880900801bd716d24880fa233274016e4a66b8005403dd4000262572ac00c608004cf04a0388030186d78006a080078d198474806e110458003c080138b0084e0805806f030002608bc36f000014800c080df850001e481a20800c3109e3b880c20801ac9029fe481cc07161c012008002ab909c9c800608000df08001671217a10032575da4007c0802e070006b480082a0904008a0808fd50002208004269d18001e08002a50e30f480383284540066080f769000820800c04c118000c080136d00ceb080a610000430ce694802a01b27000aa0818fad00077c81f608000671e369081b208017b300a57c804606b220002a,
  0x80050302c88080080800977001e70804004cd70000208004cd0186a4809081b7a400ba042f38002e6f36b4006805204c0046477720003c4741c800308d67080024055f80009235489c0006644dd0001c069408005a080136700c96c800208002ab3c4060800a03b8bc000c0334a400807fb8a4001e0800409007af88048080070903f32880d0083658030e917d44053e080003d06c87081440cdd28004a080015110dc9c80240800aed0022ac8022a878d8005c1525300028080037108003f100a081003008000d3011160800808550c100005080120c0f5c000c0803d3f001acc803a08003134517a0802418ece800243d1fd0003208001850100f48004179eec007e08024cd0d0548806c085f65f0000308002ade774001208034450074a880340e5b00001484866801b00a13c801661d90ac0120,
  0xb3bc4004602e260007808007ed7a91f0813e082060b0001bc80f0080bef3000e7c80120267f00008080244d0250a0803c655c58002a061fe40022080167508cdf080448922580046080254b0afeb480082c725c002a0801a2d09e1f880840800dd5002150806404e528001408009c7161060809008b6227000040843e080015110c6e4821c0bd2d400460800b1b00d080805627e264000a0805675000b40800203445c000c0809e5f001b64800a082629f00027080865c729c00168b7748014c08003970077c0811405f068004601a58c000608002b32f5200803608ea77f000024800608001b10293b8807e614874004808014bd0042e480620801d5d00a078804808009550927b88028a21ab8002a0804ee9004584800608059e301d08880c612f3e4019e41b29004b2080f20f00038c800a080114509055880140800c2f003590804e0808231006d0c801e0800ed5006c68801c,
  0x800eb900307880aa0811f89001abc8006080037122b388801e0e233c00120800fb309b6c8809402e4a000aa0e5c0400540803a2b01c6fc8036d56c38004606c7ec00540807b4f00c93c804e0801ab90083b8801408006fb006f40802209bd93900000c803c083810700024c80600800049067ee48030046fbc018643fba8000208035c30018ec81e403534c0374935e9c008208001df010260803208023f3007a54808e0d7be00048080026b03ed9081b0cd4c70001a08004eb31b44c80c60ebe5000b8080006108001910b1c01002008003017959408022033e9400ba08080cb0043c880260805fc5016e1c80301887ec0076080110b015c908002866ce4002a080026528c808804c080d837000480802c08027b9000608801601a3ac000e32ffe0005458730801c22bafe403b21c95f0015e0803871001cf4801008009078934e480720802e8500b670802a08115ff0008348068,
  0x10f150004c080836900043880120802a650016a4806803654400a60800827014b08807e080061700a02c80f608001eb0595b08020099d10000a08537bf00006c805c08036610004fc803015f37c000c081d07b0000948004080058f005e2c8002080968f00226080480c103000de080253d006d6c8058039fb404b217dbc001ea080055700921c802c080074b00b60c8024302d74006004c7d4001e08012311d29f0804608000d3257574c00c08013f93a455c80080801391051b44805a080090500fa28801c14f130005a080260f000e7c80d8a103940006080008b0927c0805c080033d00cf888166bad164006c0800685003abc807208003cb51bb80802008071c3005ec080188b1290000c0b2e5800301d5f2800240800c830083b0803a081117300027c80980c6904006c03940c05ec898a1c0002802e8800280800751092a18804850ba2801b605d0fc0012,
  0x36c28007e0800119027ed48084080b26900028c80060feba8000408052c7000570803c080060d1a3658801e0800e7d03144c80ba08001374f1928822a90978402ce08005d50800949002aa9000c08062db000de0803cdb4008001a080079f03d72c801e5ad5280034080729b000ff080ae0800b2902af248044038eac0100034ca40188082b085000c1c8030080222b0112048180080064704b98c806c034f1c002208005db014760804a09126400160800e7500d3e0804802541000085f88400034135f18004801b01800300800871004c98802408039fb031aa0802a146004000c454be40008091092d0000148034b24154005008063f5007acc803408011a102f78481ca0801b73001060833c0d775801d47f3a8000464f7244004808001c108001d30981fd003008bc761000024801e080090725aad880240800fd918e580807e080f0ad0001a4801408005ab0987c4802a0853f15000068800c,
  0x8046f900846c800c0871e7300018c805c1e38240022080004308000957340410158080ba7d00029080600815605002ff08048879ec0001c08000a3080017b13bd39001e0821d0100009c801a08006f106db6880465b8cb4000e0542f0005e086cc4006e08143950003688244074cd002d2080146b001c2481e4191574001808001a301adb48012080089f8d3150801827a020003286981c001c080082304a64c800202104000460b0b1400060800cb36013c880b60c38d270000048048080051700412c80421327e8003c02aa30006608008f91745cc801c08000d3014f6481a408024b5003ad48314099ff2700001c802e08001910319e080080fa4900006879e3c00360a2628007e60b38401420800d2d21df6880720800b030280ec802432baf402e80394740026080035b004610802406a078006086db6800183f7d08009a080abd7000204803c293f7c0002,
  0x85a7f700003881545eb0c0008a115b9c0026038c20000c775378004e0fe90c00fa2401f8007a084798d0001c48366080f74f000ab8802e0800f95001d94801403494c002a0808c8900cb20800a0404340030b55d1400200a123401240a0ecc012c049dac018c0801b6b00192c80420801d87096f9081620a4692300000c803e08be7000540803599000aa88036081544005e182be0000208000b30e9dc4806008137e1001e8c800450a2ac005408fc7c001a08010910a0d388022080394d00048c8002082e34900037080ee053cf4006e0800cb5092768812c50d5e0016c973608010a08003f513446481ba023dc001a6138f6401ba634c80003808001017ddbb0809a0802593005304804a043d9800249c05000004080214f0051d880380802581001418803c080015b6ec87080880800b9b0b6d0080540801d09189fd88042,
  0x65b774009a0811905000c78800e080460101dc8c809642f7300556488ea401b208036af0012a080282bbff0003c023ad8002a084f66100003c802002e27c006408000b501ddb4801e0819937000a8080d40801afb00dd48802808006d3299f88806808007cf01a2d8800628759c005403d90400521c3c200026021ab400160806a8d000348804a049454003a080017f08003f1015a2100a825a670003e029dac001608002b308002ef00ea7900389a32380036080008906eaec800a0800239008a78816220e47c00240992f400ae08000e521693082e808009ef031a4083a230cdbc002a039d0800083b32a80024080028307e070802e0cf89400080c5bcc00f00803fd3005f44800c91469c0046080018d88bde080085fc4100034b66478001a0d82fc00280800ddb00585c8002080036d004520803008062ad0002808054514f880078,
  0x80025908002e701b98d00341ace440012080051100b2808014b4a8f800540800e754e4cd08132080110b00b85480060800a810059c08012080276d03064481d2381528005408004930094b0804e080022d03339c800808004bd033a6c8016080363b0010688050080758b00368880820800bdd1379dc802008076690001fc800c0802a0100113c802e08006cd591960812209916c9000014800a108678005401c92000140a684b3000008800a0802c0f00381c805a08306a90000908032086163700016c809c0f79f401da17c9200226107a6c037a08d64d7000020807e04f8440048080008938c4c4801c080004f08000830aed45001eac8d20000e037ffc009a08004690391b08002080015102e05480a80801d090033ac802206dba8008001d3a8000408001a360a470801a0529cc002a01b7e8002e10119c0036082b17b00006080386fe29000a20b4f1400703d7094015e23d3700012,
  0x962d940052084ed0007808383710000c08092080269f00134c804003d59c005a08001af212d18801e08afb5300006c800808272a7000de480100800a8b003d8c802a3c5988008a0800a6f3c85bc82a03d253400e6080644f00caa8801c0805fc500b7f0809008035770047708014080039700ef48800c369d3000120815bef001424802808024dd027f6c8024083265300006c814a080684d00bee0805408044590003a880260800f7f033eb4800c080649300ee64804823ee8c001001ae8c041c0800c2f0505c480fa078a38003201fab40024080025f00aafc804212ae8800a808009e3b36ab8802a08050fb0037e4800a2744100042087a1400120c4a8800185486b800300800f29049ae8806e053624004801cd8c01020801475017cc88030029d680066087ba400d0080dbcd0055bc85dc0e5e9c0006080175d01f2d88038c11d0800225856cc002c,
  0x80763f00175c816608918550000c0802a24b454019e100010d0fe67083660c1e9c00261690e8000c01a780001208007cd04bdcc801608001c900fb7080060806d3f00074480080801e13000c7480d8086e0e3000044807c0a39ec100000c82d60969c0002c08000c103c998803408002390d11008054023598000e0424e4009c61d5ac001ea5fd28007e0935ef9000014802a031a18008e46494c00260a5bb000d844ba2000663bac04001e0800061365b78801c08714d1000060805a1565f40050080d29d002bdc8054080629501015c80d2082dbcb00038080420803dbb05095c80cc085ffb100005c80e208625a30000608084d761a8000297b374022c0809d150015848014080d5130007648088080a4e100036c801208066eb000420806004e42000ea0801af3005e5c80568c19e0000c05606800540394a002d0080cd490002c081a4080112d0be8f88012,
  0x8008db005d788150170fe8015234357c00168c809800020885a8f00001c800a08012470058508236040994001002cd2400960831a2d0000a8805008009ad002bb8802e09b24401028d5e68028e14e29c006c4e5d54002c08031f7020b9480120806f9d005f68800c02e2d00012022c6c003c160394004c0801c0901e39c827633dcb000025e4a5c00542154a4000a08000430a0dd08074087bcef000028801805411800a80805afd00225880600a8808001008002f9027558801a0801855019a8c80f008000a3080031303235d016c08001cf03fb7c810808043a5001cbc80e608003fd0602e0800a14b974000294ac78000c47fe9000340802ab9015948802c300850018a08003a90095f480b40801c8108232c8020082222500013c804ed766d8001e08010691e0ee4801e080027700c32080a80800e4b006b3080c0cba3d000ee084553900003c8014,
  0x8004a90bc580800c08001e705ea88803008002693f8a4880141b6e20002408005f3060868804c0800517002d00806808012730026b0801e08002410800503016ba5005408010af02c7bc800a1e406801500805fd5016998800e08000ad08005cb01c94d00662cc810007c15a48800440800115089830817e0823e4300051c824e045ae8000408004ff64a6108432104a0c00060800683004f20802408027ef0007688006042edc000c08090e9011afc805c38027c00063ac55000120801a6900112c80100801871101cac802c080058f0130fc8042080010f054af080363769e400160d53180044019b100084080759d0002a880900802ee7008c388082080031301a9c4834408044650031c4803008039a70206148082071f5800d40827431000410803a5669dc001a0800463018d2880100465780048414a9800f80808a5b00156880765594040048080009d2458ec805c0fbc2c001e080195b0988e88070,
  0x80013308004a901b3b501c20800b7b0026e881020800167035acc800208c5a000120801549000ac4800699ca90002861ef60002c080454100087880480822e31000758806c0800fa306b060802a0807fcd00071c802a080023b08002a100c2790010050da8008c080605f029bc0825008011c301b8a0802a08001190800337034d35002406d1f400e60305a8000a5ae7e401fa04be30012008147a10002b083a0079b30001e080c7bd00030c803001f86c001e0800eb1010fc880020800b8d00445c8030080068514b8bc803408001010f12fc800c08006cd252dec800209e7a6b000010802408002234acd38805a080028d00adfc82ca082ce6d0002208042092055f00001480220265c800420aa1cc004a1ab600000a4f110c0042025698019e2f65a401aa0ff7f8000e080aced000ee4803a080433701d0588024247e000318080153d0013b0802a080bbcf000a2c80260806037000d70804e091da4000a,
  0x80405d01204080ea08036590014fc802208001c101bfd8802a0fcf3c000803ba440010080122908a9cc8002080020b0074e0800a0804831000c6c800e08010c9001e708010238e30001e06be2c001208ded000ae206724005a49c020005008005510349c0800a0828def0000cc807e080184900789080920807bd30021bc800a04204800620800679112e4480829cd8f000385b33c0003491417800fc080155f0676e082c40823c2d000258836e4ec43c0010095d84000e0800d3d058c4081aa328ff400304b686c0060080202903d6f4803c08579dd000074800c080015bb2cdd4800c04226c004c10a13c003e08000ef019e10803a08002c502928c800c080232906aa04802c01a95c015a080028d013a88809e086a1590000c4805e08010850d038080480800335008cd080e408045610012d88114080004708d600812e114a5400cc8bceac02ec08001f300c6b480e4,
  0x8016bd09c6e480e40801247003e7c81740a21d402de01d48000600571c000284e56100054021348003851c8680052150c24000222f5d0001e603f94005e23be18002a0d52dc000e0805f330086f880040801b911319408018080267b0d3110803c080009503f6a8801a35395400a2b932a0004e080567100052c805e0800bfb0649c880e60201a40226082357b0001b0829c031e9801ce537bb4006a0800167015dc880b4038ca0005c0802c6902d0288004051a200006080089f0096b4804a1a0240004e3410540034080a6cf0003548014080039701ca44802e3e28a80032080022d080040f00ba7d0046080077936df0880020801aad01198c800c0807991000214802e274e3000180800b1500ca20804a0806553000fd4804801dd44001c0803b9f00360c80c008029470319d4806e04a94800120592dc05dc59cc6c01e6,
  0x665c00046080049d00896480380dc87c004cd3c95c00621447e802fa08002391d56f4803a6b9280006233dd4400401e879c000601f59000500800e3b00163081ec0d89f80088086529f0001f883480801091008928801e330354002c0802d6500568c80a072db3c00a80800a850212dc8008088aa5b0000348036080007107dab8804808003771769a8803ad99a94002a084a88100012080180800049043ef0803c0802f0500eb08800c08120f50001e0805a08006cd005154801818f5640092040f88003a080044500b22c802a413070000e0801b230041bc80460800db7003918805408003ad0708c0803c08008c300283880cc4a265000083ab2e0003c080006d032078803408004190060c0800809457001080814c2d0002e0803c0800347008468802e0800115062d5480fc01d3dc02a814470c000a08000c5016ef08042083d57f00006c8074719704004c,
  0x802b3d00160080ca63f9fc0054300000370bd14c0189aa994000e0800bc30044c8804298f2b4002a08036e903962087f835aa700040a5e430003c0800c5f032568801405f1d000400800185021c9080320beda39000004802808091990018e4801e0801d410062a0800208010210012ac800c0805a010022b48006079558000408028bd009990807a0800c950011cc800a080238300efb88024080b15b00906080988a05b0004c0836857000048801808121cd001ae88012080067f01c0d4800eaf52c80042080015b06c73c8028089e7290000b4804e0629e80104081e04d001490817e08004c700e31c80aa179da001ae053124026ac80e50035c0200d800060800b570276348024744cbc0004080056501655480060800233018ab080360800827a3b174800e08010a5092618801808036ad000ff88082080063d015174800844a2b4000c01de94005a080fd5100021880280800f4d0a2ca88014,
  0x8002ef00e994801e8584200060084b6a30001208086080041b395414813c0807a0f0008dc802c08006477e7c7c84ce05060800ee0804997022254801808002e7351444801e08005950363608038083a1ff00041080700c38d0000230335c00120a6cbc300000880340820755000540800e70580c000c0ba34c009a08003b3476808803808107b70001b8805a0800c5f011bfc803a080444503d440802009f880001c01b1680048080006108001bb18eef900da07f004012608013932ee628829e08135c50010d4802a08002ab032808801e14a93c00261be1e0004e6b73bc04720239a0000c08001c18ee1f880200a05c31000008803a080006d08000b302d0b500260526d800880800e9b371148804e03a9d40002ad102800580419e800147263800096081c6ed001bd480243544b40028080108505ffac800c08004490279fc80508d836c002a080017517f5d0801c08027d1003a9880bc,
  0x99aea9000018805a0412d400ba0840559000150802a24bdb4015c08006ad09e10c801a2cc03000100807f4300861080543c1cf8014608050c900295480520800047032d18802684d03c00306d8d1c001e0288b00016080366d000744802c0807e2f000b4480d20805f7b0013e880a6aff884000204c85802e208000710212148246976b38000c0800f0d049270801e080044902471c8078080021d028054802808004690071f48014933cdc001c02964c007e4b31f800180852b1d00010880020801d6900572c801c0806a8700078c8038081bcad001a2480524111080054080082100e9d0813208016a9015f54823022036c006c0c340c007e0242a800120197d4002a08037ab010160800a08084ef0001ec8032138c5800a008d26e900001880f60800cb52bb36c8066289d1000f091e0f00008080006708000d34b9b01000408059030006d88032702db4001c,
  0x75bd3000060ad0c4000c2f41bc005c09d76c000a0800815005400806008018e50009c080064b143400240819895000384801221f1c800022a3bcc0036080b9830016d8800a05c7e40036080002f077748807408072f5000cb0802e08019150fe13c80d2080026901365080c007f3b0006003ff90004806b760002c2212b8009a0802fa500054c843e080025f0167e8805611821c003001bf4c002ab52fe80052080040f05787c8168080a64b0003cc81f20800067039c608018bf7690001a202b64001208000e908001fd01f829001ed81a5c004208089630077c880420801a17074dec8012080444b038ad08042080177b0012bc801e5bff10002e0821229000c6c807208003c70800713006f310008080064931e460806008038990008e080600803367003e60807e08013af028e4c82fa7b833000a608078070004448006080429d019bd881320800cc71d7b1c81a6080028311ef788028,
  0x80006d02a56c805a080042508004cf00395900660801df5001f0c808a08021b50067e8801c2d25e0003808001c90526308006094d793000014800c05c9bc0042081abcd0002688010080455300c8e883d208005cf30ed8484580800815022d14800608000956b47e8801227271c002e08016bd0769c8803208073810002148046135b5800aa1d611c001223f2a000120801db7002bfc801608007e12b8c90804808006ad00d680801a1cce7400306e09d4001008024f500081c801a08000a708000b5048009003a080cea700375c801a08105830024d0805a08b61f500004480400801fb50060b4802a0822ca5000528802608038a700175480220801d3f0031f880da0885493000064810208001cf0800335041a2101aa080461300872c82b80800a6f00e98482dc0ad4a4019808003f507f10c8016184f38000c0815cb50003908030382ef0000605d2940020044bc4001c08000e538094c80060801337002340804e080c6130034d480302902d4002a,
  0x800f3100c97880749365e0004c0817d290001688018d50948002408060e90006908030990f30004a083e0c001c13c11c007858857c001808006d91ed8fc803801ba6c0012081283900071080a007b870006808035a1014fe0803a70577400363b2140000808acb000346ed5580006080022302475c803069d344005a1b970800b63c085c00ee0847f0300006082e8080055d003510815c0aa98800020802c0f000a04802a08021e5001700800626b574000a08000e350da2080202b25e0002a06586c0178080082935c1cc836008059e30098ac8080080033501a17c801e080159704d4a0802e0800859aa6a6c801a08293090002b0805a080003d1e4d0c801c080139d004cd4809e080510701709880543800002ce01c8c0123d645c000c4445d400120800233015f208016080006708001c12fc8d500e008009ef03e4148028050ed40014080771b0002548048,
  0x6f974004c0286ec001e080013901f218800208000b31217a4800c080db850024348010080028379911c806e0d59500130623d3001feaab8fc042c080741b001374808c100d74000a08104f90000f0803608015d703d8b480a408673010000bc8072082d32b0009c880ba091425f00004c80183a2214003c0802ee70005e480160804cfd003630803c03826800540800c9102ae7080c80829561000080806408be367000048800c081222f00096080080800ceb0b52b08010080d0ab000bd08026514b4c0006080018d0800409023fa9000c080238300230080760800b15010a4c80b608003fb03162880cc2ad51000540856e45000038807e08721810000c481f8091065300001c800a0801d4b009d98803e14a2bc0004080012500daf4804a079750000a21e82c006686781000ae065ed403980805aa300b5b481da0803f6700d5d080d80819675000680800401dd78002abd110400120800161080028d010501003c,
  0x1f660008e08001990acd6480480803fbf000da480d8080489b00c234800208008bd2cf24080128b7e7c0022080560f000558812e0a5614026840cb6c003608b5c000a80811d35000390803805d800010e3e72b400de08001af1fe7588202080325900993c813e251d78002008015cd0166188030116c98002408149e90001c0802a089a4400340a2a87500000c80020224000100080244d005a00805407bf7800260806791004f94801c08026150537b4803c080006b17d1448002061e28003a08003370e121c804e08001df02f0b88056b3a4e4003ab7baa800f6080035f005b44801a0806a7b0010888216be316c00a20800685015a18828c0801aa7000a80815c08002ef0108d8803e04543c00520262380032080074b008fa481300802353002ebc8156c92ef800ae3d6854000e080642100a7c0801e0800d4f0073fc8036080210d00506880062fb15c0018,
  0x436ea8002003cff8003a0845bdd00003c804e08003b309b688802a08108f50025bc8072b79fc0008a20601c008a080089f0cd66880480ec5f801b6167e5c00021c05f800065ca1e4000603880000640800599074cb88068080067901f3788036081693f0026248076080062b037050809003699000180800de5003240802c0806947014048801e5d045400ca080009d08001e7054a09001a08008c310aeb4800405313c00440835f8d00046c807e0800469004f288036226bac0580beac940068080092b12afc4802e2a5940006208009550023fc801008358af00057c80546d35fc01d6022ef8011a0804be5001e64801c0802af100273c8036765450006c0d19e8004e153a14005a0800f9511eb488014037ee000600800551172520802428e128002a08004b100cc64803408005db033bdc809c11c3940012080018508001f700ef41003258b4c4001e,
  0xb8d97000243ba79800120800c07001b24800808002e70535ac803a080e3230002a080681cf79000d008000e303e670805c08030d10014a88102080115f06d984802860b0940048082825b000c9c802a2778c0001a08de6af00001480960800071098620842c0342c80040843a98003e020a5c007e08009a90272908234080acaf000e488096080010f013c0c802808021590b5ecc800e179b30004650f55c002a080033b8fbbf080de26142c001e0800a13007818800601e4d4000c0800e17053b74801e0802e5700b0b8800c0804c330051c08042080006708001af1f0add00060899d970000308024061698000c08003f10800779004f51001e085ca95000054800c082579b00015c80740f48bc00940803e65000fe4805608002c500574080e20800d4f3d73f4803664b5d0002c72cc6800060412dc010808032b300148481e40810a7b0000e48020299b34001c0800f5300d55480420803c85007bd88048,
  0x7b1b48002a08002a1021ad4804a3471d000581173c0002a0801c4b0239f480547f505400020801fa5012ac0803608982c700001c80e40803217063e9c8016080028d01b960801401cd0800f02eddb800900254d800420ba74c07740fcebc00e2024858003e84ec5c009a0800bfb00c168800e0804b6d001534801e2a4480001801a75000120a114a5000014802208001250527e8801a08018f500114480040800af104c05c801e04521000080aa56000820849f370000fc804208002f51df38880420325d40006021c7800e44eac80003c08000b308000c701f00901d618baf400d8080940100895c81da081b991000458816e080697100bfec8150080f12100314c802208882e9000048804e0549b4000c030dbc0036cb3f8801be2493ec0006080042700ac308022019eb4003008002bd018b7c80023587f8002208007d3005d9c814a,
  0x3018c003c41dd5c00140800623113af48034080011509f054802408008ad005c1c804a0808bd500b7508072a853bc003c69d4a4000c081794d0002e4800a0803bb7003138804403b2a00072028c34001e0801ecb0012808096611fbc00ca5e02c0006208009a949b0a4804e0800223080032b007761039c04ea180396075cf400120a4998005a041834001c081397b00057c803c421c8c00840802eb105ffdc80320808b57002468800a0800cb900d7dc80081299740006039d5800d08dbcb8001e13812c00120403f80018038238001202fd5400ba0800151044130801e08004070609fc805a030f60006e023b6c037c0813625000924800c1473fc0030091d340080731614029817946c01043b7d040006080061f0056f0805e080e09f0068f4800c080047f0c92c48006080428900285080480800ac1c243608024,
  0xcd38c005a2b2d080044080025108003a901c94103782ca010004e0806e33005c8c80400ab78c001208001a32678708020083ffe90001d080660809c2f00c0ec8004080217300c294805a04b1f800380ef008000422d7f0002a080005308001610f7fbd00c01733f4003c0800617b1870c807884f18c00440807e7d000974801c08020e30248dc83d80827c0500008480f60805f5d00439880f00802afb0028f8800c080015104d1c0800222d624001c0b44ec0002a78700002a08002ef04536481c66bf52002b40800b5d030ae88066080010f09e0ec803008005a723d7648048072c14001c0800f5901d39480300a7a2a100000c803208002090a790080520802e33001a0480620763e8004006a8a80020068828002401c75000180800c770bf3e080100801ebb1944c080620801bc50009a4803405240402ca0800ae7013f80829a72e30401943cacc4011e03f9a8002a,
  0xab33c000608000fb080037300f361003008000a72db8808080087c800084150098009408006f1d2bc70826c080023b10565883480b9cf80106080299b0d425c80660801cc905f2b08026082f38f00097c800c0392fc00103166a4003608001cf008760801208067ab00024c802a0825f330001f8804208038b70006cc802c0801169001d14805a080c9790087b88022080ca2500717c801440468c00400a0b05b00000c8030081490f0007448012083dfb70001388084080240500636080bc08038d5026588813c0801a2d0019b08038080037101234080cc08014a10321f881625606b4010608002230080e8801408055fd00b810800416a8f800540c0000002c080259d10fa7885880812f1300062880281113a80014081458b000160800408001eb219d688012303054003608000a7033588801a02f684001c061254005a57fd98005a080058f004944803c08002770762e480203fd004003412b5d4000c,
  0x80398b0083d4800a20f88000240800cf705b428803cceb4400044080664701794880360451e4005a3560780016080085f0330b482240801b4700142c80c408006fb00ac8c833608007ed637770801208009a942a104801e2699100060080102b003c9080260c4cf40136081012f0015a880de0800a9f001b9c8092080540d002378800c08061ff002320800c08e80550000388004070ec0006008000b50cab00800e0800f7f00787c80360800373073d08807e093cbb900001c819209333bd00002880ea175814002208027ef00e6408054139ed8000c7f2a8000240800d030afcf8808c059ce0015c105ef80042257a14025801a0bc02940803847007e7480b40802e6f0036448054025a5c0040080042716044c80064f53f0002447cf58001e0804789000954801208a708003006592800207dc578002e0804eb501eef4808408004b104c55480180603840054,
  0x2f1cc001e080065500ac98800647c9c4002a802ed8004e08008ad29ac54801e08361b500024080d40c7628004e080175d02ba14805208007e104d5f88020080da77002b88801c0805197002760802a0883c1d000054808c4881440010032cac001a0e3560004698535c0038089e5cd00008c80180806b2d01b6bc80540819f9d0000ec80160801d710358e0805c080084131bae8805867f0980122096abe100001480a0108eac02de080064701a7388040119718018216319c003a08016bd01c38081920805d3d00d74c80509e3ccc0006080033d02f7b080ae08032cb06b6e48078080011947c6cc805a1dca5000101ea410003008009a3192cf0804a0801edd0561ac8060322c04003477685c008c0802e9300152c803408018491539b4803202f9b0022c08a9cab00001881100802add033d8880e408047ed00e1b0821c05cca8000401df70000c0860ca10000d88032,
  0x913ac000c02b0dc007608009a91263a880360e850c01440800dff03dcec8018080166f00357c801a08016331d49208006084fee900003480060801f0d002788800a08005b305a3fc802008028bd03e77c81543ffcfc018e08020630442f0800c8eae8800a80452680022485e5c006c08031c700570c802608009f518b320839018c10002d05aa8a0008408469930000588018297f5800220800d79015cb480600e8734007205f34000f008631670000608006023874002a0654000008080b5ed0065b08016080031d00af8c801203b5e000ae6133ec003807bb0c000408001990f59f480480d088400ce080c49900032080660b889c700000485b208390a900005080160800b7b0124a4800608001f303f078803208032b703fa1c80c4724adc002402cb14009e034fb8005441f260000602711c001608000e308001850314e9006c5f52f000ae,
  0x8001330156fc8074080119b00266c806665bc60028eb79e5c017a0f83b0001e05abe402f83c4cbc01d60801169079dc88046110bec000808006f7017da480460800c950fc030802a21fe040026540a10000408964070000188006080027700a4c4807a0334580042080113900227c814a0803637001e1080100800e7100a89080543dc938003c080259f023bb08018032ca000301f6800020008008a509dc00808e0800815c614c48122082344d0003a08010080c577008e80804e07131c00544bfeac002408d673300005480480815f35000564806e1b31b800120816bb90005ec80a022f7dc009c08192bb00027c814404782c02de022b58001c14523000180800281b42f40805604e73c005a080072719d3e080460804bf700288c804a08000c508000fb0d21c100360800f5900731c8048095434007c06f45c009002334c003208001b704fec88066,
  0x6963c8026a08004490c627480d2033a70000ab6e35c002408002bd03144c801a035a40004e08000b3039cac80842790ec00780896b390000ec80120800b89006a8880ca0442a4001a080012533784080160800493030984809801feec00220238e000240393a8001808243d7001188801808000e5253518800c6b496000b408133bd000138801a080ae4f000b2c80042ed7fc0036721e30008408000c50313f8824c080460100bc1081b8026a400340080022308002f9012fc100622fdb8c00240800b8d0b34bc819008002a10259d480508ecc840030080052901630c800a0806a2b000c00809c86f2c80038a940c8001e02a434003c9521cc0012080004308000f108b5810070084b7b50002a0800e4b9f7c007008005650056f480020806faf0039e0802e1254cc0038080291102d6d4801208087a90001d0804808010b102e0a0806a0baa2c00d2106ff8002a,
  0x14355000200800b99001310805a080042500c314802a960ab8040e08023f908152480342d5c0400560800685003718804208007eb0d34a4801c08014750fc30c808c08006c50101fc8030c58a3c007208016cf0e6de080060800d4f002ddc80120800883001b108010224a90001808036590037208042080cb870032ac80424eacc803980800fd90accd8803403f3c000780405f0004e080017508004690256d50048080361100237c807408002d709795480040801aff007014804e0800599014028806e080170f009f74804608001d308002090185110020083b5370001f080062c31940016080050307e1088068b1fe38001c080cbb9003d50803c046d88008a080017b05a21c80ea07ecf000243776e8028e080013708002f902427d00540c1fbc003824c40c0012080b6ed004e10802487b8180006080073700f9f4801c080241709f9e48050165f34001006da34002a026bb0007a086a5a7000034802a,
  0x2024580188061bf8005e0680ac000208135590007a8800401bab000440832f3b0001e8804608087dd000204805008075fb000df48078415c7c00780bdf34008e0800581067e00807808a7b00074080025708002f901fec9000c0737f0007e02567c01960502680044080f4a90001a0802a1c7bac0058080010f08001f703b73d002a3664f801b20a97140052080037301fe0082fc0831211000128800408006fd013800803e3d7fd4007037650c0198080044302e7ac82660800a63002de8806c0801ca502c9b08076080403105b0a4806e0da63800120806079005ac4805405b264000a08173800801db2580094b76900006e1790b40018083b7fb00037480fc0804b490011a4802808001cfca18448014080095905acf4812a08001b7851490807e078da4005a0800377006d80817408000350800239294259010208039eb029a0c800608004c7026f28800e08023c5001b6480be,
  0x8188b400041ca13c002601c870002a080402100a19c801c08061090068348008080abd3000ba4804e0333280018cb192800fa080045d04a85c80301dc5a4008c08015c502365481a295fa78016a08484930002bc801e01e1b8000a15f84c0030172cec00aa08000b508006cd01930100a0080017f029340816ebeacdc018601aaa801b808004fd053378804208040b7000fdc80720801c2b000b0080460800cb31f0e9c80a40345d4007208d5a8004822a158004008025f900a1e88006162924004e0345900012080018506183c800208080f5000ae8804286d754008e05ef3800180800443004e7880380800d01796af8808411de20013c08008e1049cf88020032ed800840800a492750e08076080087160203480f005f0dc01680800bb76bed4c812c230ab400320800071041168801808276b50003288024080003b08000479247d100b41f57e80250,
  0x28450002e08008dd00468c80aa080d01f000fa0801c0764e8003608030bf09da4c80c6080045d03e490844c0804f1900b6f88016b05c14001a0682280040226128001208046d3008ebc805008f9db100001483044b921c00d2033a0800602fd2e8000e0819c1b0001e48042430c7800ea080ede5000784800a08160a90000c08008080008308005e704baf1004008005fb008f108026139dec00160ecad8000e08000e501b964800608002654c9f10801008029bf00d110800208008210313648048a4b2c4002808038a7020ab4801439233c00220520e0006608008c32c955c8168707394002018499c001e08024cb00c9f8831e0802531064c1c803410ce0c004808019fd0b5f4480740821c0b000c4480a2080ce6500161880a608022730cca2c80b40aec0c03c6442c9800140808db500184080363439ac000a3aecc00002082fd97000064803a0801b6b000c788002,
  0x8003a10081a880780800aab03a1e8803c1032c0001e08091f100b64c805c08000b501dc54800a08003fd1abe188048080011b01c3c881c208002cfb3d39c83c804793c000a080249b00258080020833d0300021480420bfcf8002e080026b011e74805a04597800120800eb711f37c80260800b29015478800a080011b34973480320830e8900050080580811365000150800c0812eb3001ab8802a0801bf70dc9bc804408c44a70000148066100006b0d6e508136080092f4f1c64807409922c004c08001071692cc800e08007ed0038488010080188f00328880a808000f10580f8814c0801bd100088080ba99f28c02504c6d340056080187d1fd44080160803c85005a3c801861208400960329b8003c08008710036c0802c0542a801ec08001335b74d080ee08043b5003b6480140800dcd01267c80ba11b08800220a806c000c0b4294004440736c008217cd30001a12a76c00640702e40032,
  0x4921800060805a8500348c803608279e5000450800208005fb295024807ed0d3b001b0947090004e081c8350001548028081ae6700074480120800335017760801401bd480042082e6b10006d4809cb152c4000a080295d025f08803c02cf1000020885e9700004c8070098652f00002481b2080be210018f880224de8fc006093480c00ce080011b0312e881000800d3f27940882640c54c0003008029d70014a08030132a80003e08049e700535c802a0801093005290801e0802ccb01d38c801e0800e95073d7881600806efb00028880900800c5f00580880b008a20800ee08036b9000ad4801452dc2c007601fd88002a08690bb00002480a808000250933b4814047dbb400945f220c018208008e1020d88812008030ef0008a88114084c66f0001d0802a08218e3000154804e08002ab0c58608022081b98f0008f4807e08000b50303608002165f9400160800a6712e190801e20ee840006,
  0x803b89001ca0800c080004708002ef06399900a0108fd80050080177704fda88082080009d15ef648054097ee4001408006d3003364800608cf18d00002880782fe478005a08129e5000e24817a0801b6501519080103845700006080008b02e91480203334f4001e132a880006080108703e70480be026d000168080063d01a550802a2f4d7400c01d15ac00b67c2bf000180804903000a40800c080d16b007f5880180d3618004c01f0e0000e26462c00540c318b1000004801803f11c002408018b3006df4803c08b729500001c802e0f8910008a091a799000024801e03d380021e1c5e9c00120d5320000c0805b970064e880e467db40003c02472804e0080630d000988802221f2940038080fcb50001cc8034086c70d000054800608005170073e08020080155f0456a0801c080326b01aa78802408001b701b2a0801808131570016508018080011501bb40803c,
  0x8414bb0004248046d08978000c08018eb07f3e080329c04f40016088ac2b0000308060081ba07001ef0804a9848a400280804be3002d0c803c3be80c015e08033c10015f881500800abd15a8888052209bd4002a0824ead0002a080e608044a5002ad4830006f9ac02d0080351d007a84803a0477c0003008000470f4c20801815e5b0000c0b0da8001a080fc41003e4480160801223079308800677727c00380336340018071d740018082004d00019c8046080006b0800151023131000c080025f050ad8807e25a6ac009e0d3a000034301a8801ca162454004c485574001e080a3510038108032033c2c00288235cc0012549f78001a08077ef000d7c829a4b42b001300800097025770809c36fa6800600434b8000c1a8980006c08006410153d8828808172390000a880c0bbf878000e080006d0284b480720800277098108803c,
  0x7043800402185f800140959db5000010806605b9f4009605d308000a0800935066f5480bc019dbc003c08005fb004e14802463a6e4009608003d10189a080404ad7e000560800f0d138b14802808005e7011c7c8192080172700a140817c080134f001d38812c47621002b608060cd00546c801a3e8690002a1a720c0016385fb000540831ff7000408806e0f1c2401060800035092f408098080016100a510800a28544400380801e6d14f23480340804c33034f448086083c56500006880540801a870b43b0809a5dba0c00140800e5941798c806a780240034208002a100717c81280801279002b0480ac0804a87000384801408000df080042d01fa2d000408009c716437c807808b3a401ee3e75c8000cb7020000d20800e211d58bc81ea08000132ca1c880083cf308000a08025070410c4803608003c71b6618804208084650030e4801a4844c0003008032e9001de0804e,
  0x8004c7004038803201fe6400640800c77062fac80620802b4f0539788022682344007e01f9680092081849f00055480be4ba9980162022d34002c8ba6bc0010cd3a1c02648a924c03b633993802080803e09000618802c1ca7800022080005902f43c803c39e5bc001808970c002002260c00062564f800120806a3d0092448024070b94003a080094d004a5880a208053f50230c48044080973300025c805208021970020e88050081a64b000b3880542b4db00084080004708007e10320c901620801a1701946c802408001a508002f505790500220802ec100a5a8803c0800185043560804e0a839c000608003f5003be8805a080d7bd0070148024041304009e08000479af00080660800a7f0c27d48022039cf000b408016db0fdc08828e08002230f7cbc8228081bf130002c481f201b70800140837a890001d0803408000ad080041b047aa9001a4bc74c00fad58b800044,
  0x808fe1001a3480380805a2900229c8034080022d06159c811608045410051e0810e08069c100e3e4823e08947210000188108025338001a070c640006376ce8001808013bb147518801c08001990336f0807408013ff20304880180865cfb0001888028041718001a08021e500115480ae1f4b78001008040a901324880cc08c7717000060802a01e51c0080adcf2c00acd33eb402c61c16f8007c0804d8d0068d0800650f69400247c842c00087129b4002e08018d7013950800e0b684c0016080646700acf880085820f8006a08001bb015d5c82ea080c895000190805a08001c951e3fc8216080038f0339d0801801c9a0001e26326c0004091fd40098080dcc70075ec809a354b88001408015d700ab5080461d3244002a2df4b0002a403fd40002150758009008016690106e8802e2c640c0018502cd4000c08002f9192abc8096,
  0x2cc5c0012080037319e50880d267ac54029e08128e3002b38849e080179f000e348150063d4400840803b030077ac80560800a85172a08802a57100c001608032f30053b8800603338401744e537c003208019a3000a00800c0e7758005a08001b1063604800a133ce000200800cb9008fe0800614594c000a2268c00020111280000c03c0f8003601ec74001e0802ed30016c080360800d13001a3c80100801b7f053bbc8002d999f0006408096d1010518808c0800c3105b270800c08022ed000808800c080026b01af60809002b400024417986805700aaa78007a08034e100098c800c140e6c0010080138100b7fc800e0806a37000b30801e9c9c2c00a008084f100e99480080aae7c0096180001f1efda880a001f938000c08001a3053040801406a0a80078023038000a02cdcc00560278f800040761a0001e,
  0x3a53000180800551003300803c084140d0000a8803e5c71fc006a0800481019398807a2003d40012134b6000460aa85c006e01b968002a481384003cbcfefc001c13f2cc000e0800a6f0027c880820977a61000024822e0800745006b28845c0800ac1001f8080568e31e4006008c081100008c802208004c7027450803208048b9004964807e0808f3f000230806608164ad00014c80520801e8f111f00802408003b90071e880e6310a24002ac360c8000c0803a13043280802e29168400080801ba7000cd4801e0811ccb002258805208000ef13d6ac80680a16b4006c10002f50097b4800c1f423c00820802ea3013e908062461c44001643368000560806a67000d34808a0bec40004008008590405c0802a43a40c001a0805b1f00a9d8805e089fb9500009c8006080052937f7d08014322378001eac6034001608007518725e080441e13880036,
  0x91a22100003c80f0084a6030000b480440844b57000034800a080121d009528804a080708d016ccc8052080025900f810807408007510fbd3881c684324c01f214e39800380800065024128801e08011c50b09d480fc1562ec012a0b6b800188080001119c99080480879ebf00002081b665db14000a08006237535a080200ac460000c01dca8003a2a5b2c002015cc940040080026b10ed8c80d2,
]

theorem S0 : RSFrame.seg 52065410000000 52065410997574 0x410400000110500114000114100000414410014410104104000000110004410404104110504114114514511105415554515555504105155511554515555544114555504554115555554115555554554555155554055054551505545515114555555515154155511415515555545545515555515555555555115514545555545555505514554155555514554155515555555555515555555555555554515511505555514555555515115155555554544555555115554554554551115555555554550554555154555515555554555554555555555555555555555155555555555515555545555515115555555555555155555555555555555514555555555555555555555555515515554554555555555555555555555555155555555515555551554555515555555155555555555555555545515555555555555555555555555555555555515555555555555555555155555555555555555555515554555555555555155555555555554555555555155555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065409991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52065410000000 52065411000000 52065410997574 0x410400000110500114000114100000414410014410104104000000110004410404104110504114114514511105415554515555504105155511554515555544114555504554115555554115555554554555155554055054551505545515114555555515154155511415515555545545515555515555555555115514545555545555505514554155555514554155515555555555515555555555555554515511505555514555555515115155555554544555555115554554554551115555555554550554555154555515555554555554555555555555555555555155555555555515555545555515115555555555555155555555555555555514555555555555555555555555515515554554555555555555555555555555155555555515555551554555515555555155555555555555555545515555555555555555555555555555555555515555555555555555555155555555555555555555515554555555555555155555555555554555555555155555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065410 * 1000000 ≤ n → n < 52065411 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065410000000 52065409991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065410 <= b) (hhi : b < 52065411) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065410 52065411 RSData.cov b hb hlo hhi
