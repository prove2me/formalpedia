-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999729
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:49.979137+00:00
-- url     : https://prove2.me/submissions/67d2b3ee-e9aa-49c0-a425-bd7fa1114b62

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999729. Every even n in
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
  0x80b7f5001e7880322b33c4004e082480f000538807e33480400300bb5c2b00000480160803c0d0309c08060080026b01ab80807a20617c0028cbdd2c00240d8b64000605eae800740c9400001e080727f0004248004042534004a0cea08002408000df0e05a080180ad4700036080275300121480120801fa503ff208072142b0401a41e8ccc0118080049d005acc836e080091d009bf8801e082b5b50000ac808e0800ac10059d08044bd735800345d40e0002c171748001e8362b4002e128670000e0800a9309b7d4802a188e4000821d34cc00540800b5d17afe4801408017f5082664805408004430073fc808e08180530002588008063de8001e219df40004080166d000c3c8038080490300a19c8006080f7ff001028802e08000c502987480121548a8001e080041ba2a94480e0bdcd04004e0d28c000a8080006d080017b485ed115fc,
  0x802cad012b7480a80803c7100304c802a082d96d0005c8802a0246c4000a08007ed00f2a080c00245a001280827d97000550801608016d90799bc802a0802e5706d17080248b099800320803139025904804608003d12d83b8800c08000b3049380801408017a5000ad88064082f059000090815e21b224000c080092300d6e48030080c7cf003184838a08005930031488342080980900a624802e0801d3900271880541500c000c00800c910318c0806e0c9b7400580801145003a7480c60812671000618801e080834d001cd48012081154f00031880b00800fa100c65880286b52780012556b0c002622fd08003c04f1f000289967e00014080008b3c3bd880120800ac1001c5480040801da508115c8078031ddc000242c788006008010bb02de3881c60800481258c0c80d80800a131482b4819208016af16afe8845c06f9c00074274ca8003008001e730fc088006022fdc001e2d9ad00034,
  0xa0b5cc020a01f370003413aec800a821175800c86bb558002808001510645a8801e08005150041348012080052749c93880320a43e401420494700006080179f000a7480b008000298710248130080023903ebbc80060230e800142147f0001008053b900069080120859f4500009c80360264c000501e75a0002a13a6fc00a60800049115800824208a16ef0000c480ca0832e4f000168806e0ae22c013608005ad00e2e080c0080013700e8e0806c02c088000c063ed0005608324fd00025c80a05bb6b40050080152904480c803403e97c001e08000c13309008294039378006e08016d30060a4803028a5ac0018ac7e4c00280feb4400e6216230000ca227c800120cca1c008808004c72283cc8098080037706b15c807c0800a6f033b6482ea080166d002c3880280801697042a6880801268480028b56b78021e,
  0xd7c9fc0064080121f02b8848036080223113ff08806c10d790019a0802dd3011d64800a080006b1a77c8803e14ffd400160809f7d001f8080420802abb0b0964804e25cc2000142da8c801a8a65f48018c08006fb00aad080061eb28c000e080010d00e6188004080280d0103e080600800b3f03cba08038080df99004930800408002331d4d08802a73143c00b4087a8c000c131afc00200440cc01c8852dac02520801da503316082a4066738001209af3d500000c802408002a500db6c80380801625033e1480161381b000080803347000dc0808a08aa7950000bc80180800185080041901d74d000608097d90067f08156080010114592480d2080033b23f3208166031fbc001804460400320800167077bc0804e0801237000d84800a04b0f000180b68200030131b800050a33420002e0fd26c017670fe980012080028d01fe6481da08001510e4ec0816e,
  0x8006170970c08054034138000a2ca06c003014ccc4000c375cb4003c0802acd07bbdc8006080011901e55880c008006230abd38808408003b3006f0080080800a7f09407080340cfdf800740cf9a0000c08aea3100002880400a14a8004a08028ed0d2cf48064080015d08001a504c47d00021c6fd800400800eed21a3f880a4080913d001460826208011a100348c80780803d9702e6d4807e535d10001e080042d0572dc80360800df3012a68801a080051700799c804c080033b08003fb018f2500021a94e80084080059f38d55080dc080446f000408808a096d2e7000024832a08013570311d081a0080072700f89080a2152da4002208033670086288008080319100062880120801ead01b56c800a736680003208020b1000a64804603f930009808019450052a080302af800009ac5303400e6080741b00a70080ae4c234c00fc08001f308002bd020ddd00c60802275046e2080880803b59014c10803c080025902deb8800e,
  0x88ed1500010480460803c35000708803c080079f00cf30802a0801c09001e6c8074045aac000a0f6480000ebd35cc004c08018550080dc8054113ff400060267d8000c081770d000f00800e08bea4d0000448040080031d028f5c81e0083a67f00059480601dcdfc026027bd0402560804643002418802c0802173001fa080241877980016022d340026080103d03b5608036039f4c004c0800ce313c0a4800e0ab940005a180000b7d9354822c09af74016aaad9e0001c08002c500e808802a08008c3012d74800208023ad0286f0801c0562f80060079818005c080009d08000c50ae9210046089724008c10a9b4000c0804f91008e9c800608042b50019a8800478a170006208195bb00017c8004138f3c007208002a500e820800e0801d75000f7c80a00aefb4003e0a1940f000008809c080009508000e9047f91014e08011151c7f4c819a08004ff86f2c084380801f51004bd08108,
  0x80042787559c8040a86744004421198400340841ff300005480800804255000b2c805215391800420801af3000e34801e021dc80024087b98b00003080621630cc00b2081fd802e408001fd01f720802808006a1050eb080f008000c508000c707689100680a6ca00022080534500221480020efdf8006c0800b5d003bc080040802cdb001848803c080016f00c840800608619ed000114800208007f733d970800c08001eb0139188030089490700002880280801f9703a728802c093bb00060cf7f10005808010a5005ca080240e3e0800721bc624003e01e93800a2022414023a08002d71783c080be080332500642c80d40800a67107aa4807808000b50804dc805a03005802520806fcd00203c81b0080017b080040f00edbd0090031b44001c6111e4000c350874007208004fd013da0805a080110b0f84fc802a046938002608048010041fc80100802543003dbc80d208018b3097a88801a,
  0x8011fb41e38480700a36fb900000c800e08043690030e0816c03c648003cc87690006c081589f00151881589feab8032e080061f08a2f4800e168a1000280808885002340802033530000280fcc9000141ea0b800960800511080078d003a4d001803b4bc0004268134008c082bbaf000754802eccb2500014080027705a9e88040080549d00ce58801a08024bb0008748112080026b0174f080b036d8100316080796900042c80cc22c8cc00083eb5d40064080015b16a10c80122d6930001a080007f08005ad02cef5002e08003fd90d80080088ff690003408005fb0245b880180801e2f008e38806e1a2834006c1b03ac001e2c87080094080009d188940832c06bc4800ba0800133080040702398500644464e400fe0eccf0001608026c9000e7c8012116a60001208000170ffb7c800e0fd72000ea080037700bccc80d2080281f001b888072082b79300070c836c,
  0x8056d500cc0080ba0800c413456e480307e030c0008028a1400125feb580036084070f00005c8012bec198003a080065503e61c81be8b025803820e2a9401560813780026080dcbd00013c8006080169f004f9080483714a0000a6a83e400680808003002eac803c49d5ac006c0801aa703e41c8034081169500014480aa05a0b0003607a53c007802a8e40016080034771725880840812ab7003120808a08011272932a4802609d1000042080e6ab0022f480c40e310c008608049190031e88024080065500b860802208003f5007614803602ccd0002a519b7c01401002d40220467afc01587b3a3c00ba1edb58002e08000533318b48002080184d0020c8804608000c50538d4800808050e30008fc809a3183480078d24fc8006c08089db00054081e6366da400f0080100f1436f480d408000ad4e023c80120805b01000e688036,
  0x532bdc008a36365000100801c8b000cf0800c1c85b8000e080131909d994809c0803f0d003494807208001c929f20080b808000a301cb30805405ea5800084e77f8001e6a4744003c1327fc001e0800409007aa880300365a80066080006b28210c805a08bc82b000028802202d9e4006e08010af01c838805ec6648c0164c4546c0058c8db34005616a9a8000c080824f0012708012265d3c002205ef08001208000f1080020b02781d00320800161091a00801207b7340046080006d14f430807a14c1ac0064100002f0b9ab485dea207b80012080376100053c800a0983a0003208003d108005150047550012068bd8000c01f900011a0806ff70074ec8012080016700b7e8809618e174002871127c001e080004f08000df031a11003c0801279001f6880c008025f900814880d208000bf35d8348042080b04100c810806692025c00bc089833f0000a48046,
  0x8003970061c8802c080114500904080161e5334004e0439c8002408019b10010b080080800b99039aa0804c086ea7f0000d8807808d6d8000c08059db000780812e085fc6b00003484de060708001e7c5bac001a0805e2b00beb8807c0800989016b0080182bc83000980842a1f00016080243afa480058020bf800480800595022308809817d308000c27e2d000b21cf86c002a0411a800c80800bcb003de8807c065c10003c1af958003602822400560edb0000241ddcf8002401f6d0000c08007f70035f88058630948003208008ad0026d4800a0802af1009e708014084d2e50000c880b408005d5004a60813024ffc0045c08005ab002c88803208002f946094c800c11f384005808000fb010a04828e06a740004a730a7400340800b6f006054803e2659180042c5f2340022080129728fe008008080076d0202108036,
  0x41ce5c00501cca54010e1bcb1801b050ff98010c080003b0bfa6081ca093543700001481cc0800cb5452e8c80020801ead0013908088081f5fd000ae0800c0803b71004d5880540ff42000140801e4f0defe8806008000d314c91881600800ec3011538803c0a0bc00038080050944e150800c08003352abdb8800c0800355004d60802a026224000a418a280074080263f0005f0800449e49800b402c82000320228f4021608008231a431080d8810aa0004c082315300007880120819303000114800c082773f00083480720800f47002ad88032080042d0a414482700801a6b000dc48144080f241001abc81c820dfa4000c23af64001e080792b000e3880649cbc10003601e8940126081fdb9000f18800608000f15e97348032180388003a080095f017634800c08012c100acec80180a4a540050086cf7d00005c8016080006b08001018c6041000c082fd850003d8800608032150106ec8042,
  0x8016ed0670e0804408018f50b0068801e0805ca701a5cc801669bdf00048080010106f7e0801e080a4c5004dc4803008008a5052014806e08174800780d8358011e0805cdd00fad4827208070bb002c68811863ed48001a08007cd02ed9c805a260c000180080058f04b10080ae080af750027f480b40803979021ae4802e182fa0006e4efadc00880b3d6c0054215c4c003c08008db016df480242a914400aa0803701009cb8804e08069e50221d4800a01c9c8004a057664003406cc2400740803e8100332c81060800509008718805c0800c7302f6e0805e0607a4012e032ed8023e080d78300024c809240ba2800700fd7e8003008019cf0270d880684c301800180485680168080043f0223b880400804ce1012618800c08007cd0f8580804206408c00021244a8001c04d1c0005a08002a100b694801811f19c004a0801bd7020f48809a,
  0x9399400349dc434003008066cd0041c480361d7078000c0800125080023901fd4100420804bdf03bcf4800e081752b000160803c080a2d7000428804642986401020abac800303f9288000e0440b400040806901015114805005113c002e020d18023008006170800949002e59014a0cc884027c09e39550000148090047a74027a08002e7017ad8801408014e302213080cc0802f05001058802e080031d3485948054080d4950038c4800c080280d008c4c807208189290000a88006080467b0044c4800608000a7061440800c0808893000318803c01f1700062194a74002a080443f004e888046065934003c080364d00c99c80025a685000fa080040f4483a4802c080ef9500271c81d808072cd005c1c80180320c4001a4925f0003c0810453000118801c0e7a8001ee0801327050fd4801c081c6870003fc828208604d5000228810a0225a40018262fc400460806ac10002e8803c,
  0xe5ce000320802e07000974803a01f99801c20804d8d01ebdc81e08f024404d0080060d007454804815c0c40006d8bc980010080b0cf0005e880301f50d80008283e08000c24d8a00058080a805001d1081a60de434003a0a7fd0003c0697f8002c417160001208012bf001034808e08000a7080026b05dba1006c07b2b8001a87c4840046080d0bd0009a880380387c8008a3c007400c4080a58b005ea481c439a684007009a284007408001011c0ed4800a426978019a3f623c036632f33800183e1cf8001c4e59d0002c1740b800dc030ba0001e080184310ffd48026081ad5f0019d8800c084667f00004080220801f97023afc802aa6b828004808027950045488008080049d013f88801c8a8070000e49c75c033c8e7344016c08003b90800883004a7d0014353b840006080955d0003708012,
  0x808207000a6c8004080061100aa048018090aa4002402e9d4006617f1d8002c08005a70037608040080e29d0017a0800c0a5708002a080568d00423c81020809cd90011d0809808011ef0c1dc080240801181001718802a0834de9000334850470cb7c022c9b058c00da0800e3500455081001e65d000260265f40006081a7d30007e8801e0b7e815000004801e046ac00040080002b08001fd0ef34100440ad5480016060b4c002a758148003c080af5d00354080080512300030263db0005e08002e78be954808a0814fad001c80802a39ea84004e0800be901863082000242f0045c052328001608034a504254c805c08bd2a500004c80240800c0b001694804e0801b8305d7108016080026b080072700954d001202f7c0005672b1ec00465639b80018080134306df088020055e380036195944006408007ed02abdc80361187e8000608457cf0000cc8006,
  0x802a2f004084807e18e2a0005e03daac001a0801ae307549080460800e5904b7448086080546d0062c8802808019db0072a880268ec70c02560809da900ab9080900a8150001a0800481014c6c80540806aa30018ac8078c4d15c009408988510000fc80f008016d3019e84800808007eb00d354819c01a36400d42a98440054080059f12e0d4820e7ec798000608009eb30690c80c209d76800180902d800160800b5d067d7c802a17f478004208827c9000024803817aadc005408010f1003e8c800c066814001c08001d30190a4805a080007f080008902482900860800137364d74826a08043cf0212c8839052a248000a0808b09001e84804818fe04008c08008f500383c8090080574d00028c800c080013d0800239013f250028080187100ad34803c08001af2c892c80840800d850046ec808402181c0036083ab310003908018080a7bf000c60800203496c00a01b25d4006e08016db004040801e,
  0x8020e3108998803c0800359004ab0802803840000800802d710151008016080fd5100083480aa080079f02918080ac775398006208001b108001f305800d001804ad7c001202d13000244bea680010081b27d0000d8801215c6cc0006028b780078bec488008c09acced000010850e0800e7528895483da0739a0000a58f194000c08000b50245048014080aa3b00472c80d00802ab9000fcc80540953e6900002480120801693083d60801208013f300888c805a08008ef009558800e1793ec002a0827c2500090880180fa41800220800aa900d80c80020346a000240813f6d0001188076080e8ed001df480c2080015108003d100e829007608010e7031fec80a40c35ec0024089f95300008c806601ae6000e20802629000f2482ea08001c108003a9019f1900403e7be800ea093e1c02c60801d7d0014f881600fc978002408009f508d720801808000b3080022d030c310074080052f0800a63002af900340803979003ea08002,
  0x29fd4037013aafc004208025ab0009d880440423e000be08126490005ac801402a0040064080004f053db4806e08099d70003388054087e30004e08008270396d480fa0800067080006d05bc210258080524b00537080a2080dea70001bc800608aea000480800c89006bd080261afbcc0048042284002a9e5760001630a71c000e186b480064080337f009810801e0eac0c001a081280500016080240800ed501ea78801207b6040048082094700085c80580a5099700000c803c09a53c02ea2bc2280012109db400640802285002154803808027730007b4802a0811bf1001888869c0d21c000b2080004305948480126068e8004a20e1a4001e080075502b16880060b4f94001608000890237308030080267b00081080060810f61000fcc801e084f5550002b88018126eb8000208023350a9e34808e01f03800080800c736019b880700800fa7221cb88080,
  0x80038b00ce048048080a1c30016a4802a080003b087840801801ffb000500804ac502d7f080344443780062066304006a080003d08004bd109291003c4ac778002c8209a000040801ce1000cd8804e024324008001d26400660256700102081543f00208481c60804e9b00036080b03008c000160803307000bf4806c0813c9300041480480801669167844806208a1ea9000068805e09291c01a4080004909c15c83c20828bb900016080100803463085d40804e0802f0b07b47480201d063c001ea94138005808001cf028d58800e09812c001e3f7a60003408001d300eb98803008001a3248ce8805a0801a1700dbcc8032080160f034c40800608064db000cec80041422cc000c0800281490c2c806808f5cbf00004c800c081663f00152c81fe0803e0f055910818a08787c001208079070003d88048179658000601cdf40062aaab08005a04e01c006608002a137cdc88126,
  0x80009d040a58801a06e4dc04560800827a85e48815a9abcfc000607e4c8000c1a4bd0003c509568003006d038001208003d103e9c4800c0513240032024ec8002a0802db3040654809408001cd0bcfac80540bb0d402ca0801e1301c0e080022a5c9c007808003e53ccc748048da4f8c0006d883f00024320e7800100804799007ff8802c080016701b95080240802983001108805e74079c00080801e890020b4800601b77000343da7480066121dac000603ccf0002008e702f00005080582d048000202038c000a20800d0f03952480a0082745d00090c803e0809a4b000340806c0a34d6100000882ee0aa7c4044a08dd929000028801c0800b290027c0800c01a1a800200800371080038f007a49000608055b700803c80520800551320b688072130e6c004e0811557000b28800201f094000408002d70054b480140816bcb0022dc8070,
  0xbd4480003002fae00010080098f03e400800608001eb00864c807808007db033edc801e0c028803fe38285c005a04d01800069ac2dc000c080017f01fc84803408001250152c480080800233006cd4801e166fc000040801ab9112248801801cf080002080085d002bac805a03be70000a4281b4009621a4d00450175530016e08007130486fc805c04886c000623d3d0003608000b36622dc80060987e80024080092f541d5080040808551000648805a0800c2f0d42a48014085f80900003480362b12c0002e508224003208006a10bf800803c080041b01efb880460808ab50004a480e00831e0b00016480244bd99c01e46dae440050070214001e022250009c129fe8004608001910c1b8480c27184d800467dc40c0056084cb830000b0800a115494002001ef64005e080004908002830732c100261eeb540136,
  0x78320001c080016100d788801a08004d503b5dc809408000c5039c6c800608004eb02868080720800c310332dc806c080ed8b00021c803608009a303f1f88050066e08001836806801b003c98800e82fbfc800bc5398a000640837db900007880a208001e71df1fc802a0805f27015a80804208000b50194c4801e0801b370030c0801208202210003b480020800e5900147880dc08004939cd560802c08357fd0004e883b408021e902432080160800595bb7c9480060801247017b3880440803635000860801008000c135f94080606cc78000480801cb7002f10819a0803517000af4820456e7a40006246488007c080b947001a70800c080016f05c23880a20801051043a4c80140cb82970000048012080003b0538b8802208019810216fc80240576fc005408039cd0013a48038080112701d434800408029a10009e4808008007c3018064851a089b4cd00001880020800065025094801c080017f16d8bc8018080084100318c808a080006d080015b05b2490014,
  0x8008410b4af8801a4ba60400b43091ac003608088030001c0800624b594002a08ef4a300002080240ba7180052080063d00d1c480442053fc001e0843fe700017080700a1130051e157264001271765000100800e210088b080c20879ceb00004480160772e00026091048900001c80ba1035a0001e108b5c00366ade78001e091552f00002c802e0808f59003f608072b19ec400140830ea500020c800c4c0dec004008133bd000144801811c8a400a2086538002a080038b00bf4c8092039a1001e60804e2b00da2c80e4084f34005808016a90010a4801e46bdb00014991fd800a206b234001008002f90245c480420800745016980806231ceac03120800aed004f1883ba67b55c003414f7b400423018a8000c062a60000808032f900523080127b8884001608028f707fbc080300803cf7051f608020,
  0x805e8b0004ec800e08104450049b8802e08b0b5b00003c8048082988b0001bc806c08014e301d40c803c1289dc0018080abc5007374806e080003d08002f9114641001c0935e800aa08035dd000a1c81b602e0b803c485d4c0017604c8ac004c080050b0036b480080800b89002894800a09ec88003206e2c4000c06554c00b4080025701bc6480ba084922f00014081ce08025f7093934801c080232902c2a4800804f534002e3b1d80001808038330142b0801a0808df5002f2c807e1888a000160803ed705eaac801e08071ef001728802408016c3001e308014080047f00546880520534e401041e7c9c029815489c008a08000bf077bf8800c0800ae71149c08062081676900112c8064080217301581c824008008270bfb74812c081b3fb0001748168080006169273c80f60908a00018080dca900057080020800ed10c1d2c80a008010fd026214800e080022d00c3b080180800d791114608042846b2c000a,
  0x80340f0031388012080867d000264800e27a4680042b958bc001ec5990800160800a2100a9ec802a080685d003dc8804e0f693c001808021fb002afc806008063e901feb480800800035189f2c820412538c02380807f33001df483f80805a8500028480542a5ca4005a043978002a7e803c0024281a7c00040800a9f8c98748024080e0d700030c8086080015b080028d0121010006081a8cf000b54807608021a101927880060b5fd40026025b1000121762cc008e027090007e64ea8c0024080007f0778d48012080c0d9000768800611658c007a080028701619881542c1d2002a808005810437b0839c19e42802a602aed4002e474f30006e044d3400420800c770a0510800a0807e6b014a9c80080800acf0026a480460801511119ca08026783764003408027b9006a4480060803d750026a0801808000b3113970804e08025930ba6e4800804a7dc0070,
  0x80793f000c00802408003a102863880060800709b34a8c804490d2bc000c0800dbd0035e48030d8931400160c7f800012082f02900033c806602f07000aebbccd4001a063800003c080a55b0017d8804202060c0064080334107ab5c80780822f070000b484b005bf2c008a0800e3500892880540800049afd190833c0800017080060d0ff7f900260800617014b9c80480800065115b5c801231a7e8004608003c7005cac8014082c41d0000948040855f6c00260818377000c0880180801db7052168801e08090c10011cc8030080044304526c807002cea4002c0584540124038e140036080095f006d80805608005cf014d3480b2b562f0001a01be7400460800e95017490835008003c70484d08012b10d3c0064080096bb9ad5c80c824910402e8080650b0149e481ae0802069001c3880300800133169488808a16fe5400080831c850003f480361f4c3800460a6e0c0012,
  0x39efa40016295fc8023608004090067dc80f04fdf2400060800329120b00805a08039b300073c80400812f3500032480240a0ca7d00000c802408005c902f72480cc01fa4c00680802063004f0c800a0807a23013440800e08004c102b9fc80160800481013248804208003ad06a2fc807808000970528b4802a76cbf000382a8a4000048b9a28001e0801db30061ec805008062ad00037480240802ce105f22480240810583003a3c80280807991000234803c88be64006c08000e301eeac806031b6fc000c080406100a08c805a0800d0f06e82080a808002578afe1080060800a8b0b09f48102b74ec0004e08000c509d1ac802c080cb63000344803cd38d64008a080e71f001340819cb126580030081fcc10003a8805a70877400320366700222080684500118c801008000430872ac81f801b804019208037c90057a8806858d1b8013e0812d6100072481380ab44c00ea0801c45000cb88004,
  0x7c26b400200807cf700040c8028100002b0eb98c804a379a0000601c9f40009c093148019e17173400ea09d6d8006008cfd800220800d853c7adc801802eadc00f602e3980050553b58002e17a054003008002ab4e08dc802a080023308003a90093d900080805c33000a4880c608010b1003df4801606516000ba080ca39000444804a08001f70800277015d790024081070f000ef08016080247f087924806c081c693001bb4802c0841c4100016480643582b40222080103f0219488150825df801f8080052f01ce18811408745af00003080781aca00002c08001390d715880f40812afd000240800c080191b000a38800e08231010000ec8024274db40076124b18001e1fa994000c0808dc5000d44803210bbe0009c08a1e1f0000c880520800bfb51bfc480142169a400120ef128003c08000fb647300811a0798f40024080016f04735480240b249c045c,
  0x17a5f400241aba4c005a08f7b6700006081f422e338000695aba4008a10616800300800371009d5880180b3e91d000008802801a328004208008f9006e648026a09d380042087faff000044801e080016100a3d880f4020a0000140af197700000880100628f8001a080107905c7ec801c5efe2401440801aa704feb4801a047c90006a3b67fc004e0800dcd267120818612b37c02b20c135000600802a250042f0804a28189400300b8d44003a22d598006008003df0463f880383000005b7dd08805acc46c400b408067cd0003d480d608001670372f08132080004308000e90f9c550096479a00004aa5b314001844155c0060080748d003ed48042080088330d658800c3d9d600060228be0015408027550a72f8806808009d90173d8806008031a902d8d8800412c12000140800971001ac880760806fbf006a2c8138080c2530013a4821c,
  0xb9a1dc001c0800c5f00567c8020080017f00f74c8006a35730007e08004930961b4803008004c7003bfc802808040bd0205ec803008072fd0002948078038c34008435dd2c002441d984000208002cf005e6080843dd88800460801a110052d4801e0716d00024b675e800200809bcf0004888034081c1870002a080fc0800c951e946880b45c0dc00120080065b08007d300300101880800053080016f23b551015a08021f5069a148098080cbc005874070c012e1eee0000288d237000023aae0c002408e8dc000408000c108001af2c4abd000e65044000beb29f14001a265690010c03175801c2081bd2b001b0c807408011270034048064083a849000234801aa11070006c02ab38003008001fd080038f00f939001c080f241002a60801e08019450db744810a081165f002d10831e080017501c0c480280dbf0c00381098f4004c03dbcc00180800287014bbc8018,
  0x26fee400400813c1b000dec800608003470056408068080013300ea70801e08008a5143dec806a0800083080055705cb2100aa080046901087480720228e8006a96605400680b2fcc00ea080018d039e30811e2b94c4006e0e00780030c63a880172080003d03e66480200813a99001a7480d20fbd50004e4aef6400341e3eac006c0801e8f1a25e48006cb8218014009c6df500000880880e9dd80008080136701ac1880dc2b1eb000500808cc500727080e8125040005003af60003c08000710644f88010080033b00a848808a08003a10061748330d18e84010a080120d00cd00807008da8d500006080440ddd88001e2c6b54001608073bd005850817a08001c915e1cc8008aca6cc034883fe94000c080015b7ef9dc801e0f56680036082180300052c80300d9744001237598800cace607c00140bd0f400ac08649df0002648008,
  0x63c20802be081e8170000a484180800a67002e8c802408028f7001a4c80480800ffd024b1c804e080188500757880022ba624001603cb8800204d8688000a1f524c005629cc7800040306900036080017f442fec802c3f841c001c0800bdd24f75c808c080082314f6cc80040807b710013d480060e8f08001e080d58b0053ac80b6080015d08003d7026aa1003008b9c0001808006cd010150800a17718c004e0809e17000a20801204e00c000e08002230c31a0804e75913c01e6083059f00096880ae0a60c401b60ed850000a080037757d71c803c859e540030080127d03c9b4800c0ba50400aa11384800580803b59004ae8802008003cb03f6888016080146f00503480060806227000ab08042080055d002b44803c080d9570003cc80ae0804bcb00dc988302080f56b00135480fa280000729e5608054080066500685880200805db901c528809408003e5288510803e0af36c0024,
  0x80204d17280082828c213400620800ef95b0058811e08007ed00365480e01719a4009c92eacc007cc839c4005a0800827008058801a0801d21004a4480123bf900009408001f700fac88014176470005a083a079000154801692af300030080144d022290806808002e30a0160806c080013302d3c880de3854e401e62993c001cc0802659012b88805c0f503000461361ac00060e791800480800a390ab88880e41c9e0003e4080009d0864a8801a080529d0005148040080098f0046d4801e0819c8700082881080801bf70f32588024107850000e080152b00f7ac80480800d8500373c800c080566b00593c801e08045c7001730802a73219c008808003a1181c44804e080308505d8d080020918d40018b1b6cc001e0805293016d8080ee0801a23005a0c802a0808ba9000450806e081193f0005fc801c08184eb0001148044083f90b00008c80c03292dc012c080037300434c814a,
  0x800e0920fb2c8006146640003608f2fab000024800e2ca78800100800b11076b188048071688000c073cb0004e0803bb7024aa4800c08003fb019284802a081188d0009788024080059f009ba08012080089b02b3ec80180287dc003c60512400f03ac4940152bcd4f003005c57f0023a2be8cc03722ed4980028080051b012e588036080042d29aa8c800e0342a0000416828800209010d8001e080a331001264800a08004691f924880120836c6b000264803c0800fbb3e7e4c8066080f2690007e080120801a03002c04800c0801139008bbc806c177774001e08005cf077070803008197bf0002d0803208099f1000c94801e082f417000410801e025f6c00840801945000b9c80425422d800343cf960001238efec002440d19c001e088b999000138823408004257c6ef081140edc1800440800059044320801cdc1ce80122080025104926480b2,
  0x803b4500769c80e208029e900cfd880062cc784003e08034a5000d1080781b1f600204081412f0000e88078237ba8025c08057d10006f0805c077dc800282129b800060845e510000b480a80aa5e6100000c803203b0f8022803ccf8010c080131900d8c0800c08c933b00007880500807dfb001b58801e53a05c000abfc86800080647d8004c05aed00024a1efc800a2080025100786c80420800b930cbd00809204750c005e0800d010035a080ae897b4c008a0801b2310b5d0814c0b5d1bd000008803c1a4520004803c7f0012c022fe805da18f414002608002a5a7a50880460800de502691c803c1186a40008080743900b7bc80420800b2300a3a08010051900001807a430009e20221c001e0a0138004808004a3096e1880788b55980010080025100cdc880320801a1104feac80580a7c64008408008e9044a0c80a8,
  0x12162c00ce08e07000420c040f30000048082080da710003d88080084d12b0000e880100259c8001a080049d02bea48064080b91500063c802c0808f230002fc8028a77d1401e03d9d7c032602db98001c143e20001405b5980076081034500065480180808c8101293c80ec1215740076023b380020080187d21545880121deef401d8a65324008c03beac005208057a102d198806608056330082a4809e0c6580005a082c3a50004548076311820004e095d240032080c3950006a0803c0800fb3003808805e119ed4014c080f17b004cb48238080abdd00177c82ea0800185073db0802a080006d29255c803a930d9800240e2440005004dae0007e0800e2f04b0dc811208005d500540081e8a85b9000160ef55c0036515da800a20265d40014080095502ec8480300d4b0400220828da10001c8804408010a30023008012,
  0x80b449001ef0812e9bfaf4007001d784015c050b44005a0823e2700019880140802c93046b80800658060c00b40819ba30017bc800c820ce40084081e30d000ee48016321b40001e0a8f6c000608000c708003d10166990014080332b01d29080284263000086084f00700016481da662cc0003609932d100001c8282082576900049081f008009ad001b3080364ec714001a08016db0115d080b40800d3d1b992880b80800b9b019b788068081fa5f000308800a082ec8b0000e480d4beb8ec001c1f5ffc006e0a3e60d0000088040b1a728006c0802c81070f8080fc08007c30086e8830e08001c90359cc800608000c7014aa0806602944c003a081fa5d0005a08036081b1c30000fc80720d323000022ae1440036082f7ef0001a080240801ab1006c9880541df770001c539c28002452e9300032080062b002e1c818c1ee40400643715bc00e046ca540130,
  0x85914f0000b48050030d7c0054024394001201b5e000100801eef068e8081880800119044890817457149802502bd328038c084010000c085cb0f0000388018477bc800900802bf9002728801e080d577002464800c08de1a900001c802208001252af8d080865ef214000608002396c90c8807c0800167120cc0802416c27800840803c53000870809608000431c938c800c09e6340024c2952c007812513c002a5249a000301569c0001808001390c1bf080d408032150059c8801c0801675001230808403bfb80030502f6801ca08000ad082eec8070080a3af00018c80087437040018947a3400c408016250017ac808c01b544007c3ad49c049a0620c800880800223026f288002129cec000a0801e0701e96080020800b650804f48084084c3cd0000348006020fa8001e0801fa50030d4808211041800120806ac10008f4802a,
  0x3c5c0400240801f0f11c55c800608030df001d1080300825429000090803608355d30000fc8044080059300b55480a80814d37001db48156533fe00040438660004e080368f0369b480300803127061a94800803cf1c000464da6c002a080124704444880303731e800121767cc000c0800d8d2e265480060809203007410802a44b164006c0d4a3c00060800c5f5750e8804e0e0eec001a4ed46801600802c0903b8f8803c0831a1d0000f081a6080f60b003f7c801c233a0c0068080702700092c80460800d1f3e9bb08030337f5000140824feb0001a88064084ed37000060806203703c00b40801d4b021fd4826a14cf2000108a2d000122630bbc003a0277c8002a080010f080025700ef7d002c0805dc700037c80840488b4001208005e741795080044812d800420317ac0096101ad8001e08008bf8c300480ba0647e8004e644a840030,
  0x8213cb00045c800e09386800420804613000f748084080bef3000154806c082be250001348034080067f00245481100802c3906ee8483fa080009507456882fc08012230901c0802e3961740048083442300009c80144935c4002821135c010e0807bfd001bc0811002d5e0001c07fd58004e08004d515e6f4800c0f6ad400065e3668005c08023f9080110800c08a7b1f00008880240801c130024d0800a04b8f40078080045d8122ec803e6ed43000280800fa70029408014084a659000208802a75e3cc002e08006d901048880180803d3703f1988026710b240018080161916a854809a08006b902440880c2cc8d5c024c2f69e4001e40e43000661320440028086194b000234807a9b6260033c08002d70548c88174062bc0002e081141f0001a480180e29bc001e080da8d0014b8801a02501c006c0200cc009a0509e800300f3228008a,
  0x8171410001ec80ec0456d4028087a41c001a080958f0080208064080018db077c8806615240c0006080013d080025f06df8100b008158c500092083ac0427f8000808094090003f8800a080a05b003114809c0801ba700465c80de129990005003d9f0010e3b860c001e0802303017ae8800a0806ca9020814800e0801079160d48801c0801051021b708006080025708005510118750018080016104d6dc8012080024100f8708026080092ba2f4fc80701f845c000e0825cf9000068804e080473500370c800a0806bbf002e38806208183b900125c80280e7dec07d40827397000d8c80ea029e6800180800b3f02f0e8802a09b2d4003c081800d000d2c8024083d1a700030c80020801a11162860807808013bb008210800673c394008edce1c80026080676f00205c802408cbc4006c0b4304002e08000ad0348c080b0096860000608031a900a94c802a080833300b0808010036720003e49e6340058,
  0x56cf08002208014990056ac80146b09ec006408015c100377480060803325000768806e2043d401921f2ae8006cb724200016082839f000b04802608008e90086f880220459b40024080066501b174803e0c5da0001678777c00480c4e6c000808007ed06ee94800a08000830705c08042083b915000114802a08002810066a880080cc058007208065ad000b8c81a43cd58c0378ba87f402ac318f5c00360947b3b000038800a0891bf700006c805a08121af003c30802a08019450020948018086b7cd00015c80720801b0500f228800e2a6f04002808b507500006c8062c6f7780144080061f028010800a029bd4001e0800f670027c0800e02db5c006408008831f41fc802a080006d080041b0351d940180800257008f588006080160f02376c801e0800aed0da430804e08001bb01b57c8054080003b0f93548056081d7bb000ee0805a0800fa10fc73c801608001af0120c08030598020005a,
  0x80818900247080040800c610a6f9880200245680036230d2c004208008f5001ec8801e081f7e1000a6480820800283072fd8803636cbf40008080085156da94800a0817a8f0001988060080335b0354d88006080071f07464c8092080db1100084882bc08162a30010e084ec08021dd000f7880ea04bc9c0006354288007a0b7ddc0006080038b008b28804027d038005a0896b6f00006c80bc080057700454c801679d490008408007ed61ada8801408a7d350000208028209f10006e1ab55c004c040254000808d5feb00001c8006c43280002492402800480801c8d04ede8803c0e8330003c08006496d961880121c1f9c00340309cc00c0081ce1900081c801408022f70024648028792504004a0410600084051ba80012281abc067c0a077c005a0e2f98002004b668001e0e2f7c003c9ff40c00361920b80018,
  0x633c000200800b2d005f008018099d1eb00001080f6080277f0010f48316080238f00142880120d89cc003e08000c10a7eb8800a084c5b500003c800c295794011a14731800560508fc025608005a70cff6081a00800551075920800a0200c4002608752210000408024083dd3b0000b88016168a1400125a4c0800180806ffd00979880500808a0b001588807807e4a8002a42d7b4009a0800f0b011ca0815e08011a708f08c80340802a13000834811a0661c802d2650c3c002e080000d0800511119fb90014080010d01112080040800c070055388024c3b31000b608021a104b13c8028080f91d0003b4800c07476c001e0800883003900804a044474009a0a3c38031e080178d001644806e08009eb079360800c0801597006788801c080007f10c1108032d7fe240084080049301709c80460803f0b0027a882d80804bdf000de8802a11f554009608017e90009b880060800a9906bdf48006,
  0x800c5f22b3c0801404b758001e08009d9001fcc800408013491a40cc801201cbf0000601f4c4006e1d17b8003c02f3900052020bd4001e0a2d50001e1db3d4001e08000710374888054080085f00207080320800d6901562c801c08001cd042c54802a08004c1023760803001e6000084136908000e0ab9ec008e080008b08000a3044341001408005a70045888454080229d000810819a02a7dc000445ea3c006008033fd00fb4c80208b9534001e3ae4b8000a1d5bb4008a23973000066395c4003808029690011e480283ae774001e080064900a488801e1ac91c005c130cb4002e0803c5b00559883540801511018ab08020080336b005110800c043bf8004c02292000aa028334002214c688001421cfe0002e35433c0026080540d0009b8803c740f80001808a443b0000b080120800709008da48076,
  0x39003c00260804aef0005508028080028d0187e0800288d6fc00a0080049d0109d4802608000c1080059302cfb100040800a13040d2880a4080036d1dddc083900817c2f00032080c0080220907fbe080780805243029e70807605571c000e08122d5000158804c8ccc10008459c4480062080034700eac4813e722b88006066bbe8002201b84c003c0800e4b006c9c80ec0acb04010216dd100046080109d01e63c80060802afb018d688066039bac000c773514001a0802e6f05b840801619bb94004806249c0060080103900360c800c0805527006a2c800c180001191383c808406489c004408019510013b4819203bfe0001001fa40003693290400120803b81001170800608067cd003e6480aad9255000400e31f0008a46062c005c275fb4037201cc60003a080013d01862480b4080008302f574806e100002b9aa1e880100215580084,
  0x6cb90004c08001073760c881a40d41f000140800511116ca880661fa5f400340800293064d4c803204c9d0006008007db26ec90809aa1111400120804b130036d8802a0808dcb001044807a49c810002e0310740044a5e87c05ce080035b1bd53080420800c070803f4802c0800cf102fec4800a08002510174c0801a08006cd05c8b480166cbfa0006c0800a1f011328804a02168c00600b4154003408000ad08fb2c80120800335077628800808037490092a8800678b3d40006080a939002800805a043abc0004082f76d00018c807e08077e1014208800c02b950000201c3ac004c080025f27ccfc848c08003471711ec8006080033709105080260800a7b02951c80880800c610026dc8006080136d001ab8800203a3ac000a0801159246510800206affc001e0863d930000d080ee080ba7d00750c80320800083080013725c61101604f4790015c08002576568988014099710000a,
  0x807e050031c4801c85f4ac002a080002f08002811b04e10002080f6790003448028089514f00005480444117840012080cb87002ce080ba042e6c0030080207d004bbc802e080015d04d190805c080c28f000b6880580802e370b67a8801a0800f6b00416c801208003cb01cff0802e1eafbc001a08c540700002081442420d80330143a2803780a7218017a389b540052dadff00020080019100f6108040cc21f0005a0854f3700006c802c0801051004234802a08008f520c390805808939e9000060806c0bddf8000c0802ab90afe908048080041b0043e0801a08059d1017bc48078dbdb340052080257302ec68801e0800b6f0037ec8024087183900009c806008002830bd06c800603cca8001408028c10195a080be3a97c4001e082993b0005288180080038b2991a8806eb2a0140112080357d0149b881b24581dc00a208009f7003c80813c15bf5800ae08007c9004f448182446d0800fc,
  0x8061c9005a1880026ce27c001c107844003e06b320002e0801e010b429481940802fdd07267c8126024830002205ccdc0026080004708000a30e0381001e0800dd300cecc800413b60c0006080038b010ef08048464520002a07716c00140812f0100014c85140800fbb06c894803003752400240800853069d2c800608000c1087ee8800808525d90000f8802808007d3002868826c080163900cfb0807608514c006e080014b0293d8804008008c3002388800808005151d8ce8801203325c01540854a0300003c809608001010102c080080800aed495b5080040ee038007a080545f00c2a4800a081a91b0022e0800e08013d920dac4811208000d308001150152a100a808001071781d084c80b268000140803761008b18805402d3d0007e9d964c004e9ded7800120807ba90002e4805a0260c00118080067f499350811a08005d51ac2a4800c08021d700606c80c26cf8c0001837d8700012,
  0x3a1e800180805aa3015f78802c08019a9006550801c0800427d1f538803c080006b036d808036065b2c001821bcac0066080110b01312885d62a380400cc678f3c00b4080169702f4e4800c08000710f03fc8068028f9c003c02c564001e08009a90a14b080043b59680042080e3ff0009cc8024080042d003c3c80d208001e70b47f880687d3218001008016a9031d588002080049d22214c805208047cb00a2c080680998cc10000108022030774001404b92c001e080650b0003c880120896d4001808029830016048022080077313dcd0805c0800bfb008bd8802215573c0080170884009c08007f700836c81680a03e40216675f8003220473ac006208007c3005ea881d408005091664308004080048b0cfd38805404512000360800a49754c44800608005db2a2fb880188facd8005a082a5750000e4800608007b5009b58801e0712ec00203a7fb40052,
  0x92e17300000c804e0800d792e47a880680c7e0800060801b4700274c801c08061cd000c9c800c0515f4000e14e0c00064cc5868000602aef4003e0803ebf00097080882389e000c208037010057c480e4084f1f900008c803a08004e10047a0809c127f98008c85e650003a0c57e400080df17403be080ceed000ab0800e08bab4002a0b6020002e080b6b300030c808005cfcc007008000a7080035905cae5002a4241d0022eca9be402d801ddd4000405d54c000692a990003808077a7002fc0804c08012c10026e8800e0b5a5c001e0800abd0114108012c535e4004803582400760805d7901bc90806001c7100020da77d0008e0800a81003c8480801d5934039608016f7018458807208011fb0012ec80349ca59c00900ed8ac00600310bc00560800269336e90813e080884300290c80240c7aa9d000004800a,
  0x8064f7009368801640437c0008080071f1cd8b480fa102e88000601bd2c0038070d1400360803463043de082680800047080006b059011028a07b64c03de080d9f7000a00801608277f300072c8014080661d000a04810002fbec003c0811b130023f48014080015b080015d01526d000a0cb448002a08004fda783d480362aacc8000e0f93d4002a94f8b80064087f00004408002b3009a588024891f50001e196844004c080398b054114803608000bf08000fb047c11005a080002f08000b507ebf5009cc384e40014080348b01219c80041930a40068166564006a03f690002c0802ba5001258802e08028f70026948024080d4b1002f9480260800685002a888390080b2fd003638854408025930c5f4080baad8efc005a080ffef000978803221085c0040080166901c7c48036080142f0bbb78803e35f18c00180800a21a1e40c8018080101f04d12c80340917340026080371b016f88800a,
  0x8000591c6ee88034098d600008080644f0005f0801803b02000a098952000c22995840144089b1fd00005c84f60e8cf8007a04b0ec0064080193102a4ec80920837b010000c8812408002810084c0800c304188001a4905d4000423811c000eaa08d0000a080018d3e83a4804a08013df054f2880240251e00028d3ec9000420ad464500000c80300800b1153177480240840c39000084802a080006d08000ad169d11000808008590f68808022080808d000d14801408101590016b4801c083f9eb00029480c291014801d2080008952d51482880ac022100000c82a808008dd00d7fc801639e388006e52e16c00160803121000de0808c01ffe80118057858008403ad70002c02f318004c2294a0001e01cb0c0038080003508000c1144cf5006403843c002014199400125c7da8001e0f2b84003acf7ae8002c0805a7f0043008024,
  0x3d9a14001c0322a40066080033568f10080cc37795800f83f137800d80801d21083de881aa1ab82c01d408250d900040480600812ce500052c802a90bb18001297ccf4007008006c5002724808c08007eb00512c800401cfbc000608015b50052f880180285a800601f73b8002a0802c0f013854804e08001f34c70e8800c56e77000240800a8501a8688002080077308b18c812a08107ab0021908434080014b08003df04c859012c08055390042b08042080076d4490bc801c0abf3c003608006bb08006fd0046390006081b80300008480aec12a2000a208008e100a0d480120806cc70068b880840801a0501bed080240801eef0107e8803008007610080b8802a08a80400180800a7f21ea0c8078092e2c0008a2f154001c080fda900120c802a0801e0b00cac8803c082a18700060080b613976c0018080004303ba14809a08031b1000e70808a0c4644001e08019db030660806e01b79c001e,
  0x803cbf03a2c08042183b1c0024080252704e7148054080d28b00024c80620b0c3800d008077f9012d68814a080103f01d9348332080035f00c1f0827608045bb00487480ba18ded000100c98100030080730d0008d080380c41200018080152515c3b0800c08028f70011a8801640974c003208020650e4ff8808208013eb0096848008080871f00f85c80944fcadc006e0816a23000130805a08fd7400280e5764001805f3640008083cad50004248040080013701623c81260889e9100006080980800e17021e3081181854c0001408006cd04e908808e0590dc052a2197a8004c0800a672265f080909ca2f0003c080474d000f4880bc08007e10b6c0080646373f8004408003b9087410801c03880800860ed664000a0800f470014b8801abcb49c000608178f10012088024080358d000550800c08001c9db44d88024025cf000640800af1003cd880b60803299002fe4821c,
  0x80022db9a764801009ba4bf00000c804208000bf01ae508020251db0003c699668009408001cf00dc50803e08356d70000948024083791900031c802208093d700a4e88008082c5f70001b8801c080003b11c16080a408119ad0025d8818c50d44000220818653001e0c8012080088317c028800c0801aad1f01408080080229d0008c0801c58c15800060800a3d025bcc804a0a9a64d00000881a4080010d08005650225e1036c086338005a01d8f4021c4c0124004e083343f00034080120325dc003403288c00060b374800a217dedc003ca486d40048117abc004208000f1016068803c08014d5004e608006080a7bf005544801e064f680012304a4c00320691700006095e04500002c8016c45c48003008056f30047e8809c7fdac0001e080bc5d00a0a4805a080cb030083d080060800d2103a7dc80621ed400002808265550010b080563e666c000a08009d90203d08018,
  0x80750700bc6481be080564d008de8801e139cf400781efa3400040819bdd0001bc800c08006c50358bc8060080092b5acef4810e08076c3015270819408014590b2a68807e083637300008c80480801645002b0480fa080363103a3388020b5697800be0801c8b0011ac8170234f1c001c080c9790005648026080285b00ba88802802fc58005c0842619000280801c2b09380476080a46900490c802a067dc800100800119091908801808020110060d88020091f34d000038804c03ba600032104d34017e1af58002be08037a9004a34801a020e90000c08042dd0154b8802a0886bb500007c800a08006fb006e10801408033a3000f38803608000950956fc80160800751031fb08030aa6d90000e0801efd0959ec8012024ef00018080092b255dc0804e080006b234dac804c08078950002648272106ce8017208004c70257dc81f2646b60018209c95c001802096c004e0803aa9001450804e,
  0x80055702f994805408007d3026694805049a1a40088081f6570002dc804a08031f703ba988030b4af2800168f27ac0026146a40001608006fb08ca9c806c08091c90005dc800208004d5024fe8804c080521900522080360805cc902229c80020926a5500001080360800133316d548040b90a9c0014090bec0024080db55003adc805425c96c055c5c5af4004208004fd37df7080c80800bb709be60801c080a8e5006588800208015650bfd4c800c080061f24161c806a08dda37000018802a1c4c4c00260808df5000a48800c080a27d001b808288a31f90005e080006d080083f025345007e042258004a0801357001d84800a01a3d000800800035192a308046080004f04778480c2080031d2a1000801e0cfa7c00580ff15c003e78d738039608452990002ec80760800a3900168080080800233082a90802201ad3c00240802033007a048042035a60001808002f50b9c1080d4082b3030004d880ca,
  0x88590006287c76c002408050ef0394c480060a6478005a08000a704397c80a0080002908004070e883d015c080147528dba480920801a51002c4880040b77800074087875100003880600800a3107983880400810051004ba8803202dd2400220809037001ad0806636935400860359c8007c08002e30055e0811a23067c01b203fe180054080177716fae080100800cb900288080680800737383230806a149a5402520823fc90001088002080094301007c80280800fa7143bec80302286e400680c3e359000004805a1bb600001e080092b119fb48106020c5802c00d5a5800dc0802b6d001f80801a08003fbd58b04801039abfc004a0800515068828806c080035b156740800a083989900006c802408013f9012d14803e10ec08002a0802665003a94803a080119b13e2a0818e080298706ec3c8034b96f7c004a035e280006080115f013664800a02e7e800867549f4016c,
  0xbc9de8001c0836115000090807481bdb800360801c130027ac804e0802da1029360804e0a4b54003408343c0078885cfc002a08001c900cf48805c0800b0308ace0800605cc9c0090082263f000134800a13f4a0006c0243180006080485b01ac6480f2080033d0258c880700818df100028880480800ed116a298826608001671be9bc813c02e52404b0080013308002a50a87d5003208000fb1ad3e0805414a928000a08003350081fc807808028070005c48078080022d7f4c7c800201b580001e5151bc001e080a9870002f880166ad274001e080031d0571e080200afba00006463444005418baac00549cd0f4002a08021c102df50802a8c4224003c08081df00040c807e048c6800220758ac002026114c01480802443004ddc82ee08000bf02f178818e080048100391c8054080016f05b46c801801f09c001e5103e80060b4a4f8004c,
  0x8004bd510da4800e080158f008ce0803a02630400022f8fb8001e0800dd5006cf4802a5998a80028a71f1803240803dcf00d380802c07337800e81db9f8001a4d4a0400280817f350023dc806608050ed001e4880c8080110b00312880100800fb3004ab885cc065bc0003c0801f9d0af798801c08024df000870800e08006110042ac804203665000129e55dc007001e12c004808029050050f480080801aab08e5448066b67d00006a045b34003e47ecd000120801cb703ca34800435ce8c007abaa970005404e65801782db4180102ab77f40012080118d059d30801e083cfd3000294808a08005953e3880800e080028700763c807e08000d3c68828800c08007c3056b30803a0802c9f018cb4811a14cb98005085a54803700800443040f388018023cb8010408bec0f00007080d81e0640019e0d08ec000409e754001a,
  0x80263b019870809a080202d07761c83e60dcbb000780803c290005c080120234ec002208003b9006d68801804fde8007e080ce65000624806e0800cf10d39d0801835ed20001082d880001e0802e5b00bb5c80060cc948003008002dd29fb38800c0804429000b4082240ec3a802620aa97c000c0800a6300efc4804808057c500d2cc802a08011e7005688801ab3617c00349f3e94003c0868309000144801e0805c29000378805c08000499bac50805a082577d0001ac802217be78003661ac9400500c328b900000480be0c0db003e0aa29d0002201c95c00140436f4003c3f4b94002208000a708001010d4899006203747400183220fc003a08005cf002be0802608b6b404ea077640006e03e81c004271b4e00040084bd270002a08002485ddc000401bb94003208005b30053908010080028327123080720c6e4c0018,
  0x804a450174bc80b80270cc001a080007f07d000c02a0c9a84001e08004a3017030803a09c2ac00140801949013ccc81da24526001f201a3bc04980807f3d0002b48016081e0b30001e0804a0800b5d001b8c800401cefc0014bbdd1400221f56d8005608091bb000efc800a089c96b000048807e02318400420813a80026022bd4004819e614007c05b62c00b0118eec000465721c003029c484002a03f0780008080188f016f48804c0807b01000600803c0e9ad800d84b7818009c084c69d0001e0806c14a8b801a6080014b024644806c088d3c0054080259d001ea480ac080b8af00018c801e080125f0066d88024080033d0df02080481cfb90000c08605801b808019a9223b0881980afa631000008805801f6f80048097aecf0000188062071ad40012b5693000540801acf01e698802e08007f700bed4803e,
  0x800b57006c7c800a094b853000030808668986c004807ff4c00a80804ecd017edc806603159800d60801bbf1a490c80a2080a94300016882be08006df2bef54806c14634c01e80812fcd00028481fe0815d730000e88054081982b000e2080dec4b9c40018080cd09000b44800ad7f2e000182941500024080096b051408806608005651ca8a48096daff700062098aa3b00001c800c08102170008d4801e0a7008014204c44c007a0b5a2000f605297c001c06de240060083d0c100011480421ea1b8001409f1f000b20269dc003c08001d3080058100b2ed03180840541000294807817ebfc031408086b30004ac801e098410003c1a31e80024518d50001cd74528002403ab90003e3cbf2c003a080075100aec08038497ef000940444780026080029578337c801e21a520005e08001cf230214807e10fba80122,
  0x2b9fec002031afd4000a080074b012090800608004090b8efc803e0800713022d38803a1c8e6400120850f4500009080b6de1e94001c554b2c004a16d3f800d0081538b001608808001e998002e0800359264ccc805a1356d800629483a4004608164a7000198807a080022305d25480ba0803cdd03b510802808009fd251e80800c273ac8002a9fda340032b530f00120088733d0000708082080336b0009cc8210062214020a1a59380006d26294004807fa1c0078386ae401586061cc0006025490000c080062b0031188024080067f019d5080a66d467c02de080018d99fa7880a608001d3007c5c81dc14080c001c0800209601dc4802c08004b1018e44800c222604000a080b1730003a8802602bb1c003c193a2400d2767620001011ba40002c0801bd707f928801009ceb47000018800e081531d0000bc8024,
  0x8017c900268481180809f3700030c81e8080039700b764820e080161300394880080805beb0081088066094fb4001e08024290f34908028d5a6e0001a08018eb00a49c800a080091d39109880307724e800200647a800120803f5f00563c804609fc480018051b2800380800067080008b048fb901060807ea7004e0c812208000ad0320c8857c08351350006a08012060d0c004c08000fb0b2a64803814b8d400302fb77400600805cbd009794801002b26c0050b44604002208002930ede108246052224000e1aa8c8000408196f3000120804208015170b47d48080081e77f0002cc803c672d3c004c080570b002bec802002b69c001c01e06c00ea1ad48000120800761017bec82dccd0df400385396ec00400800bb906e8ec8020080047f003e14805401d4bc00240801cf9003244817808017b30c725482840806a3d00098c82e8040c6c012c25f9340040,
  0x80006b0fa35c801808004c705223c800e0805f77002bf0803601b1540058080217d09e37c800c0801ba7001584801e9499800006033444007e041f88004e08066c500024c8062080002f04d0a881d40e93500006080546100e7ec80a608008590192a880300804729001878808c0b3260000a0db7bc00a208017b913a17884be088db4016608020c30c5400807a080091d24e1ec802802a21c0092080075711f4b8809404e4b000500801aab002ed080101f959000420803e290015cc80b69c0bc000e208d00990000548002949a08002a02224c00c6080096b2ba36880460800a9943e8c4801e0844b4f0000f0800c08016ed2b7d1880244e1f50006e06eabc004008017a5040ecc80380802fc3000fac800a64fef00002026534001e0819cb1000190801e0256ac001601d92801460333ac0160080023904239c8252258c48010209654c0008,
  0x80f60d000348806215d564002e8c30b8001a0800c6d0032b4805e1019280198a7b5d80282080061f0948848356080095900bf38800c083c9eb000050805e46a454001807d2a4000208000e30800655014f01004e080cb3500022c80de080f241000b18801e0468d4001608015c1061d408032080011902e424801e0957d2d000020801c08005930097688066afb534003202a578000608d95c000c08102830001548048080385300153480a80d604c0022039db000080803ee701f7e0800a080150506a8b48026022d80003c0804a8900c878800cd04690005810e3c000840804e4f0010f8801e081986500009c80240594b40036085cacd0001c8800c5096d0004a0b440c0018022c6c001201d1c803520896cf500003c8668082db35000064806c08043a9000d04804208026f509f2f8806a080187f015dec807a080d5fb0058d08006094ce4000c04289c0028,
  0x8002cf009d2080380976ba9000010801808076630011008124833d4801dc080aac9000500803c0803b5900bd388058080184d001c088108082654f0002e880e4080060d005a0080140dd4c8001c075d20003c064368004a087554000c080dcd500013c80d81075340022145f0800560801d23137b1c8018082a41900086c80426dc3d8000a25a454001232b710003808005a7009580805e1bc5340098080006d07637c80460802593039738813e08001f3a5f54c813a087b3d3000088805a08071ef01d1f4806a0844339000270835608006c50403dc82ee080023309ea288042024854001e02ac980016094d04000c0804ccd0003cc803816f69c001641af7800440806e770051a0807e080220301c6f4801c083bf8700027c8030080103909ba3c802c080363b0042bc802808a15c001203e280006620de3400380544840208093f7c500003c8008082288300028c8016,
  0x803c6b015468800c08042f1001d10800c080024b00f22880383300f800420801d89003d0c805e08d2b80024082ec0019a9aee0c011808161a50000cc81340818bad000d54804c080043f014afc805a08f298000c08004430e2d10802c048a2800041eb850000608008ad003b0480d2256c80001402cea800880800565078ca8804a0803b9b001c4c82a60802353000d788244085885500006080480802cdb0115b0800e02ba2c000c0801391070db4800a08005cb05a25880c817fdb80036057fc4001208001cf008ff8803a08020290157d48018080082901adcc801a0266b00054080083f0079d8815a17e7c401d008013ed0213d48028127614004a0aa45000220801069008484801a080010736fe6880c00800f5300a2f8802a08186250007fc804c04b804002a08220f7000078803c08019331e7f8080a208027c100134483d40801b5511467480d8500344000a081e9170000908018,
  0x804369001db080220803c0d000b64801a0800b230afe388036061fcc00640803cf10016a4800e080062f5366a8807c080009d01bc3080240803c290014b8808609e06c002a08e46a7000038849602bca4002c08003f5004ff4803c08000c10c02d4801c0276b4004e080a693004098807809a63800a40a44e000e2092fdc000c080521b00bf7c80027dfec000060801fd30019ac80180803145008dac80e4afb25c019808a24df00009480f608110c50003a08006080179b0c15d480780800aa9004d6c80160802af10014588050080824f0010a8801c080d5590001e080961f17240018081727f0004a48018080062b035d3c800c0800e950057e48066039ab0001a02efac015403a86c01d6080011b35a4d88324525b60038201a07c00180808cf30008dc806208099cb00dc48801c08011450575d0800ca9cc3800080803c1f010d3880780808f23001298801e0800be97dbc3480360b0d500004,
  0x1536940064a1f8a4012e08016f907da108004030af8003c08001a5080055100fcf1000c6ff88800627ee5e4012668fa9800dc91551000a80800f0b004b00804a020924005e019fb0000601c62c0032081306d0002c080542934b801620345dc0330cd372401500800b8d0025048120080177b136a548028080108701bb048080080029313930480040806d7f00033c80141002440022080155f089eb080541dfa18001a081758500021480700800cf7126ccc801e6d40e800cc080009d17ae40c06c7dc9e80066421d340038080025100c92c801c0805f3b0041348020269ef4000a37a820009e091b8c00ac08576a300012c82ba0800713003f88818a08024b5043a6480d44b827c00c482bdec02e408030a900ad848034080033508009d9004e6d007a11fab0004c45dc3800a20800c5f5749448026065978000a086263900012c8032,
  0x80a87d004cf8800808155f5000f88802808025cd017fb880aad63edc009c0849ff30000ec802a080003d03f458807808016e501f4c882ec08000430ad49082000800a7b3fe17080a8080079d3b0fc0801608001990905c4800e06fff80024181730006408017e91015f881d0083e1ef000518806c0800d3f00d910804c08002cf5f3a188050d03cb8002e084210900009c804e08307270009c080481e147000540b5d2800500807735003aa88268080187f00c01880746a4a50002802dd20004a01dcec012620ed8000160802ff900452480800f32540268080214f00513c804409c9f4012a0801541001d88801e08020ab071cdc80aa08016971b474880b2080011b05d93c802a03f2a0003e194a3400dc08012d102d0248044080016103488c801208032b300728080221016640080085093f00010481240800fa342885c810e08001c10b014881dc080001f0d2ee080660808dc50001f4809a087b2890000608026,
  0x80026b08c7a88054479a6000300804903000480803830edb00006080473500069480120801ab1020ea081ce080e3c9006f34825c82af9401d6080024117f7e080280802987015b10803216b61c004808107ab0003ac807008006fb0025d4806e09eea0001008001cd086940802a031ac4003e6a5c1000060832a8300023c8006080103d00422880880800c5f06907880980c9de800c608361e7000064808208028df0008e8803c08005d54b4a1080540878b110000a8801a05521c01120800e5900297080d2124434001a0705580016080c0d300240c803c082218f00045c82820eecb000c80811b13001e80820e0b0cac013402062400280804e7900c96c807a039878000a080048b00909c808a0801ba70026108072080042599dfd480240803acd00750c80200adf0c001c08043e7009a8c80720299580042daf664001a0801021022bb0807e40534400300801ae3006224802e,
  0x2f814007a08010f301994880600806b2700252880fa080570100072c808408903f700003c832077a344005216da1800a2080364f002e14809c13b21c00780809b6f000e4c80c031da0c0002c20f9800062258bc001608006a1686d60805008355b7000700800c01f118001208004690036a4800a06477000781ee340002608004bd0034e480340800a8100f9cc800c080984100033c80386997cc0096080bcd500093883de10183c0012080ed37000f6880ca19394400480b3dfc000c04476c000e2a54a00006080032b00914c80100800161080050901278d012201f8b001a208002936ad63480b40bbd1c000e08003cb164a28801c0801079001950800808059030012a080520b05a4003e080100f206680803a08029ed02699480480801d7d058f1480140800ddb0052b480280867abf000024803006d25400660671280026080f499001504805e062a900024,
  0x80010708001af08d8a10042083a69f0006b481080ec5140050021dfc016604aa6001c208005cf003f0c8008086bcb300009480cc08073bd00115c805a08001010f8ec08088088c9f30000908020080bc8f0005f080be7fa97c002604fbf8004208022e51292848018085496500020c805e080351d00d668803204190c007608004936576d8802a080123110dc4c807e08005bf33c01882a20f9a0400240800647270274801630192000440801459039b788046172ee4000215e0c800a8082caad000058806a0802afb006f3c805418c30c000e0800f0d3d5ce0803c0807925000688801e02787402fa086c29f000058804c0801a23001c2080080805db9019d908046d12b240002100002b08000bf08228102440800503002f58807a08001190d1ffc80108618dc0014080017f04462c808403cd0c003a08f0400060711780004e96536400740800a390b99a481301532940084080842300036c809c,
  0x802cb30064c8804aac6fb400820804f2d0024c08014080452b0016288040081112b000738807e082baf500005480260a03f0001e080667d00059c806406ceac009c08001a308005a7011ed5002c4b2cd4017214f4a8002004fb88001c0802029001ce0800601d6f40024080010d015984803c078cb4001a14d3e00072080472f015d6c805a0804627022298805a082957f0000ac80640d1454029a08001cf13d6e8812c080003b2dc6c081ca08026290014e481da2107e8004c06426000240801a3f0536b88044080139d21829080480807a4b00e480822608010f3002c34801208008db00d8f080500800ceb0178708028080059f074fa08092140824006608023c9006a9080040800f5b0026b880420cef04002608002510d2518800c2c95c0002a080397d03aa2c809c08003f102dd3c800649d8a8007c0801843009f30807e03a70401520800833006c5082a6080016f5d302c80282000005cd353c802a,
  0x1821f400103f648c000e109a0800940801c0901b120801208024f700957c806e01cbe0016e08be8c00780f295c001008000a708000e90cfa45000c37e5ac0056335990001ed7c234001632a3480030083028007208042c500066c82f608310e10004d8807c08009855881208018782e500014031be800420821fc00823cfc0000904205a0019208004631d804480088607ec0052104f280008046cd8002408160570019d080ea08000e5021fbc805e100016708766080ba34502402960800043039f80801818000171a5190806c0807f39000d78800c0802923001f60804008002930be4a08006080c91700171c8038b38db4006c08016450015c481f668aba0037a105b440094083515f00005480020800fd1245680808a0800cb9002c1480100910f81000024800e08444610002b0802808000c134a220801a08057b500034c8060080335f0021d4800a,
  0x905d1000a20863b9f000104800a08003b31416a88072080158f00cbdc8042083a90001401ae280078136028000428d97000fe0435ec00a01b6a74008408150f10005dc80680805093003c3481000687cc009e1bfd40008e0800f4700210c8170085258b00007480d20b5960011a6aa75c04f0081c529000fe48018048d44002008009ad03c4c4800a81a1280020083f2b10006088024080186703b30080160855c4f00003c80022afbb000820800101014e8c807e0801073001a70801404c558002408009490076a0805e03c3cc0086080128f00e968807608000b5111b4c800c08004b100668480260f66f800dc0a4d3000c6081693f002f04803e0800a7f00d8b8802a081e0a90002b480485667dc011806cc540014020c1400040605ac03ce02679802e20802ac5075cec804e33f208000408004e10162c080b4081fba1000d0880aa,
  0x80103d00138c8026abed5000ee080116900fce4808608045d900e878827005ef7801800800647069368801232ebdc005812401400243222e4003608004493fff008042131b7401b226d188014a8e9c6400820c4980000e18c94c002808008f93411fc800c1e6e04006009234c018601b5d0003e0804549005b3480782340d400105f55fc0002593120002a08020770b536c802e080c2ff004a708018880740003e0803a6d000ac4801c12ecf402d2945578040008011d116ac2880200d121800585a85c800020800ceb0188bc80120353b000705365b0000808003710baee080100808df5005ac080060314ac001807d91c021212c1a0000608000a301bd3c803401d43c00600367bc00d4084863d00008c801224b02000160800b03049b24800208151150034f08042351b24001e,
  0x100001718089080dc0514f80030083898100007880800800b990507b8802808062ad002ad88018581c88003e08e1740030066e0c00120801159426c8880280801bd7189048809e7e5f9c017408060f502902c82e60800359005808808c4ef4c0001608051e302f07c8024589a1c000e0804ed7005fb0845a05727c00fc0f6e6400360802fab00409880300800773002988801e080042d0785048098246bec003c08005c901e1948060028dd40048a336ac00d218536000062fb36c003402a51c00b49918e4001e08002f96da9e88018026b9800120802ed30005c4803808060ad0099a480420800d550fe480824a0818449000474801e080062b05db1080201a7c70001c462af8000c08026050007e0803e0801e6d03e5fc8090080098f001ce4819e08389f3000098811a080f4df004c0c800a08001eb56f700801808f1f000e02dc89000460803dab02c5448174,
  0x800b237d8a64801a034300005408189550024c8800a0255cc00540268bc007820a90c0066080002f1b6660802062992005760800c2512b524803a08001b102eec08006080019903b28c80380ce89c001608649a30000a8803e08002770fe02c80221a0088000c080005908003fd07bfc100661ad00c000208004c1030a108010080038b1cb510805006d3d00022080bc3b00171c8062057cb800c4085023900006080145185a800220800e6b05e38c8080056be400360800977084d48801c084ea03000030804421ea08014e0802983001944800eb56750000a85f53c0018083de4006c080539f038004800e025a48022602966402840801d87002654806608052bb0148e8805808257a50001f8803e08002f500d4e480040801a2307d04c804e0df5d802040801d9f01a46082300837d0b0003408082080157f00141c801a01a138002209f66c000e0db748003c,
  0x80035f00c940802801e4b0011a09b2ec0164080868700a2c48006080901700c5988030429d78002413fac0002e096c5401080317c4001a08038dd05dfa08036070dbc002a08016bd00a820800a0c5ea401740804d4100d83c801208019b1062ac080087a0570005408016f90105f8802408603a9000040802a080181307cf9c8066082090f0004a08034141e58003820a3c800280800025080005911050900ea080045d19ad5480680801c2d002ce480d8080d2650005848216080149f007b28806609d6fed000014844a08046810054e8801011ffe8001a12a0fc0058080cf5f005994803c192654004808001b1080021d012d2d004a4ae20800180800a8b232438802a88edac000a100006d0800095023be100720800f53003b7c809c0824551000294801408017e927fe84802a2f7338006a08180e50024b4800c032e74001403bc54001c5239a4000208002830fb6a88004075db0001e,
  0x80050901fee4800208085d300ce90800a096ce400124801c8001e055efc000c0835ef70007bc802c094b440006080199300bae080040800a310074288062024c8c000608005cb00dad8805e2ff19c00980283e40130082f5bb0001bc81c457b50c020234197000120a5114003c0ba72c00f68afca8003e08001c90456dc8028080085300d9bc80980800b5d00827c802a03b4b8017a080a229000284803a3466b000500801feb008890800c080024102a3e8806c0804937000aa08052080486d005784805c0c6ee8f00000480760800209b16d98800c080008b01ff808074080338300a5c88016080023b00ce64806e08014bd001930801e0801d1b000f34801e080010d0112a8801e0f442c000a0800cb308aeb8801a62846c0052080334700b6d0806609050400e67ce41801ae164de4014008000a308000ad0296b502560800071080010f0e7f910086080146b0032e4800a080074f1666508038,
  0x1cfd400b64fbd60003a19d19c000c0800a974d3634800208611170000b0801c08403c7000048801e080006b080011504b5ad00441000035145ce4802a080093500dcc0800608505b700005c81f0080bb2d000a5c815e5d8d280178081df990009d883380355a800a608016f900f6cc806602a7e0009e1b7d44008e0801fa5094cf8803808e018000c08000c50f1f40801c03d638009808007512008288004080014b19cef080920800463789d94803a10a118001e08001d3080022d019a95000e08003ad003da080240b5fd800220804d81013b248060080098500f1d480840805345033144805403888c001208002c5056ac080c8086a75d000070817a08486ef00008c8012b8a398041a58b5bc014a047690001001e45000903cab30001e0802b990045b48006322bd80006063204008652b83000220800e95006bac80020456c8000cb9d6d002ec08000e508001190115090012,
  0xc4408002e08040df005b8c806e05ef9000e40a8878000acf9aec03e0080f359001e1c8022080513501605080245139d800bc04f3f0009436c5b80014044d4000b807569000b008002ef08006f700721100840818f6d00035881cc080060d0e35b081ca895e0400220800dbd005088801808009a3006af8801e0801f7500591c80020803085013858803a084179d0000cc80a2080570b027c908002d155dc001e08b450000c0349e80090166f18000608020fb0223248094364b54008c0806817000f04808a241e6800a00801aa701d448833c080059903984080063c8694054008a7f690000248002065bd0001604be6400200819a8900045480220800e1700798080500801d5d001de080060932fc003c080374900b4bc803a08140110001388014080001f08000534fcdc100fc282ed80064080147110a1008008080bef3000430805a0cdffc0024da5b040034,
  0x803ff1000690801808013eb00132080867b8a74002408bc4c003c080477104d19481da0802e97001960866c02ca28002a01eb3c001204ba7000342e7568001817cc2800020423740070d4b254007a080d355000ee080880800049080010708e711003c08001a500bb0880481938a800ba6f0774000e0e55c80016161bd4007e26bbf0001408cd49b000028807c293cd00018080028302bf80800c0c58c8001408005fb37dd40801808375df0004d08046289374007e08023350c99788030754b780054080434f00048080b4080074f01e13882a6daecec00261bd48001bc080094301a398819208287c001e0e5b38001c6015900048d1d7e00032080017500e03c80240804f190200e4821a08003a1017400801808025930066f0800c03d098001e275f34000e080030103cee0800a0800df373cf5c801e03cd500014,
  0x81f7e90003308006080058f0053f4802608015cd284a58801608b4f400f808003a100536c804608002e300639080c806e08006e808395c30000f08080080006d2f51b0800a080a85f00b934801e03e460001a0801f0f007a5c808a0289e800f00800b510038d8802a080027708006cd00a33d006420b104001401f44400904f1a7400526760b0000c0465180020026608000a13041c007208001071a51a0805ab42a540036080eab30006c0812e23362c00540800c2f02147c802e08017770f6960803052a400008c0b8118050802fe6802a60a17f5700000c803612aaa0000808011c50025d0800a0801ad5006aa480200800f4f00979c804c08199bb0002dc800208003a905afa0801e080cb3b000fdc80185c513c00462ccb38002c0815d4500083080100307b00044020e280006066914000c406ba4000408047a5001344804e0816a0b0002a080a8,
  0x80268302e7c48054099183100000c803e080222100208080940805035012e2881ce0802c8104142480fc08001910169d48240a425fc00a40807439008734806c080676f002f44801208000d30c100081a40cdee80040080021d05e338805c84ec8000280800065be89908090080dcd3001e30808c2514380048234128001e0816e0700010480400ad55d500000c804e084d2f9000030800c0530b80042080006550312480263ae1b80016043bfc00329d7308002a37c834001e080048b005588800c08000e908002d70485f100300800745003fb0806c08012b500c3c8806411ad500072ca6cd4027e080016708002f904b3d10120080067f05f8708262144bdc01160895a000f0144a00002a0362cc003408026f500552c805a01e39000260800233080042501714d0028aee0ac0026080155f016f78800404a220006c08063ef0267788098080687101ca3880480860e570001a8800a0806139000e048072,
  0x28da400d01aa7bc019808023d5004074845008007cf2a953480861b37600024d74d18000a0810fd9003ec48062082d80002a7b1edc00363656c0000a0802c87000774800608008230047a0802c0800dd50012088018200ae800b40806fbf002ab080100801619001b90802c33f5c800120799dc0058081643f0018fc800208298610000a0803608dae40040040c4401b20a6a0eb00001080b208000bf017afc80c231385800280cdd28003008005270431b882ea080fd310049f4800a8dcb70001a02b6dc00ae0800b29002e0081380801bf702c150801e08010c100bf2c80fc087e76700007480160818ffd000510804a059e94002403ebe4004008003ad0b0db4800c0801a7d01e4ec80f06e139c0086081cb23001930802e0dba74006c0a51d4000e082d3d70009808042080b9a7000c6480ac0800b6501b42c805c08001254cd6548066080201d0591e080be,
  0xf2c4c004e0800a7b003fd8800e0d72b400660816ef10000b080469ccedc01221e3560004c080721701c72880b6080188f0204dc817a080b599000398803a10000e5585fe4808402e4dc0026232520005415e6980046a5dac4000208000e908000ef01554900403cd2a8008c78e95000280800c77003e4080861f738c001e04a258015acbc544031808019c704617c824eabf0b800460a29540002139c88004217882c000480e68c00960803c35007b30803e16381c0166123588005608068b100028c80166184b0006e08007f700952480760edc78005408c88510000608014080762d000418808e0231240044083aa0b00038c801e067a38000c080716300f980805e080013707a99480b008020ef001f948028ba68ac001402c8ac00220808f9900e0b8801a080015b0460fc80120800bb700d330801c03cbb800fe,
  0x6e0c00016082984900035480f6080927100ba18808c026e300018122a20009a080b381002a0c81da0801c990fb77882f00804c8d00107880420805713009bb48078080009701a7d4806c054b5c0310080037392391c81225c8fb80016080161300194480540800ddb0d8fe4800213d8f0003417f928001a02ed6c00344b4e0c0036682f2000080800e87036c708024080019908004ff00dda9003408018df078d20803209970db0000148004724b3c0030229c440038080358d00781c800a48b6d0000e04907c042aa6e420001886061000262958740030b0e7fc002e080091d0021a8800e01e9dc00889ad784001e0800199074e80804208102bf0001a4801843136400e008044510007ac847e0800d8703411080aa08003970e755c801ec12f800034080032b037a28800e0b8924007c028e840002080024b50ff00803671b3540010,
  0x804e9b00825080ae08067e501005c80080800dd500e824812a080010fb8a5b08036080f42500089480120804d9b000c60806e19043c01e6024a2805c20fc4ec0006080065b007de88084080addb0001e080020800be16ec89c800c65375c00100411cc001408004d5022a9c800c080758b0005448010097014003608111170000d88008080c06d0002a8801c05a1b0008c01fd98002ece3f0400723c38880006080029502055c8032020308000614e8bc001c0801a2d002ebc85e20802b1300f60082540816685000b18801e081033900094c800c0bb5865000004800cb1dcdc000408032750079bc800208001cf08002590119e1001234aa4c0060d3466c00103aeef400120820af50008288018080f5b1000138806208007570044fc800c080737f000f1c802813d7fc008a529ba8006c088974d000030802c080042d007318800c08000bf080012538c80100780802681000a90804c0802c230146b8805c,
  0x8043ed01842c81ec91d64c00a81cee9403a4cd49fc000410781400ae05b0b0006008381b5000090801a0802d3b0036c4803608001df13aa5080280243c00062020c2c00060801cb7004630804c08013c3012858801288c8840066119c58002608008db093284807e095ae000480800db700df70801808030d10007a080460f40a400243230ac00200802fdd06aa9c806c0802eb70007e480fa08000ad09e700826a9f552c00600221c400081a10ec0094083e7f50003fc805a08007f7034f8081ec640788017c39f7700042080c28f00273480480804627001784803008008bf00640c802a08100f10002a880660803edb05ad3c80a011fd6c003c08012cd194004800c022cec0056244460009408012fd053f5880500800301014368804208012df01607c80b4113d7400280804e1d0118bc80566e16d00076026f64001808028210103448012,
  0x2998e00002d1e91c003cadd004001208000bf26f540804208000a7080010d03fa95000604dd500036080009508003b908d635004c060fcc01d40801f4b0030cc807e149c88000e08000e3050d648060082029f00064c8012080095f10613880121205d400c6128218000c1b01c00076080164505a39c807e222f48023a080668b0002ac803608003a100d0f882be08004cf06c5348008559d5400040db9b40030084ef2900003c800e3c3fb8002404e02000303d90c00048080011580c6908070080134500a83080921958b4043876a1f4002e3c26a000720808dc500450c80028533d800580840bf70002888092080a43b0009448012080132d00ce80800a4fc2cc002a080114500229880720ed0b4000e0800dbd0623c8800c9eb9000072083ddc50000948144303a94011a0804459007160801c673ae800780800503006bb8803042e7a8008a,
  0x2150c001208114d3001c60800c0802a97005ca881f20800dab00558481ea200f7001ce080563f002e2c804a7dc920003c2538080018036f580024080011b095950809a01c38c001e0723c0002a6cf5ac004eb27f70001a2a99d4000a086e4a30000a8804a080e02d00064c80540809fb30010248016080467b033de0801409606800721707ac00424dda30001008000a710f77080cc01eee80032025b8c006a08001c908005170196e10014080002b0b7728802a2f31c4005208234190001808054080074b013e18803808007374955f880dc08180a3000150805408001cf03f9d880ba065454027c080061100c1d480f208088fd001a0880d00800d5509d1e881ec06f3c0004408447a70000c880deb021d400063304100042038024001e080b131005b708072208ff400e208015cd05f5f88014080548f000d608010a2f6c0000e0c9b64f0000048022,
  0x8002f9afb220805e219324004a4cd23000720803e65015ba480b252258801e00803127013998805a04c55400a8095fb4100000c803c3251340018881c7c00620abd8800cc0220c0004e0812487001c04849e111538000ad9e0fc006845976c0084080011b01e154801e482740002a22201c008208000a3080011503cf4900240801ecb01686080360800a8b03737480740814b87000b44800c08a7a4d0000dc804001f95c01ac118ccc01a2062c28001e080025f0d2b7c80c602eb90003c02ffe8007862e038001aa9e68c00040803c710061ec803c0b5dac002a0801069197ee08014083482f000758800408009c77c881080a8080254f001320803206daa40006021f1000820b0c9400b60800295033e008058080045d0637b08018d8966000a20f984c0252a1bc9800600390180014099b00b0000108006,
  0x800b230300b480ba15fd6801fe08099ad0013d48128ab51bc015c39332c006a08001c11b714080262e5a64003c023d94000a1db6c8009602136c004e083af810001e0805c02238801925fa0f400821578c001b8080314b000b3080cca79348005a08306e90000bc800a0d2630003216179400220800161042eb8801e0805b4b000c0c805a02f47800ba0802ce1000ccc8068082c07b000ac48274043f44006e5016d00048195ec00016080ad5f00057c805a088d3a3000120800e02acbc004069587400060652c8000e54f5cc0094080279508837480363a2978008c0808c3900427084b608e551d0000148082057a800032158894008e08003f10abc00800608005db00aaac801a08cf2990000408040a482c0000608287c90003cc8036085428000e0801fa5004814808e0873673000030801e041dcc001a,
  0x9e43c001e06cb2800240800059d567808002080169700150480643772740002991930000c30a208001008002d70182b8804408020c5002590801e1c8154006a080128f1324e080ba08045e300198c821608002f928a340815c040f0802e40800107365540807806ecb000300f84d000040c2868001470c64000240803d1900b06880ca0800ac105ec748116080f5990009388058080014b012558800e038f6c00523a348800080272c80042744ddc00fc04a36c00ee233760017c0804c4b000998801608004c70efcf4802c087c69700016c8018154f240004080033b13e42c8084100002fad8c2c803c11b02c000608000fb08001a505dde100a4080b8eb0072f8808a3f39c4013c2cc93400d41d57a401620395200184080159100aff880260852dc001665dd2000c009fea0007e080555b0017ac803e0827b510000b8802e,
  0x95798007cac818000200800cc700d9c0808ab6e83400a0080050306fbdc80060c38a00024080142102e00880300801cf3007728805608077ef001864805e13203000780802fed0043208276080120d32f4b4812eb84f6801320a1ce69000014801603841800b60800fa727ebfc817a0802a1d00a32880be8501ac01560800e35003180804208000250800047c0f24d000e4323a00006b1790c0046080b91d000258805c08786a100007080101b72f00054042c18005c5c447000041d06b8007a080c1bd00067c8048049ae40030080712100f0dc8046080040f083658815208005570542ec816208002d70800359023b7102aa474594009209a3a8012601e39400f008006adc1949c82d4080c3a7004d4c8048090a74005a30e760003008002ab033e40800601cdc4000e08009ef004798802a4157bc00040806ca100027c805a080653901d898809e2e6b040064,
  0x803eef034990807c08034690091688032b2321c007226947001740800d8b009a88801608034810006e480509eed0c002408001992934bc8028080a2310013bc81f4080fef3000434809a0802fdb000828806e07a1dc00c004558400dc0800fef0f2e7480720802149017a308182276c4c001e08008270021b0804c0834fa900007880d2035fac0084080a14100351c803c25d19c0048080b875002ff480424d4360015e08002230127dc800a089968b0000f0802641aecc01e60800161080035f00cdb901d209248d900003c800882d6e4003608003df073498802e084a7eb00009c801a0800fa30058288006080061703f2b484d808001a52aba0c80183f027c009c5fbaf4004408035dd000f2c8010080041b032dcc801208005ab00d608804408001a310d330805a080035937a294804e08084af0001c0800a0839e5f0000cc812c66cbc4002008016e5000d34800c080a5cb0029ec800a12efb800300663780008,
  0x80112705f924801c0801d99003a8c800c05ed1c005408000ef056244802402522400120800107080018503a531000e2044fc001e087793f000128806008a5001000038804c02e9e0018c080038f00c37881d0080c18b0003f880580b80c80020085c60b0001d8806a08000bf04815c860607b9780048080008303bbf88014421520009c08001eb080030100cff900120821641000274800c0801543018a4c803408004c1005544800608003cb0134588020080015d039d2880e408008f9b82fd08024080172705da88803a083143b0004d480080801f390017848004080043f00a73480180804115000444805a0800425391f68803e0251fc0084098164025809ee8401ec01bbe40046731760002c04cd480060083318001c0800dc72302508102080848b00030c807820925c031a08002931ecc68801c08000e5280bf080a808000532e4be08002088bc4000a080024116054880140800083040de0804e08056ad000334805a,
  0x80973300af8c801e08040db0043f8808a076cd40084ace57c00200801c99006bd4802a0802bf3000d2880cc1a9f8000b810d3100140d027700316081b5e7000684803c0472ec016408004a301099c81960800419016db8812c080060d0139e080aa08068030023fc805a08013eb07dfd8804c080015d08001a3193201000c32ce08001e083989f00006c801208018550128b880020800bfb00987480160800065269868801a0885e89000104801c049d3400240804e0b002dcc801a08010250ee610803c0802353003f988018080122b0098188018154048000c7d9d8000301fa02000fc6717b8003c08001d30b4d7082700845bab000310865a08003f5043274802a4bdbb800340802395005a608008030f10000a0806e750010d480380243bc0054166fdc006404e7ec0014081eb2f0001c4803c08095cf00086c804208003d702c3c8800a080017f75b3c4802408023510069fc805a01dce8001a,
  0x80015d08001cf00b61d001e309990002608016a900172c804836700400040cd5fc007870de8c003808014b70017d480be0800bf509cdb0800c0801ec100094880486f8d48001a9d9d9c007240f2d004060800c616dc8e4842882a6fc004c63615c0012b0338800f0080a29b003cd880626164bc0052080003509483080249fd9f800861fc2bc001c08004190122dc800208007bb2ce8a0803c1b290800240801a6b139ba08046084767d00006c8024080690b000264801442f574005a080016103f1308060080017f325a50801e08002c5008a34802a0800d4f00836080160311c4027e0a1cf8f00000883780805c0f02df28826e0807211008844805c0805633026f9c8040080010700e58c8006081f2d70000d8800e02a49c001e08004ff01213080b408027c10027e8809a08000d303054c80440821e4500017c800a082f141000618803605ba1c00ce080004303e350800a0efb14003c,
  0x801d41002a80872008001e70a8a40802408001cf153998803013fd6800061fb3d40018080b999000374808222cbd8000c05d840002a3e23d4007a083df51000088803c08005f30a1380800a086a9ed00006c8024024f54004e0a9638001a09140c00c408003ad02978480780800283b7ba9c80140800511c87544801e65e3e8003a0e262c001a0800f0b0aec7080ee9b711400020379700018080051b4ba340800a0802cff000b648078975f3c003e08002930157c080700800c9d0d1ee0800c041e68001e08005ad0046a4806801f4fc00be080084100264081e008030d7062100803e39dec403d80eb73c0190080440b000ccc8006080283f066dc8809606273c0008349354001004323c001a080121f001888803a04d844003c2e508400240807f61000b6480262ed4f8004208004cf01481c80240801537002ec480b8080026b08dd448048,
  0x85c39500003c801e0802a650090d8800808002dd029a8880103640c800b0080048100c698804e080778100547c8042062f1800220800b6f00339c8006080772d0072a8849a14e3ac003a08002870853e08050080014b0a0dc080720801a7d012fbc8010165a44019e0800161048c00800e080178d286bc4807813dee4001008026650281ac8030abce7c0038080164f020764800c3607f400be080137b1d79f0804e080011504137c827008567cd000264803e08041f9004dc8804e01a8dc001608043250033308288080019100cba0804208003371da534806e0801d09004840801e08012370125e480480800761617ccc800c02eb5c002a080d1c3005ba88054080004f237460809a08003d724387c801409cebc000a080048118bf108026080019900d78c8030080b82d00529c8084084883f000064802a0828157000068809419cbc00036090534006c0803b03003aec808c0800239014f4480580803f5f04356c81923206700008,
  0x660ed80030231838000a9f4944004808016931043f4802639389800220809e33002004802490cdec000e5e36f000640c9dc80024d88100001408002b30087c880d0a278780066080d50d00021c800827a12c00461570b000f608000a303e4e480240801de100c9cc804806f744002a05dc4802b8080038b0ca96882e401a18000ee0800851001c1480060800737002c5880506b62a8000408036350006f0800e05cf74001208000b3466a9080220876e4003003996c00500805707000d04804c5d2a9c020a08019511b86408200080307d05b3408006080021d054aac805a4afc00000c0805aa3000c08801c3c057000ce1db69c0054080125f0538fc80d60bd54000ec0ecaf8009a256a6401280809d2700016c801816e08c00589b8854008ca9903400b8081e9f50019a480380801c810106948064,
  0x802905000b88805c6d1e30002408008dd00e67880642e11c0001408080470007588066057fac002408052ff0084dc801608b8a80030b496a80054080044918ad70806202d2e40562104508005ca28b9000ac0802f7d05fef8801409a3700066660dc40010031074002a051330004e08000130ce3c48032065950001c0c3af8031208038d500570c802c349f24000c07b6ec0036104d880058080044302d4c880020801a110b990c806a080001720fdf08036080109d03fbac800e09a74800100802965075ac8801208013c300b75480b40df97400380801faf0013b4801008057ef022dac802c0868ac00184b8af4002a0800edb18aeb080a801eb60000c2090c8000422e9000096080aa5900024c81dc081a8401260231500180081d6f9000a708372199e4c01da084c2df000178801601d0c40002,
  0x800e9b131064806208015370324e0804008000fb010f2081460de06400460809ac700bef882c008026ad0013b883e4080021d04d98080d8080db550002b080f6080040721d8ec80221000049190b60802c0892c6300003880040818afd0000c0800633101400420355b0000625f04400120eb68000500800f670bf02080660394f40016080f689004938803e080aac900129480820375a800060800511193f5c803c46b14400180817fdd000b64814a08009070070208006081533b001eb4801e08003cb00a0c8803c08002ef08005ad00ea6100d25e437c00de02c400007a080069d00920c80d657b6a000e008026dd0026e0803c08001d308002ab009009014a08015c5207d3485c43a37b400160eb6e0004a01db34001e0800481607f90802224593400200800f3100da5c800a080076d1588f880365bcddc00180800eb100ad648006065af000120db294004201b9d80002080038b598d8c808e,
  0x498d80012445c7400320804c7300aa80800a239afc000608000ad021d20802003dea0003008c9c00036080855d000284815008033f1008d3480ac03ca8c014003604c0072080275f0adaf880f60800a7b86886480226265f80008d2c458002a08011a7004bbc80764319880042080c17900039c801a0a45c000108d3f60008a0800da3104a9c80064b3a80001a36f9ac001c0801f1b0081fc80420800517008a90805407eee80068084cf80042088cc1500001c802a0800115047a408022aaba4c00bc0ae5cc01600801241000e1c847036df6c02260b8998004a080b9cb000904801e0346a80004080618b00084080200829b6300028080125425940022080079f005d1880240804807045ed0806608003c7008b748050da85a4000a0800b5d001590800c08000e31743d880300800425014a78802003341800340800c41057cf08006,
  0x8fcbc0006084219d0001708010081ce050000f080303da2b0001a1fbc5c002e049d4000842b12c8003c0465c001340801343000d4880aeaca3cc00720801a8903377880480811519000488800c2f88b0000c080518f000868803a0472bc007e02f658001a0804bf70004f4800a08009430d8de080360801feb0059ac807a083fa73000140800c08004c10066e881ba0817849001884829001ef14000404281c006e080038bc4d9b080225db87400560fca40012a080049d0f908480c608090410100e08144042bb802100ea64800e4080040788c2f0800e0800c5b36359c80120810b9b0003b08010081e5830000908050025970001e0817281000aac803608010b1000ef8800a08017950afbfc80560800c8903a808802e1af91c00147d173c0024042b6c0018095b85b00001c8072738da8002a080010725d884867c09e21400a21cf0c80048,
  0x808f4500568080463c74c4011001a2340340082e30f000084803e0ada45300000880180801acf06c788817201fc2c03a408b4e4b00001480280b6184002a084feef000288803e080028d080042701c9cd001c03123c00623e8d20000c0802a8900e9d8801c08000c10aa37080020493fc000c0800035080031d1b5ead00060800f4d00a3e8800c08008bf006f10807808004070090a0800608220f70006ec80344ae944002a5648b8004211d96c007225e1b00020080266f09b71080364b87a4007c01bbc400240ca6a4005a08013370769b0809c08011c3000dc882760829dd90008dc801a5515b8078408026530034b080080800df31273a08006080872b0088dc80487428a40016080f9cd000b2880061a315400685dacf4003c0802ae3002c5c801c0c213c00260f5c0000640800c0705e60880060807dbd001b0c8006ac63e0002001c4e000340f2ec8000e,
  0x801543148c80810a01be2402b21716080484080079f2661008036085554005a08029870037e080440800c3100bbe880100804ded000948801a080c01900326c80221860c0002408005030059e88014032e9000280815221000c00805a0957a6300000c8026121f000006307f840010080116910e264800608011d10704b8806c08000ef041c10806e027424000c53f50c01b06cd37c009408001b70800557014245002a08001eb0df0e08026080082903ad2c80348dc54c007411fad400460802a13025098800c9a1fa00054080033b0ba8b881da0800463a8b58c834208018b900ab00812e08007610039ec802e081dff3001338812608190fd00009c8032081b3d9000368801808063f500801880cc0800a7b016f108006080041b14e82c809627863800481fb8c800280800935073668801202edac0024080005370c0d4804a1999a800540802e2d000ef0808e0805e2d0006fc805a082d7250000c080e0,
  0x4bce70006c0843a8016416ad700010080d0a3002370801a3a12f4001e0801ca50015e08028b83710000208164170008a4805808c110900003c81b801d3440084081c0c9000f7c804e050ca8001e080121d401b7c804602058000e008021d7000d4081f83912d0002225e4a4001a08000f12d0dd8806a1cc3ec00c60805395000468809c1230c0025e0e6754003008008e90024e48032080071f010640806a0803437000bc4801e2a96f000020b642c01de0800d3d05691081e208041e7001d74802a08fe88008e03c594000e0978cf900002080ac08005bf21f9a8801e08030bf0553d48026b45a40009a9e23bc001a0802c81000ad8800671813c0046080004f0f7ec080aa08013d9000fd4806028337c000c080026502ba54801608024dd00b898802c0801d950eaa7080e22ad98c00141396ac00281971e4001808022e1000c2480d2,
  0x8b60ac006c08051a100094c80842d938c006a080061f13a778803c080d98b0005d080061d9d3c005608038e1001f1880220982ef100000c800621973800023ca8c4008a0800c91016df08016355914004e0800c412f0e68800e694b04006a0800c730052f88050c087f8040e083672100004c82167d975002b818c800002e080357102f73c8006080382100f9d88012082678b0000848036080007f08000b3187549000687ceac00240c5244009208005fb0834508036080003d042c7480c408b2c4f00003c8008089801d00007c8024080a03f000f44803c122684001008009e300693c80666ccba0002a3995c4001e080025f0c46b0800607be9400661e373800121684ec00a2384cf00020408ef0009a093cec700000c81bc0bea040030095d6c0002080564b01c4c0806c073ca80066080258103241c80dc08002f500da7c8278080035900b0848172,
  0x8000b50236c4817020ef0400040b916c000608114f50008e8803208006d9083234805eda9958001408fa0cf000020803008021c700088080a602e32c00540e4c9c00260229c00022080269b0081cc808c081032100025c8136082aa9d00067881681698780050080b465000278804c0802231013650806c08059f5003a68804a0b994400420aa68001260800191080020b0953550244402804032a0d0fc800321793e4001288cd90006408025f909193880180811ecd0022c8800e08006bb2d8b7c807e2339c000b20800e6b00b064806c1c0b240098023b9c00b208001070800239033451000208013af000bfc809c129d840046080295d00181880140800209045700802a02d44c001e2495f0002808084f10001e0806c080015b08004a30104e903983e6ed8000c02bc00005a1bbc8c02708a6b6c023e0805d4f004ad0801aa3c8ec0010083b5cd0001a48020,
  0x8006f70058c8800c220170005008003050d99308006093d1230000148004080a279000174802c0d9574001e08002e7006f58804209fab40018318df4005422540400e808000e5080010701949500b4231594016419222401420470e8025408084cd0080608154080091d3bad9881f81ec7f80044100009506cd40800408007c314fd18807e080f155002454807a0804f7b005e48800674a59c002a0802a730005c8804e080a8a900036480520810439000168801e080cad90001a4800c08000490800139042ef5001401f09c00100581dc0036080020900c6608044080f535000488805408005030445d0801830b8c0000620d2d4012c5b3c9c021008030a900c0ac82bc1c691401825da1c0021616c30c000a0801e3d035b8080c6080067f063f9c80443afd8c004010f86c0066080011901c5608006080013d209e8c8032080110b0151d08004080023b0120188096081228d0006fc8030,
  0x801139003c00802c08008333440a880240804d05000fa0802a3d81fc0154120eac00f8080648d0002e480e40372ac00f608012370dc7c0803c08043f90028e8800a080103d00870c803c0801eef01a994801408023270037fc802828bbc40006080bd5f0027d8811a08085d5003c548302081e611000b0080a2231d8400960a69f8900001080040804285000a38803805fba8004008200f5000dc881328b9cd4017008127f7000734804808017a50021c480c403b0c4000e08022850016a080180803c2901109080221b7284005c1bc154006c03f9ac003a080ab0d004c68800e08199400100801b3700120c801e08003d10eee308002080f2270011cc805217e128001a084b26f00008c805a083fd3f0000a0804008001cd01f560857c08732010001988038080fd55004f78801c225a800014158f18012a080139f065d2481c40808c470014cc804608014e3002d9080240801c09005ec882340c3cc0003c,
  0x2000003af66b0803230063400040800239064f5c801e123a08000c02679000260a451c002e08007e10048d880e0615758000c1fddb0002e080044961d154801208007733b3310801808139190020a0803c2c1e58000c2035b00014af3438004e0c1d14001c080091d0034bc8014080275f01bd648034044ea4002a202590003c0837fdf0001c8802c06eb600100757c20031e08022b70067448174a2ad3400ce0801655002260819008000291ec30080bc037dc8000a43f5fc005c083e5150004c4801808240e90002d480220807a27005178811008105f10010b880b2038754001a0804f850105d080360396bc002208047890033608078082290003e0215e4001e05c348004e08e8c400060804e910328d08042080042d0039dc801ea9621000100805afb01185080361907c401d002bd8400460802c77000798800c,
  0x805c0b0033f08044d56f28002a080008908000e311b235005a08000a702b120802208029d703c6b48020a7f9cc00340aab5c002408d00c0006283ce0003008011a505afc0813e2ad44c013808005ab01cb6c8168080069dc368f4836808a800500002c805e08017c9008538803e02addc000c1a1a64004237d6e000480802287002ad08072083486700007c805a0803e290041388012067d84000a0800101080046303ae0100420801855011d9c803e0813e0d001900800401e82800367a331c00420803aa900c10880380815ccd002288804e150f8c0106080141b101fd0806c5480280048424b1800680843d21000068809606ce74064e08157e5000fd080280a84e0000e08017bf00d14480420802aeb01a8008046080d4830039b4801e0801f0f000738800ecea77c0076347d3000140265e80144080040700a480803a0e817c005c08033c1000b148010100003551cd2c8012,
  0x803bd7000988800a0835f8d0001a4802c080556f001214801c081f0e70000e4801a080033b077f50c028268740000e0801d4b0cbc0c804e080036d1e2a08800cb9af100030087bc17000050825c658db8004408150f70001d082da7daeac013415aaa400d68e90980074bd2ea0005208010855719d481a40e7abc00a20801ff30a85d08024032028005c0d445000120800641004f24802a4f7c38000639679c00a0205e3c001e0800fa1009210804808001c1010c20803204efd40072270dd80004b073f000c8042f8000ba0805e2b00644c80640800551106dc481fa08000c708000df020cb10108080a7bf0007c0804601ef540026080074b0100a8801c08083ed006db0804a080387100041c81e408004eb15dd4c802c6614ec001eaf7fc000120800ffb2b9abc8046080a4690002d080c208002b30321dc80cc08013d5037c548138145b2c002a0800e21233db08160,
  0xdafa000b0080b62f001a00800c0801073022538800a080004708000590c1e6d000e0801d5300ec7880100800503165a08806e08001bb01de84801c080082302490c805661859801ae0801ab10009e482847925ec0070663b7c004e080034703d69884d40b1510004e03a52400260802add00b2488048080789500dbc880103875580014100570003c03fff8004208ba895000044800608007ed003cc8804808041930023088042b7fcec00360802485068f788028cf2e68003c080872b000540800607e42c006608008e122d41880020800c41004444800cd85f3c004e08029750de8b0800c08142810005d882bc081cc8b000120822e080065501c3d4809e04c92800348da320007437c65800349d93b0004ab8f76c0168080f9fd000c5c8202ad33b8009008001bb02572880024730b40024080051709e23c80c0080011b01519c800a08194db0003a88048080413b0067c88038,
  0x81077d0004e480fa080085f0ffcf0801e3a46c400300801591122a6c8008080f7870008d48052167460000c08032f30069a8801e1288440032213b18005818a72800ba090623500002480360801ebb01ed0880960801c730405b4803c08118cf00050480bac027c00086081c3850014e4813685af2800620450ec0336070d6800100819cdb0000a880c0132f1800320580ac001e01cb380046081fb7f0003fc809e04f6700070080042d011fd080180800097091200800e08079c9000d54803c16dca4006608059f3005320811abda2bc003c133d74023816f65c026408e7940006024330000e0800883ad4ed48010080010708b8cc800c0800025242fac81f20801f75009888820c0800683005ea080d0c3bf40001408000c708000e90a3d190030080064d0218d88046080360707305c80680804a8100adb4802452507c0066231c98001cc0d8f00018,
  0x8005930032008012626aa400540800aab073774800c05df2c00060ca5d0001e08018eb1d52a4801208014a1002e708006081e263001a74802808055fd000984801a16b520003c08023f9031c1880040ae8a000ae08011c3024534847a0800a3903ae90816e4a35bc006217e93000040801b23008b98801a080051100403480040869f5b00009c802608005992850a080120830941000124801008032b304c5b480c208002f5005b4880060802965000a2480420800067105248801c0af11000501eb7d000340800757010c988014d995e0003608032590013b480ba0815683000280800c0831f4f000148803408000c7d07100800e08006410fdcc480100801efd0065dc802654608800066db4b400240800517045cac818a0808447003330802a08003e5080049d00a8fd02606fafac024608012c1003f70801227c58c0180026dbc0024957164008e349f68000803fce800700839d0d000348804a,
  0x80139f2e9eb0801e080009d01dac481dac32780001c084bb8007840441800200800a610060e880ee0800e951a2f44803004ef0c002a143c880254080689f006f2080d80800119080044f01cc31000a08006cd00276c806e59e9c0000a0805fa100153c8006080597b002b2080f008006c500fb40802608003010a6dbc80de080016f08001750b3df901c60805341005bbc808c63cd1c00100801db300e1b4801402f0bc001608003cb34c4a0802a080047f01fb248026dd1c800010151f20002a08004b100551480840804a3902c3f48024057ce40042080009d080017b02c6b9007e03a23c00261e54d0001e083953900013c80780802c8702059c80224d208001aa6c2d2401681adfcc01f808321fb0002f48198080102b07272c800808006070041d4802408000e304db0480220800b290a74608002080571f002bfc8094080017b118b9c80ba0800f4f19cb00834206225c000608002d701b4b0802c08000670a53f8800c,
  0x801c81002db08042080004fb96b1c80c00d9e5c002a3589180054c50dd0017408123370000c8816808010b1021f9880960801085004754810284b2d8007803ef38000a08162a30002c48078080032b00de24803c3f7b84002c085d2650002b4822860790c00787ae924002e2d3408001e3467dc001401e2bc001e0804ce70004888016080127900d254803e2622e00082081543f000f248074080099b03b4d4806c01c27c006a0722e800b408000df1ef4208042080063dd67004808a080229d0fb508812c973e30036c194658009e0800dd5001634809c080059307be3c829408001373cd61c80280df86c002008dfad70000148052080122b2d862880320801c13002ccc801212ca0000b80802e01033c90803613edbc00180800737039444801e0808cad0005e880500800101015a28802e080022d08002e700cfb5010a1f62e8001008001a513c9c880725e2a14001a,
  0x80d84d003db8802871860800b42fee00002008f740018418e3b800b6085a0a30000448124081b77b000eac820c588d3c00428fc768001008095890009d880b4080038fa78aa080020807255006104802e0803ed70544808036da397c002008037c90034f480040805fc500042c8110080db73000eec80364da640000403160800c2080025904096c82a0080025100b63c803a17ee0000085de3f000ac741ca8000233ca24006c01a09c001008229e1000324800c058e6c001e080025f08a318802a080124100d62c803208000d302d470804e0e0b64057a080016107b30080c0080383505e980801808005571b5610802c274c88004863f96800100801d21013a88806808039bb002cc880720804799000614811e080570b00037882100800ab5002028803c0c6240007a11bd5c000608006fd4991c0804001d340004202de4c00620801021016bf88024,
  0xf992c00fa08004490054c080da080010f027b3c81fe2d613003ea08002b300d184801c028adc00080275e400540801183000f34800a080556f00187880120800083079824802a0802ae3000540800c7de1e800140822577000200801e08047290028e480040808e250071c480240803a13012b1c800e080026b0800905006a29005e07592400388e84fc005e0809a1b00969080060806d0f001ca4800c081afed001be4802c080715f001d14806a0804b1f01266080180803bb9001dd0814a0f0d2c00ea2441e8007408a174f0000e080a008005fb12072080140a9f58068a594fec0004080365900053480020b7518009a080024b1f6b6c80240a4c22100000c80060801e9505f730800206cfc400101affdc004a080b3cb002888800a08004c71f113c806608006652f2fc8802408054d100483080140f0988003c080327703d6d0801c6c1b1800380802d49001eb880120808af50035ec8042090b7690000408084,
  0x11c50801ac080036d06c520821a4f12d401b808039a70130f4804c0801e07000cfc804208005c90315608008080059934cb70802a0802773004c7c803405dc54001e6f85080038080903100053880c011b7c8004809ced2100000881ae9e178c003806add4000608041e7036980800a080004f26bee4800661116000c0615660003c0658980062061864007063986400420868749000240804a01d264022e0831d1b000910807008009d90d63b080da893cbc003c11146c00180801ea10bec9c806a0a53c00014080024b01c6d8808e0809ce90045e48312b3adc801b0080201b012a9880304aeb180078361e18005aab92ac002033a8c4003008149a50007848018080ac63001294801c0805cc300279c802a2384e800de3c85ec00260869e53000110806c08001bb00f0c880120bdb6c00d80800b472f39e480b415470c00e4,
  0x19da3c001a08006b90b05e8804c0806ee901ed20803c080052f549408800808031730013e880047df7f000080800833361a00805a04121c001e08011fb2e7c5080580ddbe0005a08124c00200806f9b001dec803c0807b2b00085c8096086e4800b2168fe4002a8c5d70003c08039dd00430880a201ebdc000c3f7fec009c08018b91c8cfc8014080c313001234808208018130a9c688386091583b000044800c53fcd4003c039f74001808005770d7764802a18000078dfc988048d7fd58001c0802fc3012ed0819808006df332640802a084e1af00003c825a32c85801060fd35c0038080032b0286f4800401b45c001a082060b001400803408009f700298880060800a630032f4802a080120d0012488120100003d0effe8802c10a2a0000a0805e3100b5d4801e40323000020af054004c08002e70c231c802a08008215e8ae0801402ae08002a080cd670003f48076,
  0x1bf6c001e20be30003c0ac6980054080452b0122708056324a240064081bc430001a4802ca3a0ec01c8080035bc174ec847809f9e402660a78b8002a0204a4000c080031d009f7c805808000439c9a14802a08c76f7000018803c0db87000060800869003aec800c08000f1015a2c801208002770cbe68803e01fb1c009004480c012608001df0906e080100801c0902a1808012080e02d00042c80120801e3d000ac8802a2fa144001208014a101be40802008031b1000b80802a73651c00360808d0b000740800a080224b00e334809c080277f0008dc803013d874005c04182404ce08005db00cec082440807d63001e4881f40cc49000040801279002ec8802c0b30f0008202c2140008080720701168480220802a730007c8805a080049d0a7ed4801a080002f08006fb05aeb10058080025f04f20080840837c7f000168801405bc70004e0818049001b8c80160808fd5006b58804e,
  0x802141041e50803e0800dfd0026bc8018088f7e900004480f60801bd100ea2886368aad0c00181abf640010080326b0134dc80cc08005951231ec80ae0807a2d01273880740aeb20009a07cd34002a0804d95001f38802c08071c90006808018080062f168bf0815a0990499000024801806eebc0044402d4c003a08000c708005cf0268b10024080059f0076c8803c0804bdd0009f0800808005154784e0805a080245f00262480240800f070328f48028149a840020080014b00e1dc805e0800c770a6ff88012080003d400f5c801a44aa0000480398f000ea01f0fc046e404a4002b208019fd0013cc805e3559200014080042d0040488052080089faadeac800607d5c800e6080050b004b1480660801c4b008270806601d4940004080052f0182c4801808017090a15bc803c3a191c003802a424004c1de7ac00c808003c701e47c804c081489f00021c802a083154f00027080140522c800ee,
  0x80079d0b8d1c80789d0b84006e35c398002a0353e400480800ed50a687c816e080511100aa78805208001eb01896c803e08036cd03d64880c4a685100020b5a0f0004e05990c000a08012cd0041a0802c0e2c2800d232557c0046ae7ae8006c08000a71dc880803e08159130001b48010080405d02e464802008002f50b621c801208000df89558080ee0803c3500bdfc80540800b7b01ce54842ccc5c0402701c0ca402ac08019a300105c803859bf9c0022080349d00b4a8802c0802e6f039c20800c68b3b800d207ac54001208011d1008080800a08009fd3232bc800c04704c004a080110b14ad40800a08015c5021fb48042080481300e2f88008080038b1b1718800c159d00001e01e88c00c699b3d8002a027fac002402d26c0030080cf9d00436480420ab59eb00000880040800eb738e470802a083fa8b00021c80120801541003498804acc3d4c000a,
  0x8037750254908078082d2890000a0804e0800d8505cad480162ad398000e777fac00220ef41800360800851216474805002111c01f608000df0867c08204080149901b55880f2b43f7c01ce6cdf5802b808005c9007af880160293f400120801b73001d88800e03617c000442fe34000209db70000428f3c8005a2b38e400960800923020748806809324800c006bf080048080296501ceb8801648380400080803e570380ec809c085eb4700004c8028082068f000354804214c640000ea10834007008169fd0025bc806c308ba400cc2dac2c0276080112d05dbb882ee6b7c9c0074080039701dbcc801e1a4458006408018b3036ea08024064c68003c05e3e00008cc6970001c08001c90250f8805c080227508bfa0803004cb80001c092d78001e01ad84001405f86400160849993000348805a,
  0x88669800540804b07004e90802c08cb0fb000038808e10000b5013a4c80a8046c140002080380b0665a880d01d74980002081affb0000dc805a1774100022080a3db00411c8338a8672402160806d3f0031f080480800fd3003c40804c0808f45001428803208154b500175c801c08e751b0000248036c2b9e0001205373c003217b538002a91d204005808085090003848018a5090c001808056ff01626c80206c7f3c002a080006103712080105a8d000056159b3c002408006fd006e14802a09c8e170000088012286b1c020a08284b1000e8080700800287005b2080901ba680003c037d2800660800d0f053034802a046458002608018fd09905c80b802def40026100002591fc6080c4080025108003df01996901aa0810c8700090c813e08001a3014cb880d4d9e8e0004e22429c0016080091d0184c88030080341b0027188032080115904b5e4c0d004770c0032,
  0x81ed6d000f0c825406ee7c01bc0569e400060f1550002e08078350010d4802608001190869c880520802d9d00248480420800b8d2a24c0800c080b4c10002e880240803703078ae080ea0802fcf000bdc80600801271001c8c802c080163d00bd7c80420819eeb0015b080161335e400180823a9d000204801a0c49a0002280abdc00240735b400f04780ec004e08267e30008588038080079f4dca98801808422b3000088820408002c506e3f081860800dc919da04807c0802e93000a2c81b00800805005ba4800801ec5c000440ec54002601b508001604b684000c08006f7002d2480060802443025a5880800a77980214422bb001700800101080028700fdd100722ff62400520242b8009e08002090800277026d5d005208000e59e32388008080115f0a15288024cf6850008408010c9074c4880dc08018c7000a50811c6e51f800460801de100780c814a0802ac5065598801a080010101507c8046,
  0x80a24d0004b08012d0dd840060c05fc40026080147505aac0802eb855dc004208004fd660960801a5af35c007c08001c1009684805408001fd10b8c4817681b3e0007e24fa64004c85f65c009208160f7000208828e36a1e402b88e2844000a0800335016d2880301c9068002c083413b00007080340907bcd000018805622798c01e008036350018ec804833e2cc000a070ea8002a081af650002f480121f9560003258742c003c0293b400460800a81177738807e023c7c0024081789100018c80140806c5b0002a4801808003fb1d56c48016080006d08000c5032eb10030080161b00da1080489a0380004808013930019b0813e08004a303726c80aa12796000a0081b2110001e08054080076d1034b880cc08193e10002a0802a0763a400024ce368000a0806c3500093c809c4f569c028416999c0030082112500067c800c082a52f000b5c80a0,
  0x9261c002002cc14001c080397900bcac800c080032b02af3c802008004c7024a4c80127cffd0000605e0fc00900805e13000ea4804e081714f001bf880040af0e000800801ac902e9608576080d2c00f488e9cc0146082464d0002808046080019108007cf00bd2501703fd334000c62884c0076d56810000e067b14000a11a060009206a37c00c406e2740008080325d000c5c801e0802fed025c488052080028700aaf480300e1d8c000c0806cb300a02c80300a14cc003042a7ac00360800bfb0976e0805a080e3fb00410480181d1bc4010408a71c01bc080164f000e0c824c080013920b73c81620808f2300076080241bd118001608019b1007704802408001f3080095900879d00680801dd70954c4834876d954001008726b5000054803e08014cb02cfd8800a080021d0182f4808a080f5990015008036069aa4000296d010000a09906e70000248006,
  0x8007d3003448805853cc880042805d640048b1321c002a0348c0000808a610003032b85000720800481003f74807616e18000181e60300008900dc0018643a91403d20800a13b1b6b081720802add051aa480d20800b890038b880120c7eb4006e08030df00b46881ec08008050432b081240801ae3033df8806e1d2afc0016080038b00f1208042048d14000e02464000040a0b7800380801e25003088800406fe400054080048b007428800cbe35000038103ab000940bf68801142a8f40015808007270070f080f008059b1004d9080b41f8ef8001608023f905ad5c802a082603b000f48855854742800140381d0004e0802e25003d248010606a2c0026080368b001f2880480f26a80064035730000e0809a7f001b2c801e63d4480022b2b144001e08039830141a8804402bf700046,
  0x80637d00d158800e026a140018065fe4008e04c8c000060800503008d548014320f1400ae0805bf1000e90806a09aca403140818afd00021482220800a3101507080044adca80056080015d080058101f15d000404bb34003e080558501d49880461b61ec00b4081485b0001a48018081c30d0018cc802608002a120849880a0080ace70007c8800808021130006b8801c24ce40008408000ef0e4138804a080fa0d0014a480360800b5d001e6880100800841004f0881fa08011a100a60480dc08001c900920481980385d4001a0801885005eb880284745e80006080017f08003ad03ff0d00020813735000178806c0d3f900066054884000c080010d01b71c803a092bc801ca20777c046208025270009e0802a15068c0018092f7400109220ec007e108600000c031428001e09459e500000c800c08011f518ddf48042080085f058a708066080018d00acec807e0802b3f007ea88038,
  0x800955016440803008060d900e8208096080e96900078c827608054a90076c88180080033705086881b80800257007228800c2a37c0005a080125f0e7314815c080222500e444812c1187cc00ee0800089d2546081e8405d70002a0f4e34001602367000020800199009a5480580800bf5689cc480481294140038c9e10400340800095327f3c8002b52170005e03171c007e654138001208005a70fc114808a08000e585b9c080980800a850027d08034957b880158104a3801420809b2f0019148122080026b072290812a1670f4004208010c906b1788068080085f1c2fb8802a0800eb70098e480700815e2100041480c803245c00640800469016074802008469a50000ac80d0080037300bdfc801e6b5020010e08029830028d4806208083d7002a80803008003594371e080460dc644009c6e2fec00e05f528c01aa080d5df004778813c080491f012750802a0801bd70b988c802a,
  0x7811dc00360446700024069a38000608013f90bbbe480860913f0000606413c00540801ee30009ac800a2cda98024656778c00540803497040cd4820404905c003e0802bfd00083080a001e7b0004404ddc801600811ed9001d2882c60bf4d400060803533008e7080240803bcb0090b88054031d600040088244d0000608026081d4710004c4800c0800f6b0d312c802e22ba200006040f5c000e5a8ab8002e080489701cb0c80c28100b8028608000d308000ef01bded00300804be5009edc804e0800013080028764aaf10152189adc0142080037701abf88080080a5df0019e880540268c002a0028a80009c080a8550002a88076032cf4002c08008692ea6fc8028092cc400b6934b68001c0801fff001ad080060ac444f00000c800c080019101d13c801811cbec000808602f900007c802808007cfc2a3b4801ebf7ba000140803631011ca8801c,
  0x42dc4002a08000b508001390199c10118bdb2500030080032b00753080863ba37c001c1cf2fc00500805da30023cc80100802cdb07c884806001b9e4007808003c70440dc8054561cb4007e0354d8028808001cf008a7880c620718c005c0802239000cac801c081dc9b0013ec803202e3d8000c7abe5000fc5389880058852288003e0800c890f9ae48010080669b02187c802c0957dc00580226a4021e04c958008a33a60400700ef0f401fa08010e70031608018080cdd90002f0809a08017f3008004800c08061cd01b77480502e165c003c0a0e835000014830a6b4468005008002390073b8813262eedc00f61ae20800220800f4f03312c809c720e34002a080fadf002568806e69972400160811e1b001c50804408010bb005cd880c60800095019d84800a02bbd80018080031d05e2a8800e0f271c001616cbf0008a,
  0x806751000408800c0800049329a6080c804beb001480816c61002c408006080085d0ad70c80780802cb7003bac80320807e29000a60802408026c3001ec880220800f6b0617ac806c080003b049a4c810a7c059804d20a2d87500000c800c15f3cc003008003d1051d44800c080032b005ff4801e08040f7000b88801a97fe14008e0c2a18002a080017b11ac6c80620810b890009d08028080326b0066c080b6099fbc00240808d7101390c802a080403101cbe8800c5d66e0010208563b300002c808865097c000208004d502bd1880465a85d4003c0803c8501002c82160802351000f488074ccf0b00022080cb9f00015c8050091d7402bc169bb4007e09418800b616061c00be08002dd3726f0818e0802e6f0047cc803a080792b0007e0801e021ec4004a0800a570278b0800a080bc5d008cf4801e0800059042600801a1bbd4400e2072e8800081aefb8015c0242c00096,
  0x8000fb08003fd012e2d010c0800de500699c80140750ac006c080157f064ba48004080345702019c800e08000c552100080a608013d504184480ea081268b000ae08150080002508000a33042c10030087132f00006080380881b0008e65598c00120905ba70000308020074590003a02e0d401f806636c036c100001f1d94b4814a08072250121e0800e080428900412c800c0804e950006d4801c216dec001204a1f0004a0802c8107211c8096080018d00b5f080180801e6d006ce08066080ccd100170c805a08001df066b20805415d29800543ba7f00010038af000260800c0b0579bc8046080358007a0ae6a400a608012bf00d90880442b2f10007231dc3c005a146f0802d0080033d00beb8801c135060007a080827b00974c82440805a5b00431481165de3780034100006b2773508008118280002808026150397b0801409485f100002880ae05a47c007e2f75b0001c,
  0x572e0002208010690213b480120804d510015188012080dd3500347480660801733007e1880c608001fd25a2d480140802ce90006c48064085d86b0000e48104080043f10527482c80800827030f0c81800932e6f00000c80cc080062f581ab4800e22b080001608002a5188eec801a0805f65000820801e2ed0ec00663c0da8001623dabc0144080e35f0009b4801a3717d0004c084f1ab0000788096b62efc00324609d80148080110b274ed8803c0800061080010f02f701001e04934400380803b9f000d64804e08013df0077c880121b81a400160d02180134089300000c080e0f9004c8880122944c4009a0827c1f0000908026022c9400281f01ac003e2001f803d81c922800ea08029a1000644806008002410a758480360b60780070080060d07fbd8805007365800460801df900159c80720877dfb0000a8802c041480002e08021850026c480420817f9f001da08032,
  0x800841011898804e1bb19c008405016c006e08017bf05dff88010ba52f8002c0805d5b014f908058080259d002ee0815c630438019408019b106d0c0830c0e64e801f2020abc00160f33d800021c1be4000a34c8000104cd5308003ac6ac44005a0802911001290800890b14000be080032b726a14807268f52000380eb870007008010a5150a50805c08000ad0b2628801e054b54006a0856ad300007880849fb7c000027912cc002e08001911b8fa08026082a60500036480340806869004e84807808005b33265a4847c080116f035bdc80180943c5100001c800a039900005a8b9f44000c06351c02c0503c74007c08263cf0001ec80120808c6f0027d8802008007e1515a58802a08011c3128224803002de5c004601def8001a0cb3d4010016e3cc01ca0810ec5000a10800c47c69800249f119000a8,
  0x800a750790c8801808000a30800151043639001a4aeb8c0024080099b00292c801608004493e0d30803008492df0002d0803c08000ef04c24881d00801145010538803c025c400060080002f0800557071c0100fa0801e49040e0c80bc08009f50150bc801e0843b0d00006882a008003130cbdb8805e0858dd5000174822a02bfd8003408003290df3e0804e081d5ff001944801a08021c7016270801c08115a900355880200a74f8001e0808411000a94809401dae400a80800e8f195834803c080421903ac8c80261239e0002e098318500000c806c40db4400080814c5f0004c480a8081dd590003a480e82f781c02e410601c007cb8a5d403ce7ebf200196080281b03a404801808000590c726c800c2a0e04008003e6ec0028080568f00126c8002169b08001c0557a0001a080283d00079c8012081b6eb000568802a0800853077e9c80f6083182f000398802a0694ac004e082da930000c8800c03c68000dc,
  0x7121400362d6ee8024e160fdc00ae081e67f000200800c0800833ce16e8800c024730001e8c02b400160800fa30d6db8801808004eb0114a880140804d41001a30828239400401ce08231d900035081560803c0100f7b4802e080028308003fb011c8900361aa51c00142e4aec0040080187d030594806e08000b3080014b1ec6c9008224b76c0060080ce4d0001bc800609df08003c080008308006df02f2b1004808002f904cce083b40808ef70025f8800c080023b426d208006b465ac0038080011b080032b03c43d001c0805b67004be4801a096f380006129a6400760219c0003e309fac009a08002dd2480d0801a08091c9003a24803a0801a2103fb588044080085d005960805208004cf009c8480c801c654007001f41c003608000df08ac6080aa080162502906c802808de7370000248104080089b01de7c8244d1fd5402122a336800a01aee48001405a3e000240800e6b0247588028,
  0x77041000340839e7b00007880540204c00170029c6001360844dd700006c8042080004708000530b9251002a08004cd94857c80120f7de8003608001251b126c8002080103d047138801c04d37000b40803533016f38831208043af0035c4801e08bc1c7000048803c0291f00020453490001e146e3c000c842dac00120802c4101f018800a08004a9075d14801208005a707fc208014ce3e88002e1f97f404b608003550087f0801803fd8000680710f0001808002390800373008f81003c0a12b8002a2542cc00180c00ac00060b606c70000088006080f6ad000244805208071c9001278807447386000460801ddb004b248038397eec0028080163d005b448006080061f0e314880c608009d91835ac807a08015cd120908800a0a49ac000208046d301e0d080660804969027f34805a08444d10001f0806c08000ef012b6880a8216308003c04f1f0001808c7f39000020811e,
  0x2da42400300b5abc002804d334001a06827000a8135340001201b29c00180800283080028701af0d002817a36c0014b2678c006a08008db001fe0801e0738fc00020804e2b00d220806c08034c90085e880480801f4b0023a8808a08010f151052c81540803ee703f69c81580856cf300004c82f410ecbc019010629c014c08c192700001c80660800655003ee080240807c0700e218800c0f0340001c08e3af500007880300c4e18003c080061100a590805c08041b7000e38809a08002ef00c72c809608038e100724880120814791002cf480d20800c070a3d10801e060dd4001a08000b3137020808208033f100147c803804b91400be0d6410001a08024c500085c831602e1d0008608019790ac1e480ba0dfcf0003008fcc4f000010800a07da54003608005d5004590803e0800b9b030614804c7b5afc00720800d2100814880ce08c12dd000064827013ef7c0036,
  0x44f0c4003c080017500b814803c080026502724c806e01e1d8001c080440b004a408024080079f8d4128803c09cd8000020b0d74001e080136d034e40800c0809c9700d6a88012081770d00049c805208002b3050520803008000a30cd500801803465000e01afe30007c0715f8008408000c5113bb080f8080041901a660833a559aac027009ec0400660819229001b00801a02cd94001201feb800ba08047fb00079c805a0859e1900008080600801e130008c0803a54924c003c770d24004a08003fd00a1c0801c08009ef06a518802a08004bd0161048030080037100b0f480a4080c311000b14809c0832b3900008c802a36ba8000880800095059310805c083240d000208807008046d500379880c00800b7b029b6883480800025083b3883ba0d9c14023a4f8ea0002a0801a7b00e934802c09525f900001c80120811bf1003530802408014e700a148800408a1b550000c080122f0cc40014,
  0x813ddb0027f482aa0e862000c857b93000b808075bb002820815e0cfdcc009408002f9338c6480204348ac00303bfd2c014a08005f3371a5880c65a13c4000408114b90001448078,
]

theorem S0 : RSFrame.seg 52999729000000 52999729997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410005045100400441410454400554510001051140055454410510110514450414554014510015514110010511540511515515145454014545510451155554415101155450555454450451140415541554555414415455514510401415454451515515551550514554514555055414515555554555555450551555555555405555555515555555554514555515514555515555511554514454555555554054554505515555555554455555555555554555515455515555555455155554555555554551555515554515555554555555555455555555555511555555555555515555555555555415555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999728991808 0x0 D0 7509 = true := by decide +kernel

theorem F : RSFrame.finOK 52999729000000 52999730000000 52999729997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410005045100400441410454400554510001051140055454410510110514450414554014510015514110010511540511515515145454014545510451155554415101155450555454450451140415541554555414415455514510401415454451515515551550514554514555055414515555554555555450551555555555405555555515555555554514555515514555515555511554514454555555554054554505515555555554455555555555554555515455515555555455155554555555554551555515554515555554555555555455555555555511555555555555515555555555555415555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999729 * 1000000 ≤ n → n < 52999730 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999729000000 52999728991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999729 <= b) (hhi : b < 52999730) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999729 52999730 RSData.cov b hb hlo hhi
