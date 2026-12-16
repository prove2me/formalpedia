-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999724
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:19.954289+00:00
-- url     : https://prove2.me/submissions/3da35d42-6eba-4b12-b9c2-6dfb59872140

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999724. Every even n in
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
  0x801391042774800203af28000408116f3000210805408003f10602588078201f78009209d09c02ca0e62c000a8081aaad00113080a808012b302246080280800dd300279080841e0258006808007ed00dad8803c0800fa7005900800a0863d8b00009c80566a84c000369d8274002e04f8a800500914091000028800a0801ecb00297c805a0801d3f0629d08084148a58036c020f100006081f0f10008f4801408081af00367c82bc08072d9002244808cb51e0c0004063fb4002abc1ab0000808007f70ecb00801e08000ef080017f00f01d002406a624000a0437580086080051510928c8004080013302580c806001d25c00ea080004708000599c5c41002aa5a464003860bc740036080016f08001cd038ed1001208009e301b8e4804608023630118e080260800bb90013c4806c08018850016f480182dec6c0060073c0c000a080658d0003a88002164fa400d24f8df0158c,
  0x80aa5700030880220802ccf00a52480e0d57964000c080cca700029c805e080043f665b808006126534001e080002f0625088036081984f0002ac800e34fcf0003c08003cb00ee78801c081a75b000f0080320800dd352b0ac801630da70005c7e66c800721eca5400340b5a0402102bfb84036008035c300465c81740654fc00780f54e40014080c6b300884c800699ea80001804aa700010080316100069080260800f29018cc4800a08385b100009080381ac620002408026270732f8801203aef400342d50dc006e080042507ab70801e0805e85000604806c0200840190d12e2400b608024cb00271080c602d5fc000c9786dc00300801feb00a814807251c7b8003074b378010c02037001b8061dc003661dfd5c00c0081986500010480221e987000422bc26c001e080332b08ff70801827ef400012,
  0x34beb803ea08b140700006c803608005270b43188018084278b0000a88044080107b000dc0804008012bf005040801808006470903f0800e080010f014404803a0801b4f001680800808018b903b750801608f631700003c8026080a0ab001bb880a201d2f4003c0debfc000a6baa0800a408009d98015e0803c0800fd10028488006022f24000c07318c001c080949f000834808a026da8004808011ef0016f880140800b5d136640800c142838000c08238330006508018091420001e0b09ec002a0804109000af080220baabc004208012730056b8800e080170f001094802e0791d0006ea46a14012c08013ff02795c82760808cc500659080c0080069d005d50844a03b54c0022080092f0021d8805a116664005408d00c0006080011b074250806c080436900dc988002086f4db000134800408006850038dc802401a31c001406de2c003a08011e7043068805aa160ac012e,
  0xa58fc500000880a00802b69019db8816e01b0cc03da08005b301650880580802ba90030a880fc08025cd000870803201ef14001e080038b030c5080181f38a00120080026b0251608016d15a0400720805d4f001bf08024080004f080068505b9690006080007f0615e480fc0815ffb000b94801a10663000102fc550003033771000240800fa3007218808c651e50002408009f5002098803604c75403ae080189b0244a082100228400048080141b088db080a008059e300573080121cdc94003c08012530040a48042085d7000240806265000708802a08167890000e480420800955011790800e08039ef01dda4802a08014e7077540800a0818ba1000b34802c0dc7d4002e0804d05009a98800e0801bbf04165c80a6080157f023070800608005f35d11648036024708002c848cc0005a080a0d900061c80229162d80032028ffc005a08015f700f610815a080007108005cb02b6a5008c08001cf77993c8496,
  0x46704002a080094f0e5560800e49fa240030266794001608002814867f8804e080229d001ddc8020083247f0006c480183f93c4003cc4d404001e08172790001288034d4e95000260801229029204802a0f8390003c08000a304a038804808003a9061a68802a0774dc0024046384004e0801087005510800c088caa70000288016144414007ebfd2d0016416bbf8076008009e3021ca8805c0800373028f9080060800cf700134c804e08a78070000688004030e40009e081352b00044c8016bf1b88003208017c9007534805219a4f0008a08004cd39adac802602ce70001c0ca8a8008c0ce4e00010080018d21978080140419980004080014b78acb08050ade27000660808945001414801c2e446c001e090e961000030800608020e7035064802c0c4b7b700000480462f98800042088fff300002480086bb57c00245c9efc001e,
  0x9af340012080be21000b9081360800517103a4c80e41834bc0126080146b0060f0801e081aa5b0004bc8038a33a8c001e021ba80084080214f1084c08036080b4c70010fc803008926a7000044809c08017a5007b94803c080416b0069a4807e1b51f8022e097f4c038e080132700d350801205634c005008292090003d4802234ef78004201cc14000c08006171e12248014082e73500061c80060b9018008e0801d95190014801408f9bc000a0800373080042701176100500822ef500050080a208002f900d4fc818c080b3a5000ae4814a9c8db0003403586800300aff38000c0a25d0000e0801741001d1480100801d87152994803208000fb4f41108004080059300c76880361527e401a00802af1004e8c806a08025b100124884080720a80056c490c4001e086b51f0000b0807e095139900003480820207300024080004f2e9ed8821c05b3b0000c08008838de6588042,
  0x6c963c007a0806a2b000640801608008210adf7c800208085eb000350800408003b30a96088038080128f3ed8a880244ddeb0001e08002f912a4448066080043f9752f8811408000c5030c20809a08000470800049109af5001e0803d85000b10802429635802e84e86e8001216c9d4001e081286b0026e88050080b71d0002a880288aabd8000e0800c8306a2ec8076080032b08904080080806a3d01d65080545820580036082890d0002d483ae082e759000140800c130598001208004e10044d480180800ddb00426481620ac1b0000a07f9440002297868000c081fe0002a0800c4101bc64804c080048b003534802a08044a503fea0807e0276240032024340016c080040998cd1883320805227000f1480701251540012080008901ba80800e0800d0f003f0480580465cc002a080094330bca08080d784e00064080274d01e828805a03048c00240882345000114807808038b70033e4802c,
  0x9ba1000060802e0d035efc80040cadc4001a080c635000188802a08067c100f58c80e40803aa9021404801e08004d502a1108196080062f4bed3c8068431a7c00be033078005c0800dcd247840801c0bb128018c2dabf0027e080357b003c1c803a0ade80000c8ff988001a02ab74019c0801a4d00191482a80801391007ea4803a080238f0060a8801a6f1e340058737d0c000208129d9000e90805408d218004004dda800320329fc004843d54c000a08ffe3f00006080800d8460004c08006df01bf1880ba7c96bc00681882dc000604d7080030bffe88006a08a84c001e08122d1000738801a2e1a14003a0803c3503e820800650e3ec001a080e61b00022080545a07d800a20ef3440030dd20c4008e4972f8009e0800b932b298c81a40b31c4006a08002836ed12081f808025f9007b3081fe,
  0x86d76b000030818e68ecb40744080052f0083cc80040738e4003008123190009b480c006efc40026446e18003408ba70003c14173800180800aa9110e98801e080155f000ccc802c0c74eed000004802e182628000e08033a30005e48012422318003c08000978adae080220803aa500354c80081abad400420813e7700086880220315e400260802a6500b1f88022082351f0002648038631834000c035f8c001c0803b710030fc8002080169f0087b080b4080067f0976188046b36394000c274b54009c08739fd00003c802a0800529038448801a080089f02c00c80041fcac4005a080062b02be7880aa08f54c0274087654035a08027350008888192499134004a080b39b000700802e01c23c0068080335b0056ec805808006530099e4803c292b5400600636e4004a022cd80012080a8d70035d480040ba6fc009208002dd4b7cd880fc,
  0xaba5cc01a60469b8002e08a147f00006c800208186250004d8800408103450048c08024241788001408007eb020d50803cdc56b80016080d3a500285c8044766394005808001010a329c803c0453b4003608007bb203fd0815e081893d00039480960806fcd0060088012080015100cddc800a080080f7a8f508002098aa40034044814001a0800833d50a7080d269715c00c00801ba7001d4480be6632100390091d1001340ad488001c08000b308002c506081100a802d420003808012cd02d8b080461b657c0056080129711550880ae148a3c000a0809d5500d87881500320280026172e8c000c08076b70026d4807208841c900002080240801e0b00156880460d328400120802f4d0005e8801e0800065080018d09777d000c14454c00aa080010d0efb00803a8a9c54006859506c00060806c5f0059f0802402e8f8000a081a8ff000d2c800e0800397582bc88004,
  0x79510c006a08002f50e8dd08006080016f0af62c802aa8315000420802f0b00447c805408058bd002994805c080c4d3005764800408004b1004d3480720dd940000c4554d8001e99993c001208041350137888020080035900693880880808e7f003c7880180802eb10005b880120801e71063e1c8014080a5df0007b480e408242b30000dc80700ed05400da0805beb00302082bec7c71403ca08082b500021081b6080025701683c80181e066c00cc0803bd100044480024c88f800de0f1544008e08005ad012780806e0800137147b8c801e02de7800125abf8400121eb720000422c218001a081095d001144800c0800c6d0012948016080016702c3a0808a08023090023ac80427390c80006080016f74ec14814a0802ba5008d7881800805f770007c880560800cc70a7464804208d2b1b000028806c08017c90435a08010023c4000380801bbf15fc7080f4080094d013458815e081c279000094831c,
  0x869da90000a0803408002a100aa588030095ad800800800b892556b8800c4000002bda27cc03608010a5018e14805a0803445003820802833f0f00204038fb802e408888710001408016088ecc00081e99ac001208002b3036fa0801eac70d4004c3c4cbc0006060180002623713c003c080121d001dd481bc08568401ec0817d29001394805e080098500f9f0803818d040001808133730040f0802e0ababdf00000c800608005c90026e88026080017f033aac802208006fb0a22e8800685710c001806c054009619cd1001342c9cc805220806e3b01031c802808061570038ac802448aecc003c080011b0194c480122588d0002c019e580024080020903a190803408007cd0f1ba8806208055e700e1c480420800053080009d047981003a080002f08001eb16fcbd006c080005307c95c804aa8eae000060815bdb0003ac800aaea380004e14f0940042080cbd70071a0800e,
  0x14d88800240395d0001808000c701200080540813a570002e88096080570b00984c807a080003504b0c8866609af640060061204000608003e5117ce08036423584009a0666000096080397901e0248018080b0e9007104802608211b1000668801c0c47a0002a08005db0209f4801e08002b306ced08030096b700002081e92f00017c801608000350800185062d010026999a6c0048080468b01466c80940d005c0002080058f2b10c8803408002f9004ef080060800071080008b0976450020674114004e84893800302a819800d24910d4009a0800af10c11d0804e080004705fdfc80300801af301be34819e16144805940802b55000690815c15ee680020086d421000028800c0dba00003a04626c00320804e37001a68801ec08294001208009eb0017c8800c080387d0036b0806603f2cc00460800e210710288062080033500ddcc800a0589800030080038b2d3d208020,
  0x2c04d4008e08001b10b9da8805a03e4e403e008008ef9b77dc82560805c05016248817008139670000c880721d39e400ae039a280034080612d0003c0805c08360e30002d880061c756c0018406a0c001c0801ae300e31c801808133cd0001bc80302a6ce400241b79a4003c08012df066714803c082177f000b94800c080018501cd7c803008002e3035694807a1ad1a000d2b4f4c406940811923000144809039540c004a48f82000462f87040002663010000408a6277000018803208000bf08400480ca08000df080010f0d6dd1003008091bd0001b0804808011d700e6a0808c080470f0059d8801608004fd164bd4800882bff40036086d20001808008710027d0800a36c33c000208060bf0032788028041e380020023ff8004c46fd100032958f7c000a08005ad0707b880681cac6801de44a9e4009833248c01140808a1900146c802e,
  0x4b106802b488a8f0014a11e38401c80c1a54000c0717640064684e1c000c1c8d4400420209100006080016100b4fc8062080089f123c40802808000e3099210805608001910141348022523380001a0800443083d04804c080265902496c80560bb6e80052080026900b91c80240800d87006ffc803c080010700fbac803827f2e400100802b6900191480320800fbb030610806c08000b3014e28806a3a85dc001861b2340014958bdc02c879e30c03c211a1d8018c08000ad08000c50ba28100fa0803e2900105c8024082009f000864802408fdcc00360800b1b00153080540bfc58004a0807e7d0002ec803c08029f30ae88c804c080004f549d7480240800b8d9664bc8030081fb910005ac805c08035170095548004021d8c00380800827124e34804215a47800040801a2f02046080080824641000350801c2380980122080004f0ac1848108976e5c0060,
  0x3a72a8005ab4df8400166d72c80026080031d04fd6c80580807b8b0018b4800e3d5f5000ac08000956ea738808c06c5e0001c154d5800c808001a507d548801e326d4401680c5494001e0800347007bd0806408037a307b0a8804408003351577008012080adcb000224806a172c68003c10cbf000a8664d40000202938c00880800eb9001be4802c080c401007b6486f4032214000e0805e75000df08028233280004a05f98c000c01e2ec0030b1235c0034100016711b35c803608017a5099c608050080064116ea00804c085a13d0002e8800e080016f010a9c811208198e5000498800c04311000540801297001008802abf6634003e2392a8002a4ed22c002208004c1032100803c081dbbb0000a880143a97e000040d0788004e08048ef000d5c80c608001eb011310817623094400a2156a0000d2089455500004480e2,
  0xd08b2000120806191012a0c800a081f4bd0007f8801e67beac004e0806f3d000450803229eed40052080bf8d005b68803c080077314ded0802c0bb348000a0801cc919743c800e08610eb000268801e08009ad00201480ba053978006a08000b32b8c0c802ccda00c018c9785ec035208001df160e90800c327e28008c56a1c0000a08002d70d0884806630492001b608040b101e48c81160832da30003988016096925f00000c80665f09d000148ad0580054080bbc9005600800ca857c80022080074bba588c80080a4684003085f304000a7f76a000080800233080055d012d7100b4023f08006030cb9800d2077dd40010082a119000dd48036128688005a0800ffd00adc4809c08052eb00102c80ea081ea630001f8806803b64800b4080035b3ae8c081f67d45c400e415cec4019208003df447ca883c0964c68003208001df00d7b4801e,
  0x9179800004082bb6b0001c8804e080015d05b2848054080009d76d574805a08052db006480808a080063d11640c805a054eb80080080154900a34880400bb638004e0800e27006954800c03c7d401160359c8003c1ad3e0000c0800ad90050388010080028320b908802c08055390157d0808801fa4005de080375d0269ec81b4080dbf7003e7c810a082b36f000058800608003cb2b0714802a089dd95000088800a08006c501c824805a08008050096608006082214700018c802a080012501e780804e0801e4900204c805609223b3000038803c08029d500074080a008001d3023880805008008333d44a0802865fdf0000822dd80002808191e10006308024041448003e080114515674c80302fea3c003608002e3b6d4a08030080245f0006408082080204d00945c82e2080032b04402885400804eaf0009a8811403f510002008001b700a4b0800a259dc400361c1490004a048a7c00a201c1d8000c,
  0x828bb900014c8166c5746800260802f11001a548004080003d08000ef0d79ad003c080fc9b000f6c8050476adc001c2d999c004e8b23d80054080013d00b4308068bcc380004c0800c77008dd8806073093800e60812f490023b481a808000fb0169d4829c02359c00de08028db0e7f58823a080038f00ec2480302d299c0012080015d169ae0805a1ef5b40040080028d10536c803c02b1640072086b22b000090803c08bc3d7000018801808004a31de6f8805001aff80006080289f004ae480520800f0d1f78688048ca8d380048080298301d7a88018080202d025b78802073acf801fe08002d735c17c80466a5180057201c5c4001c08009850047c4804208006a100cba080240801645001368800e1b0ba4001008003b9038514802c08029bf05750c8022069e4000c80807d530003d0801c0809b8d001e78804e031ee400484cabbc000808a8ec000410000475bb2dc801a,
  0x32b8c000c0845a85000294802a0823ecf00012080560842d3f00014c800a0239a000d40a9808000c052f6000dc05c9580042080147104028484943107cc00520800f4f06c3d8815608b4b8d0000848062280268004e080b051000604800a14aac8001495fa1000181fb1a0001e0800fa7290684801256a800000a627d74003008017e103429c803e09352a5000010804e1257dc0004019eb4000805536c0030080917b000d0c80403527c40054080550d00216c80060819780050080446f02ab08806a080aaef008ebc81100800a3909863c804e08006ad011b48800c08a138f00008081720801d87000a5c807a08003ad0077a884986d67a8002203ffcc000606c048005a08002c5080080f00837d001405daac009006080c00960800eb13260008058024030000259731c004008002650a0d0480542556cc00aa4245b00066,
  0x579224005808001fdaaff648012c19b18002c080065386b1b080300b76b000280800ceb001c20800e08092710006dc807e175ef80012081db09000b6c80045ce104005a0a7ec8004e0e220c0012039ca8002a0800c83001f2c804818bea4001204ede0009008006ad76da0080e0080026900bfc08004122598006c0801b3702a4e0801208083e9010434801a0801fb5039ea88058ce2938000c0800191080048100e1c100360851ac005a0800b9922a160800608cd9c004a08172a9002680827c082687500015880ee08016cf00440480a20803e090069a8801e080230b0012248024082706d0000b480d2080011bb18dc0801e08001010a242c80200802419000e0c800a080025f02e9b080780e1cc00012080da5d004c2c80260800b7b008990803c08131950037d8803c054460002a29327c0036080062f17e06080c60803e7705d194826e0800199c788e88012080002b080003509138d401474546c0010,
  0x2b6c8c00382a9cf4003a08000ef10ad488024080cf9b001ec0800608006d91a92d4802c9883c40048630e5c014808010f3053064803e080492b00064080ee65252401ec080035904ff7480e60800db750ce4081a4080010d052cd880520416ac00020802c41001e70803a0801cb50309fc800608c1dff00003080380800c8310fe2080120803be10036d4810e080044905c7a0807e713fb400520800bc35da20083d808027d1000cf0801a08006477037e4c064088fa4000208050a1000e90803a0264e40020057c2c001c080312100198c80ea08000c5128cd080900805ebb01227080a40817035001328816808005770230f880100701b8007a374bdc005a080049300b63080d671ba7c000e080dea10005f8827008062830015f8801c051db000860293cc00100808d370001a4808a08000c704509080060801253005fac8006930be8001e080004308001153437950066080494500033080ec08048ef0032f8855e,
  0x15c098001c080f4db0006c080ba12846c0044037ad4002a086f9000302a5770006c6d2c98006c08000a708000b302a6a101e415d1e8002a08363b90000e480f608000890352c88078084648042e080359b07b32c800c02f39c00120417d00036080006704d6448036080056502d538801608000250800053162dbd00480801f4b02f2bc80240f276c0002ddaef0003621941c008a0800b470015d0817a0801d69031e348046283110000c0801b731917a88014080125301265080160852ed700009c812608010bb013fc88042080299b05a504818e08017e9001d48804e9784fc0016080cc0d001110800667eb1c003808115a900120480302a823c004e0801279001ce8804e08009350794a480100fc21c004408000950368b480ca08000b513878082de08016af0019ac8234080543b002c2c808e08298250002408038481ed0001620fd6c002408001cf35bf14801a080125f345688805e,
  0x6d94b800ba283134000608201790002588026a91b4c00cc08009899c3d04804876f93c007208004b1080086900329100340502f80462755c9400d208018d700d0e080380800101049fd08024ad66d8001208005810a9324808208003130081c080983d4d500036085b58500016c801e08049d30037b880880822a750001c8803c0803605000ae080080a531000a20806ae700172c80304c451c004c08094690001d48036080631d0039188014088b6070001008024080074f006cb8809008003475a73a880160800eb713b51c801e080264b001b90808c0614d8003c0da920007208368470000ac80360823a8300025083160800fbb05a9cc80e4080095f002c4c8002081d1110000f88046080078d072f8480c00800b991bfd74839e229d90000c080082101a858802405bed000180800e21009f8080480803feb002dd0806a08017950d09bc80bc08435d30000bc80fa0ab930003608002ab00b18480140815a6900013c8012,
  0x8012af00f6f480300fb684000c080b54b00058c80be080044f0038b88020075668018408006650025808032025ea406c0080055701166c801877ea6c003c031534003a041280000e0927a1100002c80100b0e14000c0711cc000246670800181e1c780034185010000e288f04005ebfa2b8000e10bf5c001009d6f9f00000c80ae080160f0098a080020599a40060047a7c001c38bfec00aa080018d00cdd08090096010002808015370046e0800608002c501008c803e08297bf0000c880d0084cb7300019880fc0802c57014dc081a6112c0c00b449173402daa723380156028194003201d9d8002e08011ef00d2b48018080b2810019bc802c0800a8500499c8006c413d800126e000c004207ead0002a0801c4002a6dbb4800dc08016ed015f308026080002f080011922d24d00f4080032b0052d480ea,
  0x8002d7080064900b19d00d29ba7e002c602fdc40238080098f82dc9480480b65a40024080236300a62c811a08039dd01a5388062080a0b50068ec8030080928300abc480180805b870096d4801236b960008a08018df007144811a0800b7b186a28800a28f1f4001208003f10788a0806824be7000700807a590004508030055a70000278013400240804859004394810c0800b93002eec81b20800755043a9880dc08077b900657080664cb9e4000e5ff09800060ca7803000004804e481780002e02f8d400f037bf6c041408001a374c9c4816e04cec0002a080052f0047f4802a030f18000c08017c900c78080381cf570000a0800b6500a974809e080006708000950716c1000a598f2c0002080178d002af8805a4f11f4001608b3de5000018800c08adb00026080036d11255c8012058340004e0805b010005a4800c1a98ac0012132f08006a66c21c00ec,
  0x80094905c490809e0807e6100f544823a08013c30b70a083d008000ef245d00813e0800b5724eb74810208067bd00078080086ebeb000167c2144001408164e9001b44805208000a7031608803008001cf0fe62880080826623000478801608013ed0137f4803e08078830037608048080052743ca30803c01bad8005868d4080014124480004208003fd1e2074804808003b30245cc801e061b7000400a1af001980454800080080007f54ad8081300800de500516083e620756c004808169e70003048042653240005408009d90296c880c4042bd000180800907005760805630113c005e085608002c08007d3001de080b47146c8007e4acf8400c60802821000d108028088106b000060801e0800293080079d00825d00383db014001602b9f8002a29c94c001204ad30003c0344b8000c081c6f7000300804859ba1000440cb948000608058d30270f4804c,
  0x2fa3c000e080009d08000c1086031008a01d9d400220979dc70000188092035da4003405cd54001a08012713f1528801608005ad30fe1c804e5c2f50002a060054005abcdf1800de41103c024e137cf0005a08005772db0fc800608024790015d0802e593874001403a18400360800125011cc080a6103f5c001a9be4c00036080014b02251c8006558f9800340824fcb0007e0813801abb001280249a004120801c270014c48006080058f01cb90802402161800560805747000dac803606e0300058080015b08001b70c4da1001a080fcc003408000595f724c801208000b305d06080ea5610fc00021238f800300b71180048148b9800d00865959000228808c08012cd001ee081740802ccf0024c880244e40d0000c3d2b98004608115430015b4809c17b3d4003c06f714003808210eb000e3c800a0e4e280024,
  0x1a7dc00220802c8100c67880061ee454005a0800fe90226f880860801c19017b1c803006c8cc001c08013690059f4802a08005bf04245080545e98d80042718734003c1c34dc00fc08105050002dc80320805395000890801029a6900032081157f00124c800a080015d080025700a30900600801615002178807e080002507d33480f808bab402a408051cb00039c800e084938025c7babf0001259219400320802cff00057880480d2ec8001608004a30519cc82b89162fc000e080010708004b101192100220803a270009b4802a0803bb7009b28809e084c66f00003480160800029080017f0695a1005a0808e7900cabc80320279980048081ab9d0004788012023f14000c08100c3000bec803c404bac000c082b97f00073c8060080136d00f6a4801c03efac0018087891d000024800608000c502b87880d4230e10005a0495ac0076576ab0063c0804e67017b9880261421540010,
  0x23acdc0054080160903c6ec80120873d7b000028805808022bd0396a88056088a4330000ec802818f12c00300c2ab40032354ef80544080016fc8145083c208053db004324801e2714300028b0b6800006080b40d0009e4807828acdc003295e220002229ed940078080c54700147c800822c3240028080011b013e848020030ecc00480806ff5000344801002c484000e08000a33ffb808022080026b20be54803c08004550162b4800c0800577002b5c8002054ce8003c0800b511b2b70801c0800c6104495881ce080094f0979a481521ac6d8001209346c002a0332c0032408007c902534882ee03309400a0080155f23c73c804208019db01c36880080821745000128800c080007106545080300470b0002212f9cc000c08053470017f4800e084251500018880221b5e1400e408c06400261c6c00002208025070772ec801acc4978001e,
  0x80011908002930a691502b2080018d080024b0097e100c00dd1600008080058f01045080300800de5065cb080ba11455c00100804bd9000924819a0804ce1030ea8830008026ef05ae08803c0800115341b30807c13321800c0208ba8001a1dc93c00720a23e0000408079f3000a08804a180694000c0805aa10013ac80220801c81052bd8801e07095c00360838915000600805039e2a0002e080690b014124805008266400540804e3700ee94805a04d4f80052331adc00ce08146b70001b88016080028326c96480620800aab1cdc488118054498035453f100042206f8ec004610000834c9050805a0804f7b0065f4804a1964f800100800a39043968800e085b9b700002c80368692400052080003d0c597c800e081ad77000380806c08144130001e880340570c00024080050918cd3880900801fe70068e8803818e638000a495264000e173578006c08062fb01d3608006,
  0x80082169bb5080da31cdfc02a60800d1f003070826208029a7001284826c0800859001d74805a08035c302fc6080160816a090002ac80244ec33c00b6a8c5000022082cd830001d4803c7ade640042080f6dd000b40804e0800061080007103fd8d00560f5ba8002e08014e700693c80260f20f0004c08005d100f1988012080121d00107480740803c170006d480420800955202568804e8354a4000603550000282b8b100054030858002a1b0144003008033cb000ffc8074084ae0f000164802e0c37b002480815221000880821c08001f708003fd011fd9002809068f1000018837417f8f00064080b7ef003498807e083e0570001448018080f20900375c80200a2dc4002e3aae8000180802b3f008af0806e0801ea102fd1c801c22467c01200e199c000e153be0003c02cd28000a28407c001a08008bf29a8608048081b7d9000130808a7126cc001e403e4000be,
  0x807f43008fbc8040886cd4003c08000e508001f30e7ccd0020080189b01320480700804d2f00c7bc80300805639000f3c802cd55d3401b406183c0096160788002a085db2100008480c008000bf01b90c80260aa3c4d00000880489aaa98000608178d50000dc803c08000c767c7bc821a6170a001500820a3b000180810408049450040188028094f18f000018801408000c7013f00803608003fb5ba8cc808e0859a11000078807a08000670379fc8030276a3c003c09960c1000014801e08a809500005082ca082fbc70002b480940b8c74015e08000df01b4a880d008d3fd900007880780801c3d0092b8808a2e94dc00244aedac00183c528c000e080009708000ad102741002a08002ef01bcd4803a12b238000803d9280018881c18002808054b301ec4880140800b1116334080100f32a0002a9152c40032080052f00501880580643980032080fa250047cc8054448abc007c22182c0042,
  0x19f4ec0028080a6490032dc82f010c48400306451f4001c080067f008bd48042080202d000d808086082203100020c805e0d6458002a31467c00540840ceb00027c80780801d9500267c828a7daab8009a0804dd701419c802606231800161168bc001208030a3000528801208b095d00005480060805e0d0047588030080011508001cf02728900440598300016975eac000c0803899009da4810a08010c9088bf8800a079644005408141d9000144800808003b901055c802432d2ec001008012732d4df480a808007c9189fe4801e2745a801202d2f58003c08155f3001e0080b40800185243c18818e080045d004c0c80cc584374010208000c51405a08018100010704cb7080284765e004ac01c598005249b80400384217b40010083029f0002ac80120e2dd0002658163c000c08006df008f4480a20ae84a300000880640804f25015fc0803c0801327000f48806e,
  0x80035b19d328800202388400220800527026a0080060800a9701ad9c80c670cc3800c207b2e400160800f9500dba8807e0800e7117b6148086080035902b79080240d4878001c08000bf1184d0816a5b39ac000405f52c000e01f8f80018757648002e53a68400187521cc00c608000c1013470809008006fb03d290805053b1b001020802db3001a8c808a0802b6f000d4884123aaea400420868ac5000030801408007c30f6a28805253befc00120800257011b80808c08002bd30b9c8805a26d7dc00a0081dda7000084823045c36400e8067494004a08349af000530805802220000120800b4700387c800e01a6c0007c042588001e08002e30bba34800608009d900468080741a3a8800960481fc00644ac61c0008118a540022080022d0092d080120801b6b017c64806e08093a7008e30806c0810015000b78814ad151bc000c,
  0x67c988001208052a50053cc80460803a31000978801eb98434002408001f7078eac80084488bc002a4371100004081e2c9000be88096043b240020080091d2792b481060803e33023310802a0800a850abeac81b208b48b300003880960a018c01ec08001390137cc82ac5d402402f40d95440034080f1d500014480300800a990058d480020803f7901c888802e08000d308002bd0305f50006080033700966080302a474000088bc63000040cf168002c0800565336b90808e080348b059394804e08000e920a858803e6081dc0030080b66f0025fc800408087470002f4807e01e6480048080058f0cb77880207b8548008a0802f51073ba480b808724c00681c6834009a080006d08000c502c161003008014b114280080b6080028d08b9048274080370701854c8012080160f02a6d8809808021950535e8812009c3b803300806f11000418806a051aa4002a08000e503135080022a0eb40022,
  0x7b8a9c001a08002870176b08066080800f00055c803c60ae1c0060081e07f000be4809a080007108001a5031ba9008c084b143000100800c0800b7b023498801209e56400280801e2b01065c802608032a7043c88801c080023b0406b0800e0801079382e5c804e1209f8000a4873bc006c3576e4008608019b50029c0807802a310000c08018b301b9c8801e038c24003c080c28f00485c80720801bbf0063208016080068500f7bc802008054c502e384807e08216ef000ba8801e0802fb30027bc807e08004eb114200802204407c011a07861801ce04aff40030080460301dcf480200800d1302bfe48048080122b002c0c8108080020b0115348006b55820003601dbac00ac08019ab19cddc82a211ad88003c0800083080010108d461401291ad7c004826437c009a12a2a80002091414b000014804e080ae61000908801e08006d9532ccc8250085dd2b00003c805008c16fd00008c800408004c70174848056,
  0x8028d904d620802208075d900054c804a08077f3008d2880340800e35002ee080140807019002698801e040c5400180800a1f011f5c804c0800bb900891c80204c5fd4007608077e900025880b68adffc005808001b100c774802008123d300103480c408020b101920c80b009d2a40018385db4004808004eb0033048016080207d00aae8804208e95c00541370c4000c08024d703894c815eaa8748065a0dcab400e401ae0c00ba1ed0d800101ba2d8000c083d3cd0005d0801e112f4400623c58700016062f4c00240243cc001e0def00005c34f148003421a560004e01f11c008c062444006607cd60000c0ad3f8004605f9dc001ebbd5800006c9fb1c00125bcef000e6085d865000124804038c1b4024006d47c00fc08029e3007cec81860800107c7f380810203c1ec027c,
  0x8118b50008cc817a08006d301e1588024086e5c9000160801608008151b579c802a06c4e000064da354001808002512dab6c80842667fc006e0a5200003a01ff5c000608000df026880804808006470813308030198270004a0f244c0012080534b002878801808007ed2f5cb8807201af1400520394e001580821f00696161fd40096080c27b00084880040805213000330804a08017c9000bb48022709a8800140805243027e30802e6f29dc002408185ff0009b4803c09363c003c0805a1700149480d20800bc30089b8806808016eb15a40880220d5b94004e083889300025880122f9ae400500837ca900005c8010080634f00b1248038080043f0053d48004100006b711bac8062108de8006a08024cd0027fc809c0805d17002b7480320805a3b007c1880b20800ef901a1fc810e080033d3097c880ba0d08e400e6080017f08002dd04bfe901965ca1a400c608048970043208440,
  0x80035b00b55880d808006fb014a6882880afcefd000008804808030c7090ff880be08284c30002348062080215f007b0880b208002f903d55480183407040012028e30002a0801b37041c64803c0800853005964800874b7d4002a080002f19a44080120802e3f001804800608007eb0a4a5080640800257949db8804a08007c335bbac81a40b97dc005208003fb0eafa880ba0801e710d974c805084cd940022080650b0093f0808c080563900041880220803e41002f4c800c080075100d8cc804a0912e800a60212640188080294703643c81a21955280276023d8402a80b2e44003608002e33b21e08010088e00007a080351700fe84813608017bf00a920801e204a5c00020771200054870278002206e82c00026ee8700060080be5d0041f080400801d39002bb0801408207e9000098800426f40000420800943005b7480c808008dd0074bc816e0825f9100037082621405140338,
  0x236d9c003008002e3b7c84c80663d4a7800540e3880000808002f500f3b0803005fa5000be08000c101c32c802a0802b99026640810e080048100bd6c801a080ca37000fb0802e24dbcc00364c2d080018080033bd57d28800209996400900800427080052f00692d000a080801d0053408048080010d1817d0805008002230138d0807c0800455013068800608003fb0bd7a480083d8cec00640620c40018080685900077484625c31c000aa1fa77c009a071fb8008c08004810526a0801e08034af05f83c806a08050d5036ed08056080ecad00035c8048509b04002e01cd88009263fbe4004e5a63580070258a6801d0655b38000cc3d8e00016215d3c0066080003d08001674d8039007406a54000120806caf01295c80041aeaf400300801ba7000fb480320f109000580272a0006018f1e00044080004f080017b03ce1900580804787000ca880f8,
  0xc8b4540022080004715cd80802a0804e9101764c800e08014b106e4d0800a0f1524000e0800257070ea0807e07ec64009c02f65c0432080c641000188802e080404302cd6c8030032b14002a08004cf050b68803c1000061d0df408036080a7570022bc801208001010b1390801e1b96240002080028727b150800a08001fd010e8480860811b1300029080e8080088304dd0080080805077000490803608083e900bc4480a20800a39048ec0837843db10003408074dd0041b8801818559800660800d791c6efc800823f27c0022080086900ec28805a08240400120819e670003c0803c63b7a80050085d1800400801ca5037b48803c2712900026080808f0027bc82a015535c004c080025910a43c800c1459a4000c080cac3000cb4801e081e60d0007e08012080669b00138c8056dc41b000460bb554000608017cb05c0e8809210624c000a78ca80001e0876cc0078,
  0x8004a303180080067f2cfc000808021b5002a0480840804ce70022cc802431d86400120800445053530801008150f700075080080376c0003008000a3061ee084d208002f50abe04806201ac180064156ff0001e0756cc004207b4b000ce05722c007e080657d002a5882e6080d97300042c8006100003508000a3044581007408006a1002d58801c08038710257a080080617b000586f01e0005608002570232dc8030a2cebc00a209e922900001080420334640016080539f0007208030080008301dc40802a34932c0024344d3c00f259dbc0001c0276a800362f6acc0008080152901ff0480220800a7f01495882de0800e5d001afc8190080119b06fa14803825f0f400220ac908001802a498003c0800683006ab08032c790040028397f440030080006150472c8032080093503432880040802335003db08146080004f080038b05927d02ee0800427033a188072,
  0x7f39a0003608006fd06ab5c8024a9e6bc0064c02f34010817580c00020a703005e008009f500d3b0800e0cb16eb000004800c14326400540811d25001e44801e08166370020388030080cbd70007b8807e4108dc000a080063d0449e880021c99cc003c0800a97cc87c4804605eb00003202eedc00287e57fc003608025f9002fa0800e080298703c0f4804609aa11500001880ba085cced00005480260863733000278801c08000a7080017503e1c100080800c6107e5f080840801a2f083608801e080524b00d55c804804e164006608001b77717708010469dd00020080f3d10001308010080077904863080140a97a37000008802a17d824001808001fd44de4480649c0774006e082bde70001c0801e08002b368a3ec801c25bd7400ba96be08002a0845b5100003c81ce0399a800080801aab01ed4880120802da10026bc8006081a7a90001a880540ed70000ba09740e300001c81c6,
  0x8560ff0000e0801c08179050004988038080385f00e0a880341578900008080016112134080960803199011f54804616add8005a0800ed539ce648038051ac4001205f840002a0ccf4d5000004804008353e10003cc80180802c39027f84809201d81800a67d4504015c0804c7f000414835a4e6f60039c0800623074508801a080144d0afa3c800c01b61400120803bd70120e88016127a9400020800f4d003658802808033ad00f4c88012080067900438c802608000bf06fa18800c03dbb0007e080004908001370c9db500663ed57800041d346000624a4bd400940800089256ee4804402ea8c000608009a9005ea080180c7db000820800d5504f74c806e0806cb301157080240803c4300047880129bf774000c0bfe5400060800b3f008d40800c080750700c8388070167838000e0800dbd018374800c08016af000a64800401bbc40026085b1ed0001c080c622d7c400ea,
  0x8000fb0359c0809032f5600142085d9c50000fc81220800199743f0880ba080139d2083fc80a804e43c0034089364700003c80a20803e57000a0880da03585401e408000c7513e1c810a20cdf800820800481053ebc803c07047c006601dcd001101266d00024073078004808003f1009f288028029418001a080251900a7ec80040800a8b00d65c8014081ce05001ba4803a4523100030080749b00d23080ae0a4ec5100000c8240080280d0027b4803612b2f8012c093b1000240a2a68001e080042500429c80669adee000262efbdc002a08004bd066d00801808007db002390805411fca80024080201b054320809c08000c705264880fc0467b0041a081763b0000a4800a08006fb007758800c080f7b10003f0800608049e5008994800807609400341722e4006601e300007a6ccd94010008009e30277a481ee450190008801e5a000e0,
  0x800f253d85c4804802da2c003c29817c0008027ac400220c6c48004a023b0c008409eea6b00001481b00800ad90018dc82740800e2f245c3480dac133f004c6080017b150054802c080468b000e848018080020b0314bc805208168dd0001688066080033528e774803c0818b5300033c802a08000e5049bc08026080012502f2cc800a0be0e00002496814002408008690dab4c80400c9294007220d8d0000e0807d03000434802e0820c09000a98800681d3a400780312fc01fe080303b0225c080e608762610000ac80b2080da15004050801a0c69c93000004804802f9cc0028036b64000c0800955704ba48026080099b00dd1880be0800c770642e4809803763c000c07e244001e080730d000dd88006084634005219f3680020b934b80006080d6870018c4800c08ac83500007c8012080016f00b360804608000b508002c505742d0066080a075000d08814a0800829002f04801a,
  0x801319238020803603f684000e0800bb7001b68802208000f108001f701dbed000608149f300046880781338a800486105a8001e0800b8d023604803608086f5001560802443384800149906b000402217f000a80801e7108e1a080080800f0703cd70803a05fc4c00860800af100d5d0802a1efacc0064080013d2ee624814a0803e6504e7e084680802231000bd08006080281b00162c805a0800c6d02d390803808145e70001a080ee075ffc024e08416b90003b8807e089884001875931400062808500024cf8dc80024d971a0005e080081552788c8044080019952e74c801e0802f510105a0801e111d64002a2166d0000a0600fc0044950ec400060874b27000068800a08008c304a46c800c0804087000dd4803e4844c00066080e279000224802e0bdd08005023caf80004322dd0005088b6d0007c032598001408434c30000b08016,
  0x80151107fe788048080cf19002c58801a0911631000014803c0802c5908695c800a08017e10ca2d88036068d0c003609430bd000030807e0800ad963120c806e089a765000058800408003ad03663080200f7d50003408003770ba558805a080047f0ab6fc8014c6bffc00480800d550022ac859208001b112bcb8804808001b7025c68800608083350002dc804ad5f788008218c99c00120812365001e00800262d0ec006addc238000e042854001e081eb5f000470800c023d58005451749002280d53400124020178004e10d31c001e08002f503be20803605c0ac003c0810a0300123c800e0803a4b000ca0800c0803f41001298800c17a490005a0803bb904e79c802a59e61800a80812f4f002d988228080006116d138843e0800ae541d944802291ec48000e08000ad08000c701f99500220ccc480002020cfc00100800059029b448032b24c60000c8f0de80094,
  0x80024b006b30804801b500002808001250d6d70806c0ddbf8005008000d3022b28802a06a0c4002a08043cf0096b0800408000ad1b4278802c08002392ce4f0802e08172b70020648002491ab000160805dfd00a95c801a9441b000161db53c004408005151c538c805e080103d00c000801e080026b5918f48014080461300e93c8076080016729b3508488041d20021408007eb00bd188164cf07d000162fb9440084041f1c004e080084100e2e0802a08001a30238748014081460f0003c480480800905020c44803a53baa000140f41480064b18010001408018712621d8800ca69a30001808001eb04fa00800c1097a800400801b730723d8801401aec0003a056e4400e4945cb4003e0ff90800e803d9f802d00801e6d01efa8817c0801d3501246081aa0800df307880c80361674a00012037c8402b808006170054d4804016c0a4005a,
  0x6e67c012208000c10d9d0080760803fad04812c80a2031830001408006f7005c08802a12e4bc00120800bdd048fd08028278760001e08000fb080022309036d006e080017bdb55d88004080061f0c66c0800e0776ec019003dc74017c0803daf00904480ba02df0805fe33f00c002a08036af013f38808a0800e7500312c80060800407009d38801aa5521c003c080009517f2dc800a08002411b84d8802a08005d183f034803c08054550069e4801e277f2000440802f4502442880163b111400200803491000dcc80120801fe1001498809408002695ecc2080144aac68003c08003e54bd700800a031e8400080800509003e3c800408071fb0050f48032105bf0005a080124123b91c8028081ba0700048c803c080b2a90011ac803e4c539800b4055f30002e080099b32d3cc80800812fa30003dc831c0801a23000ad481f8080067f0df254830c0800ed1001a3480920804e37032bf080544ed718000c,
  0xca58880066080017b0182dc810a080092b01a2e8800c080230b07f6f08016080448f001d9480320bcc800010080098f0f8520801e059de4000c083137f0001148012647d7800260801655005ac4801e08021b50018a0807e1aedbc000a08003e5080044300c0f100123da364004e1e89d000360896dc00a82071a4004e080028d00d72880140800905d30db0819c34be8802f4080024b28aa308024089c2804860800185256bfc804408005ad13fde48036080f821000838803c0800269010330800608174890001f48016407538000867c3e8005a080e9170005b4800c1796e40016094350003801f1800030085c98900016080460803c350014f4800e08658db0000e8803a080041b1b7ac480080804be301c6ac801804e094003c080114500a88c802e08005290b8170800e1648f4000636b00800180a5b0bf0000088024250910000c080003b0de23880120811c230001fc80e8,
  0x80006d032390806c1618b800a808021350007e880041887c000da0800b4700c65c809a4854d800e008002c5011ed880400805827024b288062054344001e080040f0243388028071a48000c0a191000200802773003a90804e21b32c004c081359b003b3481aa080080f00ed788680101458000a0b775c003c080011b081d74801e0800b2902ffa0802a0c123c001ed8969000620804717017044802a0800dd36bc3a8801c088d4000540800b110043988002031864005e08000c10747d88074080a3490011b0807e08000e308000e92e6775001e082226b0000c880ae08062ad000c748004ae1d7c00720800f59014610801208050ef018f24803208067450007a8803c059e7000cc0a6e38001008008290878e8806203c2d4011a0822ca50001408028080033500d8908806080c0d900103c8006080023339b3688094090042700003080200800029080002f137091001202b924000a08003b900c6d88018,
  0x812aff0004f8804a0808f3f005b348006080148d000ba88064b3409001e806eb60016621e45401bc0805afd001a6480ec090ae39000014800a08002a517c37080200800eed001b108042080e879000214813803262c0022042d680026351794003c04eb2c003a0800199080024b015901001e08004a3005d8480484a7594002a0801a7d008760804e08076f101b2dc8026082e57f000b68802a0807957000254804e082a7c300011880b20668c400320b62c0007208117df00098c8094080156504329c808c6be1bc006c0d4644001008009a3002fdc80300800e4b00165c805a051e1000e408001cf00ade880142e59a0000a9da094005ca8a01c02aa080010f080078b00db01035a05393401d6202fa000300427c0004008015f7015e40802c0802eeb000908800a08d4ec00240a896ab00000c804e03387000026d7a1c0100080045500eb8c80083ec30c0036,
  0x36c5b4008803d74c00de2bc57803720c39fc035c020534001603384000562e3b8c00280800059080028d03080500260800ae7002548802217d3b4001a031a80000a081ff6f000f24800205ceb8002a076574003c02e21c0066244130000ab08d7c006008001bb11b50c806c080010745156c80740649040072081e94d000458800412b910005009d69000340800167080034700eb09002c080015d080031d00b051001804d0c00024462c2800240807a6900d31082f408029e3008f9881c604008c00300801ba70399848012080032b065838800ebbb7c400600800047080006d1e6acd00d0086c1c100009c82e8080526d02e77c81640c949c003408020b1001be4807a080a9d90088e8802a199a0c004203ab10004067113000560bc1c4000408017f5000f54801208005938416688026080747b01949c801c0800b930072b480321bca30004c,
  0x82dd030002088084081f901000080802808014b1001a7080120803cd100dd7c80d2080006b0800449026599008401c9e0006e0800bf500fa6c8060120b84005e0800f3116810880c825f6a8003c71da00000a080026b39813c80080283340270095cec056a0de4b8000a0802b3301c674800e080015101a3c8804208003df162fec803a0801ab11b87008024080010108004b102d0d9000604e5340014080227f012e4480ee080031302b608806008089510004c8804e5ea3f4008c0808f2d0002cc800acac3e0000c080a0df0001c880681f3048003c0430c0001801a1b0002e160ac4004a0801b47007360806c080b413002f08801c02d090002a0801d8901b2c480020e4c38000a080074f61d2ec8048080022d471624803c08041ef00321c80440800035670454802e140ef800860800a9f0063a4800a0800be12bec788030c01638004e038c6400143e8a5c0034080021d30a32c805c,
  0x806695001db080226304bc001ada69980012029bb400364ea708000c081dacb0012d08030617050001c867978008a08005996590c4802c0800b11001ce48034080f241003324804402b43c0048a477c4016e080478900e83082e608003a900720c85a8637acc004e069728004802046800121b158c001004b1bc001a2599f00012030adc00100800e95002b74804208543b900007880142af620001808167cb0019d0800a021c840012080543b003fa88038051a28000a029ba4005a27da40004808006659aa5b0806808066b500572080900813ddd0016c080108ef0e0000e41587400ac4586ac00e608920210000a0801e0671ec003413d574001e08000ef0d050081d420b72804220801faf001b8c806404e66c01620844161000108803008009890539588014080006d039d00801e102a84001e,
  0x1cf390000a080015d8d5e14803e080035530fb80836608001df0d216c81b0080017b0b46648238214c440006080134301f2d8801a70b3d4002403f37c00281033bc0050114cac00040808a19000204801e8a70f8002c04acf0002e080191b004224807203b670003c08002a508002ab005fe900720808233007adc806c3a2564009608003a93455d080122ba10c006608014e701644080da0805d5500eb9c81c20800dc93229488048dae468001e08027b9005cbc802207c0c80074080118d000f5080de03ca24001610bc4800b00803275001298802808009070066a8802c08031b106c3a0802e1041cc0002080cdfd00544080280b9490002a0c6ce400780800a6300591c847008005d102bb7480b86b805c000808008dd0070848012073bb8003a08465e30000e48066080619d00124881b60800b5d00dcbc8066454a70000c0830a270001088020080ba250001d88024,
  0x36dc80020031c88007808023330006c88028058ab8015c08034370214b082360800a632c5d54835e0800653b129e880f003e6e80008798938005e0832a1100050480503f3a340048cd19cc00062e27a0003c08005f3005fc8801e0801073002864802a0807aa1001808816608039bf021a5c800e8cf7b0001c080052900c948805ad6dc640044080721900c38c80040844b4f000054801a021200001e080017504d13480d0080055103d08c80f608009d90032e880a408002392196b0820e20166c020c08002ef080031d00ee4d020826db7c001a078328001c15fe40001a033c140042080551b00e4b880100800ae70035e880fc080042d188910809e022844003c080181301d72c815c0801f5105164c800a0800097036b708014025138001608004eb019bcc8054036c6c0018080b215000d8c80385b60f400dc72380400421f1aa800c2020d1c0042,
  0x803cf1003e08800c08023a7013900804ecb9e0404fe834e48001e088d33b00005c81320829a8900024881b60821455000124804608011472d2f70800c24af380018080a53b0007388108080061f2cdf18801e08095e9000e1c802a025488002c080a35100b410804608023830045b4807e0800067080026b034b19003808156c70004d8800c080033b01a080806c0808cab005de88046100f2c001208000fb032d18803e0c169c00660802cef00bbf0804c0819f4300103880aa29f0bc00240806439001d54810c0800a1f006024808408001b10c1b84838c0800b8936f41c845c038134001e7771f0002e9f4314000808001e7080026501ae9d000a0800b471a3490804208005e7002fdc800c0800c1105de94801445761c001c0857de70002348032072310002201b32400d8080201d0228b480a40802b990036448066c41278001808756d3000088802a395fe40082080092b39b8e08012080052700a92c80b42b3ac40036,
  0x95600000408000ad059b38802c080177b0049a0807008007e13924c0801e0800449080050900927d002a13b6f0005008009c7005710800c08011fb00afd88028081be17000318802c0828bfd0008f08082998cf4001a0e73b80018080064100d328801608015c500495c81b20805b3d002d68811e031c2c00088c7104005a8e11f8005a080c9e3002104801008ac9c00500ad7d4000a080007f02097080120802047006954801208006df002b98801482c8a00066084d56100040c85ce0803c65000d6880f0a446a8000c0801cb70f7080800c146328001a01df44006420000078e545c801a0b9ae80006023474003a0800aa901471880fc0801633028140804a02e53400e208020c505c9b8803c12b5b0002c1c62f8001c0233a0006ccde948005a08004c10173f4801421cdac00be0800151011df08054021558000e59350c000c09e8cc001e,
  0x15740c003c20de6c000a64ff980066507eac005423433c001a235d80002808034ff051750800e02afa4005a08586f900016080f6080006d07c454805e0253980084d1fb50002601e64c0084082033300035c828e080115f0016c084320ff7f4006412bdfc000e0801d41061988800c052d600022081b29f000084802a08005172a9d38800802fb28001606e8d4002c08002dd683c84800a08059bd001b608036083b09300005480de0800329c97ae8803e5958c40034080680901341c8012081b6a10015f0803008115270000f08048080010f02e3808060080033500b640802c08000ef08001eb033f990070080289f01117880240ae240008405cdd8004e080050baae59c80445cbe14029808031b1008f0480081def0c002808616b700003c806632dc4800a271eeb4028a43df6002020d902c00380800b9900ecd48040596dcc00b6,
  0x590da400160809de70002b88042080555b0004ec815204aa20015407c7e8003c0826b6d000480804208001670800241013cbd001a075508006c0800f950034f08028080c07d000ae080747c11580010084be801220808b91000604820a0800679043fc08184080058f3eb09880120800af117dd44800606bef800380803a1f00cff8801e080448f009a4c801e08047b100046082acb14808010c0803581002b5080480800101080050b0298e1004a100001f0954c4802208003b900ba78801a9a700c0048080025910d4ac801c4675d4004a0800af3005af880b408052150046708106486dbc003c08005b364068c806008c0e9900003c80785c079c0014080cd5b00100480d00392f4000208000f108000fb10e411018a71715c01a00ae344014a0817041000a288340080008b0564d880080800727061c8880640242700044d4f7c8005a01bcf4001e083e5eb0000b8801008014b700a218803c08041330012008026,
  0x8f96bb00004880480b04a8001405f920000408002ef080042d010b19006008016090579d8801e274614005a093903d0000188234080007f08000c519d40102de4dcfa4006679ade800ba08018c100150482020800137190800804419c8e8000a08666c700024c801a08bc4e30000b0801008009230028b080a8080006536f0c0800c055818004408049ab002aa0802402acf80052080033501c41c802c023c8c003a0800125022188803076801800ae0a029c002c08014b70116a4805205bef000020b7fb0b000004800a0d984800080800089080016f031a39049e08137401e00800269080045d015f8d000a0802e6f000798801e0822981000114805c07a584002e08001512a68b88278be8628001008157d3000eb8808c08368ed0004008052530d540002082f78b000058801c080026b0100e0809e080079f0cbc9c80240b563400be1cab20001e081afcf00174c8090089315d0000cc800c08006d305427c805c,
  0x8315740028080cf37000234800e08010790010888024080183b003140809422ba38007e08158ed00024c81be080089f437d2080a80800f0d0015b081b40824a510001f88002080e101002e04803c57632c0036229600009a485c64009803280c007c147e64005603d47800341f8990007408173a7000b48800a16571400020801b3700a8708028041dc002be088e6fd000054803c080061700615c81ac081c04003c06a0540034080098500a37480085e9ffc0070d73de4006c0800a1f001d4c808c0801ec500d624800a08002bd21cd2080da38ee6400420805b67009d88809c22673000b208002230c6c84802008000ef08001071795e50030076244008e080074b023190800808018f5019e80800c033f6800180696580064dc8f90003c0382f800cec7b884003408004c70066cc80600af20c006813596400280fa02c001e,
  0x800b5d00262c8010084439300018c8012afca4000ce0f0184019254e480020a08009ef00289c843087bf4c001e08001c100f390805608000a7029414805a14fc3000120800397325f7c802a080244d0020a88058100000b8d53b88042d886340018894bac000e1285e800300c9f68001c03afe0000cd73868003c08000bf36add0802a348e1c004208000350800137053e6900380f1c580076083b6cb0002dc8042080066508006fb0039d900240801dd701f71080140800b8d0394e8802e080089bad9bd48002080032b027b98804c1a0430008408019b1025968849a11effc001e0a7de800a6027f6c00a40804c1b00127c80a0080abc50002ac800cbf4dd4003608676000240805d65000d9881220d1b6400040800c5f0ef70c805a080038b054b58802408080bd0002d0808c07b958001e01e3ac00d615def0002428ca580020080021d096f38802a,
  0x8020140078080025f08005d500650500e60800cb514142882380204a800783a7e68000c080010d0800301089ee100ae288f54000808009054a0a14808208008830c8670802008020ff00ceb0808808c46000720800125080015b0191ad00080800a93001db4801c14b02c0026c9f2c800401c6e78005a3a4fc4000608000e903217880600800eef002c5880c885cd6800d604550400020fd4a8003c0800551002e90801c0804f490010c8804a080177b04345c802a080028702e3d083de0806b9f00043c803a08001012393a080ba076ac4016a0db808013808008716ab988801c0bbad00048080303706876080300814c1d000f008002080d591000284806408085b700e2d4805003177400a0081125d000fcc80840c4d64003008006b90bb67480785577fc004e396660015804f5d0001c125e3800440800b932740708040125d30004402459800d00dfbd80062,
  0x800c0b00279080c68318640120080217300525c801a07cbb000120805903008984802e030870008c08047dd02b748807e08027e3011474813c08018d107f0bc805a080068300357080260280f40072080391d0057e080a608074e10185048018080238f0052d4803020e91400020713c0006c0805563000938801c08004cf04791080980815ccd00118083ca0801f7b0052bc801e0800f6b3f4e9080180800773248e80801e09ea20100000c8092081b7610000a080160a9c31500000c800c05dabc00d2035aa800380800827001d3880288b21f8018e01de9402f411f50c002808017d50bb94480180800125b3d444801a083d3bd000040802808073e50005d0802c088fe8007e406534006a080175d2aeb0880200800a6f93bb288048162a1800120540a400f0069a1c0102048a3002520800dc70261dc80820800133012738809e02488c00107c9fa400060800233012d208006,
  0x801a2f002df88010080048b03325880060ae11400366f0de000500800b230d60c0808a0800097101ac480c60ed9e002e6080011b066e3480ce63e0d8002208032770012cc801e0817a01000108800847ad88000c0807f79002270806a14c75401320bde2803d8084f26700004880a208001cf1f0cd480020809b590014e0806a096b793000024800e080425b029b10803c080043f08005cf0045c9004808011a7024e08802e0293c4000e0a2610003c0d4bb80004080121f1bdad0800c9c1878000e01f3b40024083d44700033480de3f0de801d40423b000a208001f76fff4c814205e78801142dfd2001760805d6700228483f6690908000c0680b0000a0800907018aec801808034690007a480301605540002135068001804d1c80046085aa9f0000cc8074082d54003ab229900060080f233004590803c1a5398002c08054fd0123208028,
  0x61b2f0001e08000c50141a48078080026b02f7c4801808c344001e2e1ab8000a080015b080018d01cc5d002c08002e715d6348054080b07b00acfc80ba080077326d0b0800abc6b44007e080b687000ae081d008009e30d5e00831808e21000a02b4a3000080804a87001a8080223d191c000608002d70131708024084df800140802c1703cd40800a04e1a400b011aa1c00040a1ff9500000c80140800ce52a1eac80f0050c2c003a01b1c80012080078b0169a480080af19c0064d186ec0066080010f01680080180826ebd00015080182e5f60000217dcd402e608004ff0038d0801a0800a6703b1ac808eac4b80000c0ad4d8003008003d1080052f007699004808015050078d883b608773890000a4812a0802ae3002e6880c208001c1020b64805e080028301351880183b9c880078024558001a3b299c0024a43944003a1bade80006080582b000e7c8032,
  0x8002413befb0802408024b50fa848801e080023b080034700855d00c695b26000ce080363b00442c8004080243d0d68848056080051b037ed0805e080017b080035500ebd5004801dd6c0012084a0cb000120800e8b8bcc002a0800c893f4bd0800a121cbc0266123d90032e080011900eb448048021cfc008008135070018ac80460800f1703c7388026100002b195e24803cb39084007219b910015c0800dc9038948808aad8dec003c086fffb00015480460801dc50238208012931e0c003e114e0000360802fc30a5d5480224088d0006e08004490076f48024080205f00757c802e6bd4b000b408008dd916338802012858801360800c7733a1c4818c08002f54ce0548342080fb47002a6080c06cae6000740ac41800340800449032c70802008375000300a246990000108010030bd0035608215170000d4800c0801ae300700c800407b99c00180802f4b000c0c8048084f83b0000cc801a,
  0x3612b4000c08005ad08c40c80740958fb3000014810c428ff4003833326c002eb81460002008002692682a0802e080156b181a34803e08007db00660885b23c4f1c02701a58a40016080013900b5c880360804dd70003b4805a0802a6b00f40880500c09f80004080002f145dd0806c08003fd006c4880186502c8008c5aa330004208005d5070abc80461d59200012080107900c3fc802c08194a70000bc80101b4044003c080d5b90028d480720928be7000018802a1184640012cd2810004e080bd61000c6c802c0541040040585d44000e0802dc7036160801008000a7041d0080240800565d72cc8800892499800a07723f800060809c2b000714806603c2d00014098724100002880a008021970967f8829c5f9090050a0801e2b006c1c8036169750000a01d724003c0803119048c84801208001397a3640800e49070c0096080b7350030588064,
  0x53a00001804bf9000269f32ec0012080d567000da0800c0800af3071f48800a033edc004e080a7230002b8802a02fc4c00804369dc019e080cfcd000268807091c848001808032350005b880202cf58800760800047083c64802008016c3013a24823a08000c516802880189a41c8028609360c0014090b8c00040800b51899dcc8012080565f003378800c0804a39000c90800821d420002e0810999000c2480060481f8007808013073119288012080630d0030b4804225a9a000ea080035501941c804e08046a90004b080140804177002d28810208d75b70000348106080094f06aab882a20800409003d248144080032b00da54809a080f44b000c48808a08013af0a565480180802a1d0020048078080ca090002dc803008003130067ec80560806f790007d8807e080017f0617148082080015101429880321282f400220801e0b068550802c4e6158006404a3100014080f3670000f88082,
  0x80009d04fdd0802a35cdcc010a0806d310013a880180800e8700440880104ff008001a08024fb00127c80301b854c000a08018eb04fef0802008026b3006e90800a0806fe90009b480f6080096b051db0815e0800d81004024802a166f0000ac0800373094c388114081b3fb00078080149ef04801600812ab70046088048082ace5000b888384080127d066f0080140e3018004e32392c001e0a22000006080260b04594c80480801bd912a804801208178df000d4081ea0a0caaf00000c800e06a8d00012080009708001a303a355003a107aa80018087c18000602604c000e080894d0035e08088080017fd38b1080680803497005a8080840e333800780806a69006cc88196080099b2b2834806ed6c180002852d730005008001e700f23082ac0801a17000b78806c0800b890098608262149fdc001e082c933000060800c080bcd50001f88006383ed4015808101ab000524812634dcc000a0,
  0x80302301cb18802a4e2c34004408331510000a480060b0a80001008000350593a0808a080023b08005ab014ebd001e08016af0016b080480800713179e8080c275e2b4029a677198047e54e01c002c063c14002805910c000eabf3b8001c0800347971df0804a0802abb09295c804608000e90b70f0801a085dbcf00026c80160cf0f0006c02eba8005c08092750001c0811401d87800341023900030080a38700b730801e080ffa70004448050026b0c00be0816705000198822203d77c01aa0801c550036608294080006d080010741d5e900440800859002b90802208001150ad5ec802403bacc00200800a8b22d3b4805434013c0006a29b30001809f280003a0801c19008f9480801435ac009a1a2d8800ba0b2e6c002c080139d00a7fc803650a16000c439cd3800c8084daef0000388036069aac0022080052f0034c882cc080013900fac082c8,
  0x800c0700385880d810b288000e065bb4000a021a0800ae080038b0072fc800e23b610001008000fb01887080360811bc700108c8048080016f05e5b4805608003b38dbff8804611a9cc00800804121000814806a080262907ec188036032e5c00560ed950004c0800d690028c8803210af2c001e0801e07002cd880a80800a990247d88018080d9a50056488010080027701525880320800f470023ec804208009f500701083e40800bf5015748804e08002930542ec856a0a28b5d000008804c0801f51026ca0803e08001af0758e4802472137c004c08028510005c48006152598001208abda30000cc804a080ac15006940801e08016750cdb94801608000c1034a888006051324001208011f5001578801e084294f00035480060806bef0004e0800608001390199ec800e38094800f60800a9f0039bc8004080860f00f1d4809c0259a4000807cedc004c0807f330002ac801e0800fb31c918880bc080009702b3708064,
  0x517e4001c655cbc00320821ee10008d880ca08006ad003324804234ca1000901de8300006075b34000e0800e3b002c9880460340ec003208015cd004c488006082abbf0000dc811808026b3003534813846b36c058240f6f8026a3a389c0050080194502de74800408007610031448044c5dd1c002ec41718001a03d88c00100b070c000e2913980036080f787000db4801e08000a701c030805408006172075688016817a34003c0808ddf002de48032080033d1c50408054080c55f0001e8801608007c300201c804a0800b03002f38801c0c28e0005606635c004808011a50024a48004342abc000e08024d700be408042a249c4000a080008b57d0088014085179700008080f614704403f603278802e20814add0005e48048080ca93000364802808004cd4ffd048092080122b293f608028080f8ef0000f0800e2accc4006a08002cf0050a080cc,
  0x80025f3f1bb4803e26a238004c044760008410330800480807b01000d38809c0804d5103639081da01cb6c03b609cd6ed0000108006d9780c00720ebd8000dc085477b0000a880260800cf100b57c819e1003c000220a45bc000e0801ddb01f2a0805aa3fdd4001c7c923c000c0800fb5218034801a08006d90028588016080aa1500030c801402902c003a080009708001af18ed6100660806d5d0003fc803e080430f02c968800a509334002008012b303e7dc807e080be79000758868403044002be080041b5c63cc805804ab44002a0800115740f40801e0800eef010554800e0800985132758805808007513c30a880481539a8005a04878c0006349248002a0808c810002ac802009369db00001c80040800347005ea480147645cc002e105cd8003c080028d006c90802408004c100c0a8802a08116410002c4801402f98c0064080ab71000774801a08499070001708006,
  0x8008ef1324c8802c082990001c0801997141fa881560804d95000dec817c229f9c011208deddb00003083f82a578000100dce6000b40523c8009e67f12c003481629400180803d6f00048c803808006850226dc803c0804e79003dcc803c030304001e08000e301bb98800c01e3d0007008a450003608002dd067cec800c29ff04000e0806221000770803c08655d50000688006192d3c001208004076877b8803c3b2f70001602529c00200a4fbc003c86a07c00fa0727f8003008064a30026e881b2765f6405580805cf902a064802a041dd0005a081e6e30002b480100591b4008a08003b3027108815e08001df04e4dc803c080b465003b8c801008dbb8d000024802608005cb006d2880100801e6d0029e8807208018e50033b4808008001cd02149480523f51000008b87950000408002770f9a68801e0f285c00600800c73001914803c,
  0x80020910bb5480c008016190012a480e205ed58062c080137b0039d0801c08009a9006be8800e02904400600804bd90011d48034084faa500003c80c002af8400d808001f7049734802c080098f006a34806008d9d4003634b0e0002a09d804000a0800a610339d88032076c9c00460800049066948805a7e7c44004e08017630dafb8803808003f1008a08807c080016f3173d080800c31900162080234505b574865a01f38800b2085cf29000084800e08000b302caf880ac121f8000320800b15006724800a0803aa50096d8802408000172a15c08014668938002a05f38c000aab6b10003833494000341a00b8002008044bf000d2880d0043d28000c01dee000241aff88000608a2ac004e08be30000603e2d400420800083080011931dfa1003808066d1011990801ed1e1ec002805b89c000c07d364006c2946cc0096,
  0x38946800ee080037300467481c8080067f0a35b4833608000890ce8b0803263cb44006608008dbd44700807e039cdc002808001670182ac805c080138111d94c80460801c8d000ff080200800259167c30800a08008510213b48002085a28d0000f880640804d29000930801e0800b03166d6480260800cf100aee8800c03091000104933b0004a080040f00d40c8012044218007007f9c80162099a8a30000248014080030100c91c80480809ebf000ab4801e080768b0044c081180815e990000f080180d78e000080960bcb000010802a081c97f00059c85c208006b904e4c880de080152b05d87c803208000b560f83880a2082148d0000c4800a100009d108a80801e0800c61413dfc80aa080006b6c7270803a08006fb01476c802608000b30255b0809c098c18001e10be240036080064903479080a002799000984d62a000221a00c4004ad18388002a089084100008c801e080002f08000670a09890034080031d00d4108032,
  0xa1b440044080af8b002f74800408008153337d480120800101080015108e5a90050054da800401dd5880006925d4c000248eb8800160800a810c2afc800e080021dd6e280803c28d4c8003c080856300029080400800257335370806c08002095e0998800805991800280771a8002c080016f28ad80829284957c058e08b34ad0000c0808a44f19c0030081399f00122480200803f7900175c804e119e3000660807dd500049c8030080176303da4480b80c44ac003e080c8f9000788801e0802cdb05c84c802e290f4000262fb544006a107a6000502b2e80005e9a020c003208018d10009a0802e28d13c00720800d8b04752080180800139cf5f10803208015bb0027dc805a2a9268001e087524005a09b638000a0b7dbc003e080275500062880602bbb78000406993000680800035d766c0808408001df0338388208080009d0ee18881d0,
  0x805e2d00105c808c1d3bcc01c8080041b05c9bc813e080079f00ce208042025b8c00040801e95007d7c801e2913a80050080685900c35884865a5b7c00903ec03c0004080052f0042848086aa02e8000c081bec300022080041a54580072080de9d000ef480483a87ec005008bdec003c0802fb300caf480100802e7f000f3c815608002b30054c0800601bc5400180800c5f00285c800c01b1ec004a044f0800100802d65023ad8803601f344000208008e1001f1880640803cc700528080308fc8e0002a106a1c001e080067f0062708098050ba000c40803c710021a8805a08aa2c0236080094915e7c882ee08006ad0025cc808aa86928001c08029a700447080a218c444001e0813f19000810804e080044f01854c803c3d8984005a06f888004408008f503f8c0802e08001cf02e70480c6080e58b002628813408054110176b0824608b356700001c801c,
  0x80033d0d1698800a163c2c00620cc2000114902df801920801169001f0483844c9a14027608026f5001cc0800c0800d130012b8801c13cef00030021bd00024036be8001808005c9011598802a1d68d4007208eb6bb000060807e21dd4c009e0b1ed80034044ac0002c21998800720801d53001024800c086d783000064805208011c50f0c78803240549c001c08003a100a17c8030067c2c002a05ec6800480804c0f025428801420000110e1ac0808e080705700798c808a06b25003f8080023b00f4a0801e080943f00f52c806608000711f0e2880400803ba5002bc8817c0857c730001a080d8080c59f003c50804604581c0144080037100804c807208009a300e1d880540803ba7025e30800898a1c00040aa0c40004e08000e901338c802408009fd004044801a3c5b2800400800971003eb8802c08019db00aa30805a698f74002409f4540028,
  0x3cc54003808002a10708648078140794001c28908c004209ae78024c0803c17053be0801a066b240052080011500df98801e08001c9015a2c802c0c634c0036402638000ca9c810003a0801d7501a454807e6029400012109a1c00020e6b8800300808663000638805a08947401de01f4280018584838002c08003d7132c40801808192a7001ab080460859d9d000054803c034614004e0800511005190808a03f7d400c8704f1400ea0adc3df00000882101892c8010ea0876401bc0800ffb078c048058080059f47d594811016e5e400ba08004cf06d1008052bdf5dc00301a6db4007208048a10165d8805a1b792c002408000a3492c6c801e0800b93a799a080180800b29041970804e050844006004050c003c083bbfd0004d48006080b8c1000750805a0ddeec000e080048129ff00809a0811b31000114807a,
  0xf4f7000163f843c0026080074b0619488006081b8ed00070c801c7381bc0012080b9a70004b080081649e001060800bb70014dc8026555728017e13dbd401920800e3513294883a812082800540b7870000608002a5005cac80026212e0001e08204a10002bc800c08006f7075f8c8010080017f095ba4801a292d3803063656d4000c08003d700422c801c0800a577b051c802c0801d9f000f04801017a5f4000e03f3c8001e052cfc00a01b2f7c00a805346c0008080611b0010fc80a208002e3070508800c1c8bb0002808006f10108008014080547100033880c408320e700033080904c161000120887e4100012c813a0800107a609d8802808062510011b88132080020b0223bc8012029c40002c174e7800300907c5d00002880722bb79c007c9e74bc0176122a400280080060701ee4082d20800a3d0358ac801208503470003b88052,
  0x24a14c00380815e1b00259480520802197000d50801217a444004a081bd6f000e78802408057d100091080360802da1000e3c800608000c508001b7018bc900cc05dc40016c0832b2500010881460548a4001e0800be10697a0806c0b75d8001c048f30021c2da75800f208004190213d4821a0802a5f003fc0815e22d2c400580808a0b000204809208469090004f080220aa9c1900000c80324fe508002a5e23ec00e80800df3002604803208000c7080044f04ef810010054c600032083bff900013c80a208077a70002f8801c1a4d80000c0a3458000253c4a40016080d577005fb8828a08064a30004e4818408000b5080070901ec85001a4fc448004001b018012c07dd30024020781001760802b2700179c80644988ac006e064900007e08aaea3000074802e0460380042080166f22c3ec80d4278b5400120552080028025f08004808050a10092288074,
  0x53f13400040800dbd2ee9b480b63b5a6000c608007cf019094831208028750355f0801803f3800018080183b015df080880802ce3000e408032080022387ce4483c608001eb08005cf00c471003a08339a900018c8044672b54006402d30c005008083e70018c480162a4d4000080801459012bb08058054c00001e08215f50004a480240800e8f00d98c801a17e41800660801d3f0009348028080a9eb000e1c801a0802fa5002608801008000ef616b78801808006c50062b8802a08004b1006234801408011c3001b1c801608133cd003900801e03e04c00080b4424000a08018c701c3e080080805e1300cd10806608001190385cc804648d0c8003c9d134000843bfc88004208043cf00aa34802002040400b80806d2701676480b408002f908004cd013c75033c046314015e0801475115318801001af280096080048b00a32c802008002dd04de54806603cfd0000601ecac000408723a7000054800c,
  0x807ba900eb78809a080009d017c0480060800be1059cb8806c0800cb5037890800678efdc0078084e0ef000054801808011390155dc805a9f36300038080165500458080280b145000260802581008dbc801c08049d30006548032080d3750010b880348964600012497f6400080809ac70019e480640e26d40038cf7da400640802e250185348026080004f20f1a080580802ee7051f90819e4d640c0248080082724b17c84121800013a53fc08188027070000c1166c8002493b930000a086e7650001a4802abdee3800261bbd7c003a08d9baf000018804ab996cc00e4080445102b7b4800c285df40070133c8c00360823f3f0000d8801a080098906b2ac80100807079009eac80a20800259092df0803c0801e170cc378802a17ebcc0006db3be800b487861000a8bc31c000061351ec005408036e3017f1c80500801bf70060dc815408090fd0005c48038,
  0x8da94007e01f4800034080004744941880200805b97005198802acad264008208001cd01b480800e08061ff000e2c80283df4f40042080015d018450800609cc0c000c0803daf000e6480200803a4b063b44802209efe71000018802a08930d100003c8012021ab00032593e6c0096b2216000183e8a9002641b068800a00800b930ad56882400a84f805760800e5910ab5c8002027e48001608000c171682c800c01e02400140804541001b5c801810a524002a080032b08004c7006e790012080295d016bdc8034080008b0211ec806c1e3bf40056080032945e9988094130d10004209114c0002020c38000ab162dc0068081967500010c80301f4be4004822cdcc0030770644004c25779c01043e267c0192080089b0046f0802a08153a7000634807801b16c010e08001390a5bb0810e080bd8f002d04821003db1c0186,
  0xbfd1000640808bff00511880f80800ad95ca4288004cad250000c08002f908005cb00b1d9003808017b9000c08805808010790e4df8800e086ceb10001fc80160830f8b00027080240800f0d1d36e8803e0806bbf0011cc803008001cd1e8a34800a127ed8002a0800089720264801a5556500072080009508001eb0475c5004c246b1c000c08375df0007bc80960800607010d1082fa080035b02103c838006dae4002808096cb00a68c80060800c8900e3408068b21210004012da700198299dc0012caca6e800080800641040b98804678eebc000c296454002608001eb014d68800408001071634a080140800bdd03f928801208029e90006f480660801cf9001328802a08009250455e480060802c17001c488018080022d0a62888036080eb8100248c805e080be070001b080080802ba3001180802a0800a6101ca2c80340802627000eac80960653b80140047b28045c0800f7f03296081d80800f0b006030817a6f86640020,
  0x800d1f2327b4801e0808047006b90804208003fb004de4821608002dd08003d7022d61003608013073ee06c8028082c947000144824874da7c021c0800133023284802a0486b8000a095962900000c80180b93c4003608099410034388030080002f108678801808082430007c880600875f5b0001688030082113700121880060813ccd00033c80b008007cf007a44805e08041bf02208080060800d69015e64801e490548000c025f20004808027b301afd0806813f04000d874413000ba0825c43000244808e080008b08000ef031681004208001af03be7480201b52c400be142440002c19332800360804e35001b2c8046192ff000b60800f4300206c8028080c8a10054248072cde930005a08003df71718c802608000e901f330807008001a50499508050080094f06247080ba86fb640046040650015c0801a2d08bde881c845d428000e903f8c007e033dd0030698027c01f802801c0012,
  0x5a21b4004208e1e8002610000f1072ecc8010080280705523c8008116564004c08046c9009624802a0800c730b18a080620800b5d003a7c807c86333400240806faf000d8c801e080247d001560808408006d900ca088014130ab000720cbb6400220827ebd000228801405ba6000a001c4a0012e08025ab00debc800c074204002808eede3000054801ad2834800162039c4002a0800599022ea880302ebaf8004e02d15c01ee2a1e500322080177b040d34813208006790026e8802a08000430412a480381d3654002227ca200006022884000208022030f55f0804606a914004e20fc5801ee09b414000a0b42b8001a2d203c0006158468002e08030a301881c803607a9d000c8094077d000020810e01b6f401801651640016046cf8005403e790000e0801bd700699480222535300002,
  0x46c300040080079d09a8f0801a045c04006608008410054d0802408001e7061078804608005bf017664804a8bd30800e20865d9500002483546b7204001e08976000260eedd4000c080783500143c805e080018d080059f0126c100a42d7b38037c89508001d608001e701b7c4802a03f580003a100005913d88c805c63044c002801b504005c118f0c001008000ad0256d4802a08003590873a88002080094908ce648036080298700e2d88004085c20008008008e94899a0803008013eb00d60080060804a0300467c803022157c002e2a5898001449883000220802a25002cac80240804751000ef4800e08108af0001288046b6fb1400248912ac05900873a403ea050f200018080007f08001f70e9c310022083efe30001bc80786821dc002a2131c80056d847bc0016080300d0055b08012087376b0001a4806827c85400040816e430000e48024,
  0xdb412400161efae00062c374cc000406591c01460282580040080058101159880e004e7d8011a08006cd710174807808020630c556c803003ea4c0034020274002a080a6e7002b68803809bdf3300000880660800ed100501480340229740012080026501590080980802b69057bf0816e3035d40066080077300ba6880a00b1af8022a080036d08005ad00791d0004089cf4001e0232500078080006d04dd60803e08071cb000bcc801e08001d304148880040800abd26e9208036053514009019065c001a2520a00310080e7e9002040800c08000e908002bd022279001a080384701ff5480460806673000348805a08000b301aff4804a0e972000102dd9800180065280006088194000500816a590000a080460844a400140864583000064806c0801b250029e480de782918001e0807baf0073648004081147100432c801a056720005406e0980024,
  0x8037a300072080360816d3300075c825a8fd7c000120806c83004f5480ac0805aef02b7dc803202dfa0014e08f3dc00180dc43400de0f0ac8001211847c00ea1448a000080801d21006c7080be080263b00927c800e24ed88003c08002832368c0807201cc7c001e0422e00034029dd802be08039290008c482280cb1b400080801ae3000df4802a034588007606af7400260800c5f01de70800408004ff1be7d8800e01d08c003408020ff000f3c8020080028100da248042080cc43003f80803c0800397008558801e05f63c005408000e308001e701d825014808005770330cc816a3a5c400010080822500162080380814cff0010f081f0080756b014730810e080020b080059301818d002c3310dc003c08068710011ec807e08005a70851d881d8080e9330002b8815c080022d76f20080020806d5d004c64802401ad44007e0801e01014e2880dc08010bb04890080123eee6c0008,
  0x81186d002864840e07f8b002640800da30d34c8801c080011506ea90801a21b5e400be08016af008be08012081684d001b84802a0800b4700aab88018c64fc8002a07380c000c080033704979480061104c0002c086a21d000148802e0858e9700027c80320800b290617988010128448009c3d7250000c02ca48003e08008ad033a0c81da19b03800701696f802840471a000640802231002a78800e08005a700aedc80160cb610003c08001cf00ddb880440458900004080009d080033502fad9002a2a354c00183d2c6c002c08003ad00fe5c80120587c8017e0210b402a8080493d002e4c80be08001a5278ac080d4031dc8000a075c0c000e080d44b00294880420825961000ecc802408010e71f39ac806c1aa23c003c080354105e38480e203ac0800420800e095c4d748014080019905fd34809608000651f7cf0809a3faf8c00bac4add80054,
  0x8005150ca0f8806e08000473e2754807c7f5d2c0012080042d0077d0800808021410a6040801e08043a502482480720f57e0001865d610002408129d30029f8801809023a7000038800c022a6000042b9f98008a05d89400120800517297de080023d6264004208010fd001ac8801808a488002e0ded2c000e3d0670001208032a701a39c801c08008dd21648c80360800029515178817c0800185080044300b351005808001df080044f00c30100660801a2d0722ac80025e79b003d20301ac044a08037450011f881800807079000238801208059d100b21c803408a3f0d000024801208001c90f61c8804e080008b08007d302709d00180801633000f84800650a69000020804e67000e8c80121004c800300fefc800220536dc001208018d116b480800c057c1800241171e00024356928006e0307840088080028d01f11c802c08017e90062a4811830614400c208014751ff7e0811a,
  0x801ddb0074b4826e0800a3d4139d080500800af30acdf080527a85240020082f21b00007c801cd6d124004e08000f109b98880020824f8900013480b4080bb970021a480282c304c00061442100018080038f0e8c80800c0c706800260801d1b06f304804231e60800042f781000440801fa5002a5880364473c4002e08001010201c08020082ccd50001008048cff1300226d47a2c01bc0802f0900129c810402f5c404080811e5d000d34806c08013c31918dc802808012b300645c8072081780d00031880080800b8d003a4880160a5d8c00020806b87011978804208002ab0188e4801608000ef0800377032179002a080033d00c084801208004190c82e08050178880006a03cedc003c0803f37001f44800e081f6270004788024abbef00054125b48003a26d48c01f808015830068ac802c080911300a52c80d61a7cc0005a0bb2b4011a082f7490000a884aa01fbb400de,
  0x80009d034884801208000b302922080500801a3f04cf40800a89f814006229f908000630697400a80ebcdc00287edb240204080007f08002d704c3a5002a088fe001ee797a1c000a0ba210006c041ec800ce06979c00c408218690007a4800e08000e909b2e8802e0800af31e5b14801e0ac2c00024023a78003eca973c001222f9e80036050cb4032e0800c31279030826608033070017bc806c08000430e1884805414476c004c278bd400180ac94400e6310f3001c057c39000020800a6f9a9864800a17bbd8001e0800c11027bac8006080191b00b6d0801808004c7009de0801408018070009b8802202202c0036081ebe9000588801208176d700012c8026130dc8003654ec24001e2624500058080022377cb8080081b5330001e288fc4003408001510800191101bd5005c0803a79044704823816317c047c,
  0x2255b8010e0800a9700621c826c0803e0f0005a4804c0521ac00a80800f5304593c803e08007cfda26408046080155f0026ac80aa08005f3d0c46081860822d4100026c800441322c0006080aa8d0003c0802c04eed80004307020003e080169f002c9c8076080087120bd588066136794001801b7d4009e08033a1000bc0802e69a2cc003808015050155d48360080531500824c8004080253100435c8014092e6f3000034804e080006508000971f75e900649899a00030080096b00354081b206229403a2080010d080062f014949011ac71e040010488a3c002c08092c00100816e050008ac801e080008b04ab5080982e1420000ab113740012031218001e01f734004e0803653015e7080b408190cf0000d881820d5d6c009a0809fb300201080540800a7ba6da7880140812ccb001160804808075070003108006067ad4003008371b9000074805a080e97b002dd0848a080052f06e7e4800c,
  0x80c86b000aa080160800e7d0c078c804808001f700cf24800808068ff0215a4807610f7e802fa0800abd006dbc8164080854b0008ec80421d780800043c8b20001a04c9cc001c08082d50028a48026d4d4d80036080683b003634802e08001f34b50a0800214e1cc000a04ef7800120804fa500774c80b608017e100215884c002701800020b3b3c007c0820ab5000ad4817c01be140018080013956017c802801c79400020800a13095ec080ca2257bc000608005b300b8e0801808003730800397005251005004915002d6088d11900001c80b805e584001205cc10005a080013d08002410506f5000e04f34000580800359d7c4308008060b80001e9458540028080238f05c5bc802c028f5400109818f4000e0800a67002e608064421758007208027b901ab74800e0802ce9000d78801c0800059421da080ae080058100df8c802c2e45e40072080b0fb00711881d8,
  0x36cac006c89584c01b40e5764002a08198bf00069080140810f690032c880780815335001fb88004a44690002412a548002aada12c00321f76f002500800d7900f990803208312eb000094806008002a505367480121426880370c7327800cc03a1d0000808006cd0f5e60803408208d900037881141ea3b00002082665700008c803a081449d002718807a080016f1af5cc8090043ccc010003aee40012082db4b000120801808653b30000308008080033b00bc20801e0801723047dec805208000290e6580c05604be44000a1347c0001408005d12e05888294080b6db0001d0802a0804a2300d96c807608022e1005f108002080035b00d91c802813239c0068c49f7c000608000610800599037a010040037f8001dc082e2f10000c881ce38e14401f05255f40006075b40001a080035f07ee8c800c926974001623128800240241800050,
  0x801ac9008c2880300bf4d8003c0800a850a4550805cc55fa80004096b100054080067f01bd98804a06ab8c00240803dab04645c80041bb364001e08146a50005b88024080023900d68080560da16400d2090590005e3a43ac0470c25d3c0172982b900042080645d000834806c080a673000cb4804a0801f0f06db40801e0801247059b94802e084438008c08e40bf000010803c080035500cbd8802408014e7003730804c2f82a800144faab0004808047ed002000808408065a500c84880a808274730003088016347b2c00260800f25002d10801008018f505f4f0806611e5540018080135707a94c81e0c9339c014a56904000542334480180085518f000048810401ac50003c08014cb000b48802a084e9250002fc8114080077318bd5c81b60801a0500c91081148da35800b837a4a80042080433900141c8060088769100003c802a0815589000180803e,
  0x8010c1004ca0809c080017501f928815c0346f003340a32a800e006c66800100800727571b78806e0801807001b8c8034080011908002330dd5a5001408000830b24e480d20a17e8001208015830d75ac80165272680048080078d00dd58800243090c00060804a87020288801c0800329028d1080060856cdd00009c80240803c0d002094800c1e83dc0096081ab090000a880420c7c8c016408851c028608022db000f00808008014d5289000854c1e10a800240806409016ee0804008e35190000608054132bb8005c033f40007208383d10005a4804008010fd001f44803e0801c73002da0800c8ed8a8004208025d90054dc800404e7bc008c0800a7b02f87c801c156c9c001492e58c003608098a700e608801c08001bb0800443026461006c2000005080001f45823900261d1f5c008803ef4c0122080038b005d58801006df38000837f68800547bf4f000100801d89000bd08084,
  0x80134500b9f4800608225bb00012080320e2b74004008ae2c90000cc801ea7460000320801253005ca480180c0df45000004803a080148d0219a880020f639400b208061cd0285f0801ecfe70c004e08039910371e880962c50d4007a08260470000c884260800e1d0330dc808e08076b5000570809005193000200800c83741cb0800c0c2408001c08004bd007f80816a0806d2b007234832808514bd00003c802a0811f39000cd88006080644f001fec803808022e5003c748054214c6400220800bb705976080320800a9f019b64801e081952b000200806a080b6ed002a54801e6febb0003608001d311c61c801a081c85b0004708006080241700142480465082180018080074f005dd8805408010e7004c20803e0802735000a1c80421ab3a00016032ff4003e080f2bf0013b88028085061b0000a880c82ffe7802d408034690057f0806608004cf00db9c800801d05400220800a21099b7080602349300038,
  0x10002dd019be4814c080121d010bec814a08007cd002110803608065e30004f4817208038a70009c0812e08013d91ecb84806c08030a900055c80720d49f800520fda94003c0805ced004fa4806c317754001e08006c5011a18805c08006d90a964080f0189be001960800647038d2480aa996a6000528442b40008091654001607ab80006e080032b00955c8046053ce8008a087c00300003c80720801fe705202081260805e2b009c3c803c0a91b0300000c80983fddec00b40292840022084e7e5000180804208002bd0315248020080c8ed00184480e80816375002784806204b5d800e20803fd300695480140802c09000c34802464768c00280a509c011c08122c900020c814a36b33802500800bc30551b8809e080122b00c7cc802a995a980016d66554001e322ec0004808005bf003ff0801a08005c92f284480ca1baea8018e019e7400c6081205b0001c0800a,
  0x8007db00390080360f33e400980800a3901589c80160800dd52a2c2880260801ca5066e2c800c05287c00100cb514002a0804ac500bd60800808006d30de250807e0afa54004c080022d0333248032080204d0169b880340e5230002408107fb00574880060dac940018033ec4007e0613b0001e08537400560803173006298801c1dfbb001320801a890176948108022b0c047a080011502a1f8803605262c005c080038f033d4c8054080187d0049cc804e0802e0d008180801e32f06c004e08000ef080010d02dd49005a0809cd9000424800c47c3d4000a080a29b003768805a0812dcd001ecc80380548d4003603a798004608002cf00db8480260800bdd2ebee080dc080191500223880d20800b65022ac4802008147c7000a6c8012a4f7e0002a052c3400ee0d33b0000c2617c8008c08009e3b948c0800cb11ca8002426ce6000181a6a70003a,
  0x11b26c00ea08011c5024b1080cc08005bf9f1998803001d088009e083a75100013481680855d1d00003480180802da104d854801c03d20c000c1153d4001e0734d00030080059504e930800e2995fc004e080b173003a18803c039860011437ce880024080205f0031708010080090501b030804e01f86c010a0800b3f01322080304762c0076e7d702c004603d66800180dea380066080139315a11c805a04e7c8003208115450038548004031af4000e08005291753a0803413783800364fd55c000608004c754c5408048203c7000d802c280001401a8a800180830e6900018880ba080017f03d7bc8018080fb4d000214800a28ae5000120be9ec006e3ae170003a0800aab3e84f4848e53936000180800a9fcfeb90802e08031990018fc801e4f65480086080010f3f91cc80901bdbc401ce058af00028,
  0x74f2ec0008080269b011b348046080048b003930800e63d8740010080227f024b1c801e23c5f8006c0803f7d0301e08006080316700c66c80327252f0001806808000c0080046903110080040822951000558800e0809e470036f4800a51ba18007208004c1010c8c800c08031db01e7a481c807db2c01ca080b45b00068880340632400020ca8400015c0e2a1804cc0803e87004d7080140802ce100086880160800101014334800208015370012f880240800dc703b690808208036bb004bcc8006037e0000300801e13006d20803c18a1b800381251f8005e080001d08a9b480060800dcd01ac108014057db800540279e0003c0642c8005a08bfbc900004c802a09d9a0002ec42e1c000e08033b9003658813c08001cf04a970800208005b304b524803c7e9844000a119a6000422a24e400ea08e03800e6080020904419482fa05eb680082,
  0x80160917abc48026081f3690003c88028089cc4900004880ce080098523c5dc81a843d634002a081a8ff00025880a2027924004401fa5401f8030fdc00220800277080030500cd99008c08025cf05c69080b42f1788013008c08800420758c401c4080166d00123481b608952c3000070806608002b31e72ec8018080013d08001cd017bdd004c08000e3029f7c802a080c71b0044b8803e067964011e08004eb01e4b080b61464740030b621b400040cd194001e0800175112d408096081fbd300015c800652c3f8006c106950009c0800463054c48804a080019901bb6c8054080928700220c8120083300b00008c81fc0801bf7002d5480148a41e400488ea60c002284eb6800b441b560003c033a9800d80854f710001688044083d9810000b08004080026b11b218809808011ab4c095883581ee088000e042cec0012080085905640880100809bdd00d398828a01ab840004,
  0x60a8400760afa400078048db0001e01d96401e2080008b03ca1081de28f824016a08099910038c0816678f78c001e08022b704f728809c080001f0800133387181002c12f938004808001a30800305012f29000a08007ed0033e48186080072700a4b880361e68f40138080002b08004490d247500809f931c0036081831100143080240583d8002a08033410181b4804802f05c00065ef048000c20a760000a085cda90000b4803e6f30d00042080169f01dddc801008009fd070d7c81c80676ec01020834f090002b88326080cf0700212c80880800047042d74803e38cb4000480800abd415df0806408046250003a8809e0864440012080fad9000398801208087a900ccdc801899c3a40070080100f00743480120800481031cb080506e6f30013808013ed00826080300800419081ac0819c920e6800c63da334002008814c3000034800a08002e300da88801a08b81c0028,
  0x208194001e079ad000240aeac8002c0800683004250802a08ce137000014802815677400aa080b3450002088180081fee3000148803a5b48ec00f208015c1005260807802bdb000409c0930005a08016af002484800208021c100d6d8801c044dc0007808002ef00c0f080201b6a7000c00806241003790802e9d06a4002c736a84003c0d2c14007803f52c00ee028ed801680f02580062719c3c0088038d0c03ba080c1e1000180808408001c9015e28803207c934000cd1e6fc00ee080214f00e2e081ac876bd800228d2db40026081333d00066880906b04c8001091c3c8000808675f50001a880280804bf1016de8803801e268007e08005d104ff4c8016080008b08000fb15a20100143efe88001e080025f033d0c806608037f1014ef0804c0255a8002a14ce5c003c08003fd0230348008065c0c0018,
  0xb01eac001e10a8e0010e08001670786fc80e6077e280070080004970e6a880620ea2bc000c06feb400c00d264c00460801d71006e7080d8081dfcb0000c08078175dd00168080e9830010808432080a72900026481dcb291cc00220800035080016f43a8e100840800b6f044628801808003130cfb88803808003a9004dd8805a197edc00640802653001d34800e0a1620000408496810003d880305600b8000216eefc002e0647e8001e0e5ecc00d203880800380803941007f788036bb73a4002a02d84800540f5f20001c07c9c8000c08000f10153f08038080013907436080d008132f7000300801402dd5801800808fb900f818829208a64db00003c81740801ec10017c480060802b3d000e40805008006473ea4a0802e04f08c0014080051b03017c80faa2b62803e4084e3830001e08008079210000a5e1a24003808008bf4d55c48040,
  0x80158312519480120800cb30016e8804e08409d300044c8004081a65f0006e480560800c4100edf880160800833011ba480a2080010d0fbaa8803806a74802d43561c002040800161108d08806201b194007c080591b00c9e480062ba910002c081563d0001a8806c0a6cc00022080147502d14480060804c55001b3080680802113001060807e08000b54ac914803603ac58003ab981940026080902500b248801808006531673988024022d8000160dd67c03da04b7600144806ea8030c08012fd137c00808a0800059041dd4802208008510210188050025c58002e084ad1900029480120800107080016f02611900720360b4000207f0a000600443e00040080281b00d6e080540801025202cc8802a08000e9016cec8018080405d000a5c80a807f23c005c08009e304c634800409749400180801fe7024744805608008710bc4b8808e08016d90049d4801e2316300066310e6c0024,
  0x801541000c6c818e08010bb002a40801608002d7014dfc8002080006b0800133086b11007e08011c5015b14812c08013ed0c02d48222100006d1083e880040783f000240510a8000601e38400120b17080084080008b133710800808000ef08007cf00efe10028080082319a1f0800208095390002448016059160000c082ba7d0001c8808a02184c000808024050864d480ae2b9b6802161f169c00a21d5c180004027870005008004a30048b080123ff08c00582eacac00c60802011026d308038080416b0003e08010082fb4f0003c0800c0274f8002a0800c61283914803c08000890de834805402645400b00be6dc02a4081a95d0000b4801e0f447002c0197d1000400538b000064f6c2c002c083468100010c800608005cf00b7e08076614184001e432618005c080470f000e808022afd61c009c117f3c0068080004f08001754820bd0250080389900ea24802c,
  0x80138700186480ac080a3490006fc803603f978000c7f67a0002a082daa90000548014080cd150007b480280800e1d00153c8060080fb75000d8c801a03a060000609ea95d00001480d0a5fe1c00185c6394001e032aa8000c4682d000440599d8006a080359b00080480188d0f0c003c0e4834008a0802975000bb8806806ac8801d40388a0025808018c10049f0803488a5c80018da3f58005408008590a851080840800be90a7958805a093c8400140804c6700087482d0357de4005e0a6e30009c028e48001802fcb8000603d07400a408024d900084480040c2c4c009c123384003e08048f7013678803404d010000608003cb00caec800c0819e8b000dd48014065d4c004008003b915e54480380b6d140102080058f06fad080701655d00044080048170cac882e8075ab801cc6bb5000012,
  0x1edcec007e04e8b800362e92b40054081434b0006b4809c0803c0100f3248026793db00316814524002002765c000a0826fb3000450804202e464004e08008bf0104d080060a477e900000c80120789000080506e00002209bb63900000c80502276a4024a0800dff19d688804408004bd17e400802a08030bf03febc802a2211e8002833c25800660801a050009fc804e0824b1b0011a0801a0805f630066f481e422c4340006080222b00c52880fe0cd7373000004810c02bfd4017008000f103dc64810612928801764bb20401440816bcd0000ac808403875c002808003fb01d9ac8032080022d3046e8806c241c30004ca3a17800364bfd740018075b4c000601d37000060800653002dcc806c46938c000c08018df011acc8104081ff9900083c80d2080041b005b88813208107530001f48036361138007c08004fd0571e081b2,
  0x800ce3007f7480141504fc0012185110001c314598003c08057a9000f00807a08047dd02b774803ab66868007a08225c5000f34801e11e86800660f3b6c0078761aa4003c080031d00a844804008007e18dda648252273cf002be67371c0014080042700511c803002549c000a100001daf861880022844f4000a0b406000620809e17000944809c080121f002744801e379d68002408036e3000ce080062fa8b4001e566788001e082f64000c3d1a2c049812a39c0024081ec3d00113c80240c8d5c000a0dc050002a0800d870105e480b6080230b0050b080820a770c00180801fbb005f94810a08066c5018148803c0ad5f0001c028f08005c08002570b2b80803c080004f09b978800609989c5000014803a08008bd002a7880360583bc009e0819289001ea081b608014e3000f74800a8fd4e00072086838d000024800c,
  0x81b179000580805e25f5cc000e0806421002d6880ca08003cb0f8dfc8008080035b0088b4801c04b12c002c682b7c003a057c000212081890100119c802a85c748002e0802ce30059c4801e0800d0f59d03080360281ac001e08c5b69000018805008c9715000098809603b53400820809b1d0093788116090163b00001c803c0801115003844801c08043cf00281480020801bd900a868802e11af9c007208008232b1b6880663017ac01040807e3500043480d6080009501ab388138080045d096438824808000430800115053e790018080575f01d3d8802e031b0c0050081611d001834804008006cd0b7b648096080321d0237008038024650014e08007ed027da480680b67dc001e637e580012080149901d0748022080336b000480831a084bab1000044815408c004002008017b900bfcc8052089451d0000c080ceda5754000a060ab00018083ca8d0000608024d35c7800de08003d108003d7018a750270,
  0x508a28005c08008510093708012d31434001e0887bbf0000b0803403acf8034408058f9014000832e08004a901bf3c81500801993002c4c80020c5b00003c41e3180084147380009408000a702f7a880380862eff0001e8800c215a700018399520003c0a29ab3000008808808016bd04ce788084027cf00014bb1978001c080009d080026b05a2d1003c08061c7009498800201d5b4000c8f02e4001201f648000c709a6000060800463080052f00503d00ae5203480078044c48001c082d1010001b0802a08001510dcc8c801405f6d40010089f49f00003c810208004090182108050196df0002a08011a1056234801208001df0f5e1880100801cc9012cd880aa028e640030080380500424c804e369f980028080015b014208801e0328d40048080085101175482cc081b70d00019c805408061f100f56c80e8080016f00a2fc800e25b920000c083956f0000c88324,
  0x304fc002809564c00440809a75000244803c08016330879ec800a080020baa9b50801e04df1c000e2c02d800100ebed80054119eb0000808000e90800133033e61406678e504006c060fec005820cc040098bf6fb4004803520c00060328c0003c0801d5d001b58809008298c30007788064252720003c0800f67002a7880ce022394003008078ad0031dc809a0820c5300013880140800edb0096b080a8080013d2a29c0818008095b1008bc0842a08003b30102fc801e080481300be50800c080008b1f54f8803008007b5723918803e080b7c1007e94801657add0007808060bf000a20825e08000e3080050b03519d00e03db7f400400a91f40086080033d006b98801014fb9800740802fcf0134b08006080017f08006230168dd00040781ec0024080078d529374807a0800115080033b057a41000a08840830000cc80440820ec90006a4800a080015da778d0800e1cf9b40036080a680040,
  0x800f2502a510802a080009708003c703f805002c08008cb052234804e0819dc900018880060d337c002e01d040004e08023dd07f3d480020800139309560800608056150011e48028194cf4008c080223900655480160800047146580802a3722ac0014058bbc008208001b700e700800e03943c007208007f7022000808a080103f1311f48084080f17b0025cc80520802eb1005c4080300800e750e7c6083021cd164040237b028011e30603c00ce080148d230500805e6c2c040012080e09f00036080487782f0004e08593810002348002080001d0fcf50801c080107902de588030296aa8000e080065301d73480540ee33c0004458b2c000206da780078080612d0140a880cc080004fd6910080102e82a000420800c0b083e14800210e328001c0800025b749e08068081f2df000dd080049713b800184e718807da02003400d80800b6f01752c805408000f1a1f0c4808c,
  0x26f2c0694080047f00543c8026de1660009604b5b4005a08007eb0085c0800c0e777800124b28dc005402057c002204fe78009c080001d0fdce080720805107014bec800e0800b03015aa0803408091ed00efb8800e12d244003c04354c000c02fbfc00b22b81c8001408000b308000e9036d41003c0a42580006080028705e174804c31bb7c002c080541900592c802222ccf8001a127f7c0012080037321f830801c0801525004b78802a08d582f00005480bc080001d080033d38adc5003c506cfc004801ad3401fe080acf7000e78800a080015dafbd8c8060080065303bd0c800608005db0059b8802c0802395000d10803408001d310a748803c080023300a7d0804a082ccb100025c804e5b87600210080050b1ab1c0806c082647d00015880340802303017700805c08470dd0000388010036f18046408020770026e0811e080a74500d4dc803873e8cc000425971c001e,
  0x80025710bf9c80420803d85005eb0800211a79400760800161037e608018080259703cf30801803dec00048d55f70005a081016b00047480020326980028080020b010ae8803808842b10000888064080521b00c090806004d610003801f5400126080280700065c81780fa974000c080ae67001a94801e08005ad04b2708020019ed0001208270eb0003bc821c3b968400a6175c980048087ce91000078807a0803a31030e5c802808006f704dc34801a0800acf2fe6c0809a0800269009324802a095b68005ab6e2b401dc029e3c02da080085d002e688072c78c3c00ea0801aab00a620800203102400187e5c6c0054083ae6d00021480220805e9f021b408026080114700161c801208017c90180d080540819db90010a8800608002f5007eac80101398b4004402fe34002e08f9e800360802441068fac8060080020902fa5480480800035080006714175d420a027b58001a,
  0x8039bb0153c0801a0a8df4001206d91800283004680042d96ecc00380ffb2c001c0801e01011a8480181389fc007e0861c0004803723001a408002f5049f98803c08002870f591080260803ebf0004348006153b08008a0800e8730f004802408016e50487cc8042080289f0077c8820e08001fd08002e302ac250134080467900032c816046c0bc007a0813553000100811a08032ad0164e4818409e13c012c080096b04d76c8032080622100ccc88024080ce4d0011c08024080010100e54880061631a400340805c47018624800659bc980020cd7648001e3dd27c001c602664003c0800481009144803c0a59d8f00000c800c030d2c002c08005fb3091f4801c18a1c4006e080119b1072308028080493d01698083aa15a32402104783fc02dc0822bbf00044c819204025000280647a00038761ef0000a0801a210078e4800c080132d0e98a48018,
  0x86bcf300007c803608008a5002d20800c080019108002a100cf8900120ded9c00125c9cc000a00802a89023280801e08000df080010704b56500180800a1f002e44801208003130390f080240908fdf000048802a64eeac00540801bd1008fdc80800800463040cfc80124323f8000c6071f00028080005308000a303b8e1001e080acd90001ec8026080004fa183a8808208000f14a5a4c803c01db14001408016c300a83480be08000fb37822883724029fc01702309240334056f7c00ae0819585001470804e080786100060c8032080025f0d7ab080060cd7a40040084e53500015c8002080004f03b1e080a8289fd0001c080048107ef188002040304000c01e434002208010510062888050080c325002438800c080102b1410408022087289500009c805408000c708004cd01f9d5004208002b317991080aa0489dc052650c55000260801655000f8c80486fe1bc001e23b1380280080094d013938810405ad9000e8,
  0x8014a10012e4800808029d7000f34804299e7280070080e143002b988018080a699000468801405db000030080035907bfe080c00c3d6000640800f17003f7880cca21140005408017c90158e88014111790002a0ae32c002e2bee4000bc387fc803060844fe70000a4836c0835b4b0002fc806a080247d0095708014141db8002e39d01400305f8cd4004a0822f5d0000b8803a7c3ddc009e43fd0800240a49e000180806fd3009cb080280800fb30077a0806018e3a000080d60f0001008103c3001170803608000fb08002cf02b135002a0800a5700e670801408069d301f4f880b2080b47700360c80620800035080009d097d61008208003010d0854806608031210008d0810a1d6eb40004080c24d00129c801e026928002008177010000988004024c90005a7e828c027c07230c035cb87044013606b52001ee08000b5083aec803623f3780006,
  0x2834c40018047b8c002011605c003608005bf00dee880120805dc1000c7c80be080098f119aa88024131100006e0817a8f0001fc801e3f1e380586080445900165c80962bf35002541c4ba80018026e18004c0804c2d025d40802a0518c4005c08077b30081f480ac34d72400060924f00050080215b00f050801208023dd028d9c8042080c4f700017880640800d1f00ad4080146b2748000a44298c000e080b2150004788016080010fa5c15c8008036ddc00180896d0300001c806408000b508001e70363cd005010c84c005a08000971f88e082c8085d65500009081f201e5ac04b803beac001eae6640003c0809319000de8800a2b0494006cb898b4001e0800a3d27e5e0800c08017f510f068803603585c005020e124004207adc8001c0ecdc0001e4b1e0c001808038d70058ec80309d605c0008080064d00946c804c,
  0x80013d01eb8c800a126f48002608119530000dc80ae7b0230002208058d5003edc80540d7a24005c84922400ae1d52500010168b7002402ebb7002481274c00366abfca4006a08020470ca26080c015c06000b4229ab80002080a03f000d6c80109f03e40032080006b024ef0801c083791b0000d8802001b968004808695ad0000888052080006b049164804a0825e41000350800c0638a8004011d9a8008a0adfdc000808002099b233c803a0800301099240801a0801949010e748006080064d00eb0080228af36c001803f1d4013a02282800b2080444500155481707ff294011a080f4af005960834808f46ed00005080a8b9a5c00046083081100008480b60800241056ab88028c67fc8004e0803d7b0022bc809c0dd034001e0800a6104bc48806c08001bb080040702bf51001408026b30047a88010250a8800240805aa9024c00801e,
  0x8fef3f000018804a0201bc00ca08004c700447080440836df7000148801606defc0002080d4930013e880e208000a7020c9480183f8274001a0652f0003c08095cf00c518800602025401e603ade002b002dfc0005c08016930d9e68833c08009eb09bd5081380800509036e20807008267530009c08006081395100014480860b2d48002a0804135001624805e08000e50800239104fb9000c080125f02ee00804edb846c002a98f85000900800bf54f2f308012080073700270c801408006070079948046080036d03d00880500812b3b0005d880160a917c000e080061f00383080640a0ab8001a1bda84003a080011b1b5c4081b811153000780813e370003e0858c0801421017658801a01e364000a026d0000c205e144003a0800dfd30fb8880441d9c80001608003b305060480360800f25004ba8804208136ab00012c801e08008691399088012080102100534c801808007bb001ddc8014,
  0x5d254006c0803f3b00058c8046b559000044080083f00eea880520329c4002a08001af00e580815008004cd00ab60801a1f41dc005a0c9ea8034c4ac3a00014080020b08002c5008169024408003f50a03b08006076a64000e080a5850047c88070080625300052880ae0928bc01f40658e400100807e290004ec800c0805a4d013d34808c08288af00028c801e01f988000cc8414000465f08a4003c0808f5300528c80741965f4006601ad58003c031930003a080378d0014dc806266d468013201cd3c002e08b0fcb000078808008171b9000778811802d5b8036816b9f8003408064db001470802a080031d051bac8068192a64004c089b67500002480060824be1000078801408011390f80c0801e0801a3f003ebc80542ba08c001e0801517002360801c0802519000b88802417b7a00048646770003c080047f023b68804e08001f308001f702784d0042,
  0x9026d8009c0800cfb0117508006c4122400301456fc005e080092b00b9b88146102a94020e083340009e080247f0662cc800c0756bc0012080999b00234880641ae0800006082793d0004bc805a01ac40005a6c5ed4015608000472077e080ea08008bdaae3a4836612ce4000140804adb002d3880300806d3f0004b8803c08081c70002c0802457fd18008e08002bd00693c804e0800199602dc08024283e78000e050abc004608808cf000150800225207400b4ddfc8400ac06c7ec042006fc540002080132d0013d8809408017b9004e608032a38224001808557870000d4804e998450008a642df400729980d8003a0806a690007bc816808003e508004b1005eed00da08004a900628081000800755014580801a08f494000401e86400500cf4fc000401f95c0086080233502e61080120800301109d0c807c080004f04b9848008,
  0x8b915500009c809208001fd0800371018bc90058080004f055d8880c22f3e84058c098694003e141ec0000a080163d12e6c4803c080078b63deb4803208109d5002e70803a0562a400080800d21025904801cd889c4001e879a6800a2408ef4020014b9cc017808010f1004cbc80240802f4d062904800e0806ee9002fc0803c0f7a38000402de40003e0801b9101ef04802e105e28000c0985b000780c61200008c17ff0002a0853a4f0003648012081b4a50001b8803408021850ab5d0809c019ea800b60802e07005bcc8040082ee4001e08009a30060f0808c08051c1000e08804c08033a108e9e0824e03e47c01a80800313067b3c818c0f97a4015e056ae000fc20f338012a08000c501a7fc8030080417b0125648018080001f478104800608f584f0000188074759d9000100801fd303ce10800c04b1080056080017f08001c103f4f50070080050b3efc4c8062,
  0x278850004a08007e107459c801e81ce2000401760a0000c080663b00250881443996c000e008002a5049600804c0800d79011868806854caa8002e080064d01d0f480920800e8f008728800c080cedd002500813c0b6fb8000608008db84711c801e0801f51001ec0800e083316f00031c80340c3fb400080b05ac005e080004908000c5069c91004408004c701812880360805c4b001f948018080007f0321dc8022231eb8007e0800f071b720c802a0802f0b002148804408005175dd51080468fa3e40246b0c2c8035c08012bf0708a08096080015d011d648084080353b000ae4829a0800a93005c78804808014d5040768807008001f708002e700ea49000608005ab002c7c80681a0d340010080003b0c7e3c802a08001f3127848802608064a3002af4802e080050b098550801a08045bb00105480d60800ce37906b0802c0a9be80006080142f007144803a0800c73001b788078080010f02c59880060804b77010cec80140caf6400c4,
  0x8500930000948064080394105781c805008002dd43d14c8012080374f0182f880a008036f70008b8801413ecb000deb891140042080046308fcf080fc04bf080030080665b016aa8803a080178d001a9480180807267008364808c0868f4d000044823802d1a400c20dd9a8009a5ac54c00720800b23006e70804408008bf67c6b8810e189e6c00de083c70100029083b4080221b09c56881060813873000354802a0806efb0156d8806808f6085000058800a0bcb8c003808388a50004fc80040548c4000c080429d009204806208135370005b08046080b8af0069fc800e080002b08002ef22ce59001c08007270213908018080026508f220802c0805a11000568806a080009d01745482428f17f0018408002a58df6a88030073db8001e090def1000054804a080038f40b5a8802a04276c004208024fb01b9e080ee08246770006e483625f7b8000ee20093400da0b6350008a0801ca5002f3c8010080da7b00801c8006,
  0x800c73002274809ebc018000964d0bb401320806df7005890802208c50d700002480180802285003d5c8014117f1c001c1129d4002a097debd000018802a080387101e84c80f63c13380050080017f075d28801808006f70352e88126080d1b1000664819e08021dd02a4d0832a2e450c010c1af61c00301ae05c005c0806ff50002bc805e57fa5000180800dfd0036c08020080006d059d80805a080011502d79480180819df9000ed4800608008834c379080400801e2f19fe308012059e4400740800dcd001f0c80040292bc00080a0d5c0094080b94700141c8024080467901848c802408006f105abf4800c25baa40048b756ac01aa080393d004998803c080017b03f0c08012209544003c8bd5ec008c01a4f401cc08009f50498248356080325d0007d8802e0a179c00c0080013908002d701e30d003c461d9c0008026c0c004608005e70026b880020800cb30b6abc8018,
  0x8000a7029c40808008023bf0059c0804606fdbc0050323cec001285ca50001c56c8c80014301e100048588680002a100003d13b91480340834ac900009c818e081d98d0000b881f61f1f340464080028d019594800a0263a0004a080696b00c5d4806a029958000c08000657a30a08050080071302f44080547810a80028028d28000832a538001c080016128a280801e080002f08000a7093f6d008408002bd0080c48188082993b00005c801c0a5a13700000c804408d4640030080070907831c805408002698a1f6c804c5098a4001a1421f8000432c730001808000130e1ea0c03c53ec9800382b3fd80060037cd800c40800a67010ef0806c08001af01276880922f3a4c0040080010700f414828408003fd005fbc80c40800c41836dcc83860294c800ee08005f300413480386e37c4001831d804003408ee5b500003c80180804e0b007e248024,
  0x8006a10176d480fa0800107081300809e2975fc007c0800611152a5480a8084629b000054802a6d618800ae3db084003e08003370507d0801e08d1fb900008c801201d4b002ca0805e7300583c8292473808005cb951800100084d80000c08043eb0009d8804408150c10005e0806408001d308006ad0081490038081432100018880281021680036082cc15000624801412cd0400240215ec000404d94c0038080230906acc480d60806c830049f880060804553007fec801e080010f60d7108038127820003a14397c00c80803001007fb48010044cc4006e055a6000360d14dc03580803a150069e4853c55c16c001808021f504378480181990cc0006029d200004080891b003618806008000c157b9888054080022d0114f08006080f9b90005c4803e08021c7001a68803608020b90da6e48006086841f0001908046080cac300030c804e03aba800060842ead0002dc801e,
  0x802921000954800e085e3730001d88004091da00060085205100012080660800b7b00cfe4800c3e7294001a19cf4800040dd34000562e15dc0018080033b0046fc802a6a00d000b208359dd000084802001b28c0186083bbcf00026081b408000470a9308808c08001010208a080661d3aec00dc08000a701f5b48066080ca2500699080060806f1f00056480a408038402621ef19802ba03ce44004809757400060800ac103e918801c080c7e100039080180800be10e3280800c080079f04cd28801a080183b000f148004080085303e9ac801a4bd9580058042558003e0f2f44003408006fd22b7d4806c080cbe9003264805c080051108008f50035bd01d2025d1000720811269000b64806e6263500154080820900190880840801949066fc0800608008290066e4802008024dd0d7fa48034080669b00afd4800e080010f080015b117f510052080036d01e0b480d4050a4401f2080002b1f07c08066,
  0x81cb0d00013480060802383069fa080220802c570055ec8024080548f0012fc805c082264006008094e1001dbc80e2080010108001670101e9012c0801afb04b54080b0080008901ee608022047b2c0030344f940044080025701e794807808744c006c08014a10081d48064081c1d10001d4814a0801ecb0275d082de24fab4017808000890280d4804808521470000b48008052e74001e083ea43000088802205e47c00ce08013eb002db8803417ebc00084778e4800d2048054007a7d6ce000360806011004fdc80f008103bb001fe48084082daf30003ac8046080999500ce40802608092ab00032c80607dc9b400120257300034b2a92800680be808005e45e6f4001a080288100132880900802359009f288028082bc970000a8801a02f8340046087828003e0800779085264807c08018711ace8c8344256f0c0012428e88000c080348b00c080805208001b700a02c800c,
  0xca7128003a0c5cf4000c068484001808044fb02034c809008003a100f1d4806e080015106988081f60801f7b0247d484e2080078d01cd90801e084814000a08002570eda808012782a24005059dfac0072c67558001002fce8000e08011690179ec803c0800a930ab58c8012124300001c07b438000e0a1ecc00120d6088008edd049c018801e484001208007cf028688801608bb8400b4081c28900018c80242d864c003202541801980800067148838807e06a10c00960814813001fa0805a0213dc00c4080268f02e914800208004c7004ca0801602301c001e0811be7002538808a083a901000054804208001af018660836008062db00d260808ca781d800dc08003a10550b080125564dc003e1e91d000b442ff080238081f205000f78802a0800b8d01dba480bc080120d000dfc8022081c8f5001398805408dc60001a,
  0x56368000413d190002408337ff0002e880720801e6d000c84821234006000c40800565024138801e32ee9c0054080189d14057480802d16e4001208061570006b0800a080195100d10480020812c8f0020a8801c080015d04f980803c08004190354d8801a0800af300d99c8042356e700054080085302ff98804608006fdb9fd3c80540810f3f004494800208003e5013790809608004c10fe7a480cc08342310000d480429044f8001c0824b6f000330800c344ec8009605cb5c0008080008303e5f481361b3ed000f20371cc008e54c87000920807af900a61c8052080111502d8e88144146ca00104033de8033a22428c00f2080019103fc80808e0803d1f009144800e081c9c70017f8800a08005cf01aae4801824537c00b00800d790027ac80280801b9101ef9c801a0801c2d067f608030080099b004fc08096138b8c0150b9dd64002a08000490aee20804002a7200074,
  0xb0c9a8010c080043f0d2f308104d6b518006009f00850000088394080250700b400804808002a5010c5080420839485000234802026bf24004e0805d19007af0801008d52ad000030801e080521b02670c800878a6c4003a080006d080023328fd7100200d7e7001a20ea9fc02882c853c008608063e90012d08058080305b05ece0805c3a1a28003008aea8001810f9e8001c025e600014080096b0433d880c408d0e8300009081223532dc04440800a7f00aab4803606e12800120800d0f0e41ac80460808aa30006d8801a0b242400600347e4001c084054f0000fc8014080817f006c7c806c03208c00b802889c0006080035f00c12080180804a23000750806e7e4e44011493bc3c00365f5880004c0c6c78012208024850031c48004080081510aafc801808029030023c48036325b000066258ef401760805aa901b29881600802e5b042a6881e8,
  0x184534007c100006b1756d4803606b268001a0757040096369ce80030080017508005bf01230900e80800449095778803c04f1700032adf4a400360f83c0003408065930039a8801e080011500f7bc80e6ce9870005e087b3110000cc80180800b2900393c80242b4acc00c8725fa4006c0c94bfd0000048046a08fd800e471a660007808002810318308026080335f0052cc812408007e10085d481ee080059907b880810808003291b001082168884dc004208040f90007c081540d2eb800d408003d114d0708040042c900036080185504b89480200801db7003dcc802223d300003623ae94000208031f7001f90802215513c001e0800a6f008730814408002f901d748807465ada00094081d6e7000738824e1955ec016009c8dc001a08070ab0008988052080f8b300063c801a14b93000045a66d800260800a1f594afc8028080121d0bc55c8032,
  0x800665002978801ed0c114002a0800a6f50aa28803a0804067000f6c805014c89c0034080b20100684c803e01f670001607eef4000e0888ab70000688082080174102250c802c084a1850002fc802808890090000248014022dfc001e32fd68008a0800aed5b05f48070172164007ab0c650011e87eb1400720937c710000308086065ee4001e0903c8003604177c00420800b3f20e5e880cc0800c1100176080281119f0001208a0b0b0000b483726fccd8025471936000060803c1f011aec808a0589c00010042de00054098e3d7000018801208019310158c4800e08012af1a8978802208003f564adcc803608010f100dd28800c02c9d00014080d8670001588006342cf4003c08001250226b4801860469c00f46aa2bc017c080183706dbf480ca5546a00030080c8950009c0814c08002510428d88220c90c18022a0800bb70019cc800c,
  0x8009ef03885c803618bca0007a0802dc7001a5c803c08012230eef0480f60805281003cc8807869c4b8001608003f10bc0948060080335b0029c4831810a5a40020081cfb500043c8226082a49700015082e2126b6400802c710c00240808d9b0022cc80220cdfe000060ceb7400143ead7c008812a50c0054080d0a300543c801a08000433d180080540800a8b232ec880280800779001de8800e03ccd4000a2bfed800680d6b3800240578c00066519bcc001210dcf000060803fd300c60481180805215000bac8056080345704fe9880180809f890002188042080020b00a7bc802a3e87e0000c03cce8003aaf99bc004227c690001a0800d8b004a44803008021490042ac80b2080071f8eb5e880500800f4f002eb88040061218002614fc14004806e6b4026208063eb000be880ba2f268c03b408009777b74dc81f80817401001b0c801a,
  0x80493d009f108034080262900ba488008080166f0a6d38801608001cf08002ef018445008408001e7009a2c8006081e63d001338812e08009590023ec802e080006108006fb03a921006e08145630011748126080334100221880a808013df09cb0882580d040800184863c80030080317f00aa088030080dd53006ce8800a07cfec00540807d5300656480180958a1700000c802004eebc00180800577002adc801008925d900003c803004adb4001e08018c102cbb080061af45400b4080c5090028ec80da7c4b7805b653f16c00180538d400180802d4d0136ec801e08001fd0d398080aa0457e40034095ea4003608019a3001998800626bdac002608000e903940080480803bb900b8d0800a0800ffb05eaf483209cb05c003613ab3000060c6317500000480880800a7babb3648008081198d003ddc8018080a279001ed48028100006516f4ac800601c7b80006081e41b000d148008080d9eb00092c802e0800a67011b80805a,
  0x25c4600028033f300002080137b0cc1dc80a0080015108001e702529d004e3158100002241e04001c43257c002002bafc000a08026d501ffe0802a08024a107ef6c80420803a87023868800607f88400ec3eacc4002a080178d0dc790803a070314001e16512001f280525403d85fa1d400c60811a79000b40800ea8d27c0046135048007802ce38003c08001c105c190804e08003cb5ea8ec826408012410062dc8074080094d00800c8016081a4f1000108802a39243c001a08001cd00d610801e12f14c003008013930276d4802e08001fd080028100e3b90062285a240006080142f39c95880780800851025e28802e01c64400080806ceb0005a4804c080621d00180c802c0222dc00120c3c58005a0811eed00017c801808007277eca94811e0803f4100688883b0082f12b000098801e081e71500181480280887421000024809e08007552987b0802808000bf08001f701d5210008,
  0x801345073db080880346200012080013304d16c80e608010f30716f0800c08006f7025af8801626696400a802144400122b9848003c0800b9305cc4080b00800d8d008ce0803c156038000653dd24009608013eb1c9850804ecdea0c00ca3d6800038636a1bc00840214cc004020f0f4000c0800a67003c3c8014083ba8f00049c83ba08000c7071f6880107860180008172238000408267c7000480802a08000610800191070b5500142fa46400401015ec0018190c8c002a1f560000365f030401c297b0f000900801ca30099f08026086870b00008c8028080094f05d084802a3c9000006e2ae6b4001608066970002b8800608009d99077ac800e080026ba1e75080407aed7000140825fcf00023880fc098ad00160080027701c5f081860802a8b06263480921c1fc000963e22d40204080131922084c813e69de1000d8,
  0x33b28002608009c715fcd4807c1e9c9c007206ca80003808003ad004a50801c1c5018006608062950106148008080a53b002f24800a1303c800480990fc90000188032080041b4ba82c80d00d676401103156a40472080fad9000e70803e080476f000644800a080704f0009c0801a0686b4002a081a663000188803ac2d1d400021391c0021c302018012a0800b99006324803c430c7400c821378400340cb8d400081d50c4001e0578780004080067904b6f080543c5538000c09f6f00018080004910f08080a4080157f02f5e88048100003bd28818804e0bca4c00880800f47485694815c071784054e080024101d30880367fa9bc0012080dabd002f18802e0a7581500000c80060f6b10000606ed0c002c0809509005cd4805e08002d70800685008d3101ee01cf4c002a08029050365e08024080153d002cd8802807a9b8002c,
  0x800ab5001d9480021eacf000a616272c002a05c910002a4c54ec001215f6180044080071f007b70801c0800713002b3880900414a8065a080e7d70001448386566c380004039ab0003008009590053d0802608370f30000dc80040800dcd05fe448014071ac4001c80ccc40014063e2c002404178c002201b0d8003e1a3594000a08034a502e878800608016a90069b480a81fb204000c08044ad000564805c10db04001e0be1300030042310004e02ea24000ab351400036080002b06fd448012080102b451410800c0802ce30014e880980800df30093388222d9b37c00dc08174bb00012c806c080580300b88c8050080068304060c804008010850a3ca4804e0802359008958817c082123f0000a08174041108008a9c53740054198b3c002e12a3e0002c05ab98028608ad50d00003c8026080e0b70009708004,
  0x8093f7000270801e08005ab0031a480380808365000e9c80040708540006080016f010770802c0825fbd0001d88006080146f0034e48030aa04d4009a08014bd0040c880080800b8d016af880c00800d010118d8809408003131626008030083c841000060801a08000830555448022081b4d50000d880e60814f3900016480404d9034002a0ce1780014af8220006c0836f0d000448802a06a994009c43376c01363e53500080080832900047085f4414b980052040404005004d1f40018080606b002f54800a027d20004808019fd05c0d0803208f71e900001480d60803277002b8080ea08000c556919c800e06c6d0001c035a48008038fdf800101baa8800180801807006df8800e792d2400060800ceb0044e08010080010d011dc0803008022e504da60801a08069d3000b9c802428c3f4000a02abd00092080b435000b2c808a080201b008eb8801608000c707aae4800c,
  0x8013690091c88012080c02f006c9c803e389ac80054080079d06de40802e080029301926c804e08069a30002288024082c20d00030080122b314c003204d518006a3822fc002a08041bf007530806e022934002a7d49e0001609367c500000c8030080048b20c19c80120800d79008430808606a86402e20800f4f2c7ce082e6019f5c00320802d1d00b930802808006491b4620804202270400bc60c964005462c3ec01ce1f91200120128d2000100800c1123508080363c507c0020054f1c004008965770001148042080f5db0007508012086818f0000248002085da8007e39d744002208057890004c8801e12a4dc000e08008593c043080a008010e7314b508098043c6000480303b0002e0800397003e6480c208009fd0090d0802e08004450b6a24800c8da3ec008a0e050800c81901d800fa0807bd3000f9c862c0800d3f072f94802e,
  0x802ec306473480c08e31040050029054002a0804d65003e68803c020f5000060829d1d00005c802e08038b7001c08801e08001a302ab64801a08ef609000028802a08478390003a4804e08023bf0ac37880120808ba9000bec801806869c00122cb73000180804ac5000d00806c099f2800945343000096080122b0022ec80201a5bac04e00a5014025012963c005c056bdc005e0258c000f206b6d4003c0800c9500332c804003cc9c00240800d8503519c8078080189d02187c800c0800a3d00dd1c802408007550f06b480840800cc75f4aec800c09afd4000204c7c8002e83087400440800265595474803c1007bc0022080408701c608805a047dcc00501023bc002e080009708001c1036d9900020821d1500067c80340801c9910260c8074565864056a3a07b002c40ddc18001e0355e400522647f80036082b14b000174802a,
  0x802cdb001e0881ae0810cc00185d5a9c004408000610faec480160800c07009408801a080019900b23c800a0802803000810808440bbb800080641a800160600cc002008001070d1a94802e02d330003c086ee430000d8800c07878000aa01adec00224ef0a80006080045501bc2480782c22840012080038b13c998802a08009351adf24802c01fdd4009a43927800c0080011908006a3010c99001482924000a8080017b080027701cf11003408024c50899b8802c080314502a7f08078086840007608030fd003e4c805c217bec00d6081056b000bd0834e4a44ec02d0081c69300014480b0c020740172029130002c39dd18000402b230001801eae0001a0c4bffd0000048028,
]

theorem S0 : RSFrame.seg 52999724000000 52999724997056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004101041011451541504451410550510455455555455554555555555511554555555415555551551455555551555555551555555555555555555551555555455555555555555455555455555555555555515555555455555555555555555555551555555555455555555555555555555555555555555555555455555555555555555555555555555555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999723991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52999724000000 52999725000000 52999724997056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004101041011451541504451410550510455455555455554555555555511554555555415555551551455555551555555551555555555555555555551555555455555555555555455555455555555555555515555555455555555555555555555551555555555455555555555555555555555555555555555555455555555555555555555555555555555555554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999724 * 1000000 ≤ n → n < 52999725 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999724000000 52999723991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999724 <= b) (hhi : b < 52999725) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999724 52999725 RSData.cov b hb hlo hhi
