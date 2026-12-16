-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065136
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:38.225569+00:00
-- url     : https://prove2.me/submissions/0c24ce3a-c0c2-40b5-b50c-dc6136bb87ed

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065136. Every even n in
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
  0x80becf0060b480e0080443f000434803474f69400500801ee300826480460203a0000e084bbe300004c80300807591004e7c80a808ad54001c08180bb0000cc8036080623b000b1080260810409004b648030093df400dc02114400740800a5700826c800a08002094976d080720259bc000e053fb000a808005cb61c880807c080565f003d088482675184019cbdad1c000e06bc50002e14b02c01ee082fa0500008881200845593000038801008ef3b1000018800208013ff003e6c801c081e99b00009c800c33ef6400a807041c001a080010f0151c080122c64dc00100992340060080002908000ef0d5565002c4eb8b4000408004fd03f81c80084adf44000a4946e8002c0801cb7015560803a0e997c000808056330065548066021530001c080e0030001688012ce1084000ec229d8001c050be0007869e5b00050080810500e6f0962c,
  0x16285800322ab6ec0046080010f4f33c88116080080500773c8046081799f000b7081f40f85d8016c2fe53000120dc6a4000e092f2d5000010806a08000f166321c80ea07bca80032088078500001c801052cbb4002c0801c8b00160c8060095d64900001480e804191c000802cd1c007608000df0132608024080307d0085c8805a1a1da400867d8b08005a257474002e02a88801b8187e98018c08000c7080055101c481443223443c0030081a64003a14fb68005a0800f1704b83480305cec2c00241aca54006e769330003630ecfc005e0801b2300adb88024080076d7847a080200803bb7000aa0804e02dcd400705a1a04003608487cf0000d8804208005ad002ea480369532c800260800a131c862c801608001330800463024ab100061284b4004408001cf00b95480a20803f6704e1d880580800233ba0078848c080017b1c227082be,
  0x801aab002060805e0800de7001bcc80322bb50000183fc2b00030024770007013101004443ed73800d8044778004e09ae8b900000c80369009f000260c50bc00d002d14400021135a0000c090ff80028089e20d0000488020083eb800120846d3b00007c8028080047f00354c800204a1400024080296f00836880f40800061080010729e29101220801ba7008be4810829870c01aa6b88f8001e1791bc005408079ab000d64814a0800d81015d9080b4080a83700033880040801edd02c280804298388c0002080016f015658803c080ceed003980805a08001bb0a9cf4804629e14000a2080017508002cf03935500aa05781800ee08040db0005dc80180c5b14003c0803c6b00075c80240801a930fdfd48012269cb800a20800eb7046d34815e080052f034c88827608039bf00a94c800403ec7c00360800b150064688036314e1400664396e00024,
  0x800cfb00136c80660802a97008c0081d80daa90003e0847d0500004c803608029bf014ee880100801d210035b880860822481000e6c806a081032b003ee880143031c0002e0470f400483b87f40044080059901237c808208000131910b8803009681a5000018805008026650008c8806a08031b1022644801ebdc288010a73c8dc00a80ec77c032208069bb0150908050080076d01027082bc08021351412e880c81000017a2dbb880ca080006b02c4e4805c08005bf012b8c801c3826a4000c02fbec001420622400060806f53001e288028080031300a758802c391d50009608006790039ec8004022914010e1e77a00020080025708005570069a100704b9a80002a0e92d400bc080008303f17c801208012b9196f90800a0806a75001dc48072027a0800da0804f8100b42c810c080013300c684823027be9c0072080685d00960880040805a2f002e80800e0d6e14005805cae4004a,
  0x18a37c00280802a5f00951c80180401f40038080118d44a0bc800408009eb0069e480200800161039c8c801008a2fa700003c80b61fddb80094080006d344e5081220817245000dfc83dc0278f400062e89a8004e081c5e900194480060b262000ea07c134007e080116f047670800c0813f19000348800e01a5dc005a0814d410000f88018075f88001e171dac00240800761002e3c805a080051701c64081ea0800a8b18308480448218dc002818705c0038089f91900001c82aa2eb5d0040e0801181017d0c8056102b68003c0807a27016390800a58b48c005a15f4380030081032100022880140802beb000740804602cf64008a0800b230a73a0802c07e628000611b37c003c0800aed033b6c80d208063ef0038e0808e080263b07d21480c808018e500137c80a808001b13939ec80400800ef94e2b5c8038105824009608570d700020881540800ce301cb6081ca,
  0xbb730000a0853e730001bc804408000d308001a301b72500ee080125f467ce880145b9c90004c080139300187880f005227800140800329004af0801c08ff28011616d1a40160080467b00afec858401dcd40024125c14003012935c001808ae2c002e08004433663908032080cab5000a1c8040c0adac006608000ad062b80806c089be750000d88012055a64004e08009e3001d288024080022306d3e080540db6d800920828af300012480360852721000128804008068090005b88026080022d01453c801208068ef0007d88054080413f0008f0808e08027a7005a9c803007116c003808012470aec1486fa6d89f0006e1ef2b400120800949007070801208000df15e924802801a70c009627ef700030080326b0024f0801825b6c0006e1b7eec007811ecb4012408bc4e5000024801a1f3268000403ec700008021da000f0080022d00e9808042,
  0x802dd30ad7e880540803cdd036d4080040816381000288803e0800c251077ec805a220378001008bb01f000078800808002a5b89cb88028080007f08002e703f3a900200e26a8003a08057af020cf4805a080438d0019e080a4105e68004e08341e900008c842618a43003ea01e1c40004070d1c0048080078b0380f48014080532300607c80480820b4b000094800a080335f00067880380a99597000008800408410150000c080080800b5141951080580408000104080b4170024c8803c0806065008c8080040801a87019518803c535b00003c08496f30000a8808408052730154808036177d74000c080183500f21c80320807d77000a788078649d08000c10ae30001c080062314d048801208002cf0330e480200801ec10e450c804008233ab00068480300808ab3009bac801440e95c000a4857180038080821f0001e880160801a1706c804800e080038f03a3a08004303b28001e082147f000cb4805496a02c0032,
  0x950d08009408004070b96a082c60800049148c5480540800be90cfdf480660e2160006a0bb22400120802c09004548801a3c953c004608027b900082880084d80e8003c0242600006086d8c003c08176f5001274801e094e200082084d69500008480424cb408000623229c0050290e6404fe08011e7023470800a0800a1300f66c803e4ca8600046220bb400120ee950002c6f4948000c1bd900002e08000a308001df14696500720803d910093c080aa080637d00f30480460800d2b027720801a08010bb00f08c804608006fd010fe080b603bec400e407c04c0078080276d0076ac80840214ac019608066c50012a8805a6240b4001aa48ca0001c08066cd0002e880320850fb100004c80dc063474008a080034701597881ee7e3cbc0292093d3800c008211030004c8802408000b302e950800c61f5780042080139f0a53b48056,
  0x4397900046080153d154c74807e15d548000c08043f90276f0801e080006108002d70250450050548314000408131710008dc8014088ed0300002c80180edc04001601f9c800480747a8000814c87800be08475ab0001a4802a21e4480030322968003e0804de102606c80580f25bc000c05352c002a0503a0017ca03738000a0801709000a74828a0801a031222008060087239d000140803a119e2c00020826b8005e08012cd008814800e0801a35007010802808004c7041220811a08103cd00074483fc08000594b13ec800e43e7d8001e0728b400a808003e5010624800a080025702b7e8800208e351900001c80180802eeb0815a4805a0801ee300275080900800985011ed0800c08fdc80022d0683c000608000953781688008080338308c7b88030354b9800ac085460700018080423001a4003608009d920295080020dbdb400120801aad0bc7b88030,
  0xbd37140006080061704bb58811008c54fb000028801e0d9fe4000a041028004414b850005214193c00302d2484001805186400380805b4b008b348006080dd690011208030300a40006c0758780052080a65d0005ac805c48b24c012c0213d4005e08001cd220cf8801422ac50003408370b5000078800e080658d007dfc814a0803749003b788076080289700350480a83087fc002a0801dd7093d6880120b3ed4006c08001195ffc7c800e080c8290001f082620805b1f0008c4808c0cd061700000482440801fa500117c801e080296f0dcad08134080230b003958806c080067f0034f0801808010850011008006080baa10003ec803408007ed001eb4808a01be88002005d2c8000a080021d01fa04806c3c375c00980800c95014c6c800a080009d08000fb1b019900262ec6ac004cb6a09c00a4080228503103c81000825fcf000b3483f2085cc09000128838e0525cc0026,
  0x8022ed0664e0801208018070045e4802a0800bb71e0e888002080cbb900551c800c080a2af00ea64805a052d38002809adbcb000018800e01f3e4000608000e508003c701ade1002e09bf6400c0080037308004a3005b150074080a56d00032c80221734480006067ac400f20397880028101c8800308fa34800cc08018550407a0807e08000fb02948480e6080b683005f488112050a8400ce080cf6d0019b880d608022390068ac80660823b2d000120829a080148d10bc24822408022210269a48034086cb7100003c8138027c3c00d40c476c002e080a34900d18880c2791e34002248ce40004808001a5010770800e082422d00038c8024080015104e41c80520800ce3038d488008824a880054047f500022080040900a77c802c0800cfb0099c4815c08001a30088cc807608044450009f0813a01e19c011425efd40196080020b50ffe883f01574e8001a02aab4000a08002dd2e79408036,
  0x8000c501608c801a080122b009d58804030d5d8003254b8cc019e0840f9900003880ac79aa90000208030910019f4805a03e258003c0b71c0002408001fd02ef288034080144d21f1b0805406bcb800540462c000fc080332f003f488032080436900701c80221511a00044a7bd08000a0801f9711684480660646f80114080055704623080e61db3ac010210fb4001f00800a6119ce60818ed4c7ac004c34773c007405e48c004c08008dd08fafc803c212334005c080021d0098b4807e08980c9000080809c2d5b58004c08000fbb6193080b6027d9c00880863857000054806808a5dd500005c8034080016f08001af03b3dd011c42d0dc002206fa80005c0802e01061fb8802e08003f51a043c802a353b6800084fb668000a080015129f8748002223ed000de0800ce301a2948046134268063e0801cf900122c80f6029b400070,
  0x80bd8f0046148002103660004e080227f00c29c808a15b51000fa0804b3b000b9483fc08232c70000fc81da08bb17d000030801e0801ead00323480ba0812491000720801e073d4c000e3b6fa800280800e270020e880080803599014258801e1253a4000a08002f9525738806808111b30052b8802406860000661ec70c003c056f44001e08002ef010480801202795c002a03591800340892ec900006082de081689d0014fc84f8126344001201d0300010080032b027930801808010e734c08080e00848425000040802808022e10383d080060810b13000534800c0802527000b7c80c205fc7800d0809bf800302d1c98000e08000fb2d697480604877a40018080045505ec9480100800b99064adc808008010930f79e48010080035500498c80501847a4005808044650026dc801e080025100b7f08182080a0b5005f6c806019edac02c2425ce801b0255a380156,
  0x85c3b30000d080d208363f100077c8084082c7190001c4801c08001cd00b2bc805a08028d5003be881a0080048b00650881180800509078a68800c01c110006808009494ce52080540280d800e2654dbc014463488400f2080300d0598a882320816b7d000264818c0858d6f0001448024a313c400aa7d61b0004e38dbfc000a0813b6d000c008012357a140008c0a7b400060800b11252f40802408000e305705880180800d7902e6288040080f87b004188803208037a903f85c84e41c7424000e08007db007d80801801f5d0000a4bf1d400140817c5d0005fc80880804243000edc8024080085f045c548044042574001e8f93d8003c01ad80009a04058400500801ab90011a4802e080023900cf90806803928000d00803c4f000d2081b208000a76bb7bc800405e224002c6b0da4002802bd64000808cf14009004f6fc00580823fdb0002dc80e4,
  0x802911046af4802c08007db0053cc804c08007d31e4a34806e050c50043608012310a05fc844007fae400040800fa10018b48026080af090001708016080006d1381bc809008011a718ec9480c24bf34000a808008dd60de70800c0800ddb017f088010034ab8003608011d715fef4801e0800abd039bd0801a033a1c002a08574cf0001188004080625f00df808060080034784f6c080080481f00078070640000a088f27f000054802a08000493f9648806208001072351ec801ea9eb0800e808c823100007880200806869018d78803a89fd3c0294035cdc01760514400060080016702f80081fc37117800a2539ae4002c0801a350029fc821a08006491455a8812e84a6c400400a2ffc000603ebb00006171b64004408003370aa14c801e08005ab989380801e340e64008208003a137944080380a1050001c08000834291c880206bcb880046072a8c009e,
  0x800101739b2880364df744004e621170009c0801357011f388054082e093000070801c080c72d0009d880140802203042310807c08005b3081c788024080cf370002d0806e08211c100076c804e08001cf2fef2880105630b8004a08000a702b52c801608013f90061f8805c080ba0d0035808030080184d001ae0804e058e4c00061598d8001c068dc00038c8ee100072080100f05aa848016080295d010140804208f7b400543731ac00560507f8015408001fd4c5cc080480899d0019208ff6f100005481f857d56c00e699905004e401bdc8000c0197700020080152b0047508030209d50004208261df0003a48052080d6bd000348800c08032ed0128708008080123733c700806c0e0ba80034080032b008ac08002080062320758c806408011ab005ea4801e6056e800080800a8b0060b8801c080023b06a830802005c710000c2a7b98004c85b1800132,
  0x4b924006c08001fd09cd44806807c1bc004601c248009c08009d901fbc0800c0800f4762d2e880a2080052f0265a480e408002514fffec817a08003ad0addd8807a08000710484cc81260806c77002f3882b208220670000c482b8080055d09a1148040080042d003f9c801a0b8f60002a080836f0008cc801e0803afd0023b0803a4b945c00300806be1000414800632dbd0001a5847c400482626b400c42a1314002c226c0c0082080ee21000108802a33ce4c00f62a7e4800d45ed6e00030080276b001900801c0b51e8002a08048f70008ac804e08008db6b0dd880f6080881f00231c807202c47800ea08372c500006c803208192a7001b7080c49ac818008408002ef1b4a4084ce080012502097c807808009f74318a4800e032648005a08000a308002b3133ed5004202882000a2082918300016c801e080162501f420801008004e112f540808611159c0028080043f0055bc8026,
  0x8188c50017a081fa0800c2593d5bc82bc0822145000fe4800c080019908001f701bc9d0014080098902c61480ac08221ef000174803c3001440020092d1db0000448096081adeb0002d8801c0803749009300803c13ba9800ce080862f0018d483a8082aa57000184801208000890f6508803a0812d1900012c80b608142b10003f8803a08002a1006c84808c08000fb0b534c8004081f0a30018fc8018b6fa9c004208feb0004e08d5d4b00006c80380811f6f0002cc811808018c7002fdc802a1647c000263832240022310170005a0728340030134c64000e633e000096086e09f00007c8012037ed000760da37c001e0804d83000ca88176080609d0014e483ac1aaa14004e0feb380084120ae0017c08004550623c880640800757793320801a02b0ac005a0800607002788806c3895600022094632700000c80e608026f5002e70801e080007f08003fb036035000c054a7c006c080059f003c7c801c,
  0x8032590006408064080059901baf8800227da5c000c08002bd08003fb01b9c5000a0800955053d78821c080033700d7108140080025f080051500c9710112080ca09001d04802a027678003c4336e0005a08032b7000a8c803e0812715000d10801008005a70074d0801e086b5c001a0801f1b004fa080d80800e09002d50802a36ccf4008a0203c8000a07e6e400620813873001ff080480800859005d20836608152a50000dc829e0801381053ef8803c055320006816ef500022080340101b4ec80500df60c00100809c7f0001bc80a8020bec0050091b8e9000044801e023b600042080158f1bfb2480a20800a9f00e4e8801608028bb003ec4801a03db98017e265e6c00026a11f8000c048ca0000a02c6c4002c0825c39000194804808009ef025e7c80341f178400020cb1b8001c080279b027c00800c08027b3001de8802c0804f19001c30802e08019b118861c805408001150162cc8036,
  0x8013370e02148084649284001a029b5800dc080007f12129080bc0800da30132f8802e0800e87014a9c802c05fa4c00480a33540022080135d28d130806008002f50b24d0804e9a82dc0002085fc5700023080540650c8004c0802351003570800e0d51ac004c02457c00a2080062f0295c8804403a57003b80fbe20012043ab2002840803b4505e978824a080130d152dcc80540ed8c4000e1757800088171f30000e0287fc0018080090700b1748016a0ab0800540805bfd001170805a080224b000f9c802c0b8ae4000a05f3d000200d8cb0000a08004cd025824802c080033bb462a4803c2e9364006a080020b009b88800e76af2c0066026c500084080028104b8d880ca080d397002a9c801a0804be900118080d008015d7073f208014022bf80160080006508000710caff90030080cedd0005b881a4035c70010458c9480084,
  0x1b0b400860359680084bc61e0024a08003371a26ec80865ebec000880813607000ff081160807759000f4c80fc08056d501462c835e08020690008108002cea51400045b3df400320801d5302dd608048080026b55ae10803ace06f4000c56688c00e408023d5000ef480180800a7f008784808c633e9c0076535638018e08002336f8b9480c43511a401289441ac000a01a04000900800d0f090360801a01d59c003008001a3080085900bb7d0070034a94014c709bdc0096080d925000e0881000801885000c7880aa0802a5501132c802a080036d3613c080580303300104cce798016c080aa350001508050316bb0000a0800d8704113c805a080e33b0015d8801a2efda4002208001cd0468f0804e080ca0700111c80180aad03100000c801a080048b00415080940252780020175778046e0812247001954822e0800f4f12a670803c2dede8000a,
  0x800b4711d8ac80320800199c4925880220800dab0083348032080a6c100062080c60800c310ed0f4815c05e5ec02d4092881900000c81fa080013d08001610148c100400806db70006c08060027d800002080c3250069f4804201a768000a756b1c0078080305b009f84800c080086900a104805a273fa8010e080650b0004ec82240820825000a24801008030e500615c8026088d0800a667572c00140b9e957000004801801e4dc00100805efd01e2c4806e08004a300cf28805e08006cd004ddc80320800f4706962880fc17d0a00292080326300090c810225645800f8081ce8011ec866dc0038081a993000104800c2ca4f4005808001e79f153c808a080002fbb2c00c1e208111fd0005b480346e520c0044080775f0006a48028022bb40014080067904bb2c807c080536301e4a4803c346fa40116556708001c0800035080006114370100440682a800106ae7c8003c0e1c600036,
  0x80163d00c3e4801e080003b0f3e40809e15fe8c008208008ad0dae80803c08000e30630d880a44b7b40004c08001b1054ee880d421f580007e080f373000c648010080050308007c9004d7d00123506400062080841100024480b808008c30019a4804a0826a3500006880a209efa8100001480160800151015fd880240800649008940809808082f9000cd0801c165e8800e69c0a6401120801e710008b880c6080985100f29480d20dd748003e080cc1d005b24800a080684d020718834402192000be081d80100015c81320800f4d042b40802608f92fb00002c8030509ac4000a08001df1a7480804408008e946cc48808201fd7c007405126c00940805a0100063c805a0800067080061f0412b1001403fa28001e08000f1080018d077a2d002a08182930003b8803c8c890000f40801a510021a881b201c20400c006c404001842c25c0028080011b3634bc8006080a3d50004f880500803901005d2880120a685c001c,
  0x54a78c002401e9bc0030080ce7b0003148096080ebb7001330800608011c30f5254800c0c704c002a080035b07bf08802e08001a5188e8c80d231a83803600812bd5002f8880c808002a503f11882bc08018eb06e01080428b5e7c0038132d7c006c03cb6c003008023ad072d6c800c08212b3000afc801c3e720400c60800d1f005e98804a080069d00a10c8066082216b00041880a0080a2070005b8801a085e5c50001cc802208021730cb790806e2ae1a40018084155100019480a20800049200800801808016070b4ef0800a0e8cbc000608004a9005eb0815cd6b6d800360334ec001a0804d590195688066035c3c01420844f3b0000a884e8065848002a08001150e0344803c02722c005459884c00d208005fb0025a08046080055102dc0c804439f4c4001608282e500042080240800bfb01033880de080089b01a3dc804e0800a7f09b640802608009710ca4ec80040800fd900123c8078,
  0x87c3e70000bc803ccf9974002815858c01f40a4864030a08001fd0f96f0801e08006cd0103ec8018039fb40036080095f0087d880060f312c0014080300d060a6c806a54e250001236399c00ce01cc9000401cd190000e0800a97011f54800abead600024035b98000608079f301812c804208001f7319188802639fb6c00100a40e9900000c800608001b75c8f50802c080110505d26880300bf9f8006409f21000380800047041ea080064fc97c00900802f0900239c8060089c1690000c480d601b3d800060979aef00000c8180080056502a8c4830e065fe0003c0810e4d0052588202926f4c00e403f9fc00021ba89800ae08083dd000484801601ca7000120833be700014480681f6964001c5b3434007a08129e300197080820808d5f00042c80c6362220004402b34800160800067087834802008007c9074aec8114,
  0x80021d018bd480100802b6902f9c480240801e40014080760f00027480a6042a680036080024100f0fc801e08008f5002f408038080008908000bf0adc51008208013df2173d4801402047c00180800371023aa48028080b915000b6480680802bbd04093c80462b912804b60801e2b0592d484145d8334002a186960009816f1f0002a0306d4001c05d324003e08001674b49888030083f46f000098801c081ea390002d080480800101161d0080020818739000f74804e08055e7027c20800c019a080006049b4c003a08003d7003c1880b408001373b1720802a08001993bde048008b7e524000c35438c0072081242d00350080220811d35001b9c800e1ae4e000100808891000480805a080017b0c417c803eb44d300016080238f000a7480380ffdf4008407718c00460a21200050080007f52828080d208059e300238c8096080cf6100019080be0800b15028bcc81d608005810864e8802a,
  0x8160570000b88028463218005408002e7061f2081e0b6e1a000240800b93004818803207b77c007e164d8800d00a1f28000e08009f70b483c80fc7eeaac03e218660000d40802527000ed880220800463024744802c0800b29004184807244d4a8000c0d024000420802683061b348016ca22100080518e7000e8080033b19c74080500806f110048e080120806da50002bc8004a704240024885c84001e0800a9f004830800e0800e21150bb4803601da58005408012b5007240800c0800377007bc880dc08b4d000300516f0000c0801b2300b9e88012080016f088074811a080121d00a4a0802c080037303d058818a16ccec00b41d0ea4001a080041b0f06c886ba02b2dc00280800047080017b12870d00300803c89000774802408031ed008cc48056580000271b54cc0400800dc9010f80800626d5f40026081d9f50015c8800c0808acd0013108034d4f4780032,
  0xa41a000220802351001cbc80561e7a30008e080094d99cc0c801208020b9030b108350080055d2fc35080160725c40206080dcd500012881ba08000534d20ec82de0803cd105a0f8801c08005290080d08020080348b0704b080180714400066af6b94000406eae400120805705000af8801e08032ad086cdc800608011ab03d5008020087c649000140800c080025911d7b8801008002570f0dc88002080059f080079f00314d005a08005cb038450801c3a2eb8000e080794b00092c80ee428e200068083f1910000d081980996a0021008009eb047180800a042fcc017c71618c02ee0875cdf0001b8800451fd5000120811e4b00039c801208007e10e3f58800c0547b0001e31a82c00da0807621004c408022756dec002408006df00a884805c168bbc00306c8414000c080341b02225c8070080045d00735c803203bbc0001c08011d1002ec880420802a97000c24801e0268c80038,
  0x80006d04c04481e6083336b000288826c057700002e0802719000d5c804e08000830c2f28800c0801ddb00087080140806f85002d2880a20800a930c5e2484180800ddb03663c8062080011501dad0806ad792d4002c065a7400702031cc0008331b8c003c49fd84000608004cd586c7080580802597099e4080260763cc0012083cc3d0004d08010082482f00027080c6080314b00480c800208008ad009820804608011471d8cbc801a03f3e0004608001c10337d4808a03bf40001a08001b101d74c80122c6d680222137a64052c19bbf401ce100003b2f1c308008ab0560001c0807d53000258800c021db00044081468d00174880120217040024080667d022564802e0e448000480800bcf0e92b0802a0801aa7001c14800804097c003a01f9c8000808036cd000ec880240800e5d00b240804e0810e7f004cc480060a91f8005209b85c003c0ec874006e,
  0x1b526c00a801aa04001c01aed4007e08008dd028a5880140807fb5012640801c0254280066080043f14778c802c08014b704681c804808abe9900008c805806612c004208003fb106560808008000fb0132a0802e386d9c005a080020b05ad50807802e62000c8040f70003c08021f50200188022080564b01fdf481a00805d1700765480420a55fd70000108004080092b0044b88056081b425000344809a080010f020ad884ca0808f5900c2b4813c083b12b00003c80180800329017754801a076778008e080378d004fa4800808002cfda8fcc80400ebb0c0018080a0330025148090080253d000f24814c0800d7905861c800449fb6c005c080041b037244802a0814f570000d0800c08184c3000158801208d127f00001c803c080064100259c805208014d5002388803c08005b30051c0802605f47c00160804ac5010b78806217c914006c112de4005e1016d0005611dba400461cf638008a,
  0x18367400a03bda2c007208000c107c39880202fec4800761959cc0020273cc4008408055790010b480ee19c2d80020080206315e4f8800a08ce14f0000248012051bd0002a754d64000c08000c7d5d61480e6173d68006008004c100f5c88148059a4800860802735091e94809421eae400140800f4f046384801c0801ebb0669fc802a0800cb95be3c0807203c2ac01b60805a4d010650825a05a50c011208013ed12ee98816a036704000a08001c901a310800805162000183242b00082080540d001104805c6ac01c00360800133a0ddf8803c0800409049210807008000a3080011b4feb110012041d3c001808001a508006df00a41d00320683c800063b59b40106080052f5b0c20804a0800ed124028c802e0e367003140802b33006a7881000800d3f001ed881766e12e40106080046902f850808a080064d003024816a07b72800a8080a2130003c88036,
  0x7191001880f208000ea03dfc4009a0196c800540a239000e4080591b0133f8800202e474003c08001251a650c801c08002950165e4804a1955c00022516a740032a23ec8000a0801e010f1d1c80360817aa30000a8800c080023901a2808038080af5d000410804e104ac402a408218ab00057c82ea087187b0001188052020c1c00380801ecb00900480160800a8b0af1b880440477b0008e080042700378c8252913b90007e080132707de74800206c17000060800397041bb480040804553000a74805c0807a0f0001fc805a080201b00e170806c082159900008880ac08000590800287040fe1004e08001918086d4807e033378001a08005274b6d04801c5d183c001a02dc28003c0801d390045508078082922100008084d408072170051088036080079f0072f482be080020b0d7410800a08006530c15fc80020352b80012080d7c000a3000003bcb920808024afa00042,
  0x8026c301d1cc803203b93801cc092a58300003081560868dbf00011480c608008db00c85880144775f000644205580026203d34000c05c4ac0012080006708ea80801808011a50065f080040800f170284b8801a080103900cc8c800a060000003608072d700441c8038081991300029c80ee0800a630104b880f81a56a8017e08010930022bc804e080078b0030c081ac52bb480270081ba070005f88060035468002808032a701b768800c080001f124da0805003f340001c0800bb70d6548804806cb8800aa11411c0022405c6001d605f5ac00120818e9b000b50809410000115ffa78805404bfc0001e080017f051e34805a042570004a085dac3000094813c38487c00960800bf502197880ea0809a610001d48092080c5db0017e081080800287b569f08082080052700c54c807201fc680062141d4c00123f2ec00016080002f06e58c80a808096fd003564805a,
  0x89ee4001006687c00601e3f8400082c481400106b226c0008080091d95524c801607fb9000260806b9500038c825001df64020c080044300b7c4818ca3c3e400120806f79004e50808892d4e0004801b0300002080030108007570063dd004c08015bb0d57a4815808020290039a4815c7c089401a401bc4c0016080142f14f178801201d4fc0020080943f00047c800cd8059c000405b3bc001e09062c1000018802408018f5005490809c080016f036c18804a0500ec000a0813643000150803c02737800081d27d80028080c2ff001d58804e08479090000b4803e992b000012cb55340004080040f04dfac80720b02b000060a3e19900000c803008092f300500480060805dfd02a4c8803c08011ef016500802c08195df0010e8800c166730000a894aec01a408419630001ec80ba08000a357abc082d008012292cd8a082f0080078d0155c0800a,
  0x800397a74210804e09a6d4015004baec000e08007270d9b08801c08012c1021de080300801169000d80807455a19800765bba8c00320930f09000038801001b7c800fe080194504e2bc80100b8f140204080f8710000e482a842361c004608131e3001368801a092be4003c0800b9b0226b4800a35752800020800e170019fc80060803611003e38801602b05c0002034ec8008809adf9100001883a4080001d118c30800a3050ac00505eea840016a4ba7000780800175015c00803c08000df014658821808000e508003010436d900220b2794000249e19000961c427c005a0379d0003a97d25c004e08042850014a080140809d55000988805a0800185025544810c080004f19809c81b208001990348e880ee0800773035e44802c295b640006080189b018628805806a48800420800035083c64813e0f00d801bed9c144009a1866d80056,
  0xc23c7000fc0801d390b4d3880381526d800220985a17000024806e080059500a328802e081543f000564804a080131901260880185f0c48004c94e090001e0800a99059c34803808007d30a4eac80128281a0002a080031d01d1dc807c087e3d1000084801a6ac2a00082089a9e50000b4802a21349800de08005510036548158082572300056c801e161e60000cc00b98003a080d94500066c80f61d7d98002481a92000bc022b5800a2b7d43c001839c4040064423e4c00ec5c883400780805347005ce4812608004bd0a4198836ca1b940003a08021b5003eac800608059750294c0809008003df0481e08020080349100046080480777500028089280003008004490088e08012080011b012c9c80060838c8f00027080087d7e6000660809e6f0008a480040802593000b64804248a428007e2af1d401b00a38f1500000c80b0028acc002e,
  0x800259049fac80220d47f000080800fad0013c0801e0800a630a123c8012080046908005cf0042e1001c2585b800920838d9d0000ac8072084535f000160805e5969ac00d838db1c002a080003d080008907a7610012a46b14001e0800137080030102a781001a080217300169c801e0800a570966708030080059fd90eb0801608000df2cd87c80320351e00096080058105d93480120800f590102d080a83a6d80000a08000bf08004ff01334503e69153a00138088c201000050810205c374002e28c590001a037ba40046080005323b1d080080aea00004008099e50004808030320fa000c8082f4250007d08070080051b004f50800208b719300004480ae168a10012608329110000bc817e080003b08001990545e900a808003d7031ab88002027104000429234400180789fc0078080064910491c815008000a30320ac800608001912a336084a6023b3c001cb64abc000804fa9c004e0800d2b03b7708040,
  0x4acc0c001802eb5c00360806809006328818c76ad200568022890002c0bca08001c7a0d000098080009d08000a7314f31000a08117a9003f3c80380800a7b0066f48018080224f03259c802408007b5001f9c828209bf500004119328001a08003a91ea834800469bf34002c05efb4005202f670000cc1a6280020b410a8004cd8b3a00048411e10001a080808f00f52c806a080615b009198804e24c98400300804337000474802608001f704e140800c8219c800220866151000204806c0bc1fc007ac82d9800640800097049e90801a036f4c001e111b60004608071f5000834803c297444001896411c00ba0869809000078814a18441c0008049274002e080047f011748806c08010bb002be086a208002f9004fec8008080800b001ce4801e08030fd02b4f0808408000650323488048970a08000a1b70440008,
  0x58223802a653a424007602c1f000180801feb011520801408001eb08002ef03d6490004080013902e9b0801a08001c902abb48006b511700016083d5d9000054802a08015c1272cd0803003bd9000d8020e200036080035568592c809e080022d009e98802203eab400060e01780014cd03c000481531d00028080076100ac20800c0803b030018a880e402a480006e06df7c001608000b308001b7065629003c080004703e70080720800e8f0013a48068080005908000e502851d02ce080065536867083860837d8f0002a48046080116315e628801a0809aff0016fc80100802b9900123c80360fc9a80078080277301873880980870f43000028801608017b30257dc802479d8d4002c9870ac005a08010c1004fa88030080052986cc4880943035d0000e059cec00a6100003dbdb298800e08381c0034b1618c001208d11d10000608168b15610001208018d106a824801816563c0074,
  0x802e8506fe088012a233c4003a2a7bf0005a080304002a09354c30000188008081f59b001568803c0801ce104a240808205ea4c0002080b07d003038803c0801f850028c0800c0801511052928800a0800239080025103b005001208003f5810570804808175f30001208042588b94003208018491d2bf880120803fc00d2080413b00635081360803c01058cd480a40aeebc020408000830f78bc806a0800dc7150de081b80801ec7155e90803c026bb800365658bc005a0835e6f0001d8806a109c8c02f408000c729b134801e32316000f8080553d003f10802e080107b0075cc8038082282f00008c800c080ba4100581c803a0cc7680012080121d076ca4805a15fa80004a1186ac00dc0808baf0046bc8092080684d0030d080240816d29001fa8801008018d9001ab8800e058294001208001c901dbe8804808021410070e8807c2560e0006e08b119100001c81ce08004450e41d880ea0a7edc0366,
  0x800139080022d0c22b100900801ff30e00d0824608025bd00288c800e26a578007c30000036a111080182f0520011401e3d8001a080183700b494801008147b30000b480120800aed00c60080141ab478001008000491186c8804201979400c026eb3c00620800ed1206e30801268b37c000608065b90214408012080042d16acb48060080035f0615ac83f602acd0009408016f91df9e8805c0801169002ab082a029951001d253b164003208084130061a88058bba77800560802b33003db4800a4be7780036080076101b3548006080014b010260804e22ffa400a2a60b000030080358d022c2080f00609c00002050cb4004208002e7004e98801e080293f0007e4801e080247901e140801e0802287001e8c803a02f91002820801f0d00eed485f4c24054005608075e50159288016b50a4c00021711b80012046fc40024080b0e1007d0c801e49df20009c,
  0x80850d00ddd8803608001c9034e14800a080035f0800851005ad9002008016331855d8802a10e4ac01320802c0900085080340800137b6b818804808007cf002cb88008044138003408001a34a5aa0800c08b69800ce08000b525f094823a08000a304d1e881d80804d650033a88026080128f168cbc8016652770001a03151c004c8268fc00127a02e0003e0800e09003e2c809426e1040006082ca950007b0805c0800a571468d880700290e801ec7a538002123ccc2c00a80801d5300a5ec80a6446340006608172b7001374804e08004bd20c568810a0806d270023a4825632a288001408b2d0001e080098501658c802a79966000043444a8001e080dbb9007c2c800e0800db700c380803c0809e950061e88006283e14000a84cb88007e0891e4007e085c9470002d0807808113bd000f0080e6080b17f00035c814e1a1a38000e206bcc01ec080147508a05c818a,
  0x8062a5009398801e08284ef000bec81860801357003ef0806a080a40f00027c8276080033700ff9080180bf0a0006605a93c002408006f118f2f481b20800c5f09a738807e1a4a64000a080570101c9f8802008019a9005a58800a96b97c010a080051b0800617002ef10160080001d0e673080aa08001eb00f244815422bd5c00aa08362750000a0812c5b56f8001e18eb4c002a1769f80010080227f001b78802408008415a7a70808008738710000d0801c0800d3f019ed880201de4d8001608001c1cf393c8014080008b080045501e9d50064080135d0035f48018080bedb0002f4807408001cf013d3c8166c808c800843e1bd0018603498c02eeb0bf38000608123eb00012c813408004ff080071300337500180801645041be4803c2002fc001e062590000a08041ef00a704805008509530000ac80062490d000343fa098001e08001f3015054822408435d90001c48036c503a8008a03064c00ae,
  0x81f6ff0012e8816608004cf0572dc803eb5fa9000a201f0ac01b008176ad0000f4808208011801040df6a0008808004d508006850033910008080005308002332aa9c10022023d54001201e7f8003c89dd20008c02406800b208060650082a4802a15225001f808dd1d3000060801408008dd00506880180bedc8002e0d21d4008a080018d193b788038080009d0c3bd882684884a8024008017bf041118803208055f3001d7480c0080170f06e204802a0813559003c208166080164f000ad48006343128003808088fd005a0880060806593001dec80543396ac00125c03c0009c19ec28024495c580000e080dbeb00582480164be688003807c8f800280dd1a8009e085fe99000094802a0806641012c28803c08041ab01469080480804fb7000d60803aabe33400680686bc007653ed10004402ce48002a01cc1c0016080013308d5888008,
  0xc368c1000004802408006cd0834d480c408055b70047f48030131e1400181779b4000689c988003e080115f001e64802a0b61103000008800a01c284001e08173d50009488066080357d0078e480a408037a301c4d481060801609019758816a02906c007e0801e4f019918808208000b30d503c800208002230318d08012473384000408006a307c40482dc139bfc02a6040080012e04f07c00b208002510197408048080406700bb50800e056e4c00ae0a079970000088060559208002e080ea71000e6480080de8440060561bec011878e3040086038ed000ee19f794000e080c8ef0008a88024081ec9b001810800408009eb00d1b8802403fc0000360800ed500233481148b7e8c02000800b15004b5c82400800c9502471c8070a7b3a4000c0829ac10000fc80b40801dd70af59c80080800b93003584805e0803cf7010d4080502bb860001c3513180008,
  0x83eb50000a05e4f40006b72850007208004ff010d648036043aa000b0ceb240039a080067f00a1f480f808001990a61b4802e08004eb13c740806c6fb178005a12ccfc000cbe436400080899a0f00002c801008002831fe4bc803c0800d3d0017c4801408005e701067c803cc47ec40072080163900481080280800043080006b2c63a100c0068ca002cc05b9280022080281300a434802c0882bc00400792e40002030838004650f6640008030884003a0801b6509d698802c0800d85702a00802808f282b0000308054051df80036417b1c001208014590adb38803e0801933000d1c80420bd4d801da1c4f14024a0800907003ff0805c081df990002a8804e04fe7c004202e4f8007208089ff00ddfc804602db58026602cfa401ce0800a4905c7808040053d00004808007db14d1b0803c0849dd7000078802a02c6ac0038,
  0x8016250023f880be03b4b40002087f88500002880ae0deb2c009001dc0c00e808009d90043bc803008013370aad5480aa0800ae500ea2880222bd0c40170460c94019c0801a050080948378080052701485c80aa3ce99800041e78600018080008b022350801e080051104c9bc80480809efb000564805010d4d4001805bfe40090053644000a083247d0003608024080013d08002a100c1c9002c086389b000080800c0751e8001c0bc370000608ccd27000024805a08002b3080074f0092d100da7177ac02560bc610007a0800e210016f4824c0806b2d00305c81a409fc7c003a26d078001808001d308d0d88066080bd0d00726c800608008e90317408012080018d0edb4c803c0800251005fc4809608150a70022c88020080142f000fc8803a1248e4005a080cb590007b08006b8fc5c00260802069002098806008001250800355025c590046080130d02124c802a149178000812d2b8003c,
  0x8fcdf4001002c31c00f008007d301f2848048db9744002a0866fd7000210801a0802ff50019dc8442105e2800fe04c2ec0028082edd1000054801e0747f00008080110b1cdc00802a083256300007c8076080f0e3000e40805608003b9005cfc80540842821000074804208e9a47000038802802b5d8003eb22c940028080cb3b000744800ed7443000360828c8b000674806420562c00c826d9340052075378005c0811d35001d3081b4080075111e938800e0c398c000a0806ac1000c4880800800b23015518801608010c90011c48066080f8cb00060080c82f44d003c605d7b402440800445006c84804415a2f4004c0806b4100048c8012080031d00dfc8801e412efc002408031db04caac808c08e3e400d80afdcc009c190a3c019e0802f7d01068880280211c8001e3e0fc4002c0817deb00016c804c080024100a4f4802408060230149c48026,
  0x80044529eb4080188503d000460801597007f74802615d7a8001c080010f08001b70124810048b32530003e0800a57052244802e67efa800020859ee700003482ee14bcb8000a08024fb0031bc800c020dcc0060080392900b43c80e4475c2c00200ca364003a0fc2d0010408098bf00024880703ac938000c2eef30005008000a322771080280800f0b0674a08012377094001e080081528a2808018080058f0091b08072080250100186c80322a96e800780800dd300203883d608594400e60801f910f8a2080120800f5b03944c800a6e7a9800320f950c00160804fa5038658806808134bf003628802208000651259f4801e1e6678003eb6e75c001c030ce4006805089c00be67e408018808004b108006230086a902e21a3b3400162a6e88001208040b701038c8014058cc4002e267060002cdaba68001608002f90519cc8014,
  0x605948010201e7fc001c4c78a4001e41f640001e079eb4000c7a47bc003896674c00e862b614001802304c001a08005e70c1868802a5912d4001208003cb0340d0801808a65230000e080367d85c4002a0800301294820803031480000fc62bb2802440802bbd03f4808332080064d06ffec8036bdb590006408030230095588138090690d00001881dc46e4c0004008001e701b3c0801208951400b45951ac00203e4bcc004605a5e80032333d040018080015d04e98c800a08005ab064a40801a0da074005410cbd40034080001f91026c800e4695a000885b0b300020084384d0000708082590a0c00f85db7f400b8080103d007e6c806206333800a6080006502b35c80740f2174006a0b50e0008448c978036e6754e403480800e1d001e1480760805e85011a008020,
  0x80178d1fc380806e08001c9008e0480d0044cc400ba0509d0018806748000122bea9c001e080015d023ba080220638f400440801a3500292c8054080033b00f3ec80408fc7cc00500802db5000ed4803c080078b002234804c0fa344001e081e22f001440804e3b04b400600280a4001805310c002a081aad3002160809e330efc01ce08063ef008b7880ae080355100048486607164d4001e080010f01b6708028080f5990005a080121bca1400980802acd00053c8064043fbc000c0802e9d03a8e4801208cb4a7000078801e01e99c00480365ac003c0df1f400563f5dc8002409d6900060086df390000508022080026b02724c804a080018d771e688028041f88001a0802d61033e54804c35ee54000e2cc78000400807673006300808c08001bb00e1b8813089f5c804bc0346b000e4080b8270003d880a20800b990c9b4c80e6,
  0xbd5afc002a06f1f8003c08030fd08796080480c1dd002c60802fab0007c48010045cb4005008010a5001844801008012cd2daac4800e92b2c801184c846800840801ba7183f30802008003f500da908006080142102c4ec80183bcdd4004c026a24001a05717801ae082270500060c80fe08257f5000a10802a080120d0031c480ea080016f080041902aa1901980800d2d0195f880e4081276d00019080646e20f8000c0813613002250806006357000b42bb4080104162e00004608273e30000848024102c9c00a802244c003c080319100561c805a0802b5502efb080aa0800355185fb48120080acbd002c9c808a08018d102a33880a608e53c015e08220df00020080d00f3f600012080546100a44c80140800407015be480340803aa5019b84808a0801e710007f8800c01bd80006608004e109606c801208024a102b0b0801e08009eb06395480203d7f24004208099850012708388,
  0x80051b005718803603bf1c00180ec0c4001e0800c2505f7f0802a040bfc001a08028d902bb388022080019908003fb02fb15002605ea780064080da8d0003f080b4080037113b3a8803e0802cad002054872c0802fed00501480460805437001158800e1365a4001204476800762d290400f008008dd2b7c948018057b64007e0620700014988348000c08004cf080064700449100a20821e2f000224801c0801ef700f0cc8048791f7c003008002ef01d36480300ac7c40032080b10500c1c080180800c110223f0801e4655d4005a2adc600004082169b0005e88006080055d081dec80366cc66000020811ae50001cc8036029170009cc4e5c8000a7942bc00122cfac000206b288000900807121001420803c035a58003008075d10003f8802e0808fc90010bc800c27a95c01340470e400d80270f401bcccfbd401b4080215b1434b48018,
  0x800295038914800442339c00260803079018758803a0801cc900c3b4805401cf4401b6080006508001cd0b4db1005c08125cb00050880300800b5d047e58801c0800925033540805c1e77f8001e080003505cc2c80ee1790d0001e366bf4004820928c001a080b7470001d0805a07927c01f8241a8c00a2219bf8000a0c1884003008033f1001704803e082b469000598801e0801e710937548054027e6c00180a2d94020e214338014c0dccd000fc049058000c08029a10014c0801c4af1a8003c0811a1d001230803c0c49380012c861e400782763fc003208000899cf220803a08008bf00492c84100800d0300ec7480f6023860012602a0f40144080048b005a04800a08001b1915e28805a48bc0400b6080170913c8c8804208157400220800a7b6183f0802c0488480018740cc8001e0801bc50a906c80282cb134002a,
  0x8278d7000a58803c083788b000080808e16d57400c6609c1800c8083779f0000b8806c080015d0a4bf0803009083cd00001080240b97c8004226c0b400166093d8000c081618f0003008026093f140078125bb40058bcfdcc003202b070001e08048ef000a3c8018080137b005b24803c01d88404de084b89b0000f0800e127f34006c080135d0022dc8064125e14000208007370de9108028168600001e080a0fd004314801a0805411002350801e02411c005859ea7c005a0800d1f2b9bf0800c0800c833a969880300809d5b00211880320c94fc00600c951f70000048004785f7c00560d7ba0002808001cf0143d080ba080085902090480ae080055100a980812603dd0402de0349e800240803bad001910800c0391e802920880e090000248048068a2400a208002b3021ae0804408001c928be7880640816361001770800e61e5240024,
  0x809a130011148004ba4bfc00020963e8000c06b140006609e144003aa97700001a024034001008006f1003d748024954a5c000208012290621e0800c0817533000188803619b58400600801d09004d9c809c080f56b0002e48048096205500001c800c0800a61068f84803a0617e8006e0cc87400300853d4d0000dc80f0080099b928de4858208025bd0087c88186080179b00b3ec800a242b3800180d2228006e3c39c4004008059e902d3b480240827c1f000d448042080065b0d10108012080009706dcd48066080d6870003c08002098b64009c74996c00360805da3000e688052056ab40018080112d005de4802a08112250004b0804e08002ef2f8dc4802008001910141f4800c03dc240058080019905b6448032082d1c900011880767c5e1c001a0e9578036408002a108003f10169810240080035b37bf0082464af9ac0012081198d000450800c07a5f80020,
  0x8013ed00281c80101dc0f4000c08641690000e48008c8ac94001c0801b3716f10480183182ac004408001df07c90c801e092974f0000288004080061f039e108054234648003808000fb11b078816e224df404140254b4016c0800dff0051fc829606a6d0003a080bde30001448006a2f630000808843ad000020801e0801bef05057c800a0800059152a9080121adbdc00140866bc900017c804614b6f8008408003ad00939080140800be11c66a88052033ef4001a081dee5000230803408013bb07a9e8804e0803e65003e1c80020aae0830000088046165f9c000c08058550002dc802608375c10006588010080aca9002898801a0da90c001e0800611077198847808658d50000d88414081275b001170801a03433400a20848a8700020880b40809ce3000190803a080882100fc0c80480407f4003608000e304134080060801e490015cc802c0800ed5003254801208008e905a0888012026ffc0018,
  0x8000650817ac800408091bb0034ec802a0800d13006f60808009102cd0000208006080187100301c800608050470033588018080006108002230507c900ae03845c00ba7e3ba8035e08000bf14ff64800e2e9d5000940825cf90004c8808c0800ceb001b50804cbb381800244cec9000c871f300000a080006d080068503957d00060d07a001980cebb000b6085c83100010480460800dcd014988803208020ed0510a4800a080070902db40802c04e5d80012080baaf00470c802a0800199039d7080400800755002730802c082a64f0009f880780803e0f00108880f67b766c000416224c01dc080a60300019c83180648340022c9dcf80018080285d0005e8807e080004f30e84480e00800053076954823a080064d0115488160179e68001208009fd4afbec802a080063d0a6770803608769c00723581a0001ab339d400220816a59002c588074080263f002d4080241990d8001c12b7c0001a,
  0x37c1c001608001911179a8801e0806b5f00243c80600801ec100414c80e005e0e400c4100fbc007e0800c250040f88026080018d08684c804205e258006608006b90028b480e808015b50058a484ca01d19800240800647aa174080960800cfb66ce7480400805d950005ac802008000435a7684802a79a380004c2ff0b8003603b0f40128522c9400160801567155400802a03060c003e08001f300c3d0806c020df8004e080167501304c80160800b11027270807a8e6d5c00060801345180470800416ee88001e080b54b0014c480aa080118d035fd88030a8ae68002a080448f0196ac808208009f5015240839c0800cc76987a881380800089080010d5666e9000e22588c001e038240000a03a31400060b41e00002889bec00520800e35001ea880b0080086900246880222aa10400c608033d301eb28829c47671000180bb1e000360802c390b342c803c,
  0x8001bb00c78c80260805435023b9080d6025d1c00127aa24001980800dff016cb0801408003b301ab58801608005b30434c480981d4e54004e095a500024080078b024ff8817e080663100378c8354080406700c53482cc2c20c40016080689f0003c08008b50cf0001805cc00003008017e916de60801815b690005e0800397024174802c05f26400340842989000114805488590c0074748904000a08000e504179080088ec3c0003a080607900d23c8014024f04001e08006cd004088803603f9dc00400800c5b03af1480d8080184d005f4c826c145fe4003c047ec400d20800d3d00d3a8800a086d553000174817c27dc6400362b9be0045a666bdc017a0873bad000078803c05a3c000301c1d60002008003a900a8208016080507700075c800c063384001a084bcd1000118801e0800d13004de4801e08007c90463708018080189d0bfd808006,
  0x8008530064ac80100800af30c4284802002aa3400a8080032b00993483ac080c953006b9481da95250000440800175031c48801c0800ac10099c0800edac4f400b408080210006ac80060810d93000730809457769800aa08005a700345480a22e8f1000160728f40042834fc0001808040450005d0804e0800655086b14806208068e1000530803408239800500ae4e8002a31f3640010081b67d0004a4800e0456b8001e0818ffd00086c805a08026cb0149c8804e0802f0b01142c816008016092cea9480c8081984f0003a4808a08012730020a8801e8d4744006c080120d25ec2c80400bca9c00140efa1400f69eb18001ce0208dc007601ec4800207d822804260800397060c8c80100806b2700450c8050a2ac7c000a080da230024d880063d266c000608015d726d18080485f8710002008007f70ebf9080820817ef90012cc8026204aa00082,
  0x3cee2c001e45df38001208004a901b1d480505567d4000c080080503f2a4802e0800409c180608060086ca00014080c7d500126880ae0800943002494808408017f3004f9c8454080002f1176fc808408000590af794800854d09c0054081449d001e2c808808006fb12399c802a0ba6a80186115a1c00140809f89000244802a3c04c000a0080299b03a80080240800b230033788036abbcdc009c37d244014c08010b1074504805a08000c701e4d8804006f8580014080dc3900526080540a277e5000008801608008690ce9dc804405abfc000c080a6c1000794804e0800d4f38357080280800d3d13be4081140801a7d00136880a83c4ae800aa11af5c0006027ab8002a3a717c007c7f0aac0104053a4c000402055c021208007db00bb78803c08f3f00178080078b246000805608003c70276dc800a080511700ec40808a9a4f04002a2dd188000e,
  0x803f3b030dd4801e91a9d0002608001bb2e19cc800a677370003208139db00049c800a08425bf0001688078080080f02aeb8803e0805f7b001f6c8052081c0010000a880a8225e5800bc0802543017d4080dc1f0338003c078c3001100802bf90aa8f0828c08b528f000018808c23fcc000424fd594011208001070707b88014155d7000b80800a7f002b8080020ad354002208de59b00001880860831c2100016481903471e4001e2f457000fe0801edd11dbb480a008028bd002574806c080028139d80c808608001c1022cf08010080f937001ef0802c0800cf101a67880281c59d803600399d8009818869800460800b93379c2c802008bc7dd00001c803c0224e4014208003010270f080448eeb98012008004ff01236883242013a000600801e0701f720c02208071330176ac8036059250001a05fbb40012080015d00ff88806a081397b001c8c80140604ac0004,
  0x43d9803dc08001a508868081d0081ba0f0000e0819808015910158f080f6080e2d90001e4802a05f69000460813d1d000474803c08001eb0ac29c800c293dcc0002157bd0009608001e7670fdc803a0809887000750803008044ad0004b080e09952d0003004261000100800ef9045f30805c5093a8000a08a9f0300003c804401984c000a0962e80024080161500daa0800608026cb09818480148c40c400160800af3032700804808001b116ca708006b8446c00ea081854d001650801e67220400780810ab7000144803ccf890400120a6a28003008005d57140a8803c01aa9001803102f00140a8d5d0006a0810aff000dd480ae037d40028a06f5e4018c2f5bac0202080b8d5002190804a08000df2a22e4800408012b503e4e480b0083460d00013c8006adb838003a1a6394005c152dd4001c026d24001208002930e8080802a,
  0x80049d003b388018d27d38001c080021d3d8cc0802008005b300458080725e7fbc00780805189005c14801008018eb02d4d4803c04d244006008001b17d3a0c8044282614004c3e88b4000608000e3080013702ccb9001408001cd620c00805e08006bb00ed3c805408004270613a4809208009d90275f880460bc2d4000e698bd000781861600018080120d49d57080a0080a94300027081704583f004c80801613084e00805802271000020800ffd39c6c480600220c4001c08207df0001bc802a08004eb47b800802a0aaafb100000c8012215fe8005a10000294828bc801e127ed80012080138b00219c80b408003fd074c7c805c164e3c004e14d14800420805f5d000e8c803c1b1064010203f5f801ae08012230085a4800c06dd34000608007e100d368806601dc1c009208020fb061fe8800c080022d02aad0809a0816d27002004801e3774c00024080011b080018d0223f90020,
  0x800f17122b188036046f8400581ac57400080818215000604813008008ad0893c4801810000434f4f04801a0805d9501bab880889214680044080146f003fd080520800d2b30f35480aeb79e7000084901c000ac8c4018002c1898b0000c07e6580072080012501024c80420828aa10007d08370021930011a08317fb00066c81dc080307903db5c8304080008b01c9bc800e161560002e08610eb00003c80023d0fc0005820ad5000120801b3b03411c805018539c00100801ecb0679ec801e0801537001e30802c02e3580054080332501bb50801064e87000961e5904002cbe4014000c63dda4001008003df005b2c808cb0b7ec000c0802dc7000bb48034080118d3206dc804225852800b61202e4008208000d3024c18816408007cf00ecc080de080170f1759e483820800043670f808254aa0158002e08002f9080059900a5b5000c08040310045fc809e,
  0x14ec74004a0ca270000c082e8cb00039882ac0e4a0001c801fbd000700a1d30002408000e5039018802adbcd74000c081a3d10001448026479f50001c07f3380014220130000403a8d8002608007bb4fcd24800412f6fc00780800d8100d2cc806c08002ab005dcc800c080002b131a6c80180800b57018cb4803c144444009c0800ae500543c8026134a2801ae08a3fc100006c801a18011800240801237074e308042069dac026a080be21001318856808015cd001c388014080028d038920800a080024102d5348012080041b0a7c888036087f63d00002480328689e800123f961c000a21a6e000080e3710000a0800eb1006234805008000650a891c801603de90005a0511d4000208022210046a8802e084b98500012c8014084a1130002e4809a08329ed000300809c0847957000168806e08016db00544c80be08004a3004a10801e15aa04006e,
  0x158964026c04d2dc00d6080044f08a8288390040e480036080dc9f000444803002c7fc000621ba300020bb06700028080007105f280808c08001010174f8801e23e18c001c080043f00cbf48090084dbdf00009c801a68b120001608010a3005c1c818801ca8c003aa76bb00044083bc330005988006080018d0a7f8c80d210a00800cc0820f7500016080e208eba0b00005480aa08005f3d37cf8800406b100003c0268f8007a081be7b0002e4800a080004f0afc808012bf6bbc02700802f4b0a859483540800c6101abec8164093f9400be0db510000206b194002e02c550002a084993100003c800869a55c0066c01c00000c0f35f800582b2078002a081fe4f0000e480aa7cecb001380800db7076fa080040801afb026ec8811001d7b8002236357c0006080001f0e05388062080065b07a61481da08084f7000a908016,
  0x14688c030e0812aff000280818007d38001960a9d94002a08011d1006f00803c05da6801640800e57003140804004a640015e0801c4f002e948066175c18000608089110040c480160800c9d001c8080065cd7740002080d4f900311080ee0800c114b03b48060080064947c844803811231c0004058cbc00140800fb3064c9c806a08009ef0032a080ae080280300726c80320962a5d000020805e08121a50008f480320800b9300b08080101466a0003803101000e40a0699f00000886a805f3c80052080c4eb000504800e08057b5015cf880240802eb100167080300267d0002a080091d02b234804c08006a19331a480660800751a1fc5880120805c2901593c804825373400300800107010f2c802a08002571ae8f0802a08002a102d36c80360882d33000030819a07b2cc0060080e84b00029c81080a05c4001608006555b5360805008002ab45754080220800617002fdc8006080031369e0108072,
  0x23fc8007208001f3029b84806cc1a41400ac1800cc00ae0801b73003b58801a4c65d4005a0801dd7067580801c0812c8f0000d88008092a68001ea55d3400400801115001944807219e5580038081006f00495880360366f400040b400c008a30a02001d075680000460823819000114818e01e71800462a684c0006080042714c4c08054624c18009e02f60c04720802d71021be880d4080040f1ef230801608000c13527f480300802add06651c80a8b7e3f4002408082310002dc8026080009d04d6e080280800151036e108014646b880042080aabf00286c800a0e4810000208086cf000fdc802a1efdd80012080006708000830264bd008e080037157e2f8802a1cd19c00060800b57025ff880aa3eaa940054083832d0000c4806c0800abd19629480880800edb014cdc800e0825d93000328807008001f3008508800e0472dc009608001010800137053331000a,
  0x809e510013388008080701f0002188034020df0004a039cbc0012238a38001203b074001e5fe808001808020e3080f38801e05749c0042097ab57000028802291d2a401b22e7b00009a082ab2d00006c805c0c96c400be01af5804409c9e080052080749b00036c8030080083300252c80080b60bc001e109708003007c8380114080738500644080589b74b00042087321300002480de08205000660a16dc016a024a30001801e98000de0800fd90010cc803c08066b500071c8082356448001408064210019a08012080d3b100055c802a08083d5006e78805e0805c47000b1c801e0802a8301f110800e0802e0700854c800c3157cc001c05e0a40006b2e798000e08011e7003cc4808208001393655c8803c180000b2494e08398089b9000a608463c900035482a2c627e00024080b993000f88803608000610a1d8c802a,
  0xb0efc8000c0e9c10001e26bdc40032082d8db0000b0802e0802eb100084c807e0c7638000e080015d032524822c0801357001b9c80369234a8008450b770005a080051700d67481b026418c01b608001a5080022300f0f1000801d6600082080cca7001854802a08020c30019c8802020b7f800340272a0008c55e3b80036137cec004250f10800062557c400341d12c4009808005b344978c801208008e10df7b0808a080153d02e66c805808169cf0001bc811a029fb800aa0800c910066bc804e081399f0001888018b344e80024027310006008016db004df080720c11d69000004808e08067130002d080cc080061f007578817c0a71e00130085150f0000c0801e6eda8c0002080006508000b3069a0100120b79a4002a081e4e5000b68801c08457870001b0805a0ba4d4027008001cf0588fc83ea1ee1d8001808033b900139880420856c230000848006,
  0x80586f001b248044c42c140028080052f0bef14803007b72c000208005b3043a0880040cec10006808008dd009e0080041a46a80006080064700402c802408011273f0204806e0800b99002758803001deb8000a73c23c00060803d9704fed8805a0800c73002b7480240805d55028e0c821216ef9802ee0823cf50002a480cc61bdac00d601b6a8014c08001251b1d508006080341300058c800a0800a7f00a410800c097fd05000018801e08071d10012b48042164aa800200818449000118802a01a80c037c280d4c000808003ad02a94480160803c29000f30802c3b0af800640803275003f908024090af8001e5593a400ec08003cb004cf483220885ba9000150803808047fb036e8080d809445410000108234b0b56800060801139002bc4801c0acaa9d00000c8012080008908003b9036601001408ced80016beff74005a0952f80032091e5c0024080d88f001a5c8052,
  0x81f907000084804208007ed00b9a0804808415310003f0801208001fd0793ec806c0802903000ad48060080141b00552c804481c41c003a2b4c880030080080510888880020801b31038414800c0802eeb079b14802808087350002648002505598000608067c10025e480a2269038001e0b3e04001c088936500003c80681a80cc01aa0800b231190e08516423be401f2080033504c450c01614a4a4000802443c003a156a200066181adc000808004c717b82c805a079910004648bae40024080a9fd0006e480061d9250005a0800ac195def48068089f71b00002c806c061c6400481a1944006a08000d3015450801207f4ac0018a900a400260208f00034128ef803bc489d30056e08011a5000d8c807402d1c400120827e950000e8802427104000400800cbb0d6a40802a31f56c004499256c000a04a670001e,
  0xe6114001c0800083229944800c01e7a4001a080222b14a298803c0801b6b0054a080a0080b9ef0011a0801e08005290078cc8006080082101a02880500800dcd001a0882e201c1e40312218cf0023e08004490a884c801a150a6000220209340044083443500071c800a080068510f680800e0871d0700002c804603f8e80006080050b4b6b1c804a732e3800dc079f80006008003b3cd974080140817cf300110880345dfe70001a0802273005a0480100800bf501272c80da0800cb300a7788030080360500737880ac1906b000080800d130984e08058079110005c080007102c8588022081d65d0003e480240807edf002184845e0cb47000d801df00001c080085f0422b880aa08004fd0053cc8034122c7c003c080353302b3bc80440801525056aec8082080051137f4e88024080008908000ad16b3c100421d19b40012156858000c07a400003608063c50166ec802a080044f0abcc080ae,
  0x80875b004594801204d878008a2dedc4002a080094f00a550801c080146b01a1d8801e0800a810164348020c7d15c00843ebeac00c0080022d0a5614819e0800959004a0881242e0b30028401f3b800f014c518027a08407f3000084803c02b5540060080830b0018e4800e0b8d00004808000ad07fd5080280508200036080150b015fb4801826ef2c00140800b5700d894805a0803e2f0483b88040069d68003859237800400802e93016a28804e08060cd005d84806e080085f03c8c0800c080144507ae2884c2080178d01c8048048058abc001081cc3c0018c2846400c608df57d000078801e5323d4000e080020b009ca080228b5324014c080004708001a348dd8502020813d9b000480804a0800277021e74800a08013bb005ef88090420ca8000c0800067080011b05aba1000e03886c00480800c61001f7c8040538a94017c140fa4001008cfdc0020,
  0x25c58400e40800b039cdf2c803208037ab01d5c08016b52ef400060bd0d8006e080070900b5f4800408018df002afc801e08425990004c880e008183a9001808802e0507b4004aa50ef800900800fe9002a38804c0800ae7007680804a06670404020803037000658801008070ab011928801a08004a90162ec800408016f700261c8018d6203c001e5804a0001876503000480807faf017760801483d6f8003c0800607364640800652ca7400280ca83c00fe085337b000238807e831e5400480803cc7006704811808028ed003c54806c080002b080005973e02500260a20c3d0000088046125b4402c0d9e36400ac24cb1c036c080628d00998480901b870c006e4db210001208018850013dc80a208000c101b3b8805a0334cc0022a0b7b0000608000e9043dac80080807879000544803a1d7360001408324710008988070103848001e3b53d40050,
  0x517904027c08015c10038a48052080890b0030d88014240200008801d4f0000e08284b900009480a2053f500004080f25f0001388020080035b0600b88058080041b00b8c8800c08a48000445c18a804da93ad3c01800808ff900ed7c802e080084101bcd880a8028b4800067a037c0024080024b00c15c8096080738d00025881a408005b301185080440803437069b98802e33836400140e6aac001208013d9017060801e080848b0003dc8052383640004a2279fc004c08008cb0088ec800e35f4c80010bd79f8004e95ae0400420d2468004a123c4c00460825a8001a080010759e13c80160802291005b68802007d5e800fa080010d07ad2480ecb8e8d400d20819903000548848a08005d1004704800808007f700558480540803f7900040480123d9e380022143c34001807a0c4001442f664008403bdbc0004,
  0x22db1c001c08000a708000e5150edd005a0800641005730800c080141b0c5538807e09093a50000548054080059f010c148066080772d0081a8802c0e5e50002e08e91400302c7b4c003c08006530117b48030080165500981c80c6080006508000e303c7510018c2e140003006036000180549f0000e0813a41000c34802e038598008a58acac00e608057c50145e881240200700024068da8016203983400780801c190698648008080544100b36c800608010e7034bc880100c7a2800240800dc702b6b08020081300f00053080106525f0001a04460c001c044f4c02be0b8ff8019e0801efd00b1b4825e1571d0002c0278780004139fb00008ca0b200034080002b868428c03e082987f00007c801e08000a303f8c0809c080011508002330520a90018080961f000a18803008005a70ab84880420771a40054080149f00522480282168dc001e082ffe7000540803e,
  0x85115500006c803e0802203015df080b808538000183ea0f000da080085d018d1c846e08005fb0043c0815c0802737003fc8815402196000140800f7f4ff648801008008cb320958803e08001c1018c0480d6b621d0000eb936fc001e2099080090028838008e4e0564007e0800fe90010e0804e48e544004a1a1f50000a080029562769c803808005cf0052ac801e084be4d00007080100800347974c70801216ce3c0012080016100e71880481c46580012080161512ac148122080146b089b70850a0800e570729ac805810ecb4000206cb3800161fc7340038091ab7700001c8028080135d00612c800e080df3d006340801c02e158006608010870085bc80b476952400a8039bac00b61800007d3cdd8808a22a07401b60226e8001e034bdc00100810f7b00393c805a02f8380032ce3f6c004008028c1001d34803608014e3004278806e,
  0x656d8000240811d0d0039f8801e08008411febcc804690c630001802c1c0001404a5a8001808000e50d082880c0080095f6958e8806c080410900175081261aab2c0102080028d1a0cc080941b11e800143a0df0013c574c3801a00801d9916a738822e511124001008cb545000084800845b714000620a5e0000a083d7b900009c8006080019103b580809603e1e400720880fc90000308074060bd8001c5e5630008c0804511005db8805201c224007808481db0000e480304c083c001e0800833003498803c08008ad002a90805610c924018630213800d616707c02d6080007f03a3808330080098900846081160801da50035448058c26c94001e080004f080006b061c39000e2569f4005401977400161d56c8002c213ec0000a30a1ac007e4a1ff0008008000f106c4108006083c14001228cb80000a,
  0x6f2a64005e3e02f800060804505001a4c801808000fb010b24800208000df018ad880525c8f2c000606be38001808057e50008888060962f28001e03a6d40096089deb500009080d21b7974010414df94035e08004bd7a4b5880bc2d769000060ac13c006a0804b59042630802a10131c00fc01aa840078c821dc000e035128004801d998017e034ca40098080166900136c80181b6a6c0052062b380054080108501cce0802601cae4008a080007f36ec008048d0d7500012083680b000154806c0f58b400280802513001d048132083ac0013e2289e400da083b9fb000050810208060bf002b9c837e043cd0001c080045500d458804a02bcfc00464ea66800060626c400120f6678002a2201dc00aa08017b3000aa0803a0800a750f834c801e08008714097d0820408004fd065d788014,
  0x6cf05401100802f0b00290c802e21c7f8003e25694c000a080b74700121880024de9f40054080161517363c809a070578000205a16c00823755400030080036d024a20800c080090500d5a88014080204d002f2080940775680026080aee300053c805a064e88003a067a04001e0800191080020b067849009c08003b9004b9084b0852450024846a06002280aaa5000401926f0004208037df01a1e48008083ee67000524802e080095f017ee080140803d75004388801e081832f000734801c1897a40006080d9910037388084080040f012930809e67439c003608029bf01220880660800a3d0411dc804e613720003c0800c830068c8805808000354adcd8802c036b60002e03b0c400260801b55002f1881a82857980002569bdc004e083e3f3000638812008003e5039e68802a03e79400c603d4c80108080014b08003f102ccd900ba2941040018,
  0x800eb91b4e3c8138080285b08dc24807408651f70000c4806608012530bfa408112080dc0d00150c83020804229002a88817ab14f940028082c9150001748012884cd0002a080e7f100059480aa048598002e058b8400c20cc388012c080044f0754f0804608016131fcf748026124328007c04a400001a5526ac00be08007c92292f08002c0842c00e408001df080032b01b7c50046080d65d004038800c472c20004203356400840860593000294809e0804b1f009c2881f00800b470096a8801e080096b00564c80063e8d700050a84a30003c0a5de8000a0800d3d49fc1480660800a9909f1f88032078e840034b3787c004a08095bd0001888060080715d011708802823a9a800ae3f300c001808001b1180b0480b60800be92e33f0807c08166990000d882640cf990040408000d3039bd880240851cad000080802408008331675d88018027428006c08004cd03245080be,
  0x67f0800a80800517002ce8801a228674015a080001dcdbff0808008148790000b080240805921007948810e2c014c049e0fcc10001c0800e87019f38814c22e98000b40800097021f98c01c057720001a08003014a431480300800f311fd12c801c75347400a22dc570003015f270001ed8dfec00840800359554b2c802a08000a308000b310b859006e04febc0042755e1800340801aa70051f0802a088635700006c80800f69bc00c6080332b004f1081ba080179f001fd4820608000b5080010106d3d1020a08003a1013d2c80c003251c0004b0eefc0018080002b0665ac80060800d8d011a1880544e00900078069fc00048080023917c3d0801a84407c000a1a66e8005c08002a1014ab0808e0802be70a7b74808c0b886df000004813c08001e701953c8026b561080046d5fd5c00aa0813cc90001488082206ed400a4080a4270032fc804e08001b700efb08046,
  0x802735005cbc8028080083302ecd480860b31e80010080018d02cf8880c23a7d64025c08003e54a20d48074250a2c06166a2018002a9f43d4001a0836857000050800c06dfe800060931f4004201b08800049e6280006e08035bd00d6b4803c070c7c001808021f50173fc803414708400300812f9b00015c80020232700064080428300eb38808a0800acf0402fc80300533f400120808e15001e30803ecd77c4001608005d518d7b88098087e0801cc2519a000304851000062521df402dc0bca0bd000004835a08005fb020170803a08176d7000b1c802008009890046b4801e080595d000820805408002410077f8801008035b70028c8800c0801d99001800800808002233715908022080092300339c8036080002b710040806604b6cc004e025488001862bd88001e080bfad00107480560812be30001c080220800209080024b00b88d0024080033b011dcc8006,
  0x80006508000bf4bc5d1002c08000c1080067901aeb900d008a847300004880060803f59000abc800e591170002a0f6d9400220804735003af880060801b470c7e9c806c5964fc00120a1a90000201f82c0028080167500b46c800842b95401900804307000564806208024b50424e8800a47f54400480801c4f00c24c803c01d0c400120fa0380014080135d0024a0802808193db000150802a08002cf056a54802c0800b990029b4804e020db8003a080013d0800377010af50014075364005228fba8023a04a3dc00aaa72700014203297c00149d7cbc004e0b9288000a61611c00086f23540070080003d14205c801e1414380272d88c3c00e8189f0c00a80800f1700d65c8006080903700109880ea5e3e9c000e10a198001e08000df0bab5c8030431c8c002218ce58000e086475700007480400baad4004408dbaa50000148078,
  0xbc108009a08011fb0958ec801208004a30f7bc080660880f09000024805a080028108694080e604bb6c0138148144018441b974004edba920001801bed000080cc260008408630af00015880222b9824002c0801a0500119c816008006fd2943e480383d875400340801b4107b8348062332a20002808004eb36aa10802c0e1f3800f4080aefd0055b080a20c88d4000c084336300008480803ef6fc006602855805c8066798001e080004708001df3623050080080022d019d0c803c0801c1900b48c8030081aac009c080e0d500040c8018080006b02c8c480540802e9d001574802e01c428001e4d64cc005c08011ab00125c800408a684001e08038e101e2a0804a080624b001654800a080102b0011e8807212033c002a022d40004e24099c00240807115003dec80b69c5ef001e0081df750007d084fe0800eef01031c802e0807a650054188024,
  0x80179b05cd44800c0800565005054804219b42800783464a8000a01980c009e0a16c80004080051509b97082ee08010a5001bb481b6080007f08002a10bdd0900960800443100fa481f20800151010d588014080635f0048b0800c040b2800122a8404003c080ce15002bcc80240801855001604805a0dbb20005e03c264000e08006fb03fff88042085b7e100014c800689853800180ec7c800540964d9d00002080701b6f0000380861439000050805a08001619018ac805408028bb00097c807808000f1010b7c807e08342130001b8817e2e28ac001e08002390286508014080d933003c5880ca08007e101e72c82349bf57400240800d5519575c802601d798004e4b472c000a08000b50ae858806c0851433000030808c081d9ff00008881f841a6f800060f26ec0040080045509e45481e2334948006050a6b800220512dc005008012370413ec815a08007bb311be08044,
  0x9840dc006005bbbc019827da7400b4080004f0393ec858e08001a50f3ca0801e2b145c00043f7fec0014080091d11275c804008009ef00330c8042080029307a5508032080141b01d5fc802e0800b6f210ed080840ba67800089a20b800be08090c50005dc800e097c40000403f7680078080a46300b5f88024080044303690080809f2600019217023400e208003296e683880c224dbec014e08001cf1894c8801a0828c7f00007480300801eef0010ac80100944f40032080065b024b20807c0800af3060fa8801e08022090557f4803c3520440006a6d74800a4080033dbe29a080d809012d9000010809a03af2c02760baa50036213657c000a15865800689c88d801900813301003af88060080a7e30003188078bff02800200802d4900bd88801c08001e70385208020080060d009a608030700280000408000fb013458806c08000f133dce080b6,
  0x80017b090480805603b1c4004208003f102a3b080040802a25016d88802c29a2f000c409e2f802e808003056e4a9881681689180488180578003063959800540800a85001610805a48be340010075a4400480800d2b27417c801421911c00120804369001400801e080316702b0fc802814321400540805bc900552c80080393a4001603f0300024a7b548004408000fb080018d0212c10016810eac00204674c40094080008308001613daff5006805e0f4002e0c3f00002008005773722c0835208008ad002cac814c08071d100034c8208080c0190083c480560813f801240800107080044f028381007e028f2c01aa0a94d00072072e1c000e614dd000600800aab0096d0800a08078d300051c801808055b100eea4801a07b788000414fa90000c2920f8005604e2140048082e0010003048076029c70000808037f70043a08006,
  0x800443653a7480280802aeb00bacc80540eebe4000e05ef4000280829dcd000150809211bdbc0006080206900974080ae0804d510003dc819e08001af01c9b8800c0806c5501801080826ad394000c080c9050005c4800c01cd340042093828000e86b6ac006a0803be3005898802a0a488c006008010f3116db480867e891800ee0808acb006504805c080de3d000e8c8052080430f001170804ecc94740066082e94300094880a4041b60005e08001df07d55c81c80e730c00ba456de00230080210d032a40800601cafc0022080443f001230809208002e30174bc804002a564008608011e700cec0811408156950001e8813c025da0003c85ac2800501efa2800640fb7c00030123c60001e028af4003e084aa80036081490f00011c807208006df41f7c8803c08000bf08001910f3e21002a01ccb400b20215b8001408002f56c44008040,
  0x2b8bc00220805f09001e48802a04875c001e0835ee50007c880088f5898001608001d30cc8c480901158cc007a08006c50025588246081a2eb000214802a3f3de80018038ee8002e0837b11000444801e082b4830001b080420803aa9045f248072088b48004208014d5001c5c806808080a500569c80c6043bc80198086b8e700002881080804c4b004378821c028070003a025f5c00662b32f0001e0803ae5001b8480420806c73000e10800c0800599017e988012029ff4004808010f100471c80d2080003b08001e73c2c41006608cc25f00006c814a1be3a0024c04759800308abcb8003e29056400460800409046f20805008419b10000408048080040f688cf08018080004908000b31e080100ac080003d0800167110f59006e0415dc002a09c0e80006637cc4009689aec0002802bbf00024080006d080013707561901ac08000f101b6d084c00818ffd001050801408b86bb000068802a,
  0x6bcf5800727ed9a4001a31427001720800623007164802c3b800c005a0805cdd000260800c092d38000408000c50351c0801a080227f006be4803a020958002a0801ac900111c804e180c480002a0e7f4000cb825d400e208012b900397880020800bb905bb948070080061702fe14822e0806779016a5884e04b19f8002c0957700024b761b80004080040f10c6e08014679bf8004e28f3340022080a373006d6880380806efb0124588066080e557000284802a67d258000a0d935c0018718404005c1132e4000408009f514d09c802c7abe3401c68b99e001340818d9d0004d88004080fd5100141080aa0803c4f04390c803a10000832ce15880d812b95800980800b0301d218803c0800377030430800c1229480024080e1b5000dd0802a050834029e08060bb0010e080aa081c7e300161c81ae0800e7d01cc5080c62662d40014,
  0x80d5c1000d6880cc1d8020007e080040902283c8212628e8000f40c895800f8a33ce800580803d03007f38807801da18001e2443a400020801583004358805e09e8e7300000c808c080003d0800595072ddd002802127c00868434e800400a1778000c08064c9000900808047ec00005a13c64c02380800f0734acc480cc1cf1ac004e0802d43071fb8822831831800ba086de5900003c804a080060d0088f0804c0806a2b01a928804a6f984401020818d8b0003a080b2640e240198080108717880c8020080fb2f004d44803449acf4000203fc20003caa2a980024c64b2000180272b000180852a87000040811203426c005a029b3800321358d4002a4fb8f0005e666f5402de0801a351928f883fa08017c9002364803c0800595137e8c8002345bc8001c080361102ed108026647a7c000414cafc002a,
  0x1746c000c80872f35000050801e0803b11002594809a02fac00014080397d01b0c8801e08048790444c4801c027264000208018430108e08010080008302f580806cbad968000c080002b5424f0805a0808c9f0007bc802a080207d006fd8804237113c00b68a6c68003c0420e000189d5d7000280831717000120807811103000b008001190571708082080061f00279c818045855c01ee08002ab009df081500807f4300077082a408000f100fac8801408005d5021f208016097b0c005a08003f50112808042080729b000cb4800e0812dd3001c60800a2c34840042083471b000378803e0801e1706dd6c8030213c4c0018999994003c080f77900296c8096080d0ff003c888256080003dc97c8c802c0815db1002b7c808a080bee7009580800a84486c01b801c3e4005acb84f800461a94b4001408001cf08006fd00fe0d00100824e65000da4800eb79c28000c4711400004,
  0x36dd88002a0810f61001a4c81d69a9af8001c0804c0d00381080bc0800f6b00b518801c0827ebd000cc080d40805345011af8800408109db000b70800e0804633000d54802ac247a0000abb605c00186d299c0038080ad3f00079480360800449100d008012115474004e87a640022608007bb01b15c80e0083f7a90000bc81de0811ce3002f28812e080fd31000634818616bcb0003a0801bc500d4ac801ed660e00048059670008604805c01e404983c011608fd4a7000050800c08ee3f1000038801c080028d009d8080360829b310001d4805a631c200008026d5000120802dc500067c8004074a9c00240800d87618f3c800c08244f70008c480f0080d8e900338480200ab82c0022080e67500066080840870d77000078802608c240100004482403c965c040c08015c500da34801808007c9020e7480682127a4000a080022d04d6a08014098b1800de150dc4029e,
  0x13e70801801a7f78040e0801df501e3fc806608005bf0047108014080163901ef388024080708d00272080420815aab00055c804208013f3007c888004292cb0004a08004d5085dbc802a080040f28ee9880720802ee700623c8058c578ac0002025430004c08013af00c37880bc2ad0c00016080094d00558c80360800529002d18807e08ff22300003c80c60837ceb00006081ec0800599235398810e0810b5f0007bc800827ce54001808c24c00120800907006bf8805407e76000a008000e31329608008130cf0008a03dedc00181add04038808d24c00203144bc00340800bb900438c800897bf44008adbf910004c080fe2f00163880860391e400040800bcf0084cc818203f88000ca02d29400020ba9e8000ca25450001e080178d062954804601e73800140800ce502eca080640330d800240280500242080079d01177c8112,
  0x28684000a081b059000f308038714b20002208001bb02d33c801a088c05700011880640803ed700db6081ac086f5390000888324028f400114080067908eec88004080006b154fb080125c6a0c00145fc13400160897c4900001880080801d6900e498800aa38dec002a08021f5056a6080c60800101098f1c80200817aef0006dc801c08000170a817480480865d91000024804801ee9400260f1e70006a17b53c03c25046c800b208039af00606c80240800a210044dc80380800137030bec801808168ad000ee480460800de500588080b408052a50277c88092080747b0004c48022108db0001209336c003c08c5a40096081c5830003788042080122b224694800c080392f005064800c08038b7005b5c800c080403f001bb480c82b157c0006c645800016080214f0851dc801a736fa0002408000e306389881260a25a400400801a69024f9c80a89d434c00c20638780040,
  0x809f950016d48014443e1c003c13972c00600804ea101178c80d601d1a800960800c7701752c800e08008ef202a808012080095933674c803c0800c8900a8d480227fd3a0002c01a048051402dba0000e02b06400060807b9b000cb880160811c770002948012c51198000c080468104a3d08026080235300647c807217ebe0007809e031700001080241a42680010080259f004548801801cf6800840800059080008903ae31002632015c002a080521b0059b0800c26079800780803871015ed8805a08008690354f4828808004550083a481a2080004708002651406a100845a3048002609df340040080580f0089ac806202159800040800dff327d808062080022da25dac801e081f0d5000080810c4c20480068227e8800f4080268103c6f0844c0a0f009000008800608095170001948036136060002281381c0030081004900021c800c0819b670009e4800608021d70fb508801a,
  0x8000b30800185237cf9001008047cb0114d8800c0c9ea0001808009c70437d0804a0800bfb0d822c803c14a8b4003608006f1029e188034080611300f81080ea034fd400420d5558000808005f316b3f880300784d800a007d898010e080009708001f70c27cd0044c8965c00420802b13004820806c5f3f380006083e04b0005e48244080046300999c809657436801aa53cd3c00060857199000168805c075f500282367c0401f0080015108001b10170ad0002a3457800660fcacc001e532d00001808082fd00085080180800a85001ba0801609cee5700000c8036081631b0006d880c00800059080008b844609004808009f5019cc8800208686cf00007c80120801ebb001250803c081319500053880660808eff003154801e27881002860805f630080ac80c02000007bc7bdc80d80a8765d00000c80ce100eb800a60801dd7000b7c81b00814f2100129c80a808017cb04ed2c8104080349700a51480b20a4fd0001e,
  0xa4bd2b00000c801208018d10189f0801a080224f006164802805f09400a4d5cb44001e17be68002e081365b0001ec8018080038b006fe48044937394003c0804db30020bc807c080720700044480060800a671ff158802603aa2c001e080c541000650802808023c501098081b001ffe005d0491580000208000ad04a7f480d008023330035f4802415b46c000e080c7190022788006080512302370480301116d4006408021c70020dc80140814c8d0004cc800a33c258002a08ba3400060800f4d036948805c082188f000a10802a670eac001e080086921a760809427fd68005674cbb400409c2fdc000808ccd8b00008c80125296e8000c08002e70fbcc0802a0f11240046080163d0d9c2083e00808c8f000620802209e244005c37a35c0022080102504bde08024080002f4dc9e8800e080050b10f64c83a606339001a60330f4003c08001cf009b14802a,
  0x8b82df00009082c4462a3800e408056ff00b400800e03c4f40006b0ac9800120802605008f2c800420a1ec0024178fbc00980800259037eec8072311a70004e3cf04c0030080262705adac8004026964003623d1200038080170f0090d08132080064d02d35c80e4050d1c0268496e6c0132080092b004830801408006530b33088076080004308001f703fc85000e4a3020001003eac0000e0801a21002dd480a6921d0800f6b45db402420801337004e388012080009505a67c80f43fc6fc004e08000710621c080602ab58000a22c040c0012157c9800aaca9ae4001016230c002601fa780048427148004e084ea5b000034800c080061f2cf7bc80540812d51000c14812407e9b4015e58d01800c60800e3b006b0c8132d5495801c208025d9002a64820e0921a8002a080d72100018c80020305800136,
  0x59c58004e08007cd029b148012048918006c08007db0257d080020e9264027408045bb0234b480547632b4000c080a9d90006fc80f608074b9005d48800e0802a1303e9e4802802a54c004208000710b0928807a5cf08c0276080061f00c15880ee13635c004e0800949067230800c37b4c8003c0bbf80000c0801253077058801e240a14001a3ec8d80142076854008c080796901129c80360803c5302d61080b4080321d00114881fe15053c019e080105102e75080dc08100a500040880060c1b0c004202dd98003c04c950001808000d3080058103ada1001e08022250faca4805608001eb00db88825c080ef630002408092054a4c005808059ed0051b480140800cb90160648016080139f00ade880200800ce503d1c8808a18241400042a3414002608004fd0126d0804608005f34836b48066212388000608001b7134fac80780802fa503528c80505716c400d6,
  0xbf88400a608000530d61a080d271811c002c0821d850000f480f601b058001c0d1e8000540807e2f017da88026080085f71251480040821ca1000c548008c17494001001adfc000e8b74f800161cdd0c00d21c6008001808030d7001ff8804808020b9000bb8800c08008e90083708024080127d39c04880320800f7f04ca8c801e0884c3100003880102b1dd800320811d4d00011c800408002810517a4802a60f018003c100003b0ac8f080260806f11000214801e082c089000478802e03b8140018080052715861c805408005bf09d0a480ba2a98a0001a24794c00280808baf00036c810e025c800248020650028e080022d03581c820a0c58c00010080032b2d5820808a03351c00028e5f58001e02d4c400520809f2300bf5880b608036e30008bc80187e0efc007208001390800265024e0900a8094c1b90000288082080022304f1dc812008005c98a45cc8006,
  0x81e63d000118800a47c03400c6026808009001aa48031208041090003b4827c04c5b400060800067034bc0802c11589800600800c073f180880660803b2d018f7c8012080aa57001478800a0893dc000e33bc680004813c0000b606f9dc000a0805777013380801408003710042688004037710001a612efc002a08058c101d8b880f00800dc93a29c8803a531f24004e05554802c020ecd800420800d6900b63c804808019b501444c802a0800e8f1294f080340801f0d005bc882c0445ca80072116a8c02740800239027114804a1d892800222dc78c00421bdce0003616974c005c08003c7015a7c803a0800067031968801a080089f0058c480a00800fe9006a1480800800595016124800a23d9c000200803c3500e6808088080013d08001b7046051005008010bb1f26b08030080793f0001f0804007b5d001e248127c040e081d6f90003b08192,
  0x9ecc14003c095c37100002c80600808465003314803a07cd88005604346c00780801a7b002a64808e08006a1877ad080e4080787700b50882b808004b10054a884707433f80034253dd0000c394c680042080554f023b2c808620e0d8004c04731000200c98f0001c080038f0442c8801e08001c1b5f82480024a5468006c0800c5f39dfa0803c0804625005ac880361bbd1c004c08e1f9d00003c8002071d200058179fd0000e0803f79002464803c081f9f900127c805a6ce4e800061ff1bc01c6080cff70008108198080029307ec60801a1c648c00b808007eb0543fc8032112148000c0815065000580804001b600003e083d65500053c8022080005909bac0809c4322b800203c498800f632b274000612ca10000a04fbe400920800107093f5880540800c251becf0821a0814cdd00036c814c080043f154c3c8018081ab4b000d9c8066,
  0x641334001408a4ac001e080035f20c320807c01c9c800a80818df1002058807801a568000c08829bb00003080660800c73018abc80300807a0f001a1c800c3990fc00140e7154002e0800337779fe8800e0802e250051ec801c08001eb016fd48066080204d0e08688018025338000c959ca000360c212400421d1e10004a055c7c000608250370009b080524694dc006c9ec8d4004e089fac30000d8841608001b701b05c84f013bcfc000e02741000844e5a58000602b8040028987b6400020801231005ae880160510e4007408b53e100008c801c1b83dc0074186c8c004caff17c006608002ab041df080120800f17011094801408dbcbf000014801c08015110046a4805421269400123fad4000204338800010d363200014021428004c080a7c90034e080562ef6e4000c080d5fb004a5c8024,
  0x800241031d58c0481ad7c8007408a4c11000020808214dbdc0248020cd4020445ccc4003408021c100120c80c2129bf80004080027704d790802c08009f7006f0880160824ff100008480602d2d3c0050080050907cc5480b40813d8d0033a48022175a40001e08655ed0000cc805408024af028b6c8056080143300ab1080ba08009d956f824803408373b700059480603b4a7400860812c77000608806a30d29c01e007266c0002367c70002808031b103ab6080480444f0005a08002e301bf0c801e080067f047b20808a64ccec00680fa8040238080e35f0065c4800c080183511ed1c8014a16a4c005402da7c03a808034bb0016dc800a080201d00cd808042080a03f00047480320800bdd0548f88034089c295000090802608001c13137ec8030080c70d0001e482ca0803b2301e65080c604be9c00226fa6200026033c640016080095900f0a880243aa160004e,
  0x80139100ad28801265bbfc000822efdc000a0800257082440809201ad64006a3fff48008a08aec9700002481c410d2cc004808028df03038c807e1077e0002a0810c1f000dfc800a0fba18006c08000c50800223093ba1000208005c00166e619000e40a2dc8021c5e2450002c080061f3c9188807ec37b5c001c080d82f00330c802a084be530000f0809e038e9c002a0801871112240805a7e811400123f3cc80022857acc008c4a08cc01360801ec103cde080d8437df001220812b6b0025dc81544b465c01aa08003052c5e90804e081090d002ab4809e0828b01000a78801601efe4008010212400280800dff0f1194802a080018d0217388050030f58000c10b590008a08004fd97210c80a25b6d6800540e8e1002760d9654000c08014d500788c801e08004491bca108016080083300219c804e080f74f0048a88078,
  0x6e9b800120a1a13f00000c8032080e243000700800c7b6748003a6489cc0012080016f00e1f0802606710c00640800aab249f0c803201bcc80004080008b03cc90809e02281c00460803d19040038807853e698002c0a57c0004c31ea98006c08088f30001b0846a082857f00074c816c081e5bf00018c80ec08028c10031348114cc28e4002802157c000608002e300bdd8802a0829f330000cc8002afc450006408001c1484c38806c12fb700030063e7000720807dfb004af4802c287804002486db740012029308015c0800a8504a6f0803a96d92c003208000c702133880a69f97a4010a08002ef00a348814a082fe550000dc800a08011a507aa30808a080138b00125480ae0800c252ef5c0812e09f28c026208008f5005a608008083074f000070800a080a0990018cc801208001c90116e8801e3f81e4000808006bb030ba480be08082450006f08144,
  0x250f40024080013308002e70593bd007608013872c10c08054080606500f858800c08003a90e5080805a07d16c001801a9ac000e089d80001e080136d0014448024080050304ce1c8046159bd000061fdbec0024080073701dc7c804a08045ef0004e8800408003777864808066080388f013434802608028ed001c8880a0119e98000c08007cf08499080e408005a7080061f002959006634f1ac00180800b5100b03480540805e690017f480b6080001f080008b272609001c080033b067b00802008001e74dd8c0801609a149300000c802a055bc000600800c0b182b8080541299a8013408004ff00caf0801c6b80c801687c2018002a08440630000e480500800301008954804844224c00360804a1d000308805e082100500008480300805c1d01253480540198e4001a0800925002080802aa112cc0058080fb8f00279c80c2082e68d000158808a08647bf0000f482400845db100039482700800b8930cb8c815058858c002e,
  0x80567102ab8c81121c6f2001c4080035f1de598800a080116901e0b480200645a40016080120d1eff18806e069a0400308ba8f40034bae274002408227a700102c803c0809a0f000a1480628092f000780800335013b808034080062f73ad48802c082505b000340813c06dd58019e08025431115f4836c3af494008002657c00469ab5580006235e3c00620e3318002e0804ea102921480540800b4700a92c805088623400d808f90c0036081a4ad000098805a080055d01b3ec80f6080010700d898800a0800bcb9c972c80900442a40080084861f00006480700800f2904335c80080806917017b9c80580801e8f096bc4800e308b28006418a44000624f72fc057008217bb00007c802a01fdc8005463982000aebb7f4400584e58a400d2080022301905080182418c0000ea1e3b400340801b2f0264e480180802f4b00852c808c,
  0x9b2a000006080157d01e71c80160801e070e01488012a557e400200b75f8300000480fc6e4eec000a082d6250002288044067010004c080a6bb00784880061ac3ac000e5a08b0000c0903661000028801eae77fc001e0800713718b80807c0801feb14ccb88008035dc800a808005770165f880125ec58c002a0800f4d0e2630802203593400d286c2c80116080b82d00052480600806cc7009c8c815008009250e45248090081e0f700041c80f6099590008201f9a4021808004b100c1ac80d20801edd0e05d8809a09341400300801ca500081c805c084dadd00012480cc0801ab1001c24807808768e300004c800a051510000c08001cf015f18800e0f475c002808011271c026c807808011fb0d9ac48012035208001e080095504d244801e031620048e1f27e4007c046ecc004209673800566c9be4000608005650195508018080fff10006a0810e,
  0x2c800002459358800466805d4007e080086940c6b080320b82c5b0000048028802dc4002c0811fb30003ec80b80973ecf00000c80ec04b6dc00a601b57001ca019e5c001608e3c5700003080361e48b4002a080033b00e7908152087c0401560801693000dc08046117f2400480857b6300005480e4083c49d0000b4800e080016708002cf01184101aa080247f003fac801c096e5e7000024801849f38c004e080524b005f288110081654300012880c09eec480004080025188ddc0807808002f503bf70800e08ddff500001c80580b10e4002a180000b478350809c0814f3b00055880740a4d50003c080022303d20880584662180014082ae4b0002c081ba03477c002425227c0020080041b08004e100f185015c04c52c0028081cdc500012c805408052b100032480121809f0002acee9bc00601e8304003c07bda404e00e924400781d8a4c001a,
  0x800f0b000ffc80540803d7504041c8030025ddc006e0ca468001e0806dcf0011e4800a02fe68002a0a4131300000c801a080481900241080780809e95000800801e63e10400c04d964402f208000c108000c512a1a1000608000bf08004e102b05d00a8023904000c6f23f4007a080031d005198800ab7ad1c000608ef807000018802c1fd980000c08528350000588054080037306b2c0800c080089b05b1f8806c185ff0003c08001af01836880c4080050927ccf0809c080049d0125e880f03c1ab800840aa3d002d2019904007201f028008201af3400f6080153701d95880a40800bfb2fb310800a08011390023ac802a02c8f8003204adbc001c06a4c400481608b4000e080189b0031c081320fe254008a08325db0000b8812408004096e2080808c08018e52344e880040808fb9010ce0805003e740001e0800a63003a0482e2080102b010340815408b8d8008c,
  0xd623800006150b3c00220805d6d014df0801808000ef01ec008006084ca89000144802c2c710c0058168b04004ebeb6f0005401e3180026080035f0c4e8c80aea85800000608001d33a87fc802203ccf0001e9fed6c00261b72980594080c8f900140080040d4448008a1ca874001e08018c70b9268804e03fe1c008040e254002404585c00060c0d2800d008003f100ff48802a0bf3c400122eef60000202eaa4007cbf193c004e080059500541880124a739c000c0800c832a77c4800611d9c0002a08077f900a79480b60da900010208003f5696af482da71ce380050080094d002fa88004080017b0103e0808ca01d98001008007554009988048080076d0925388014019a30008e08024d90078e4800e080055d092ea880be080078b875b8c80b65320f0042408447d90004388036a13bd40018,
  0x804d8d005508800608585400663d4970003c0803fdd00544880ec61250002460800a7f00aa8c82164f94d80222080052f59153c806cd6be6c001608000e5069f008054079de800362abfdc0018065b5c001e4de38000500f5c6000a208fd1400220c24d8006808333890000b880c40811081000900805c180088011802de88002a08f1e2f00002480320ec2a000168050bc0044080064117c74c80340801ebb000abc803c06cec400420dc398003013d59800247f51e0005a09f8dc003636528000060521c4004e0800301016338806c080002b12fc00800e0815f850002fc81800930a4061804f294006a0bc760003c080027700c5b88018080028d00f3a880361191b4002a0800a7f35be1880623228ac00e408003df00422c80520804b5901252880a808c772d00007880a20849fe10000cc801a,
  0xa6828300001080760806a7b005154802a0ef670003808001e7809e008004080074f00cfd88078027cd8000286d61c001c0804c210135b4802024c0740010080487900470481f208000bf01b768816e084a2a50000fc8026080a2a9000920801245ff74001e080007f0800107025d010046080442302e7ac802a0298e00048080021d4919d080380802773014d208052080033d08004cd0052a500ec0c40c400360802b3d00342880c6080078b01093c800c02314c004c080011b07068c801e0861fb10000c080cc14cec801fa0802c8100b74481440808dcb0021f48064080371b00630c80444545ac00220e02c800149d5c50004605196c005608033a1011968805e08000a34286ac802608013c31b63b08364039738013a07deac004008006f112a3148020080014b08002bd054de5000a080013900ea60804803be50005608014750089b4801e080c41f0001e880283c86b8004a0cdd4400600ddb54002e,
  0x803b2d000a488006150ebc009acceda800c0081d86d000258809e08000c10796b4802a08013692e74f880040826a35000060804a08000671dd20c80060809ac70072808420080089f0d8a40800c8c5738002a10405c001c14ce8c003004eb4c004821132c00308a72e4001405c8b4003408254690003e486361e6f30005c038d5800180bdb4800160800f2900128480080803e630408148046080235101ce60800c080009508000fb0745690084080003505fe8080965ba6c4001a0300a000481d7a90004008053630024f080060800199080041b00d32d000c080568300e88c80120802e93008d18825a0800da3093dac80ba08007b50497e0802408d728003c08011f50038608100355b60004402ac58000a080ae8f0006e4804208002c506e4c0806888dbd0002e0802033001104806c0749ac0012029ec8005c0801615038d2080300801051116480825604ce540392,
  0x80189b003c64803c080038b06ab44803408036050066fc801a50879000b808004c102d60080922389fc00340a38cc001209030df00003080180557a00080080041b0244a080cc0801b7f00186881500827f4d000208867e01e4e400060800f2921b720801608011f50bb92c801408033c102123c8046080021d136500802a9e94e400d408129dd000214805e08003ad056d18803e0802681000b548054081a2c90013dc8010781f2c002a0801fa5002070805a7f311c002a08065b90128e880260801a1700280c805208003a904c788827c08012b50137408084080e63f005f58801a08018770020ec80464172b8001409315db00001080340801727000ac881bc0800841004e3080c62c7e34003c0800b89001f8c808a20974800481dee18029a4902e4000e0800503009c28800608060790249a48040080283f027cfc8008080fa0d002a9480cc08007c300835c80120ff7a000a80e42500036039fc40036,
  0x29e88001c10000713fd860802674202400283b0ba4007248cc600006086246d0000cc80b0083f03d00022c80ba080011965108080ac080015b244f6880062ad134000c05a83400123d24e0000c0807ef1000708801e080051b0f945c805408002572befcc806205e8e0000c08016f711c9f8800408016db00210081620806e81012234803e9e51c0002801f2f0060c03dc080014080017b080026500b8f1002a08003e500b7f4801825811c003c38065401501d6d1c002e0800fa1012a98802614f284006608000d301f720800a0801475008124802a084741d00004880060a002c006e103070000c080813b0043a88012080d15700100c801e03494800361a3a0400580800ed5530b74804a0925a8004203541c00b4d458dc001e194d80001808001673697d08012a0fd2c005219bb2800e603917c0088080052903c03c8014,
  0x11c4f0000823f6e0001208063f500326c805a83a2c800541d0960000c1d0138009408008690022e0804e04761c009839b744004e0800655062ae8802804d8c805280800bcf105108808c04f4c0008401b298003ccd36400042059ddc002a08000fb06b788803cd17c70001608000d302118c802a08000b508006df02caf1003808006a3002800808e08fbb2d0000248032080116909bf80808e080020920742c802649d2b80012080f8ef000244800403815400ae252c30003808007d3020aa0809a24e544000e081824d001150800c022f48001208004190037e4800c0804a6b007744813608006795746b080680801d990019c0805201bbac00a20820063000828800256ecac007609c5f9700001880089a9958007c0828bfd00036080620809b51001174805808396400c2b1ebe805a620e70c01020806d250061e881500b5640b0000088030,
  0x127b3c003c0278dc000c05c9040036080083f11b8a8800e1470d4000c080007f7c9f84803a038d900020080183b000cd0804eca82d4004008023dd00132c800c042654009625d4f00090080c997001e9080480800709001fe08054080c2a700400880440800167211550809c080089b1b8678806008006b93309f8802206aa34008699c6c8001c02fa3004ec080366b0028c8800c085779d000180805009a0b19000020805a03f3ac006c652a5c016c08005c958dd3c8092074c4800040e96d000140800cf104aa6880040233a0001a08285d300034c8040081ebed00126c80202cca2c0016080091d029a00805c080033592f038802810552800080695d8003c1fd630011e085d6670001d4826c0800d2d064364813c1da0e4007e08001fd00967883964d5ee400b402d4140002084ad000669e46ec01ae5e0de8003c,
  0x8001d308007c900cc21001e08002770653fc8166080149f0da1d8803c1211a0009802e4b001d80800cfb030d808560c75ec000641bfbe8000e04297c001816cf1c004601fe6000360800241023e14807a080092301d44080942686c8000208023ad017a4c800a08004a9007980800e9bdd9c000c08002bd00637480160804e35002820805011de80000a19a07c000608000fb0af920806608019ab08064c80e60913e801740800a5787c6a08028086b8f9000030801e4ce7a4002008862ab00004480580848bef000054801e0824767000b588012062dcc00a406e4140288081abcd00018484d4080d9f10081f48004082bfd3000444802a08002410089288030087388b000198802401e300001a080020974932c800608007cf006a408022083f0c1000264803068ec7400a808001d3027c54801e080011b061530c0720801a7b002e8c807e08004250040b08030089d30000c0961680012,
  0x25f6000a60800f0d01230c80180800aa904400480503a931c00360800df30016b88006085e987000034803c08019ed0129648010310c44001a0800049076ac0806cbae3c8000408002e301abe08026027ca4003c08000650b8664807c029124000e0b886800240803167012c40804008013930d254080e0032c0000300558200012081e00b0006dc802e01f0200012080175d08e64481161919f0004e06be6402a408000e90162b4801a0800083025d78c2760800cb30020bc81ec44a52c017a080003508002cf25990100040800905013f08803008b1451000048802a28452c00080801b910008b4801006edcc001408062d700208c80240800293080044f008ded002e08036f700052880121d2f14000c790e3c00840806191000b4c805a158e50007a08056e700601480460339300044452218000a080006b02c904806008068bd0005f4800e0805cd70019888030225a88000c,
  0x101f98001e079f6c004e08002f9080040f016581008e080267b000c9c80060800607076d5880142303b0002e080b07b002514802c1de63c003604b010003c08067450011d880dc039ea0054e100000d08000c7ce4f8d01bc0800445051bfc8024080008b01b274806408000ef08001250558fd000e01db6000d80814485000190801c09e499900001880209649480058070e78002a687edc000c0809d3d001d1c800c08080470150e4801a0800623003f70803a080050901b1a4802a40e5e80072080410b01edbc806e08003a907e938809c08001bb00a4b08016080038f154f448012080004703de0080b48301a8000e020b2400185242dc00222c95680024083849700024080aa080022d02e604802a57eba800040802e25000990807e08024cb11691c80260e6338005201c50c002a080484700129080f608006ad5ef50c805603bb8803be0800943005c7c824c2458ec0234081f477000084800e,
  0x800481393ff0805408041b703a1588008137fa800c008d23801c01000035825d0880060800b93001d64803219208800041b58e0001a08009eb6d7674803c252ae4002e123dc80482c74c2c007e0839335000238822611f37c008a043248001408001070171d0805ad256fc0030080770500260c807c0ab084001808005db0461948036084fd800500800745063f68804608006410ab924801a091a38000a080383307143c80502048e400480808cb10016e4804608003f5012138804a2c5a2c0004026f04003e08008214340e080be0802807057594846a028af0000402275800320801871195f0480360360c800640800089080022d191df10480080000b1b30f08018037740003c0804e5f00c078800e1ce7dc000c19524400340805fd500f954801e08000df268230801a653c8c001e08006cd007700801e081b037000ddc801e5158b80018,
  0x60bae400b4080011508001511769ad000262b94000708266e0000e032b6c0034080069d0060cc80a409130b1000034805808001b700efdc800608013f90673f8802408010f10011108068022540009a7bc69c00080482740064080004307fbfc8036048b88001201ff7400a23aa2e00030a58100004294e894000c0585fc000ca0188c000808000a703cc4480dc080055100f47480180800f470a01dc80180a380c002a1a48700014076d68016001bee8010e1751ac00624ddc0800280800aed006b58800c30e6a000480800aa9003ff0806e04fc84010e08003472a1288826808052c9008778800c080afb7000d50805c1dcb7800040801e070553b0800e348914008204b7500002086687700009483d008001a50107ac807a0d35f8001608168bb0001d4800804e404003020b44400120803f0b001eb88034,
  0x81125d002b44802a08042d303e8b0802408000df08000ef0b7f49002a0800e4b0023c4800c080078d022d0480922ce4a8003a080103900a68c80240801cc00429babb801ce0f494400380215440174080357b0222f48208080092500201c817001b43c005403cc7c01b60800fe900f500801820b4b000180802f270039a080be1c365c00060807beb0006a8809646efb40026080739f006020812008001850800269054ce1001cc07ae80006080273500ed9c80ae080004f3ab0c08128080cdf10001d0802e0803059048f6c801ed8e2f8003c080022db938e0801208107b70045cc80245e27bc001e01b8b8001e0800bcb3820748026059e10028829d2e000c6619e44002468dd540028038dfc001e0a3bc000c66f1f14001a0364000186ceca14021c08003e50128ec8162183cb800a01bfc18001e08050ed003edc802a4efc48007e,
  0x8000c1080042d0138e5004a07cb70000a42a71c004e08002b30f8a00801a0800065080017502d14d000a48af3800d808005d156e3c8812201e4340222080003dd6fd8080043a46b800260800a31001ebc8034080625f003e6480246f27b4007208005c9009a6880303edeb8003c080006508003b30258c1000c08007db03cd38801e081278b0018fc801804e03c003c080074b0037d4800c035034001211f838000c0801a7b001b30805408011470991f88024039a800066a9be94003001acac00360802861003f788068d02c38000432d03000aa08010e70a9d9c803a08362ff00016880144f2fe000e408000a7045f58818605bd44027608001f7080021d012fe1010e03967400f619bd48016e08005cb2065348016487530003008008bf826d1080023799f4002e080041908006f7003d51001a0e7d340064080045d0099b4807201eab000d2199bcc00360802ab90022e0801e,
  0x1869c800420804541000674800a0804c0f01e54080180eff7000140800f0b0075c880285ce6c8005c01f1200046045e6400500801ee316f93480d008069f700663c8012191a90000225e10400dc08000efa444d4811a304e00003208fc29300005c806c0ac4b4000635e1f800fc0616c0007208017bf0009bc80c608022ed013450803c080a8c7000298802e08171530000cc800208001c11b15e8860c5b546000908b2dc0000a0249fc00123a6e4800180804b070364f880120b5ee4002608001eb080022d02ba990036ab479c001c0800515003d74804e08000a31d1168803c0e92500138384fc000b608a7fbf000044827008010a5002194802a0801a05030f20801220b054000c080f7730009c4803404cbfc002a0b2788000627801c001e45e5200018080008b0a2c3080244341a800140d82c000ac1c1e080012,
  0x80036d2a1ef4803c09b32c00fa01f69800482eaf2800c60800f31001d6484a408000fb0a1f04802c0d5fec00540f20d4004c02532c0038080975d0009ec800cc670cc001008e2f67000024802c080003b056a1c804209e440f000008805e023a6c000808000df0134fc80c638fcb00034080002b05647880aa08009d90047a480de07277800d0176da8001402fd50000a08013070020948032080c3490001b8812009c178004614c34c002a0807d45011058800c080040f01bcc080b0050f2000a00808675000c6081747882c80162081c6210008c48014080e54b000b5c803c080121f24a8d48054020a3400060858433000220802208003c7706194802408000b508001cd0b3f6500680801bd9004ffc80e208007bb003a8080cc080021d08004eb0146290354080109d5229c082000801a6b00f1c0801ccebd28000c339630000808005ab081920803a2000007b0fd84801a0b0e5970000088030,
  0x80e0710033a48004b89344001a08001cf02078880641c3c200018a187d0009e0800c9d047224800a08009eb0049e080300800397006180801e04cf2c006202ca80000a080020b08002e302a5ad002a080a37900895880660a2ec4006c0800241079af48050193084007808011fb00349480529552c00006ce8ecc007a0803e09036ec0800c080001f0c07a8800a08098b90008dc803004a2a4002608021410ee948802804d658005408005c92ea3d08044ac2b78000408003010ad3a080e00974e0018c0cb9c8046008024b5001818815e4e0f8c0042080161905a7a880d208071cb0081ec8034067704001208000495809f880e40804645000570800e0811b81000f4c80420801ab90008f0800a0e7bc4001a0800647023bd8804691608c0078d57d1c0008080010d014bb4804e080001f0cb2008012080015108004bd022e1500dc1c9d7c00ae343b48008c080e323004690801e,
  0x4c208001e1f26a40006240520002a75a15c000a080631700142880da057dfc005a01b4f00042147794002474dca400340a5da4f00000c808c080652f0008bc80483c310c004202f7100126069bec01a21072200014080931100cef881843a5ed001ce0800185009b3480121000251011fd0801408004fd1ec7d88094080a837007ce08024080f6cb0023b880b4b677b00144058c08020408051df0013e080265adc6c0042080024b162a70803c78cc9800a082b2b8000225b4e4001e06c3b800a8080481d007078802403da80024c0800251080025f0063e9007e0804513004da48090080cdfd00783480d80800a13824794804011390400120802dc7012048807208021c7001d7c80ce2419b80028080d5ef0058988036362fac00562fb930008408016b5005218802e083d25300009c801e0800b3f125790800e09d3040738,
  0x80da5d00142080f005af400010080efc50001e0809841581000340e4b2800a8080010d0785b880300a1ec8004e09a6ec008c0802bf900356c80460800e17618588800e08000df1f02448058080092b005d0c8036b609a0026a024684010eda3610045e680344001e080099b0d833880040716d0000e08497ad00005c803c0800abd00182c8072080ac27000278804e0363bc00962887f000300817c590000d080363d6c3c002a0800f29003c70806a08002b300b694800c154824007403a06c002810f9bc001a31a648000a0806403000f54807408010fd01cc3c835247227800120804b590101ac800e4fbe78001c09e8e00062241bc4001005f64c03a201b948016850c6580024080fe0300276080680808ba3001430800424c1c8007809a13a3000018811a08005ad005fdc8008051bcc0028080103f09a194800e,
  0x8874c03de2cd510003808144e90009408010093ae00050033a0000126cb9bc00c45224ec001a08001190153a0800a02a48c001a08bb2800761bef3402f408000e913794c80080800101021ac4804801978400b404aa9400040c34bc006021e7cc000e01f1480006080909b00421c803039e134001208062a50007a88004080033b0800455012d8100080800c950395f0800c080047f181a988088080bfe1002f58805c0801dc5000770802808000711fa1c0805c6cc338006046c918002a0bbfe9900000480240804efb0031ac805a080fc3700062882d003096800be034164051e080006112d8e080040a73b80012be53fc00140802c8700869c8082080021d0bec08802c08028d5000df0805452d0f8000a0800515006024805608009a30633c8800a01aeec000608037f104b258807808000f120a0a8800211d2cc000a0823e00020,
  0x9028c90000548014d12c1c0042053e900042034d8c00781b77cc000c18731c001ed3d7880046087576d000024802a0800b1500f40880120412a400260dbf88002201cbcc00320805d1900257080540804d9b000cb880f60899d6f00001c81320801613006ab8828c087fd4d00006081f40bef58010e080e8eb000484814887731400480dfcd4009608001b1051cf0800602462400966c15480024507150001408052130010e880e40800371013960805819e330004472ea880024080377f00382080580535b00008080020b06b26080040800de7074da8809c1daba0005c0a95e800880800175da92f8808c6dd8400282080074f00bdec80f408000c5034c2c80080800a57004a2c801c0cceac0122080251300d0e880647e9f00000eb7a1140042080077301112080300812deb0002008060080b9f90022c0802e08000d336fc5480fc,
  0x800617008d30800605d5c400564a3648000ac94104002c02ca14001c096632500000c8026080452b000578803610f484004c080151f268f2c80fc0f2d9c011605348000120800e6b002edc800a08092d5003d988038080922f009b48801c08206630016e080560805b49009e7483d008047bf0021cc8242081e6b90000b0808e05f93400420d1d30000c2346a800b408013f90884d0800c5ca25800300816cdf002ce880440801543001810800a080015d00cabc8032080014b07a828800c08013931782a0800c08000e908000ef01cf19000a09381e500000c8038080025701525c80300e238400362824a8000608008db08008e9001e5d007008016db017d54809e04fe10008e080206501002c810e03f408004e093a27f00000c80ce08a2c3b0000208330b386c0038e084df9b0000b4804e0800503254fe8800e0801c3304fd5c8010080975b00018c804a080148d005af88010244218000c1770000012,
  0x23b08000270763c003c04fde4002a08f25801de088151100003c8450925c8c000e08d410003608013eb003a54800c080065503c37c800608000ef08000f10503c1001808147d10010d08130080bbc9002d9080a2080340f00459c8096c98c40000e58524400600800aa904838c813808089db002024808408042cb015c64801c0805363024fb4802408001b701e684803208015d7000b3880640800043080044f0381c10036080058f02c88c80ba0bd4e000360f33e400800801835000c1c80540834e6700009480726c00f8000c0801b05065810801e041adc005a01e320003c1e05c8001201c03c001ec88e3800420803dcf005ad48028080011b013f4482ac080017f01ffd4819474dacc012a5bb8a0002c0ae9bd90000088018080545300c72880b46e6830019c0812db7000618809e08c3b402aa05a9d80008042fc800100802417117198801a02876c003a,
  0x3c0ec0054080dc51001bd480a00800d0f01956c804e6658500050064910001608227690000fc808a08009e30028508062077044002e0806e9f000390807408be957000028801662b29c003039e25c007808011d100747c812c0800ce300c51c802a08006ad004320813e072f9c0044080110b0194cc802a080189d00129880460801273276834821041d95400e60801bd700b03081c2025aa40034080036d6677f4823c43a8540160080044502e1f4801454ff040054080382101516480240802807000a9c801c0800d2d0306b4801421560c001c0802851037d3480183faa04002408466930000b480620803e65003b0080160266c400680993740010082eb310005648048082c0f900039c802a08000c708001af04590100060800fa1586344805a0d7dc000ae08011391fbf9c82720809dc3004600805205d86400020800c91182ca880a00800fd121c7988042119cac008a100001f080006b0d158100b4,
  0x80564d00135c805a0800b5d00192080360843c87000354801e0800fb30cc708801a082c7f50000bc8022080089f015b40801e080d9b50039b4806613ad78007e080259300eb8c81224fad0800fa08002a101d0c480661edb48015c08000a304bf0080860445640022080064d00ee50806e03f19403baac7a20021c0800a390028b880702baa18000e1596dc00160801ab91f2c008066080006523d89480080802359007454801c080d5130002c4802077c2840012041188006a080032926fa9c803608011c5006cd8804845f1c80048080017500d7b8801a0815ccd00016c80101965e4008c10b25c0406042750004a0802849017e0c80100e16b4004208006b957d1b8801408184f90018b08034080048b033cd880122aa134000e18ea68028e08024a107190c800c29fc84001c0814c6500027c8108080152520dc0c815e1fecb000480802b7b002860801c0800c89035d78801a,
  0x124408008a03596c004e0805a010042f8800a10a60400f0080098f07baa480020a997000b808015d7003cc08054033d98004a1f8ab4034003dcbc00120800eed32982080260814863001b1c811206909001040383a803160ab1a40114097be400120803c5b015b10802c6c3b68005a05b654002a08032b70071b0803a080af7500197480b00804bad01261c802a0800c951bf008807006e7480012090eac000208024df0030e080248e2e08002e0800185080081500f2dd00b00802441000b2c8040080cf4d00483c80120e7fd8001e02ea4c00240665dc0006080cc4d005bc88024080016700c8a0800808000f10142708282080ff71000e2480120828489000478854c01bb30008a1d23940016d83f3000080800071c85ac0806c0800335008368801c080243d01461080240804061000e28801e080946900090c800e08012bf0bdfd0805a08075fb00022c8064,
  0x8009ef00eee08006080037300bd24802a080970d0001808084089ba85000018800eb24a2c0046051b7000aa0d71ec02da0860e801f43ccaa0000c08068450003e880220937df500000c805408001c108001fd02118d00740d5e2401909b774400a40496f400160810d81001860800c080090795c208801e081719d0004d4805008c874700001c8034140a24009c04b83400680806ccb00025c8042074f68011a0803d2100d684808231f2c00008080076d02acb08064080c3cb0001688104168be0003a080f2b300011480b408014bd000aec80546ffbdc00020829bcd0000f8802e425694028202461800e408009f5b0a270800e0804751000b2480ccb18efc019e2d454000ac0800f7f001bd8800e081868300019c8064061c1400e6021f08016e07ca5c003c6a34bc0004080ada10016a4803601cb900006390d44000c3116f4007a,
  0x80085f0e06b4801e0800049058de08034887028001e1830cc002a08000df03f0d880c62077140014080223908d1dc80460800089049fc885d02ce368000208036cd000824800c2f8004000a080dfd50020e8804e080023309ae5480140803023049d44806a08011833a4dc08020052a8000de08000e903b804808a0800a75009b50825c0801ce10338b8800808019ed0037b8806c3234d000820801c81017fac80120803e63000b28802a192e04004a100004903440080402614800032c9d9c4002a080106953ce88812c080021d049d9082d01b3f50000c0e9d08009408011390310b0802a0802f510004bc8006080070904acd0800c081ea45001068803c0827e530001e080260ac2d400c4080184300b37c8006080035b02db40806c081d5db00031880181f9788003208147b3000854800c55e4b40064081160300269480a4080406d002ccc806416d6c4000c0806a3d004fec802c099634000a,
  0x8008f5003e6880100800fa300796880140800047a279c080280805b4b000870800e08012b50026bc800a08000ad0800463034d410012080092300546c80560805437000ef080060802ccf037cc4808a08001b7080032b009c510058080065b00c4e080300800a63012cc081b808007512d3a108384080002f56bac8802e04f2240024080009d02e3ec80020a5d60018c6ce038000408003351cb48080122eee4c002608050830061108024310d4800300be9b800940e8bc0000e129c34000654b2580004080141b007f50803c080039701c668806c080051701404080f886bc300174083cc3b000248806a1049f4002403050400600574a4012c1838dc010e08000bf267d98c3aa0622f400640809b450045fc80863ba43000160806e77000c9c80a8036cfc000c098dac900000c8062a1c2d80016080cc910093cc8008080179b0011cc800c08db5c004e0e5568007e07ac8c0048,
  0xb6f77b00000880cc6711b000fa757d040050080b56700182c8052085a185000048803608098410036fc804a0437f80046080a8550002f4803008052810048e48008554ecc004608097f7004ad0802c0800359080065b0079e9006008006fd041f08807011e1580374080094f02423083dc59407800028629f4002e080062b00a2a8804410b73000ba0db034001803cc740018080a379004ebc801608013d9002cd0804e0800c83298b0c800602b2480006080292100171c804a0ff598000a04b1bc005a08202370015c08024080560f003d38806802543800463024cc004801f554006e081ca7d0007d0801c080102100aa58814a526d34043a08000350480d0804808034bb0522a08024054d7800180a7faa9000008835e08001b7056e4480300800d3f00f5ac804e08044ab004830806c080e917006378803201e944000c0801d630011e480185d0d0c00720800053080006151a7190060,
  0x80115f00fbe08058080a5d9000cf0800c08002ef080047f00c82900180813fed001a2880306cf28800ba9208bc000c44154c000208002ab0061d88030ce64b800cc5331400004254ef800060801ab9004f5c802401ed5c000e0a1bd8006a0800827094aac80481f0a4c00a808018df004efc803c08011fb25821c81201d27040236082e771000a308012080207705968480101184ac0020249334000a061b48009608003fd085f5c808a080378d021558800e080748d0052b48016416df003c006ebb0001a321914001214b0280034080da050040b08020082b2950005b0805a6eb904004609323e3000030804e08001e700ac44800e08022850008f8804c080043f4dbd408168241710029c0800c25004c28800c080153d016c60802a08322d90001fc801e0800427021830803c073bc8001010e67801fa081f9b5000404800ac2da500036080068306dfbc806e,
  0x96b7e700000c829a2155e0005417f74800200801a2d00183880180804787003988801203763c00460dcb78000801d94800160803aa9052d1c80bc4cc69c004e08001190a4e188082029904009208046d5000da082020809c2b0013bc82a2080045d058da8803c5281600006020474002258e0f0005068101000ee0817afd0003fc803c080030109eb748032080c59b003908803a08000e506222c801e067128006e0340fc03881ac2740008a5544c000a0847b070000788084080081500dd10800c081e81700049880140800b1b04c91080220968f4002c0806d2500923c80d8040b34004c03009c0012165ee8007e080175d0179f4801a08035bf001228800635b54c000403264c0074080283d03370c824c0abee400d2270500005e0801ae3006354803208047390006a080760801d7b00099c8030086d84000208030a30005f08078,
  0x8001bb07f00880325c67dc01ec08210b300018481140862afd00002c801e080187700ad1884bc08003f59ea4d0800c080762d004eb8803421537000620ebd6c0076080f241000b40805423c478005601d27c0034a3f644005cd5b14c000a08176b30001f8801e0647ac002409318cd00003c8018080028d2026ec8036099dc8000e084925300004480460800db70068d0800c164958004208004270176c480b408025f9067ee4801206058800140832a0015a092877d00000c80780810b79000b64801201b3180074080078bc2921080240333e801963f87fc000e4c682000060800df300490c80fa021660053a080193300573c805c080062b006ff4801c08854ff00002480a408000a308000e994e23d00125a54b0000a080041b6df0ec800e08020b100436080060803cb5031eac802a0801021056c808028080215f01f11080242402b8004a780644000a0800199024fc080f6,
  0x80121f0097e0805008008150b86008016168c5400bc0d7d5c005a35c668003008090310051588070080099b0b2818809e27406400065b78a000d2385bdc00040801d63000c3c802a2761e000200eca2000a85a7fd0001e01e08c000a08024b5007440800e0802d070015ec80a0394c44007208005cf09030080060dc0d4008a088a083000060803e70813c0010b361cc00086d1b24014a0239e00088080c365001f508498080112703af208426080128f409344800c0ab15c001a080232f003ea8800a0803dbb06552c80080800b9b0033148010080919d000b94801e15fb280018a325b800140808d0002408006df00bb7880040698a0000e0811d4f00113c80340800ffb0030e4803808008c3002e7c802a418dd8001202f74c000c0800a978939fc804808099ad00121c809434248c01100800af102db14800608184150002088118,
  0x80094d001918809a08091bd0028bc80020816ec50002308192042e5c004c218f1c00541949f400480a65e4010401e164003c5834840040027774017603163000a20e14e40022022668000c08000d365a9f0805a16be1c00e001a9fc00f6080128f013e7080180802fdb00196080220801bd700107480ba23d94800060817bd90027248032b9a66800463130bc00ae08000593708f0c0360801d7d006d4481c409ce3c034009606e500000c80f206f4d80004080529700063080144861b8005a45b59c0042693d100010080007f10545080c0080032902fe50802008027170165708042080032b00d0fc805e0800fef001cb0800602cc040054060e1c0044080078b00e05c800a083091f000060804e37af64018808001c9080071f00d60d0010080a4ed00654c800c08019a30a0e24807a08006c5010858800608002d7065fd482860800da30308d083a8,
  0x80044f16cb24802c0801021001844800c08073850001f4801c0f48540006826530001226d3b40032823478002a08017f302507c80280814629001b548008d35bfc00420800eb90fc470802808024cb05e020802a0391d400121d14c801e6080615b005304809c4870ec000e080045d0044388024025e4000223fedfc004e0800025149fa0802408046df00553880b6138b0c01060818d5b0002a0825a0800e6b00dbf4833a08003fd6fef28802027ff580024038ed000642a7ab8000209458eb00001480343bf814005a120fd8008a0800a930d41fc80080802e01061e4c811a08019a9006130800408003fb0331c8803c08068590153908030c1cfb00008432740000a33bd3c00a4082c0a700010c818c3ea9040096080139d002260829808013f3004230806e080aca90008e4801c080b1f500537c8024080e66f00051c802a0800029170ac0c002080062b344f24802a,
  0x42dbc0206087bbed00002880cc08000e98807b0803a0335c4000c080017b05202c80300801d39007614803c080569b001b24805015194c006001a944004c0800eed002a9c819a08010bb000e0082680802d3b00b1308080217970010e3b2fe4005e080033503391880480822387000198802c248cf000400800fa703027080560804f81004cdc808e0800d8109fb28800e2a767c00640ab4e4b00000c80780441b4001859f16c000ecc58d800ac183ed00072080169f2d72e4807a022538000408008f5007c50809e080026500ce1480c00c7f2d300000484b033f73c0028,
]

theorem S0 : RSFrame.seg 52065136000000 52065136997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004545450104505104415104045141400104154005444545555410555151514515554115114545555454515554515514515155551555515455155555545554105145555555555555555514555555554154555555545555555554555154555155555555554555555554505555455155514555555414554555515555555155555555555555555555545515555555515555555555555554515555555155555555515455115555555555515155555545154555555155555555555555555545515515555554555555555555555555554555555555555545555555555555554555555555555555555555154555555555555555555555555555555545555555155555555555555555555515555555555555555555555555554554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065135991808 0x0 D0 7530 = true := by decide +kernel

theorem F : RSFrame.finOK 52065136000000 52065137000000 52065136997662 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004545450104505104415104045141400104154005444545555410555151514515554115114545555454515554515514515155551555515455155555545554105145555555555555555514555555554154555555545555555554555154555155555555554555555554505555455155514555555414554555515555555155555555555555555555545515555555515555555555555554515555555155555555515455115555555555515155555545154555555155555555555555555545515515555554555555555555555555554555555555555545555555555555554555555555555555555555154555555555555555555555555555555545555555155555555555555555555515555555555555555555555555554554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065136 * 1000000 ≤ n → n < 52065137 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065136000000 52065135991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065136 <= b) (hhi : b < 52065137) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065136 52065137 RSData.cov b hb hlo hhi
