-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065093
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:01.1142+00:00
-- url     : https://prove2.me/submissions/68af79e8-4fa6-44e4-b4f4-aea814023e60

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065093. Every even n in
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
  0x80384b039da480542831ac0020090df95000014800c1b7a0c001608005030cad708026080017f0347448012023b400018096d1000060800b6f0296e48012025ba00004080064d002b68801408000b33f3430804e0df3cc004e03a10801600255a8006260532c007e03e34802580891133000038803013fd78051c080071f003c508058080028d05d180801e0802861007d7c805408052c3009b94801e114f60002a4379c40024221334003e7404f80012083a14d0000dc803a08054eb000510802c08001397e2e28801c080075711b020806e7556840052082d81d0000608048112350008c08022b70007d880a6080877f007cec80120a39c8001e01a85c00960800e9b00792080060800a670067ec808c081589f0000ec80062f7a100040088ace5000030804221ce4c002ca1a84400120805b3d01c01080060225bc00de080562f01ea789618,
  0x82fb010000a480340802755023a3c803c0803c4f001c5c8012082d419000198801a025e8c009a1451a0002c01c988014829f0b8003246e8bc0106430b7802d80804c0f02ba4881a208003a908003b900d79500060e38f800503494a800600808ddf0021e880fa08000470800133061b0d002038397401b4034ac400062388000014080075700ef488054080047f07717080340800907010c9881800803491053418802c53f150002e430ca4000e0802acd0010a8802495c4b000300800cb50077508024080f4210000f8800c08b47ff000050804664fc4400c205cea0005e0802a010bbe3c80cc082214d00048c803218d678007e080005908001c9087f7d00280740c4003e053de000161b8ed40750080254b011e1480140c14fc00300800ce503d8ac80060d7c000016024aa40008080abf5005704804604a4d80002080651100238c808208005db00cf3080ea,
  0x800c89011e98805a08004bd00570c806208080470009b0800a024b1c009e04c1000018080529302b3f08636081937900028480de8eed4800240802627010ea0800408008db72a78880180800a81490c68800c19e510008022c6f0005208990f100003c808408029a7004314800808008a50057bc81920833131000070801008034450518d08018046f20003c10c518001e084699100006c8002080110b0015588004b5e4200002324bb40036080312d0012b0804021f8d0005a0ee98c000e349160022802479000944422180012082899d000834803c08020470e41ec804e0833ffb000330818008005990207f0848803ae2000e209846c0006080c4570005108026084e0cb000394801208002696e3020801808009d90028708090377b30004c0800a6301ab68800e392f440016136d7000200806bbd01de3082a008e17c7000070801e0800b2906fc94803c02a1f40018,
  0x80206904762880900809ebd0004c880207226a8001883dfc800240849ab3000460804608000bf019884802c08007bb07ff54809a0800c5b028a88801a06aebc00880800dc7103d94827e6e7548002209fe04008c080016100a4e480c408002bd04ebdc8176080521300965880600806f85003b98812c099e2001d2063a5c00ea08020a112a968812e01bcc4001605c160001e25c4dc0020407f0c001008003df17b6148026082a1800040800de515453080140eb738004c0f2610003e080134502812c817e0800f5b09334884d60801f0d001b1c805408532630000bc80d2727fc000040812e870014e880a20800e27025ddc80680887c250000a4805a0468d000c408003d10b9208802a25610400124a9430002a1d01fc0032067c88007e0800e8f038ccc8100080007f0800287160c8d400e4546a000220801e4d167154803209bf1800e201a7b40036,
  0x80016708001cd0459a100521394940012080013d01da7884261da204002c0b521c00180800713017e4c801e40c5c800460aac43d00000c80542ea6dc000208002e701ea708076080033b048c54802608006df007c8880460800b930a5294806c05c844000208005bf267190803608002e3021ac48004080733d00045c80020814545001798808a0809f430002ec8018d9868c0016457d28001a09bd19300001480ea055880003015b96000de08112eb00041c803a08051cb006b70842e08009fd275c6c801008002950440648014080109d04e1e48006080036d015140803c45fcc800122b39840082080048b0076e08056080102500cd5480e208017bf0d23f0820c0802773004ce880041bd1d000020a17f4005a08001bb00ce08803008023f3001cb8801c080560b00474080cc0804df90006a8801808001cf04d26880b40803455009750801a080028dda0d14804c08001af08001fd00f0b50054080026b06fda4801854b21400ba,
  0x6329c00220800377080079d0064990038024c58004008d081f000048803c08003a9059070803610db2c008c0817401000214800a080e07b0010f8808c01e80000a00d20c0018c080bf0b000be880c0081d7f100016880cc0ab390003208007cd002254801008027a700102c80080807b7700047c808204cae800c00a6518033c0ab300001a1c3cb4009cd80464002802817c00f857986c00161bbd18002c0801ad7005150803c02978800220800185080028107068d008c08024a1000c8c802a08003b900737880b40800f0703dcc0805e0812e6b00027c80e6080274d004f48800a08018c701e864800e08013d9004cd88010658428000e080c77f00040c800c0800d1f00bb1c816cc6477c00b00803419028c1c801827b0ec003a05a7380014080003b080004706875100a008013bb04d9d0802a04359c00c20661d800ba0805f95005804804c085936300012c82e861a694000e,
  0x800dd32f4e00802208407e900051c80240800d3f0acc748014160d3c001c080da8d000144814c08010fd00eaec802816cbb40026083b5af0006a0802e7911b400560800191cc7748801e08005115a3afc80b22139a8009808595bd0000c8840608047bf029784809808004fd085474800a08023d511c478803c08000c50ee44080145fbad8001091d6e800660800233034e54800c075144003e080033b07b35880be730d7c0150104c1c00620802327000a48808403d270002808000c708001c902fb2100020803db5004c9c802e08001010c0c008024250b180044c707f000122d484400180b9f17b000004806a080152500223880e00808587005818838a0800a3d01778c8016080095f043398804808008210067f880f60801d4b01118482480801c4b10af9c80a819941400ee0800035080055d060db1003c080019908001eb0c01990048081cf3d0001388012084e7c000810d414001e0557c8002a0ef2f40054,
  0x8033d300ea2c809a1d9c5800362932d400b6794b30021a082349b00009c8192080121d017808800e080004772d81c805a07fdd8002808001a3080024b0578590510080052900c8888072080a2470029ac803e8183c8000c080e963005ce08016822da400b031be9c0046080370700c55880122aeebc003e425a68002a662804001008a655f000024800208004c1c32f3080040211680030080068528d2688002051c440036d8bc48009c3aca20000a03297c001a5d0d18004e176f5c003c0801369001ccc801e23bd98001e080298301ed9c804ca64004014018166402860802c230073c8811008000c50122a883dc45e430001209bb71100000c801e150ff00014b6a358002a0800da30032b4802a03a4600030080079f00c1c080a00800373018d80802c081b671001318801e0963740022082743d00022880b408004cf00aec08020,
  0x8008e9011ee080180802be7005c1080180e7b40005608023a70007c4801c0a064400ce080065500e3c0802a01bf1c001e08074b9000730805a0800eb90d2d848030080003d0a6dcc802a080c317005398802a08018df2005cc800a08004bd10db2080120806d0d0170ac802001dc8c0030026b2400fa080002b08003372acd0900fc243030000608075b900060c804a05f830005a189fc400960800407021d1085da035c6400180803d8500053480140e3014001808017d502810c80220ac11000264c6c9c003c0800aab07c9ac802a0620c800163d196401344721bc001208017a500fbe080cc081fc99000098801c08008290055b0801208039a10059c4807808006a30bec448014080082725f274800a080d7fb003fc080c208195bb0000bc806c080667d001c3c8070082313500108c8008091f44700001c800c01ac4400280809caf000c84807208000490cdbd8803608059f501320c801e2764800002,
  0x800199016530802cd83148001c834a800030080004976bba08012080044306daac8002085d42500002880403351180062a8cea400a2552bb000280804c2d0314a0807e080003508000430c7fed00860808699000218837004b2b800240bc25002820802fa505f63480502f92b400160ec160005408043bd051408802a07d67c000e08009c702969881080829393000088816c0839db7000060806608043c70005348032083ad8d0000d080240801e2b0449f880180800805013dd8802208001e702850c803e08000650f4a3880780801a7b00b888805408070630006a080760800d4f34c314801a080031d011000802e6e130c000e417cc800a005dbe80368036cb8002232e014008a03996003aa080c8a1000a64806602f20000161cd2bc001e08001b108002ef050839000604617c002008005bf007994806c46a79400580324fc00140a98f400a60bf37000d8,
  0xc8fdd9000004822608027b304cb608012080094d058fd480360800053080078b037cb1000608000952a015c8030093f2400245fbbb400bca8f80c002408005996784e48024081f7cb0000ac80460800fe90019f8817c086d34f00011082d403256800b012078800ba2d0e24008205bef000181d9a60003c12e118001808105f10001f880962ef0bc005c3c8a34001e08004070fd7788022082272d000804801a081aa4d0019a0804e0800cb50a324c810645a998000e081621700277c80a60800503da74b0804a0814c9b00370c80180802a730006bc80280800b570233c4803c07755c005001b85400880800b93042f0c8018080305b00168c82d61786680164082a4a30001908094080abb90011b8803e08054350012348228142084027608029230503b0801608a522700009c801408007c900a274803a08016e1006ee8805a08001fdb97d7480ce083fdd3000158800c281360001808004490046d08010,
  0x8491a401a407c764017676a060021c779be800240809e8f0007a08048080064db3a830801207c51c007e09b522b000010801008012b90c38708008d9c7800004080151f09178880780808cad004188803c0801b230023d0801208005cf5ebc6c80667012e00020082a60002208000a73aa694805c1bcfc400220d752000a4080bc6f001e88851408244330003f0804808001a5288a20804808001df00ba30801e081f069000114803818b2fc00701695cc01b2087e505000020802208002d708002dd00ec650006040d700026080549d00a8c4800c700ed4001208058ff01a558805208020ab0079bc80a8080011b3a5fcc80d40830c3b00020c819e062210011297569c0008080115f00530c804808174eb002c8480880802e9301a91c8090080009508002690182dd00aa0815a550003588028080582701cc08810a52861c000a03c030001e08012af00f1ec801408323c016806128c0108,
  0x69790c00160800c5f12e38880740a87f0007c080094d091a58801208000c5017d24800c08011a10070a480360802ff9000bd080fe0806ebd000cac80be083235f0006a88012080013306255c80fe605258007e3592c4001c08003f10fd8fc8056080052f059dc8804008025190dff3881589fd3580058082d5dd000bb8800e0841689000434800608250a5000410803c080201106e9d88028080cd3d000d9880f8080051500b4e880d608009050bde7c8228074ed400fe3d6cc00466081bd79000084803623b5d8001a08001fd01126c807e0802e330188a8800a8a9e7c005408002ef10e8dc806870e65c0078b0c5c40096053cb0000c03c988000a03c99c005009b34e1000014801882d884009004dbe4005408002950101d4803a281748001245eea40018080159708e644801e08032ed0071888026080444b035354813009c174006e4727e0019008000d32703c08216,
  0x8010930026048024080016100a794802a14c2c800140801c8b00bf60801608003371fef0c805a0800ab517820080ae080047fc8183480b4080038b077c948036080035b0293d0803c0247f8014008002dd251198805808003d70db49880fc0fc510043808002a52d8dc0801a080260b0068a4802a14c2d8001e096d7dd0000148040081ea1f0006e4809c08032f901737c805c19de4c00c6080060d020800801e08002b304f6648096036538003c04e7a0000a08ef1a100003c804e0854c0500009080380803bb900c500808a17ebec004290c0c80048c9c458001c2bf560000e16a7d4001208000ad1baee0800a080037712e2ec801e59ec50002044b8b0004e0800e3b06d7a4818a3e14e00026080040702514480245e9e640018253d5400240800709004ef48016080163302d7f880141610c00016719d0c00ce5b4d3800340307500066080064989f07c8410,
  0x80012508002090106090048080047f004ae880020801ef70022e4809ca6d5c400a801ddec000a04ebb80642080033d00837c82c61b33e8002236f744001a100003532b090803053bbd000400800ad900edf0805a08017cb00b3948002080061f0118e88012080035f014cb48028080026b079d64802a082d8fb0001508036a9956c002a0800053080007113d491000c047c280024080018513f6b0802a0858a3500021c800e4dfc80004008056f3004500801a0881a2d00002c80c69808c0001208021e5070ef48028932cf40026019e80007e08005a70ccb2c803cbfe7a40012384d28005abc396c0042154d3005220877519000044824c0ffa3c00460801bd10041288050080f17b003c28805a27a04c001230de100022466d64000c12d9bc00440802a55000734802a0801a6915b2a88010080a5dd00034880500814afb001568800a02529c001404ab3c007c,
  0x80ea85002100807227050400d267be88021c04134000200805147014000818408009354eb9888006080b43d00483c8024080259d00099c803c021ffc004a048e9800180805d650012b8800a08129e50000e4800c080013301aa5480c02df24c035408013570a8f5480140245e400241cc6540012080010f08001510b468100361617ac00520803635001a70801e17b9ec00ba41f64000542eb0780006080010708001d300d6750050080c2cf001aa4802a082016d0001e880582bb49800ae08159670003b4808c1e43c40024085456b00035c8046022ce0005008007c900208085642ebc8802ac0c14200072099c25900001c801008043af031ddc80120a987800425d111c00f00813a8f0003b4800c0520bc002c080015d00acdc804c08002ab04dcc4800808bc85500004c805408007db08434c800a29ac00004408000ad02a0f88012199d3c00100d7f4c0006,
  0xf318c003c081c79f0002348038376e74002e01a9d000780802777015c00802c69f178000613678c00102aa31400c6c9a6b0000e080156b001f34800a080051b0216c0802401e31800c001c5480032080011502c9fc80300512bc00660800b5100ef3880581a5a2800180800d1f006fd8814c0800b9b00fbf080c608017ff142bc48046081d953000b88804e0800eb106165c80540eb224007844124c00082480e400dc06854403a40801583000ca480a69dd7a8002607a2540016080121d008d90804e08001c101b024800c03f00c002a080139300ff18802a080ab050023f4804430149c001009069c008c029b64016008005d52d9c54818844edcc024008013bb009a84807ed99da8005808308710000d880062af2ac000e0f367000607fd7100072035b5400ca0803cdd021e88808c13ce4000a0,
  0x8000e90f8a84801e07ff080012251094007802bbe4000e0803af301a1288046090be330000548092081880b0007d88016080089b028e9c809808002e717326480a2287798057c031c30025205ebf40058086f86b00003c809e0800347065c0080400800ce3001c80801a08007551a1dcc801e08017090010d08010940bf000300bf3d0000608000b5386acc80360802e570024a880080802755078cf8801c0cd2f00018082e459000120800c0960ccf00001880180383b8005011b3e80010089fd9d000018801a783fac00d6828258003c08023351314c08032080db55001a6c80720800599004ef880c006e8e8012c080446f03ec6083d80b7170034e025abc0058080008b08001370dc2cd006e01cce8004c2f0010003c080210d0058688006081447300021c8018070c2c00060766b00096080146f0335f4800c08007ed0027fc80062bd3a0001ac71074001c,
  0x81741d00034084f20800ffb4afe3c8028b0def40030082942f000114804e0800161024810801806e9a0001205e8fc00063ee2f0005c08009f7a8bfd882d408002cf0581d0826a0815ef9000e7c8030080132d21e724800e02f68000180804087000850802a0d8644000c0801d95000acc801202c9c000042fbd28001a0800949002cec800a08002ef0800371019d71002a09aa640044080124131c2d4808e08004b102c2c8809c080ae2b00234080320800b7b026474804608001df008fd080022ebc4c003c08029ab05e04c800c25b6dc0010080100f008754800e08001fd4b218081180306f0007a7742cc018001daa401ce08000e305a6408258080032b281bd082ce3b7534008ca2beac00042c76b4002a08000fb0ab000800608009f500300c806c08002cf0176f48054084315f000414803e09c9d4d000008807e0802635009d94801851560c000608001910233c0807621f8dc0048,
  0x7e3d08000e0803059000fa4803a03b898006008003050394c880360808105012c6c800608024a1002bb0800e689d1400a21cc0700078087fe0100004082980800295014d9081800808e7f0005d0801a0aff240028080856d0008dc803e08628970000508030160e500006085b28300004c801e0805093017a288012080771d001b2c8064082f44009c080044914493c809c028b3c00f8d23ff4002a1479c800126c3ddc0042081b5c50011e0807802731000060834231000664803a08004c1025a70800203967c0112080009708000b302e45901aa0aa6940198080045d02922c8114071c1c0366052d7000020801b0501acd4800a080010725b8b8800e080952100962c801044db1c00620800199217e6880282457a8007a080416b00b374803a6adac0000e08011fb348c4c806408000a70605dc80201132cc001e08019c7004ae08028082e123000270802613463c0042,
  0x147310001e080035f0d4e3c803652bc98000c0800685151730801c96e0e80014501eb0001c080033b017688808a6abe3401800804c8d00497484400835e310000648142058aa000380359500018080bbed004180806c08002f900b7e8807608ca4e300006c800608001cf031350801e08b50c001a0beb4000180c50b0000497f7580014535360002e0359c4006808077f300124c8004080675b0002dc800292ea38012608018df21f5148072080155f063e188142082662d0002dc80060800dc7011c88801e0803fe9001f2c80c80804c4b001cac80cc08021a101c79c80040800133db5e7480022841c800b80800ce545c4f8801808013d5002bc8800c391d40015c2cd888000226f78c00360a3f63f00000880303117c80238080e8eb0020588324080030101f080801a08c8fc001805b654001ec8f3e00054036c88006008005f30102b88010,
  0x800cf705689880428751cc003c201264001e4d1ed00008080138700a720801e080134510ca6c800410000251dba7c800c24ce7c004202aa80008c08023ad0067e881de0800aab002c64803830892c016e0800e2101bee08040080048b022260807e080ba2b00317480780800049032fdc80f20804541000df0802e02841c011ca0e8d4006a080078b0b6208801408023b100dd80802a17fd0401020808fb700f4488004022f200066194034005a0801db7051660800e02d3c4001001ecfc003c6953f400500de16400c40800a9328b23480663a81c8031408020ed0a7030800c1ec928003001e1b80022080ca73000174807e08001672da668812e0804d51010cc4819608002a50bffd0841608046c90034ac80040800db7001c74800e0a8440000a0e3d54000608010b1005d60806e9eee44000a0fc6f00024080018d0a2f4880060800359192d8c8026,
  0x50e94005a080043f003ee0822c080049300a1e880062e4b2c000e0800f590187a08030582a4000be08039eb011d9c800603df0800506dbb78003c6e75e0043808007c90a4bd082400800293041a7080104b9e70000e294d94001049f5fc000c081320500147c800c088b0ff0000fc8030080092b12908480120800a75003660808c0813c870002a88094082748700006081a6081a17d00051480301883a4002a080bafd0019a0808e079044013e080e639003a98806c080118100ab30818008312eb000090800808000df08000ef0474a1031e01c334010819009c000c0800e6b00a4cc80a67e2610001808002950d1a00804a080013308001df0b567d001066c264001208007f7002e38805c0e8730003a08007c300428480b40800b230112a4808a0802e9300078080982490d001c0080899b0040b080020349fc003008a4f210000dc80a00b177400500811543000334801817613402da,
  0x6082800d831db98000c0851197000060802a74f28c0036080247f0281a0819a1a46940040080201d08f694830c670e5400200802a2f007b7c801e08023f90033e8802e080002922b8ac805008bad13000014800a08b24e30000788012081da6d0006b48050080b8c100581c8196081b6970002e880c2020c2c00340338c4007a081bfd900012880fa08005ab03561c801a1e301000160800821009dbc804408005db876404800c080035977a344805808008e9001f74803c080065323dc6c805c0801aad1bef5481a2080007f0541e080d208031d5045e1c8056080297501055080240800985024a18801e0808a41001784805a2b06d800041b165002ae0e3a4400161bd06800d808003cb0532988158085fb970000688024078160000c08005cf009f38801e08092d7009344801208292030000f88004080493d00102080960876b25000144804e0800841032d4880143683f0002808000b3028320801e0800b9b0027248008,
  0x80571f000654803c08055f3010cd480149c51bc001808011050405448028571ac400320db688000a080e21900453c80b434d73c0236080112d0228d083cc0801297002368803c774ec0000a08001b100bd848024082662f00020480020832d550000a08040019c200018d12bf0003c08001fd183b88802c036520008808032c900099080a271334c002610e34000de0800b15016ef481a40ab9dc0058022df400866ece0000306fa22000360801da701da1c8004084b51b00018c802a080034700f168801808006474d4ca8801e0801a3501335c80060803c0d0018608002928714005208020631649588078789b5800060814bb70014dc816208019a3002178803c08002e300d6808018330750005a04e93c0036080249b005250800c2458c8006c08005cf09c6c0806608000890213fc809e0800cf1001168802808c5939000048806208195c002201c860003c,
  0x800c73003c3080500812fcd0001f0800c096c58002a047224004860a62401e4361fbc0164080d27900592c802e080f7790007f88030080050b006fd880c008002dd015b588012019f44001a0265d0004c08002ef00a6688030d1abe8006608006d90a09ec800208008270404d8800ace03340056159b78002a081649b0004c4802a0802051002b6080b409ee88000c080065b004ea0812608021dd003cf481f80976f400a60809bb7003e88803208000b50c445480a263e570001c08001850102a8807e0a313f500000c80c8086e0cf0000448072023858028e080150b01feac801c83fcac0018066444004a0c5ff000840a45d80034080ccd1000600807808904af0000308048097c80005a081254b000f24802602db8000660813eef00068c805e082fbd50000a880421be754017c80b0ac01500801afb006284816c080058f61f46480060543a8001e,
  0x8003a9145d708018080029300ab6080120950a5b00000c80d20807fb5001f08805a080440b01f974800c0d18ec0042178608000808005ab23ac2880ae0883f2d00004c8006083589d0000b0801e5768b4001808036cd000a1c80420202a0016c0801471009dc881ce08015f7005d5480c808005775ccbfc80060ef830002a203d94005222f008062a0801ac913ff8c801e08001a501d2c880440a2d0000040886aeb0000a8806819f58800180b31b800120808eff00a0b48028494b5c001e080145906e988800e0813edd0017748096352600007208018670335d48060066014002e0801105007800803608053db0243548008024d94007666d75800fe08028ed009034804602c910002408029e9002aa88014591aa0000a08002cf1f917c80021c5d58005a0802bfd005804803a40b1e0002c8d908802260ab17403e413322400084fb784000a,
  0x6a5478008230483c002608001f7007b088036b459d4004e080d70900406080900991c0003a081e5bd000354801e08000b5080033d0405910042080097102240480c043f8b40188186a9406fa04ad780098329678000c0800f950046408016080083f009da4808c0814563000f4c801202a7a8000c08031a9001240802214a2f40018105744000621eac0003c11f4480018080b3ed000858800c71fd0000060800e21005ba4804a1164e000c408011a70072d8802605098400ac08005274cfcd480360804c0702cc88802c0803605000770802e02dedc0092080043fb5d47080900808cc50005b0800a51f24c003204ead8001c0800eb11547a0800608006170bd0cc80a208179db0004b083f2088fdb90000dc811809e8a400860808687005710810ebf0ca400220fa650004208002410272dc8024083de610001a4802a080baa3000150802a080006108000ad02b4054006,
  0x17d0b403c01a6bec0234080e417000a2c804a6ddc80000abf928c003017befc00c84185ac002208003d19b14088060080002b763d888014085fb75000050801213e094002a0800095d62dd880544632d00006080092b005adc80460806443007f088020079f28002e080175d0019a48014072f64009a08000b3027660805082c4000084c23ab8007c08000b508003710a0e01001a08002c51874848022080b5d500019880a408002a100a0c0806c2b2208007201d0840096082036300045880240800fa12e2110800c02232800120802363017a5c802a04258000064dc834009a0555c00014620198075008001f3434e488060086962f000028801c4a0580006808001fd08003d1019d51003a080011501890c80120800955001f38805641d16c00ee080b5790001b0800607a964013a8893d000060802dd300b3bc80240845d9700011c802e09e5200014,
  0x81dcf3000df080a808015cd035b6084f80804f910003d0803415dd88004e08075fb005cdc803845191c00461adc30006e080006b0ae7b48016080015b8960e880540801273011c40800e405ba4002e605448003c089bb0003c0809539002748807e080061f19c92c80304ef8dc0056083655d0004f0801008003adcf41d080140800acf2fa8788030080089b9e9ea880060816e5b0016b480189e7394001e0801d6908c290801608000d308000fb0330cd0008080c1030059b480e808008dd003804806807c0b4013c080bd61000924822e054f0004920800755001f5c81283ec824000611e1800028080177729fa908026cb41b4000608494bd0000f88040247a58005a0809e47000bac800ca2dc44001e0800f4d55c710800ec1513400300363dc000a083b581000540801a0f10dc00840800b8d00b4dc805a0816211000910802a6fb5fc014a0801c4f0009e881de08002f5021ad48018,
  0x8003ad06a4808046082bd930006b4802404596c0036200f40000839ffd000220802ec100110480120800b2d174768802a1a1654001a265340002259d6e40042020328001e080ceb7000d5c802c40429c003a08e6d8b000030800c025f68005a08000a71e2b2c8018080a0ab0049ec801a08008bf0031c0805e0808ab50079bc8002508e80004e275f84003408018d7006c0c8044278ce400220276300012080022308002390311dd004a25e5d8017a734674012006168402ec05cd240048080001f0cd71c806202db9800465bf17c01ee08054c50006d0819008211f7000090811608065f300481c801208000ad0a28c080060837da50005548082084301500009080600802ecd000690801e0354e4000c08028df000594804808000ad063e64803c08f5713000024801a0809b77001ae0800c08557b900008880580f41280098a97be801720a419c00aa,
  0x80252709d934807e055928006c081d413001430817a0431fc00a202dba8025601bfe4000c20e32c004408022e1035c8c806608024a101a4e0800a080091d00410480020808423000fb88004100001d080004351438100020800b2d0042f4807c6b4eac015e080028d00d73884729400a4000608102bf0022988066aafb2c004808e3ec001405557c006a08005d10556808014080f94f000a888016080144d00cb3480020c2ae80096087814b00013c800a20f1d8004e0802fc305b3ec80080800e09455314812408004074c089c809808bf5400c6075058003008082cf00e8e880a2696d9c001622426800060802e190083ac80240801aa7011e8c8038080112707f45487bc0bf054004e3e5d30002208006850712d4800c08028c100240c80120801a23005d308006080095f537d2c8006362bc80014491db0001c0804a7d01c12880380326c8001e03c6dc0036,
  0x2bd498006a034a9400180820e2b000bac806809203c00540800287367ae4804c13dacc005464a8ec0026080142f028be0805e080035f00d014806205d2e000640f5bc8003c18de6000b608038c90148c4800403b9c4000c0801d7504601480a20be29000560801db3000c5c80dc11f64c0176024980032a08004d501dc9c810204017801f2080103d002564804208024f70016c0805a080118102d0a480220800e7500118880660800d033c5f64804ec33d20002c48e30800ac080002508002651f50f1003c2cc5980030080733d0005b8803008000ad09ed188032080d1d5004024808e0ef7d80012a59a74000802d41c0082080029501134084340800fd9002798801c043c20002a0801e4d00207c80ae081cc25001a1080a2080096b019bcc8002053e18003a0c89c4003605f0b80024080011518c900803c0b371800140e2360004e,
  0xf6a14001a0d44e8000608070ed001b1480f6900560000a08010fd05454c801208039bb01e6d8803c08000c7156f908002080052f003d54801e0c66b00126085dc1100019480a819ccdc00b205aa500030080063d0051f0800e0f4acc008805edac003608005a7013a588074019ed00388082393b0008408060083d0190003008366080358f022d4c803216aa100024082142d000ea8801c081942f00015080562b22cc00520690000036089cc6700009c80d22982f000723b592c00061f0b0000380802441099f70800c551dc8003411f070008c62c278004c0801e2b0023a080780420900098080ce150019c08078098278f000010800c65e1380018089c295000038801808052c3000478801c0938a000120801ad7027f84801a53b7a800f40802419006a208356080153d01d914812011b8f402f83736ec0002032a80000c,
  0x8092d7000a98808c0196d0002293245400080800f7f006c34803c7a0c9c000a08069e5006090802a03eacc001e100016f0b5aa0803009c90000c00da88002060800fe905233c8180824ec4015a1683c00078080094f025cb080aa08000b3030494c138080049d006e6c80101734e40054692dfc000601d7480042082a47900008480063c511800021816e400ac029c4c003068241c002a02aa68005a061c5c0042026520011c0856adf0001a8802e080028702ec5c8018b1888c003c0812407000144800608470dd000258805401b09000146f8c78001008007db02122880265bf424000c6902bc003014313400ae37d82800640bab40001a080015b08002650233ed001e080c49900229081300900ab700003086e615361c011208027b9023b80800808084cd000af080180800ce318c8c0802e08001a3080026503465d000c,
  0x80085108000c80ee08009590033d8800e082009f0001dc800a080427301cde88048080085f002628803c31a40001580800097023570825e080024105a2fc81301030bc011c0803bff034ffc8196083032f0003f0803c08008ef31a2c8801a069e84007e05fd9801ea08009350ee50c803c0854cb500012c805c08009253a018480ded44508002406496000165e16ac001e0800dd31654388008080025f0a79688054080f1ed00170080040801307029778803608010f3056364801a08017950009f880100800a390051a88006080f3670040748018080035b04479c80540842e33000054807a08abe570000a080a2185adc0046490050001e1625dc008a0800025080002f0666c1018e080037103b14c838a024dd001da0804ce100073c82940808ec7010994800a080038b8f1c60805608013bb002dec803a081a82b00030080140808bfd00023880700d3a8800060802c3900198c80180800af1227d84804430a4fc009409f9840012,
  0x80060d3ace6c802a0800295036060808a0804d1b03f744806608000ad0d3a4084940a1fbdb000008800602ad0c00040805d0b006fb480840801a9300a4f480da08001a5193bf880420c42fb500000480160801fbb0017e8805a2759ac002c08774fd000094802202db58003c0df0b0005a05def4001a6fd348008a193c84004e239948000408038c5010290811c4a9888000a08011c300a11c800c3930b40014080864d0001cc8052080006b08000bf02f881004e8ae81400840802c090005ac8042080402b004b4880061cf6d4000e0831b0002213cac400a8045aec00c80801915001acc80a050b4dc0066042c0000d4ada7a8005808006110b6178879a1ae6fc000c05512c000c4f486c003a20f0d0001808000a7a52d60800e042884007208254bf0006a0801e3f6adc003a080008b0af9b0800c3ba1080014080ae4d005dd0804e,
  0x19e2c006419829400380d2c7c011e027270009237ed1c049246f208003666a214015a0273a8002001ea48001213199c000a08008ad0845d080141560f800340821f73000240801428cf78001c1757a00048256b9000240800a7511c868801e2ee60c002c062704014a115a20021a5872bc00180804f070019ec80d208014cb083c88801e3a0b84000e3e830001a4082008d00120881a40802e5b0020f0800a0a384ed00000c80a208002570145c88050701f98001808001f303ab9881d2080009d0800335037d3500508ac94c0004029b8c00421b181800303110b8003208ce17d000074801014d84c001e0880f8001201a3f4009601a088000205982400060834d830001b880700841ac70001c880420801fd301209c807a080023307b7a0821c089a6c9000028802a5916bc0010,
  0x86b9000004086cdaf0000d882ded289a402ec0805107000e4c80780802861036ccc802a080071f1ebe2080060802c2300051c804802d1a4002c0bcee4900000480120267f8003a078ec4007808016d9011184806201b220000a0800551004cec80020ab518002808043f90008e8808c08021410371e0800c058948010608027c50014348038092f68500001483a208023f3002738801c082589d000210802a09504c0012c2c9e800d20800c41002694803e081eeef00179881180872b1b000078800c0810751000390802a1e09e400120801981000b288014080139d00391080940800de71243c880840899d9700006080661cfe9c0042080067f81a83080081dddc0006008062d701ef80804e082c35900020c80e41c4d64008408000c102c39c801e082f5310001e880be065394003208003050a9ce880be08077ef00078c81b80808ce900dc1c80309171ac0028a040c4001805f9dc0044,
  0x89359500004c802e0800371040398808ad5908400e4afd124006c08001b135ebe480060849dab00010880082831c800060801835037f24800408010c9004df4802028ca5c00040286d400fe080010f011e00805a08140db000434805802dce402a0080043f009c6c85d8673fe4000c0801b5500841c80660802e9d00bcd88058100000d4a6a78804a0804eb50004dc80103b65140014b3c4dc00d0bfeb0c0038082068300022c8024080a6ff00bc5c800a0875cd70000f0802017419000160a1845300000c80320801f4b005600803a0800e59359c7c8044082341d0001048048080642700f74c80662dbc3800220804adb02df84801803b16c002006b7bc003c080292300659c801208321730000f88016050b4400140801fbb003b5c8114210854021a0935ca300001881761f02940034081f9090006fc802c080015d30f52c80100800607302034801e09d0e0001a05a8d40036,
  0x808c8900225080022810a4001864063c00420800577008e5880223619bc0104513154012c0279a4035a08009350034a08210045100003003b96000a2080438d0065a480160885775000090800608000e904f3d4800604eee80024080018529f310803208008f90077ec804608008c3314ca08020088605d00002081c808004d51cf6308010080a8550006f0803008009590319b0803c09bf58001e08021490f1a34804814d8dc007e0802f51000870802008009efa229b08034080357702bab8805a0803991000d2c8006080a7e3000168804e01eabc003e08012412c29f081300800e710425d0816408001758effa8809408003c701308083080805a9d0030d0806a1a6904001e082bcf100096080320806b41004dbc8022038a78001a97d1dc002a29915000c608096a7002cec804007e3b4001431fbc400820805da9003c48800605141400aa172078006408013ff1b58508026,
  0x800a810b674480100818707000edc80860802285002888804e080035f5b8a248252086adbd00009882f202430c000e080ecc90001488030165e68000451b7f000140800985004b58802e022a4c000e08371d50006d0803c0802b2701be78809654be0c008808043a902de4c801407588c0066027008003c0826a3d0000d080340800373284568801a07f864003c0806109018ac48052038328003206e29c0010a8ed8400020801d35081790807c08c847d000018809001f2d80036269394001ed59cf000480800755005ac080f0087ef55000060862a3c135c01e06599dc00ba08023c5001a88808c080273500b140800a0800e951773cc800e0800f67003ef08012a7b64c00180c121c001813fbf4000c0801ff30105f4805a8b2a40004609368400260ba3e80016080207d005eec801224955800020700e40034080134f0b3e2c807e,
  0x80fd190007248048080007f022bf48054080102534af5c800c08beea300001480040804ded0003e4801e08003fb0050708044c5097800280801ca3027be880260805363002224807608001750098a081440ca758002408040b700d8f08066081297d000294855e09be1cd0000188024080003d08004a303e1c1002a3631ec00120804819000438800e080329f000854809a08008f5062538805018fe08001e06dff4002803225c002c9adf3c00820330f0000227c6f4005a0291e800cc08020330f30e082288444f00124080efe1005bc8806295900c0192020a20006c061cd80046080025901c3a4804e02be60003c0802d49003918806808052c7001aa88190080002b28b0a8805a1ba07400a8066abc007a0805fa10130c0800a242694014a08000fb05aa68801aa6969c00280a8276700000c80020804d9b017890800a08063c500882c802601e1f000047ef0d80122,
  0x8000d3028698804404e200002808010c94a2590803608002c50537cc800e080004308780880043c7fe000b008001f30137c0800c023ca8008e2f166c007808079ab00663c800820bbc4005402228c000417e7f4005a08051710005b88014034400004008132a10004808078087ac2300003080500487d0004c08054c50046f880d20801319002ff4862403ac8c002a3ac3f802b208003a100732c804408447c001c059784000208008bd03e7b0805a8e9fcc000a08001bb6b8488802a08002e7035004802461005c000e5a5510002e080025917061c800208004bd004d30801818f5e00054095c48002a0801d410039bc80360801a6b07bc98803c0806779019d0080300223a0000a5b34dc008c1529ec024017c944006a080914500d1a080fe0805345002bdc80d630ab480152046e7400940800e172955b480740804e4f000f7c8120,
  0x4fd38000c3a3f9000480f48a0004c080032b03fa6880140800191033e20800a0808cdd0059ac80860802e030085008010080015100b76081081017f0014608389f300010c81f0080025f010a4c82ae0801c13013448800a0800977064c44800e08000c526d308800a0803367007dc480c6027108001408011a54782b0801c0b3e9800d408015bb0b953081b4082d4cf0001f8801808013270eea588078080021d006cd88002080169700f41c8046208158000808003c7007118803c0802263128b70805ad42d2c003a0d9b4800680802507005cd8801008030710008e880080802db300f99881bc080f5210002b0805860144001b8081f3e500041080121b6ddc00044e6b04003e0800e9b3d8668841a02d8ec01f808011f506552480047b18fc0030634c1400a8080079f05400c803c0806f830108e48074082379b00013c801c41dfcc002a08001cd04b720803008005ab036f0080260800de7077d448016,
  0x800cc70027b080820800c9100a97480ea080006d038ef8811c68b7e0011a08047c300a56481b002caa4000608001991165008004080642100c7688008080296506f7e88034080002514d180802401f128000608005a71dc6c480800bb94c0016080144d005100801808045530012f0800e062a44003a080156b047f40802a04de44014c08057130007c480880a6b6c0030b420ac02040800373007d0480060800a13201390814c087d5800640806c6500381081c2080015b029e44801208032ad0006188014040e20003602e37c0064080259300393c805001bfdc001e0ba2f0004208001c900a0b48016080045504e1e0808a08006b90048e48144080096b07bb7c808602b7f800520ce874011a08055270013e082060e9ad4001208006c58f5330802a080112d0015a482ac08001250811c4819606ce5800ae01f9bc0006974af0008024497000ac0800da349bb288008,
  0xdbc15800640578a00012362f64002a03b0880032282cc4003c08000590996ec8058230b1400501cfa24011808000890cacd480c80af7b40028209ed4000210000a3069cf8800a08002ab15c534800c080016f0a37c4802a0800841005b98801202d11401f4080335f004a5c803a0800f31004b78806e080107900cddc80160a9020004e0802cb300ac44804408010c1001e5c8010198bdc003801ab1c0336080742d003f8080e408011c3007508812ab69f1c01dc6821ec002208000e3080022301162900240d3020008c084cf79000098801008b94f5000078801401f040001204134400160800f530d917080c8080003b080003d6fda6100c0a5e2a002100ee3400016080139d00dcd480c60800503d48848803608000590438848006080015104d0d08032080c2530002bc80e408310b100020c8016080026902dd98801e080a289008ebc803614fc70001e8c56140092,
  0x800871c06d3080b81df700009808009230384d080a878c38000e4080cb6300020881061bafd40236b99d400172080062b82658482a80231d4000a05bde8003608004e1019b2480660800bcf0093c080720228b400501bbbb4002a71e32800820801241003264803c080312100092480721257a8005a080319f0006848018080240b0093fc80200804df901994c801e08001c900a4d880702cfb08000813d648006c0e9ea0008411cc18001838e378001e080156b007ec4805e0804847004ef08038089a400126088af4700004480ba08009490031008220080046905934081ee080618b016874822e08005ad0095d88058085580b000198801a26c5f400460800e7d41227880b408000efd997d0802608023b1014f2480820800493078ea0801e081141f000f0c80486859440104138cf40006080061101018080220804b490270fc80620807c49000e98808e0e4984001a,
  0x8155150001e8803c032e70000a08000c11daad480183eb3ec0072080d211000858800c1d43f000a40810c87000218807e06385c0054039994005a01acf0001604e17400020801f1b0312a080120803a63012f34802206f648005a6593f4004e080667d01a8c8805a0800119012fb480561337a800603463a80004080090710b60080d808001af0603f0806e080621700356c80a8080cc2b001ea480e808346eb000804837a08024670350e080280812ed7000450800e080250106b36c803c08003df003a4c80dc02120400d8c4e414015c08013810023c4801a9a07f8005a0241ac008e08655b100007880140d74b000a808004c100386080240802777013648816c7c47c0001a08016b500205c801c03864c003002c40c00500800e270a9b14800a1af040009608ce7d100003c80a2d7793000120821b9b00012c803e08008410a23d0800c0800ec3118ce88054,
  0x83e50700044c80280809c01001f2c80a8d0fc7401b20801b2f07416880469bd12c0134080376102f8b48118083302300083480c20581f000286a3440004a195e5c0004055f44003e19dbb8001808009770035a880a0053508011c08054b300808080ac08027e30012a8818c063c900062076b2c00703587ac0224080058f020644802e080552b001d58801e0d0734001484bdec0018080b48b007a0c803c4d4314006608000710800161101b7100b40920c1300002880b808000c504c3f8815207308400dc51894c005613ba100082081e9ef000684800201a428004074b128001808312b9000228803808004a9058448804c080125f07431080721277340140695b2403760804e4f022b008014080004f0448188016d07fac003e0800f310013f080040800607005e68803208012df0010e48252080128f0063208268080f8350035108050085ddb50001f08024,
  0x8002ef0071c080347dadc801820899b2100002c82aa0800fd121d68081b808000490cbe30803c1e6ab800664281a4004808569db000034802e0664e000300800b5100f480802a080059f2b91ac815847497c022e9b2f60000a02bd3400d80800ddb001ee480504c9624000a2296f8006608004eb00b9dc800c01b02400425079c0005a080039702ba64807a57f1e8016608039eb0008f4809808058a300058c80300859ccf00005c805e08000c50c108080423478d4002c082b57d0002b480b428f3f400160e589000541e50e801800805deb003a38807a7e1f84001c080885100204c806e1052e000e408000b30e62a882c8a6b678000808003b32790988012060eec019601a958002408042610023a08044080243d00d208800408006b9329490800c08020ab00103880080804fa9000448803c0802807002bf0800a100002f7a4e7c81200c99b40050,
  0x12c54404c008018df006bdc8024080d82500021c801413847c002a0800edb004828803c0800761004ee0817208169c000808000f10aafb480300800f67009d848016a105e00068080008916f570809a08001b100d704802a073488000c0a4490004208023c90df8fc814608008db0024a080d611f2bc004a0802e3f0006a0801e080085d00c86c8078082934d000364801c08007c301d04c80142b2e9c007608a76fb0000188020226348002a08012cd0033dc847e477eb8000cc25c80005603b2f400f40bfa24003002b9140026390940000408009eb2e7b9880420f60cc001438d664019c1e89340182a55710000c0801b050bcd6880b216f32c000c08011ef26c94c8008082b85300048480180ca9c400760197d0001808000d308004a302dde1000e0488bc00c070f06c0022081123f0013808018021b70000c0801a7b119658817c,
  0x8013ed1d5984804878bf9c001603d39800780f08b8001e03ff24001208008c30273d880a202c9dc009608008bd7fd148801e08003b91d127c800802171c002e0800427003c608038080e5750011f08088080009701e96086f2080c01100570480fc0800a8501b0bc80700802b97001d648042080a6ff000420802a080129717ba4c802604f640003608003290166dc801c0801f0d00da34802a450978006e0803ec50006d48016080220f01b840801a08520e500033480400a21b5b00000c80120281e8000c08005a705469080a8118e00002a0d1a6c004a02bda80022401c4c005008002e700eb1c8016186198008a3fdbcc001e08001cf016ae8802a07a5ec006c08002a108005d50069e50014038f3c000c0d28a4002e0801639001b30802ab39f4c00064b189000140333f800c4080e77f000120807813bf90002601a6fc00940a530c0170,
  0x8006ad003f9c827008017e1006174804408300d10000648066080011b01ae9080340800dd5008bf8800802bcd80076025404003ebc6c50001cb3a85800aa08013bb396f5c801209757e70000208016080028302e46480bcb515f40006549850001001e4b0003601cbcc000e0800ed10075988024055240001c0801d750444188074089d6ff0000e0803c26e5680228080013713bc588066a4e724003a1a20980096080bd41001824812e158890015c0939d3500002883c01a6a0800be08003fb05067c8036080da090013508054080159b000e288024080010d0c7e00804e08019b100168c800808000a718dd14805808003ad014784802a08074150004b0800e0801aff04e7fc80b20800af1934d70801414fe28000c08002f902e7b0800a02895c001808016191bd584802008017270047a480dc0a3ee4000208214bb0008f0803a08003cb0053ac803e08001670e0120801c0800c07071fe88032,
  0x23458006a1bc7d4001e0804dd701d7d8801e108f8400020bdda8003a080492b026874800625aa18001e035ea40018080612d0002ac807e0db96000920800fb53013e4803608cd12d000070807616ebc40024174cfc000c0801ae30024cc8012080371b00162080660804807009e34801220f970004208019a3002b4480360800ab50186c0815008005ab008d6080ea080013708004a3019dc5018803163c0048110d4c006a05104801dc08043e1001de0816808002cf00d730806008befab0000508016080753d00219c8218080bc5d000734801e0b8a180006060ac400061a69e000520800dfd1982ac80060800a6f017a9080420804d27000bc4802408005990086c4802c081aa9b0000f480e45235740024238dd40010080017500a374802c0359d4000a080010d1e0b7080060563ac001e080b2c700022882362026b4007002dc54016807877402f4,
  0x803aa905571c801e08011a5061530802a08004ff8f1b04800608001c900ba30800e0803259061d548064219144002a080010d08eb188042083f34700003c826c07036402080800fa303c924802608087a1001120800408011ab0d8c1880500800c310617a8804802f048001c0800223007a10801a65d05c0016080021d8e035080080800185b71b808022063f0c010409d529d00001c80580811ed900030c80860800a1f018ef8802801ebe8001214898c000c081424b003b0480140801da5000b74806c08000ad27505c80460801a7d003c608006080073700a2fc807a08004ff23e420801805f4d0024cb65a4800b40828b00348070660012a08000d33728dc804a0a4186b00000880285a2ec8004e10000a302f7e4803c255d2c0060100002548e88c80202cad1c010808001150800371011f55001cce028c0030c5178c00500b54b4000cca3cfc000c050a2c00826428b80080,
  0x811ea30002a4800482ae5c0048080d23b00027c801e1000043512058801a084a171000154801c083d95d00045c80607c2e3403b008018c70193f48144513d9c001c07e66c000c080077300e904800c080240507269c8012080018d08003c701207900923bfddc00820800c9d090b40800208000d312616480dc0803dcf01449c800e35dc88001e0805fb300f404803c04a95400409dd96400a2080037300fe10805c02ac08005829a888007a07d59c03ae79e068001c080009d2ade00800652a85c003c080112d14916c804825542c003c07092c00e44d2df4001e08f509f000030800608113890002ac801a7d5a5000160814059000edc801e0801387134748804e08045c7000a14803295d4b80012befc0403700800fd9000fcc80500802e0307031c801608003ad040f3880361a52e4009ca9c98c000c08a7b790000848032080038b038d2880600801c8d0045e88016,
  0xb3e25400120e2dd0000c406db80030080010d2446f880140bdb9000a208301c7000224810e08011e700b05082ec7c0458000c0803ec5033480803804c45000701fc9b0015c0800ec3010e7883540802f09017370809c080398301c0c8801e8bf1c40024089ee3d00006c8032080e401000fd0808a0804e3500358c804e080003b08002a5043301007008000e90139e0804e0800bfb00387c801419a3840012343ec800188218480012065a04004805dcc400a24e625000ba09fddd700001481da7db8e801981a38b8007e269fcc009c05be34001c8ef7ac0050081cf99000134800a08006cd0a2348800636b28c00608180c4020608001eb08001f7017bc10030408b2002bc165eb800541887c0002403937800664382dc000608002951e4f20802a6cb13c0054081624900033c805a08002092c80508044081cac3000a488006,
  0x25ea4403d408008270056bc81da402f08008492a6e0001008011d700258080120830341000084802408007ed00dbfc8072609e7000180804dfb013200809ec1348c000c080560f00083c80703da64c001a2397b8003408009f5007b308066080016f012aa480125376c00008023230001eb4b0cc0034080055dd13ab4802a08000654647d8800e080609d0063d4809a08fd48004408225910000a0807679d7fc0072068cd0004808007d300cf00800e41c5c4000c080772d01804c80ee0805f9501c0b080de0716c4076e1746180012080028100ae9c800e024a48001807d548004208e155d00004c801e0803145001ac8805a0801a93001d2c80180801e89012ea4800c080035f091f648028207ccc015208009430031b8801e0800d4f2e063480280fb88c000608023d506c96080260800c770e843c801e0801d3f0008a88052080002f080012504f195001a0b0cc000d6,
  0x80031dd924f080066f193c00280800599281154808c6d55fc006450f5a40038518c3c0006053ea800a2742b1c001008032b3075f2480b4080030500afd481920805219036c18804408029a1000f40805a0800fb30020cc8040080051b0038dc8008080485901304c80b4081f29b000104801c592c74002c345eec00425b8580002e0801c330009fc80420801073001fe0802a0b01fc0098080100f01f49c81de02412004f808142a9000150806210fb8c000c0808a0b01217c807e09692850000288078081f6250011a8803002f498002e0801a87004adc802408007cd008afc802054c4fc0030080868700080c805a15c2f00030083061d00013080100828d63000b10803208002833c69bc80060800035066ee0802808248630002d080300ce070002c08176a7001eb8810206f96400e80800e4b00887480f226036000180800449022570804c5b25b8006008003770142f8808a,
  0x80059f03944c804e0802fcf040508802e170b8c00c2205ee800120e42b4004008009890f966c8056080028d01aba8801c05859000ae0803dc90022a48140081480f00028c80f637680803180800de701952880ac14bf80003c080062f051558804431ad80032408026f504b42880100375780050080ae49000398805808009a3009f18800c08515830000f08002096ba7b00002c802a41d968000a7b00240024080bcb90002948026080b98300061081da0a3834000a08002ab034368804829bcc800120297b4001208001b7080049300a9b1009e080041b0065d480ca080812f00294080b40809b8d00025880f8081a4c50011488124080047f047220801e0820b91000ec48090083d31300045c8026342a780052080201b002484840a0801e25019cc080060805f570003ec80640805b2500180c800861da5c002e0fb70000600821085000540805a6e06ac00da0800aed0048688088100003d101ec8802c,
  0xb4eac00a802169c023008002ef03f764800c080b4bf00040c80480802d65000544801208002810a748080120816723000d348072081be5d0001288022535a1c037205ac30001404c9780148080205100d068805419521000ba0311f400b00814fe70013cc800603c9b0005e08000c505a39c80440800b151b4f94806003688c00a608a6c0002408001670564788018054c780006a5c594007a08045e300f8c880523c2934001e08015c50018a8806eb7a844005a02b1c8007c080037108006530082e1000e080052901351c8078390a6400b4080649f00052c84f20807d7500222883ba3d77c40010027bc40006080346907bee880240801253017160800c0800815143a18802602f6840046080002508000530eff11002a0800509095f9480a801edd4001e927ed000500271f00004080023b01633880180800cfb006ca8803608392630000cc80380833bed0001b48024,
  0x82678b0004cc80060811bc300039880160804997003aa481400809ac30003c4803c03b11c004c080ed9500062482d20804f2d005ac88522044a140046019ba80092080b46b0003ac80161b9fd80008080039700be7880541c8620002208001c1062a6c806e080564d00088080160800821037dac802c3c8774004c1d121c00080809e6f0070ac800a08094000200800097080009d080c01001608001f708002c5027d8d0006080019900f588803608007eb004c5c804eaeb6400080080143b00bec0806008000e30800287084701014a14c494014a0800bcb00f5a88088082f5d30001688440026308005a08749b3000044806a080009508000f12202c10006080058f00288c805c25cbec005808ea940008080082900dff4800a08000530939d8804208058ab00123c80420800083089760803c083ca1f00007880180800125ad8c68804204f59c0008021874004c0c18b40018021f9c0014081b8110000d48042021470003a,
  0x71e89400ea0801ce100251881920e769401bc0a617400a801cba404da0802ae3026c4880043d27b000180800dbd00156080020801a210028cc80463f333000360804b070017c48006080ad81000408800e02020c000c08c3575000064800a080102b000ff080c641f454003647c3e8000c080da590033c08072082f0110000848036066e10008002f5300052081939700018c80c8046d3c0034080022dc12c9c80381b209c00160cef58001e08008ef01202480968f661000022ffd34013e5060f006be29efbc000c9bcae40036430650005a13b27c0012035d48002608013eb001f04800ca275d400940348b4004a08006d300221880582dc4f80066a48c8c0024080332504770c8014141f2c001e0659f0003a061f74001e0800503003180802c0808c6f00942880a01713780002,
  0x446d0002a081012700173480183e8314000e031670004208791fb0000d4800608000590800065853401001e019dd4002208001a508002e70274810068a7b4f0001608048470178a4810403677c0106666810019a08006d30034c48118b5db2c00080855c1900008c803c080ab0d00481c800a310a10000e086f0410000c4802e3bcce8026008009e3001d98835e085c2ed00003c800c9fef640008080006508000a304ec6500180804ad5002aec8022080210d001f20801e080019908006df008f65004813ee1c00f81307d400b41777cc002404d194005a083f3650004408010019aa00078080759d000ff08096a6a07c013808028d9001b848098080147100106c8064080004f0668c4800816d4ac0006080016108001fd01e8010040080080f1bc480800601c464001a0c7dc0004608000e9016fa4801e08016a90b04a8806c080006106f96080420247ec00240c423c003808006a108168c80cc,
  0x80013708001a50279a1013c0838f4d0003a8805a01a13c0030208e840080080037715f734800c37ed64002a080043f020ed8801201ec2c000a073650006e080a5a900028480a6ba17b801566204e403000db60c00b00810c4f001754804e08002bd054c20802a14a0ac00ee1e63f0015606d4f4005605eb2800e4a75150000a22f65c001422643c00220803079000cf0802683d13c009608022db001018800c36aac000ba53e574008e080187101473080180800bf505ee00800e08103ed000394802803315c00380876cc9000134802813056c0032120b300018080079f00d7c080541f3a98005808006ad04daa880140800e9b0cb8408012078a7c0036080ca3900031080700ac05004400bf110017e080015d04ec54802c080d6870001b481780a1214000e078e30000c0801d7b1165e8808e01c08c0006,
  0x80010101b4f48018066784003a089b98f000030800c0805e73000d388024080187d00bc70807801a220000e01973c00300e95540256080e279000348801e080003d080005397ae15007a0800119080012500f21900d828364800e2c9b2a400bc0800427178f6c801c0801bf705f2bc8032033e00005e080095f001a348062080023300b38080520803b9b002ba48056080048b0c8690804808205550011e080a008631070001208224577b28005808001eb814578802408003b90163e082e8080156b004230807258a0dc00140806b8900376c80b4080d91b000694801008a14cb00006c812e0821adb000460801e080103f0cf65c8052080006d02178080060800a210f618c809808036ad000f64805e08363a10001f8801e820824009c080010d040e0c807a0e85e00006033e2c000617fb1800d20800449007da48094080089f001ca481ac0808ebd007c24805408126ad003af4815a034f08001808001df01e97880ce7d1af4004e,
  0xb4280004e08083b10035a480f0d33b1c01b417fe5c040e0801dd707638083020809e230082c480480878a8500013c800a08004e105c8388042118bcc0032080a427000190801c0803aeb068bf8804a08017f50094b48064082df8300009c801439b344004c080582d00060c802008012af09f61480042316fc00421d5a10000c08002090193f880021244fc001208143c9000650801e04e8bc0016080018500c048801408002f901600080f40801b2f022818806004ad18000801f418000a045e94003008000e30a47cc80120800e271761908020080410b02369080300808dcb002630800c08027950d167880c0080127902d60881ea0818ed70000fc8042023e2000140892f2f000068804816b1d8013e038f6c01f805ac2c00fc60d69c02b8080a039006e14804008089db002de4806008042d300524480c6461da800060800ae5057e948006080012508003d10444310036080006d08002d7045c9d0038,
  0x812aaf001a7c80121fe630005002e870002a1ca05c002808003730132cc804a08002a5080048b0086c9004208000e9134d04800a139f20004a87c824001008011c50492b480a2086f280030080fbc50054d8809808059f3020f6880120804bbb00d8a48064080116304ade4805c080157d008a9480306adbb400ea08024cb01f3c080e208000e502cf4c811a15fa9804b815c458016c268800004208003df005c94802608000bf0242308028356ee0000c08001fd0415c8808a080017b00ee4480cc1b3a44015c7184dc000c08014b1052aac800208016e1001048803a0801b2500141c800209a9d0001219970c004e08001f3019190804008095b9000ab080320801acf01198480e406fafc001eb8e038001c08005b307c83080482612a00002cb5ab4006a5ae1780020131558001e089d4c003477d72c001208007b512dc80806207db7c001e,
  0x8197830000d88042080155f0b547c8014124aec001c08002ab277cec801e323cb80044080033b2d4f60802a1052cc003016786c005e08006d901035080cc08003598674f88020080696b000ed8800a12ecc4009e08001d30800493012ff900a6080161b00f11480d2050148006c0a350000baa58cac0204081f7bf000444801a080006b08001bb04961100481498c003160801d690010ec801208116bf003ed08048080026b00ebe0804e083874008c08001eb01a57c80960497000004070d8800080803a5b012478804209c13c002a0801f4b000cd0803a2c9c940020023f14001e080016706b260804e4528fc004c080055100509480380800133080023b0fb57d0184080207705ae94807408055ed0003a480ae08004430a56b08054080254b048da8807e0811d830006ec82620bad0804160bfd2c00580800277012564802a0803e0500c858800608af2650000b4803c080159b001f2c80c001af4c0030,
  0x801ce105a35c816008012b33a4d9c80060358c800240c243000140801d89001aa8801e082c4d3000b44801ec0f970005808002dd08004eb00f661022e080002f07a4cc80260801b5901e1e880609a649801f208008f93debfc808208001f3035eb0826a0c1b9c0002633ba800342c5ef0000e0800eb1001eac80040811e730027b4804201c2a8004208001992067e4801223844000bc022ad8009006093800a60801d53022d1c804e6b6940003c08016130e632880a40801525199000800c21dc180006279f340012080863f001088806608005b3003bec80ae080193300187086d2041b7c009a08003ad147e58801e081c3430000fc801e0804115005f40803c0803e2f0084788030128f5800200800f07001348808a5316ec00100807c6900033c801a0254c0001c0806e03006078806e080d06f003b6c817808205390002ac803208097430109a8801009547800060800167018d448012,
  0x88b9db000078804e080c917002b2c801890552c00420801475034038802408307d50001b080086cc940001008003e5011e20801e084bef9000144802419ec3c004e080007f2a0480825a0804d05000304839608dd9750000208364043698000c087a8cf0000c0801208006a338b92c80303dfb84007e02d0c00014080221b000cb8802e080335b011184802a8b3f380026099ba9d000014801608133690006f080620800a9f002b8480120d67a8000408000e3018f0080620800a3103a7b4802207cb18003033c528004e07892400145ed24c004633b41800020800a7b0068e4802a0800dcd003e90805808118ed0018c080ce0800d2b13707480900812779000d6c808a0eb0f002a0328e500384037dd801aa080013301edcc80483c95ec00700806c05002afc801e3cb238000c08008ad1bf510804204716c004e0817c03000810800601ab14001e081c0450019388092,
  0x8017c90563288024038040003e0819cff0005848016083acfd000648801404985000100800853005eb0804e0d5e4c012cbb5b4c000c1661c4022a08010e7010150854a04889400aa1584b800723952b4006c02d7e4007008073c100b22c80c808003cb008464800a0800047059208803008011ab127cf8800e081d7eb00131c8012081825d0005988010043de8001401cb20001808000530306d0802a7387fc0076291810003e72d42400a609b4d800020861ac003a0802197080610800c080259308d198809808028df00080880dc082b685000c90808608007135b8404803608049e500acb88006080031301245481f608001bb2e7ac0801e0a71fc005a09f6f0022408013370cdd08848c08d5847000070808408023c9091d188024cb02a000280469b0003e02ff14001010000610752f480180806c7300d38c80320ac4600012080a0c900a03c800a,
  0x29b280082080033504ebac801a08142e1001d30800cac5b48007008061e1005b0880240800abd00bd3082f40800133080016f0193c9037e5882dc01ce081093d000870800e0544c4002e08020c50f043880a808f87bb000018805007a8e8003608022db0cca94807e08402010000e0800608002e30210f4800401d01c001e2e1d90000c4a80f800260c008dd000004800c0506a4000c0800fd903c7fc800aa66038000208005c9941f8c8012080130d030100808a08009f5006d4c805ed342b00014080b1b3003938804263658c003608512ad0001d880a6080077900864c8368539914040802740400420801feb138b98808242057c005a0800d1f00933080320928c4019856257400041128cc00121000011ce5ef08084088ce49000108801e31812c00600815f670013bc8072080010102ee188038083feff00003880060804de1000bbc8006cb9080005250af9c002a,
  0x80ee8100017c807808016330014b4807208003b302ff48801209acdc00661dcff800044f9fb000b40807195004ff881c80800c2513318880740800f47025df0833c1509e8013681b814001e0800c77043650800e329fb4002890b7cc005a081b865000990805001cd300034080b82b0015788044080d0c100214080302a2ce00016100025906f8ac81ec26c664001a08010f314b56880124e475400cc0800515015eec80be068130001208036050066e4807a0800313189b18803008da54900002880040d2390004a7f4e84001608022a3005550824e08066c500887c847208001b101b330808cb54d28007e080189d004e6480183d342c000a08085a90031f88002a8055c00760557b80024739260001a080e08f000514811808000df03b04c805c080795d0003c480284f7d0c000817b934001c03e16c002c0802e0703cea480840802a1d0067648012,
  0x104d9800b408026c30161c0806c530d8800240b48e000043e6e380006887bd40072080100f0cf49880e66954ac00e80801e1705346c8080089fec010842055c000a1ad79800b425980000980197b0015a08593410000b48192080149f015b8880d47ff8d00030081386b000290801c2e1c880014080c93d000370804808002e304ee008030035f200004500a18001a0d47c4016609c9d7500001882f481657000ba08011f506372c80a203f43800141fcd50004803ae4000242515e8003c0800aed04c1808022c93bc4002c07216c000c082fc9500080c80b20269b8000601d67c027608015c1001230807807ba80001e08000952d840c810208008bf90444080e48b4a48000808000b30643b88018080020b013eb8803c17474000420580dc000a142458003e080bb9d0025948078,
  0x8b5e00058080486d0173108002080026b56c654804c0801723001194802a039d80000808146b7000190803408039af00d7e8807e08000d30589d480ae037650004e17b7f4032c08008150509a4802a460b28009c01987002dc1a807801500800e35006c08804c080e5930020408056080071f162344803408001bb0baabc80740800ae786ef94800c08aaa1700006480040800647b8ea1480540801bef0189e4807e0803dc1009480801e080062f002d848042080962f001a40800e081a9c90001348042319a20003a45ca8c003c0800301023a6c80961b5fb8002a08068e1000a8c8126080083f9a54f881b80e69f8004e082eb7900023c810c400000373602c813a5c6d70007e08104f9004ccc8172080349d011670802c08008710584788108083d7a100005880827796dc003816ef7400d60374b801400f17d8003626a074001c0800425010554806608556d90001c8803c0803d7b00810081ac,
  0x8000e5080044f02f3b1008a0293cc0042080056501ae4880180988a800300800595002a088004080028d029280801a04b42400dc08097b10001a4805a0800167015ae0803c0fc46800200804b3101bb68817a16162400c0cece2402080802b13000894803022f86c002a080048101c290800cadbd880018170e9802cc080085d0917f080e2080146b001644811c0807e71009f1c804239f7100004080095f0043c88060080017f022218801e06410400362939a00078049230004a08004cf011da480460800359296d9080481489800036107c340038080015b08001e70af21d003c0a83a400301dcee4002817d30c007a168668002808002c50dcb18805c08000e90123808204065468053201f2b40014080321d06b39c801801c15c00280badbc009e7166500052104ff4003c0801cf903ce1c802608000a31716288046cda3ac000e,
  0x800061030338808408016e504f88080280819c450002d0801e08002570ed3b4800826c93c0060084095100004c806c08508db0002848030080079d36b99c802208000974a1fa8804a0802db5003754800c080ab5b00350c8004117c84003608160a9000e58817c02c59002b6640ecc01860805e21010e18803e080d84d000274800408058d300620481460800611136d1880040800125080024b0111010020083705d000140804e531f34005a031cd0007008001a316e630802c0801b311481a8806a08000e90b043c80260a0b4ed00000880420f7a2400dc845bbc004e080dc990015c0806208015170011448066784eb00088c4416000200800c7707e9a0800c0801b4f009c588048c89288007cae144000cc080259d0041e8843e1c0b0c00600804429039b1c800610000119b56e0c1082a4470001e0800061035454802c080052f006f8c802816d64c01b88d7b4400064a5e1000540801247000fe8818c,
  0xab768002602e2d400ae10a47002924c6be402d808005bf004754804609cbd0003008002810e7b7080360328bc004208087dd006f00809208a88400060800577007670803a0879e430000cc8036081bfe50018908008084224b0000a0803c6209a8007209cd6c010c080155f12acec8020d56c4c0040084c23b00011480020828efd0002f8807008009ef018cd8804202b2fc008c083b47d00038c8016369c0000800811e99000b0080b80800611007a108026081d32700015480c60e96a800b4032b30007e080078b0cc53c8006080a355002288801e0803b5300314c807014d27c0030080064711c5ec8012080059919e4c8802a08284c30001a4808a080025900f0c0820408003f102287881a408000a3067770828818000076c40208044081a8800c6059b5400040924fc003e12c5f800cc10faf000400802ea303e3d0820a1c72a400441e998c0006,
  0x80c51b000c74803a197ec800500806e93006b7880420caa84002e09189bd000048803803b4e8017e2419ec0050081f0f30001648016ae5e5000120376ec00424021980024082b519000cc0801a0800257006964801e0dba1000dc0804a5d013128802608000ef080011b0999a50018121814003c0efe94002a09586f9000010804cb6f9b802a80327580118082b1990000788336080122336399c823c08029c3002524807c68913c00488645ac002a080034700ac388006080149f080754802c080021d0ca5c4801e0800515155ac8801208127f70009c4800c08001f3ba75a4806a0274f8000e8e01440042080241710a31880600804789002d88805462ca40005408000e3080033b0163d9000c080009501e40080420fdffc001266af78000a0803bc30399fc80680839cc100023c809408019db001824815208cc9f5000038810608000610f470480180800e0900921c8026c2e3600064,
  0x1574b400ba080417700150882d01b7ef8001002a648003009244cf00001880c20abc4c001e080480b015f58804605529c0042196ff800180805a85004d28802a080a3090003cc806c08c5a40014d01b4c003a080300d08dea0803c0b9d48005008038650042b880e498038000160800083045eac800c817d04007e0800223009540807808002e306a53080562bbb740172081ab430000c081ac080043f008f1880be08000c71dbc2c8294365e4400f89e9594009408030df00b2ec80ce080015d05d85080c6110c0c000acdf470002a0800151177b948018039bf400540800a6114685c80060db1f8004a0d08ac0030080033d0407a48030081263b000164803467fb24001e437c40008008003a900dcc0807c083d9f10001388056019d140040081836d00264c8080083291700008c81d83efe74026a08000df011b9882d8114f980006,
  0x8d10530000608020369aa00030079dc000247ede38006607a8b4004610c7a0002008000530e5160802e74bd1c0048080060d23b4648008080004f03df0c802208013ed2bda60805c080380b00b168802e80604c0014019924004e0af78510000088006094b940006083a199000050801e081bab1000514800a08000e3324ba080988002300052080059f03444c81460800ce308f48081600800fa10015c0809c041ec8037287120c033601b3180026a7e07c000a0851ce9000078803c1e2b20002008769c70000e08088080067900981080141765180018083806f0001d880163a83cc004a08006831c3e0880220ef094002608018a7001b08801607134c00240800a311ead04802c6fc71c003c0800581b180e480a2036160003008003d11067808078023a1004200fbff00040080f425001e30805a08017411e1d64805c1690340054,
  0x8026590dbaa4801447ec340010080017b0674c4803c04d9ac0060054eac00324d35f0025c08016251a8b488038080563f0009388058080543b002a7881f403d93000f61100140022022b60001e0800e8f01635c803808ce5400460800a97952bd880ce0995fc008e8e7c10001e270a5c00061b57a8005c0800a9f3cdd90801c0e9aa8013a0955e5b00002c80fc034ec4006a0800049046578815e08002810800397007f6d0004080008b08000ef9bcacd005a080018d48ca80800808016690048b0800a080051b17c664803e08381830002208076260f7c006e078868001e0efc3c00820916945000048802a0a2ec4f00000c8024080bb610096b4801208182b700130880180bde8800300959e8000207cafc004208007270206008412080006b0a39bc803208003fd019e88852808001b79c06f8803a080025128881c802008028bb00832c80040801d6900915c80960810d3f0009c08030,
  0x4ba80004f808ee5ad000030800e2ae69c0028080110b51456c80060800ce30051d8801281cd44009e080007f0cb5e8801c08001370f6c0080e0080048100bec0805a08042e302d614802408a0b6500001c802e130d88004437426000600ca820001008001e75c1d8080444b4dc8001095cef8002a080235100a014801252f320001a0823b61000094802480bf24000c680dd4003c080089b0e2dd4804208243050000b0807859bf600108025c7001741c3d1800d808002dd018808850a0802fdb048a94803608002c552368880be080ae590011ac803c04965c002c1f3724004608000b30800511015121000c2cb848005a0802a7300729c80200800ffd27befc80f641a7180034080059f0e8f80801e080014b01101c800c08c6ac0038369f7c001004677c003208040db020618801c080006b0bb500804808002a10f5b50808a080191b000aec80840908040090,
  0x1b75c00120805053001980803e085a9e90000ec8010080036d00a53c800c072a1400d4426a84001208004eb086e00802a0807b9b01722484f008002832677d4805008c7a690000748036037e40000a080009d08002bd0951fd0056081539b000200804c916848005a0875cc5000024802c3e2ce400a008412c30000e4801808094a500024c803e03ca1000420803bd703820c811a09f87800880800407019b788050034f1801000803f3704810880ce080577d016f6c80222c6a1800180802e39000918805c0822661000140809004636000a80a4d05500001082a408002a1016d8880681d1e18029a287234000c0801bef00742c803c08060df002314802808455e30001a4800c01dae4005a317b38001e080183b02103c801a0806647000608801e080025703ddd4803618fac0002a081aac004c08026b301557c80128fb1700018081458d001c8080ba08333890002f480060a26000300,
  0x80259300893c82c40803b81017ad4804e080008b080047f02b371001e0813aed0004f4803406aaf4006c0e01240002081739b000230801c021588002a082eccd00083480180773f4002422833c0026027fa0005e0805a7f000dec8006081603300022880428281d400240800241026e44806e286db00040083cba1000450801e08009eb0123b480120391b000480828ae30000c0812222b2fc0058cc88ec00e40800653096834801418000110ddfa4c004080030503639c801802b79400987109e4001e08043e1001108810c0801ce10222608510080307d00de0080140803d3f046688802408005270ba6d0801c0800b995e00f880061a6034001a1a73b8001e1c294c003630a330000aa4b584001201ae380026081bfef000154808a0222c8002a05d7dc001608008dd15fd088092070ba4003408000d308003ad036bdd030208002e700d40880fc0a5f700016,
  0x8de1df000018801e7fbb64002a4ba48800a2080f93b0022a480080804be90039448016175338001e080114701d3ac80264fbd70001c75e7a800200802fd1003ae880040b3fd0004208001e700ba5480c208018c104d498805e2aeae400e60818553002740805204f77c0036050bb001aa080986b000d5c805008008cb00f9ec800c2aa76c02f412c50c03ae080013307a9e0801601aab400080801e01044d2c8034080006708002cf03db550092082cafd00036880040808e8d000270801e0800dfd45b01c808a08441530003c080140804025010928800c73ec80002e03fbf40018081452100078c800c539124004e08003b926e5c0803e16ddf400060800649006248802a08143cb0010ac809c0806ef90016ac80cc36a0cc005a08112a50009e080dc9b6b38004e0800a310a4d6c804802d6e400120a49e8000c62c94000600800d813f6c0084280824d07000a70810e,
  0x80048b03f964802804acac03b41984bc002a08016f717f988803c082c7d9000a8080063e2044000c080349100c0e480020800a9f0203a8803c0800d8700526080060807075001564800a0921c0005602cb6c0004081bf2300060c80cc08030370037ec801a07afc00064080f0f70007688032080043f015f1c8066080a6f7000cf8810c0800bc300969080b008059b300155081663d4b44015670e52800080804d83000968806608b31c7000034803608001f708004ff015f11000a0806ac90036b48006080002b3b1c908008363a60001e0801517007a2c802a027050008a4714c4004807b81400b40800f4d00389c8010080003510a4b4802a080013908001750dee1100260800a93007e2c80160ffc78002607835c006c038014002e082187d0004988038080006102c5d8801e0e432c000c24d63401b62eb698026a08011ef0091c4817e022b78012e08005cb003e0c8246081da3b0002508004,
  0x801997000f5480060800449087960800c080056501645880120327e4004e08100b10003d8801a6d1d4400040803dc9001a9484c403f70c002e080034708cd788014114bc0003a0800653a12d64800608694000060aa81f500000c8008080df09000c2c80700800f4f18faa4802408003f10ffa1480200805c3300a7b48046080051b02d810803e20f9b40078046b8c00dc25611c00360846fb100012080f2060964002a0944680016080254b0013d4802670597000520823bcd00027c801eaad21002b80529e000120875d970001448020569dd400760800d8500141080ea084d7550001148038683aec007208030d705c6f880a60800d7908034c83020a9dc8021608fb56900001c810208008c3025d788034032040000803eb70006c08be68004c027fc0003002f9a00006080cc43001434803208058bd0018d080060801c2b05f764800a0811c030020108026,
  0x801f7b0008e88018080033d01f218801a08015910044d4810803047c004c05ec2c00c00807a0f0018e48476d8b0c000040800355012078800e0241fc002e080005902a54080200800a6f540880801e3fb0ec0016080230300328880020806c8f0008bc805e080f17b0064f8801e12fb3400200800773004a248040080276b03255c80688c24b4004608013f9002100803608015c101308c80960800b3f0020e8808c081dd5b000110800602594c0016080668b006d388014080058f0070d0804008006fd18f450808635570c03480801f990079dc81e60524c800f6080023b0fda0c812a080156700b868800eb2315c019608005a701458080a4138db80012080279d0d19fc803a02e320000c180000791e588803c240090006e081b1010006a4802a080125f00e0208010080109d006240807208010e700105c80420800ae5002e38802a0fbd2400020800119080015b00f701001c092478004e063edc0060,
  0x80005906b880806201d75c0082155b380006080bb69002694805c9816c40418080eb0900071480360800dab002358806602ab7c0060080bd9d001644800c3a5984012c081a7d700014482a008507a7000204800e02b100002a0808465001aa4800408122270046ec8026031c48006c083419f00028080280354300008abbae00006085299100005c808201ad30001208061f10136ec80f60e3a000014025c780040235728003e08a1ff500007c8018083f1550000c4802a080008302ab98801e08ae6c00362d7a5000a68ba40c0158083e4cb000094812c6f92ec006a080006708003b307d3e9420608170d50009948004080058100e99480a80b780400b66db00803820862c3300003c803c080092f042c848078080011900e6dc80720800c73002b38804a080046962f684800c9fe854001213a848002a0810363003034801c0800125025ee4801e01dd90000c,
  0x33144001e0800cb904fbf08008080e58b0002008004436c9800300800151050b688054080011b00f630801208003d104c92c8024085950f00005480fe08080db00071881540802e330008a080de0802e2d00513c819e08006830579d880e09e421800480a9148011e01efb400780e8a9400200800a990018ac81de086d300050152cf000c6501304001e085c76d0000988082080050305f73c803c080002f06294c80420de4c800a8099a73100001880504fea880138080b821000788807e0803dab0003ac808401dc6c0052080015103c600804ac05164009a087576d0000d8804e080003b08007eb05715d01c20801a3f0116e882fa0afcd4003e0800139275b5880e20277a400200800c07001eac80162912580074ab527000400812ac1000b708144198738001408006d36ff760800a08000c708002870b303500e008003054f84fc80c00596cc00240800fbb001cac80187ac99c000a,
  0x80097701f65c8060088a8c500003c8078080124709a9d4800c084a4dd00041480420f156000140287980060080e8eb002e48801e0c98b1100000480181919a401ba01c9f8012e10c54401de080006b02b980800c01d02801160ca68401da05fe1800305cf8b800a2080035901d66c800a019d10002c68f758003c0b1400000a0801b4f001224800608000e5080013329c6a100380504b0002208051f70005ac806c045d7400441b7d6c007008021c7005de480c608066b500096080da0849f09000134806608036e300956085e808025430156b080761b4e3c004a361210002208029050862d4802427ef64005036a0ac00f60543f8008415e0900024087448001003ba48004e0806371014874806008000711c6cbc800608007cf1eeca0800808008bd03eb10803a080016f0463d48108c88cd4001a080963500066880404e52f80006,
  0x5229c00960edaf8000e08014cb0bfa8c804c02e554003c0cc63c011a7caf28032c9607c00046039444011c60484c001008020b9016a34801a0803a1300cb48802a0196e4001c0a242c0002080068300d5f88166356ed40036370560007418ae9800ea0801ab1005ac4809c1e33a402441b617400360802f450a45f88008080247d019808800a2ea0640032080062f00cc50801c0adb38001e080079f0708b4804e080357b0004e0803c7028e8007e02ceec002c5845fc003c1c006c005e1a8f2000d20efd0c03140804e3500152c80bebb04b8000e08002b30cc4e480f008004eb04815480cc0c904400cc0800be900284c80c00802fb30a7e2480e2074ec8008c0800e87008ed081bacfa61400120800059080008b0358690018087d08002c0802f4b01601080a6b7fe7c00180665640024,
  0x82a3c70005fc802a0b4a00001c08005170b5ea8809008bbecb000048803e426a7c00040f219c00320800eb7001c408006081943b00046c8046080443f002a18817c1c6b1000940800347004c38809e080074b004ed481f608000f12ef3e080380803079002290800608048cd0031cc807c0b0eec005a0581e800069fdc5c0128024bbc01c00801c1315764481b208005ad0274b880fa1e3e34000239bd80004202141c002a08c28c30000388028203c2800020800af10775cc800a080038b003e4080060206340002080fd850001d0803a068ed401260806f6100147081b8081434b000100805828d9700008080ba2b000640801cb732b800740801f010009a0814e4529ac03744b199c001e0800a5700f0208024080f445000298802e08b3869000054802c080037700448c80102e059c00544f6eb400020802309013fd8806c08007797f5ec08034080364f000d98805a,
  0x8047c300ccf8802806ab48000c080993b000c90802408000c702a558800c080163d084390813208032ed0008dc803e0877323000050801c7c2e88000c0817a8f0001e0800c0806fe3006828803c01ef3000200756b000a85c5b4000d80801619007c9083c0bcaad000180954229000020803483e03800b40877a85000150806c08001a507cfc88012080006508000df25e84d002608017f3002978802208005091afa6c800c08013690086dc803808011c50e7fa4800a3232c801100805e73000f9880e8081d0f3000a9880ea70b4d4011c98ef2400340812b3b00213c800e10aa98002a08024dd002a4480040575dc0006080daf5001680804e07b9fc00140800445009f1c8070081122700012c82302507ec0208080075700542480aa08042b50139488124019bf000984bab20004085e660005a0804a41019314801a060668000a09eee9700000c803008013c300bc4c80200805c7d0017b48018,
  0x802d43001394800a03cea0003c46a448004408009ad10b9e08016d4e4f400082bfcb40034080071f220b84806201bf08003043e968002a780a6400540813c87000b9c800a6dcc080044033dc000ac14281800380808fb9001b58801801ddb801000f3d68008003791800700e0358000c083917b00015080380327a0003611aa9c001c085e25500003c81b202222800300a3c5c3000008844a32452401ba0a6cb000b6080052700f68c80400804bdf007584802a08001a5c430b0800c24250800ba08657b500005480020801c19001220804608014b101f20c80e00801a2f03367480ba08539c30000a08040080002b0ddfa0806c50dfa8001e080125f0165cc80b0080b14d00209c809a08004ff00e77880240432f0006e08026d509268c802803f15c00060801ca314ffe8800808026f500b6488012080002f080007117a215033c08004e102dfa481da,
  0x8045af0480f080b602660c001808018850ab6748016818e68005408007bb0559e080300ecc400038080065500319080060803feb001994800a032c70002c085a42d00017880360800ddb010ba480340802d07001b9c80080f3cbc00345e0adc0128080042500768486e247c1180048080007102593880c234fa2c000a08053950051f080780801a211e2be080180800a390543f08020080b9d1004a50802808029e30136e08018080009d019a108014067ee80064080abf1000600805c08005d10753c8805485f420001e04a00c009a0800eef0d3050800e0800a930478b480100804a5d0065dc800c080074f116a84800c0adc340038027a0c002a080001d2e3600802a08001bb0438bc8042437488002a080c4bb0009ec801608b673b000018800605ed7c005a7f7a48009808000d3080013d2109f9001c08004cf005e8080840800eb70043f882fa09fe22700000c86480800dc900837c80087a5b2c0018,
  0x61e0d8003c08005f300a8f0803c0800043298e788012081c1bd0002c480f808010bb16826c820a08052eb0112f0806c033568002201dcac06a858692c001e0801b9100085880241df5e0000835339000846043d80040085d7990000d8801408010af003b2080460807d53000e348036987af8003208002f501c88c8052080634101dfa080260b4b2400066093280010199ff800060804609003354803601b630005a08034c9022d4c80420c0828000ea81444005407034c005401c3940076080003508000c1045061000c187de800480908b8d0000488006080052f0074f48012049c98000c033270001408004bd00a3e880a008001df0811c883aa1a10ac00e81587cc032008029bf037b2c802ab9f47000c43a50a80024080040701164080a408564d10000b88006b0bafc0028b353a4007e08002a50fa320801808175490013508030,
  0x10f078007c08007e1002f10801402a398002ea93ca40068080646700821c80062f0ef0001e08335650007c48022080251901f9b080665f1c0c01ce089918b00001884e80811a910001788114118f30009a082d9050001d480ead71ac8001425be20002a080504500092c804c2e3ca40014082acdf00017c804e0804a8f0077508004080077326188880300422e8006c08001670468f0802cc9a418002408f55670000108060c28bd0003c052358005e8e8bac002c0800ef908cf24801c08006cd00c8dc80780fea9c00120800827036288803808008694fb908804e0834ad700004c8010080b6d700051c80b4080bb270006fc82360805ced000b38833a08001af479c1c8002083be9f000580803c0817beb0021c880787026f8009408016c30019508026080501d00032c80340822e790007bc80080800b5719daf480520802a650077888044080003d08000b511aa010028080138b005070801a1d2ebc000a,
  0x423d20003c0801c1910a8f8802a080013d35dd74800e08004b1003758803a03d58400c6080102b002f588050595bc8000c0421c000161578e4007404dcec0018087145b00007c80240573140028080975b0065f4800e465f38008282335c00329e40a0001c08051a7002658804e08014cb023154807a74e4c80030c7ad58007c080125f08f9408042080022300c33c804801f3d400d208002f9080035b02170900206dc89800cc02a31001300800a7f00a2f082d8080b2fd000be0803c163f28003a04674c002424c684008c0815db10003a480e20d51b00152c38b8400ac080025715fb1c802c0815af100020c8004c02334001e08b6db5000018800603b5d400a82156ac00480812faf001f5c809008035c30699e4807802d48c007e08005fb0ce580804206b904003e02938000065ca4ac00ba080010720aa00803c,
  0x80e5cf0009cc802006e46400460378a8005a042bf40032080fd190008f080a80398e0002e08000c10800751019375014a43b3f001560ba7d4009008003f1004c74801e019ff8003202dc2c002208011a7006b40809c982fc80206a239d402144e41640114080001d2f3d0c80c80803b2103e06c807c0ebf5c000828a45c001608019a9014e98803803ac280018080083f0027988006080417b00391c8022080735b017ce880440808f9f000bb0804cc5ba28003680880c00f818ae5c004e46fa60002a080008902bbc4819208008f98a8a2880480800455130108800a6a779c0060080015d080061f015c0d002a0805c0f0045f080020800d032e711c80460804eaf000ba0800625f0bc008c09773df000014805e0800d850140408068080818900029080e8080543700df20813431d5b8000a04dc640078051bc4030e03455802c4080023300a9d08118,
  0x84351100012c802a0803a13008940801a0234ac00520c8d48027008004d5091788802c084441f0000b0803606c9140184080062300abcc83788fc364013808c5eaf00003c802c1eb8840078078934000406fc6c000c0fcf6c00360803a2b0021d8804408011d7001d00800a5c331c0008022d44002a9cf8980030080221b126808802a08010af0acafc8028080084100d2e48032c956200030080285101bbc0813e18f16c00de0814a35001d38811874740800fc2dafe00020083ed490003a0801cdbebc8001a4a3e6c000603abe800828b7de40056035c7801204274980174080cf3700023083fa082349d00006c8042080067f007128800808108430006c8802a080576d002cbc808208011270261908006ae638400da08021e5011ab08018037900008e0cb6940026080018d0c5078801245d42c002ac0d2a00046,
  0x8006a118e8ac8018080b11f00064480122874b8002208013f9038ba4800e08027950012b8805a4e400c0006108488005e080002f10ee348038c45b540010020904000c08104ad002afc808c08007450139cc80340fc54c003201c760004e2a05840010c7d3ac00500805a9d001d5480103d4fc400c6080003d1d113880020801e13001f6c8024080078b047d4c805a6145b8002808000b3080010d2c698900800adff800ba0e6194012c083169900061c8004080085100456c830e08002590163788462080609d015a4c80160842ceb000138800808010a501cda8800a080118d040f2c801408136fd002e2480240805cc901b98c800a02eb00002049dcc00018cebc70004c10a478000c0801f0d0056a0800608005ad1327a480a216ca1000720817ec0024080064d007cec803008004cf05f69480660800d1f00f8e8800c0800dfd002820800608089fb000da48018080737f00f06c80a8,
  0x30a22801260320bc00420394b800468c89bc001e080003d039e4080440a4131f000008804008052ff00edd8806c021a2000e00814ae90000e080040800c2f015678806096b2080062080ddfb00011c80fa09efa0008c0803d190147e880c4022200005008a990d0000208004089589f0000a8809608071c9000b9480a828b93c037a080013706e708819802d2480168289a780034080004767188080320631dc00180801b37000a4c806408048e500ba24800808043390059d4804e0807a69001388805a08003f100475480120806727009860802809537000420805ddd00027c803c053874001201a250003208020e3002d74802408021fb000a848088053c04006c230ae4007808012b9000fcc801208008cb01d62882fa09dc1405a602d64800203803d8000a0808f53005e748008080377f005224805208137350012c080140819643000938804e0a7e6400f0,
  0xe43e400500804d8300aae480be3944700018080469d0015c0802abaf414004408010b1008b3c802208011830346e08032080043f3cd8dc80280804f750010d4800230d9b80088080ec1b00016880f008022ed007698812e0456bc0046080158304e2708006080285104e3e4801401b8fc028e3d9cc0042c08002b30a7eb8805a080326f000cbc803a0800be9016d408060080085100a08080cc0802ddf00efe8800608051c100adc480120800ef9002fe88062080346900b0a48004080004f03c684801404fc2401c0c0c714003c068d0c00205efe940006080112d079b80800a080063d00f99c800c099b52100000c804e44ec38000808f4e8009608001f318d394804008000c5080017f03f03d4006080097100b0d08054634a28001e82428c015c08065ad00bb44805414979c005412135c046a08005cb004cf0806a0812b23002cac807408055670045ec809632ecb800180243280060,
  0x8000d31cb648803c08038b700201080082784a0016e080159702009c802e0411d800600b02980018086ffcd0000d8803c0bc5800014089a00d000058805e9d5414001e08005930067e081260749040062080031327d0d080d2021c8c01200299e40276137d800010080092b02886080740f0fc8000a080166d08e04480360800773133308804e080028d0075b480060809025000db081261e453c000c02274c0032cbc8d8005e5a84840282264558008001e2c800423a6a2c004008004250280a4805602c7880094516e70003e080085d03e294802e0801d6309ae488248189358015c080c4cf001b5082d008005950f6d3080460904a4000641c4480020080bc1d00039880580807a7d00112880560800ffd00101c802e01f860004408001150f795880ae080e52500088c804208224330013b88040080095902620880424b61a40114,
  0x3eca8004c09453000240345d8000e0805f3b00fb8480842a56fc0108039fd4040c049ee400ea08071ad012648802653a3dc004c0a1e47f00000c805a03c1b0000e5c29cc001e0800151080025909b279002e0286440014b4d05400480809f7700062c801e080399b0012e8800a62e6d4000c08000490800287084ded0080080156700510480e431a4c400be0e4fd8009808056ad0005c8808a0800139010f0c80ea09b581b00002080b40800eb16856b8813c52c2c00014082f555000128805259d06c00c20800dd57d4df0802208082450028a480f20800a210132b8801c080c989000ab0802008008e10187908046080035900954c800c182b2c0116095380035208031ff00119481a40800a8b386d3c81763ce1f8000a0800f5300132c8146080011504eef8800c01b0b0002a080de9700223c80369e5a9000100800e8f40d1f0801849866000863311cc0016,
  0x202680001212db8400d2057f480026080240b00157c805408001251a535482860800c071ee71881bc08009c7001d40808c08003f50ccb388076093534001206f79800c00cfb8802d60800ad92307fc809602c1c0002c08003050fe888803c03c79000481a5a20003a08011810019d4805008014d5002a5c80ba0882135000098802804f578003e080064900530c804e080029518f41081ce08019ab01633c80c0103c240046082f245000498801a01cc0c001e0801c4f0018b8805a98422c00780801763042fc480340255e4001e1277d000b408003351235b882fa5c3e5c012e0abd4801360802029005a84800608003df9dab208008080085d004430803c0281a800180800107c5d3c88016030edc00780800d13865e54809cd0c4c4004e0800bcf5e2d6880380d0268022c1727d0005a080110b4ca70c800201f44800c608005fbb21aec80a2,
  0x80018d06a40480129aff500030080016709777080e61897dc00340423b4017c08004a300721482287b64cc01da05218000a60800af302eb548018480c840006114ac80054354ed000680802875084880801008005ad646ce0801a23fb24004e0594d0003a35c85c00680804cfd00065c80b808000bf9b7bdc80540802d3b039da4805a0801ca303e8808008081a173000f5080049e2ab80018067e4800b62a001c0124080050b00d26c81520800115044a20803a2b3314000c33ac5c001eaf56180050080008908000e906e52900e4923d7000789d5040025210266402888a1a2400042a3c84003c4dd60c003601e120002408009f5003f78803cbec3e00012bfd0e4000208000c50a3eb880281e76380014080099b00acc08030080019100d6a0803008077a7006e00801608061c70254948006b540580024,
  0x80c95300018c802a09c0795000018801e08089cf00366c805608263e1000d7083f6081758d0019348102032720000a0801e2b002e448096080094902aa20804213c854000e080016f022640804c080adc3002cb8800c08265270000f080080828f1f000200805401bba800be0e49b400b00830b3b000164802e344be00006082b2650000b4803c0f43bc0054091e23b00002481be0805395000cf880480811dad000cc88016b3c67c0012038a7802f06144f803002a68080084080089f039d3080060809b350005b4801208002f53fff8080ae080e0d7000e148046080a6bb004ea8804e4b58d400b4080008b1abcec8036043728001e0800061042a44805608000c13f32c0801c08148630015a8801e095c1c700000c800c0800841004d1c800c080161b12b27480da08007cd00651882a62f962400de080038b07bf20800a0801e01002a6c800c08012cd021c0c80780803f5f01029c80149385e40010080771b00543c8024,
  0x80055100d710803827c5e0002a137264001c09987c004808052c9000dbc804e838b78002a12812400300800095080023b03807d008cda3c0c00ee080007f08003a109cf01018608815cf00008480020800b11537910803008008dd02fd70801e0f86cc005a08dca4d00002080182f6ab0001c08001b700886880480f718800260d729406f6238d30001053f4900018020ca0000c08001c100d69880300447a8004e08000c70800133043fbd000208006c536c448802a09e57c000a310c20003208001e7040e2c803608026c301d89081ba0805683000a148108080164f0605ac8032c8e40800a87e8648006c0e86c0005203a0a4000605c250002c61e758002a2c041c000408001f3080044f00e005002a087528004a08995ab00001c801c080226300a074806e0811f63001120826a3b194c00ae87cbf0004e4c684c001c0837db90004ec8048,
  0x7b6da40086080083f03d280801008085d50003608032080020b9dfa0c80220823ced000a08802408005950629108044083829f0003c8802426a6a003542f4388026402ce90001c01b198003c0808ddf00078080120801b371f506c802a080003b047fb8801801c8d80080879988008a080184300161c81bc0801e170216448058080036d1ebfac809c0210cc007805ae7c000e1d26d80024080050900731080ac080063d020b9880540800a6f011d30801e08115090001bc801808fe2c00544ce50400120800e950067988008081d50d00042880280734e8001e080015b080017b050c7d005a08006650042a880cc0801a2d0de8d080b60835fa500013480a07064c4039608000b50545e8801a05f69c0016080001d195ca8802008005fb83c0c880340800905060cf08026080648500334480d008001f3019bcc81220800b5d003f20830c08000b502f878800408032f30330c080264f2d04001c47b6d40036,
  0x800397cd1e60801c0804997044fe880840806997001620840808222bf000450801208012b300132c804208a8580036080030100a2cc80141a27bc000623de38000408003f10754808024251748001a08097d90058c4809c08021c709068c806c3cdd0c00040800fa317841c801e0802b5505ff10803808001b7169ac08090080189d006b6080600803d7b00266080104971c000320800d2b06286c806003451c00163869d000ec0ab5c800480803fdd000b18800c808790000a2d744c00063d08f0000c08040eb00b568801408019310061d0806620ee4c00ba080999b005b30800c08003010068d8816605519400a42be074004e0576e801fe08060ad005e2481420823ccf00127880380812c8003c660460006a0438cc00182f199c00843ec13c000c18ef1c01160a9c9001ea080d4b100074480e0063fac00ee080097701d8e0802a,
  0xc9034058808075910001f480120800be10bde1880040800b7b03d08080d208059030171cc80060800233080038f007fb10066080a5a7000b04804801adcc000208006a1415ed0806408000ef07cd8880360803805000594807204150800ce4a116c0016080041901a6d08068080547100b240801c08000670800335029d4900d49a38e0001e0411bc00040274140090ac9bb400080943857000014801608069430006c0809808002650072d0801c08962ef000048802408001850134d0807a0800853048f948046080046318c9f080120801567006ce480cc024ec400020802d6504bfd080280800ce3169800803c080e705000918804e080006b02994c8006080cdc10026a080182aab90000808dc20001808010af04585080040b0208000608ac7f300002481160809509000830804c01c69800d408002ab4b325080280800b51061da0811c0edce8013c0800089043ad0806607833c01ca080006512a7508012043a740126,
  0xb30e3c003c08946df0000ac8060301634000abca768003861cd080054080552b000380800a080e83700066c8056163dc000120bd28c00dc080071300b2ec800208000830585208022086d2401140c85140002080909d00acf0806a08041e704b894803e02cf60000a0a0adc017c15f1e400900e705c000408005fb03a5e4802035410c000c0801c8d009ae4804c0813af300020481e2087866700002880046b9970005a08000f101b1a4801aaa83b80040037c9800f60802aeb0147e480e00800e5903fb548184080258d045e7c83d40832b690003c48154019a4c003207e46000066cd90c000c096c86b000014812c08026ad00080c803a0800c9d4dbfb0800c17a048008601b91400c6080ab71001c40801cc627a800084bcd88005a0800d85215024804c0def24003c08057d1003f6c8036496ba80084080970f0003c080c2,
  0x80044500342c800e84b92000106f9d80000808003ad06eab0806608078ad007834802e0800b0324fb5880cc08024790a53f080440210c806281367b8000c2cfc40000c0498a80012323ebc000c082a70f0005c4800808004a312ca64801e1070200016248cac021209612310000108198236ea0003008058c70003408004080010d07c458801e824004003208337b500030880640800b931d37f080020ed944007c0802ce903f63c8054041274001e07d0700066080a039000714800608003b90c4ba8801e080ca730001a4803008005cb005c64816a02e748001808005511288e8802e0804d4102a954802a0803d730067f8806c0f68100050080177b05fe1080040f382800722ca3b400a208001e705da20804e08023d5037134809c0801613000aa48018080359b05a24c800e0800067c14f00802e846c5400600604ec03b0064c240262080033d243e40806e,
  0x792e800122005540046080241910d1a880180804e8500454880a80800f31099c78800e54c46c001e09c1c0001c080325d004ae8800608027a7012b1c800608059b102895080142613c800042c34c0003c0804a57000318800603b37c00365a381000360800f4f00f93c803208001a546cc00809420e6f8002c0b8a8000121df22400460806b270005d0820a0800bb7128ed4808c19b0bc01d2080001d08001cf26f70145580b421000180800b1500b8e08006080031303324c803e08009a9128018801c048a2000560812bd100199c80cc08906a300001c80040b4aa4002608001615030988028081670500052880200804801001ac880662c311400062b016000842af6c8001c2a3d20003008001157299c0805008008c30b26a0803c03714800160800065080021d07fecd0062080002f0800095386d090052080563f000a8c8096c382c801ee026dd400243fbdbc0004,
  0x13e21c00ccaa98ec002a1042b0006008970190000f08008080a3210058a08048080013705cd508058cae42000020d979c01260b1af0006a08006fb0a2ef4804802f8d405340808ef7000ef48008c327940012437bf0005e49f82400680423ac005a08014331ca0f080223f8e5c006e080007f059c50800a080b0cb0034ec80aa080041b01211880060802d43004094800cc8637400b40800e95014adc80180d9294001e4700f0003615a2f400340801ddb00236480a4080565f00333480400805623017c7c80aa07d920004808009351c1650805815b820003814b250001008277190000f0801408000a308006cd025c890012080040f00dce4803618fff8005a080512500ab4c801c0800283bf4dd4804e0800047607e9080720804d8d002424806e080452b0012d082e20801dc50027c486880800a210017c480380826c7b00007c805208009232b0098801408446ef000140803c,
  0x80425b00afa880ae81cecc000c0375940046295b18005a1421c4004e0801867009eb8802646f12c000401f584001a01b2b0002a080b9030001c4804e080040903638080120f077c04f20801d7b0007b8804018c408001808035dd002ef8803c214f50005608076b500cefc80400807bef000a74801417b1bc011a087b75b0000f8800a080024b0bcf048204080dd6900209480367e51c00024080005938cfe880500840e1300011880041e5850010414a8f8002408003b90be000804608003771c4724804e08003050873a8807a2709ac0078072e8402a04acd1c01f20820237000190803608002f9c833d480bea2c7f8003201fc94002e080017f014988803c080101f28aaf0800e08001cf0079fc80221521f0009c082a17b0001f8800e7b3e6c00046c524400d870f494004205d9c001944190c800604e5128005e,
  0x3d0450001801e800002e083d12300003c800c072b94002608000530eefc08048093aaad000010803a0800c5f39d1f4808608072c7000a70800476dcb800020802813003df4801c18671400060800eb9641ca080242eafb800184ddee8001e3e3f7c001803a80c001a08316800ba07ae04000a744b4000140800647c883b8809408000c16c5f1080fe3933c4013c0809de7001bcc81e22381380046080136d0071ac804408017d50015d4804829642c0108d510ac00100801607094b9c8078080085f03e10c807a617f00000a08002c501cddc81c20828e1100088883840839f3d000720802a08076c3009534802c0800c9d2009bc800cc3c6d4000a08005810499f8802c3d7530004e028f840024080574700093480480800fa13bff74805e805500003640dacc00143fb6740106021de002f608005db985124808e13ce780008,
  0x8020ed00278c809a0819b17000228801a08a1a2f00002c80480807cd500cc4c801692d318003c08060650035a0802a080553d003c6c807e0801e95039b708008080016f0212c0811e15846c004208000b308002cf095881004a0800cc00641a29a403ce08b230f00008880664e97c4002a0820851000c98803c7fbeb000a80524e0008a21b11c03b8080027707ac4c800e091600001235222c0016acb6f0007208007ed3315fc800e0800a97646030805a08003ad0918bc801008007eb003d4480841c8a2c007808000a7080032b01638d0020400dfc001e03030800161ec21c000e0802e1900536080040801b7300091880240800209095f708084083c919000078802656c18c005e151ec000206c6c80000608011ef018bb480160801b47154a8880320b5484001c080006702259c804a1a0e18001c08008515b72e0815e080a4c30068bc829e36406804b2081278500243481aa,
  0x80100f00155080ca08002ab052b24807208006bb6ff4688020080099b01a6a880d2098bac00280802ee7000a8c80c0037af4003c4a37b400620777b8001e080008b08003a901fbbd000c080345700cc5c801c17aa5c006e080ff5b0008c080220800f5b040dc483aa08015290053a88226080026b0800685008f05025a080016f0862e880400800f4d00ce2880849d5c60000204d8e40016080103d006e708038080077925f5808016080016702654480e6080076d04de88803408007e1019260800e080c0d300142c806002d1fc0042080c6a9000140803005522000180ac690001206caac007c080112700564c800632eb7800c00801da503b508809e08016f70c9e3c82ee08001b10250d08382115e3c01383a695c002603e3b0002a3e71dc004e13f340002401d48800240e85d00012080512300383c80a608005d500ad40803c4a08c8001808001af00dd28803e08004b14da29c8030,
  0x80b179004530805c01b03800ee080af750025ec80f6053490000202ce0c005e0802b970073b080509b8810003c08035770055b8801c170be00008080002b59dfd08072080014b02261c81140de13400466b3f28002a0800d2d01338c8278080051123c23c80a808011d700207481de08000c57f4838806c0830af3000750802a259b6c002a080021d035c8881be08016150062548034080015b02bb248032080023b03ade081308b2a8000360804b6d008e2c800e0a4ddc3000008800c048320001e083054500012480120801b410bb280801e0940a8f00002c807e0acea270000088040083114d0002b8811a0805aef0016a48150080491f003cb481340801d210020b4802a03a4f800340823bb7000630806cb255e803b0081bf23000098803601b16c00880810a41004d7c800e0db700004601c6d4000e080c7c10090f8801ca7d960003e081598f0002ec807e0800eb90027f880c408012b512df208008,
  0x801c811357e080aa08052c9001414821001d51c017246d47800660800c6d016b0c81ee096e20003008005119f1e80800a080690100087c801e0800f3107c7d0801425ee98001e0806f4d000544807015ed540024080ba7d0099fc80260802add01a6c880600e1308001c080008908001cd0c16e100c6184b24015e080008916abe881a8b7ea1800e60804a1d00a60c8004080475d03525c80184a5f4400481b5154018c08057d3001af48332080071f091b58800408000110f6570c0260cf74c000408008bd05de7c801a6b11d8004e367c04000402ad2c00245b82ac00600818569000114800e6da7200028022890003c08aa38000e0811695002564812c08013810068a480ee080041948316880326d6a3c02281ef5cc015a08004a90b976081a4080006d08006850285a9016a082d287000514801e0806ff70005c8800467ff8000120801709003774803e25cd600058,
  0x80015b080018d00a4b1026e08003fd03dd04818e0806c7d0002a8801e0804a6b0319fc80180800c0b12af3c801c103b84001210001cf130dd08096019cbc000e496e38007809930800d6079f5c000e08000b301c5b0804c08ab3ad00001880240800b110800d0804220d8ac003208436270004d8800a08001fd2912c4803c51cc3c00da080430f0012b880460801f39076dc4803208018d71d82b8810808075a1000298858e080115f004ec4827c0823bd5000154800a08004eb01ffe08018080031dd3a8508008a4c3e000160ce3340008030d84002a0828c130000d08040059fd0000e0801d410009f48046099ee8004808002950a9ff8801a82981c0022080353b0043e080182bbe1000b4cfdff8005a08107470028bc802a08001250443408020080c1e7000200801208013930adf0c800408003ad0c351c8060080082301773c837e0800eb70e011880062a1aac001863e33400260fdd300058,
  0x804de10165108048080002508001cd11a3a1000c165778002a3ff28400402807c4002a080a80b003660808001cf6000400800c9d667e60805c08000f1012b788058c871c800aa080044fa89ee48078080135d085e8c8042035e90001808009350c0c80802a41950400a61a3e2000a482c7080102081ff3900023c829e08037a902dcd880384118a800360815ba50013b4810032d99c005403df5c001401b6bc00240807633005b3c804205c4a00288085c3f30001708076037bcc001e6b1048002cc77d500154080038f089e3880060810f03002ae4800e0800cbb34df808004080036d14ce08803608000a702c5bc801a08045e30347a880fa0821823000f248054080007f0360b4810a08a478013608001a5080050b00c93d00141438c4006a0800dc9081cc0815205344c002e2160c0001e05c424006808013c3003f448012089e90007006f3300170,
  0x801c4b061950809c0280c800c0139a58009c041e80007e0fc324006085067401c2080c7bb000b40800e0235540042080642b0019a080be08012cd002f1c805c082e88f00016c801225c948001c23583000020807f5b000adc8016080013900e460805003a6400006097cc40066080afb70002f8814e0801d8900af5c81289f694c02500aa19c00060e8f5000fc3e59680020393448000608037610017cc804608009a365280080c80802fcf0781308124036c18000e069e8c001e2ac6b00004082650f0001c8800e080006b08001af02197500160800f430dfc808044080e1d100059883b808034f10004688324ad934000725a912c0012bf39e8004a080035b35170c800a08002f900d9b0802408006ad0f1158802a0804c6100735c801e0800823118128804408f570005a05592400ee6008a00138a1a090003e02683c0042,
  0x40f24c003005098c016606286803560802b7b0047ec804c0ee1c4002a0726600092204f1400dc080159b000bc4800e0800d2d1d5468802e05877c0020560c84007006e0f400320800a1300590880122339440048080beb5000dc4802aa92dc0004002124001bc7017a801b60887ac00ae08000fb03a380804ab1518c001027294c00149fdd6c004008014a1039924805608017f52829088036080510d00037c803c9111c4014425dfcc014a2a8678019815f068003a099b023000024802002b5340076179958002c8aa19000340802e1905cbf880740800679050f00808e08019b50559d4800208054fd000c20806a030a5c003602c820005008016ed01c60082d01b96a000f0080042501bc8080900c3ce000340801acf0737588036080013901242c803c08005d1002dfc8012080017f5ec41080c0,
  0x840c1f00043080060f1c4c00241fe514003c0801c0900134c835a13c850003c08073e700d79885dc08000c701d0c080040800af12257088026bbb584002a08026c30011c880460490ec000811cdbc000a1037b800080846c8005a0e150c002837e1ec00020800f9514f690801c109b78009008046c7029508805a01d67c002a080009508000e3020191003c080010104e3a8804e080375d0080948012080e2d30016f880a812730800020809a610001f4804e024aa8000a08c9a5b00006c8054080013301796480080800119013ed481840cbdb400540b97fc000801f96400a0080181d04d184802608028c105923080404ce63003781011c0002a8a6a440246080041b00afe0813e0da2bc000208600eb00016080a025e960005608029d501ea3c803c0201d4001808002830b1e14801888540c00040817c6b000144801a0807bef000260807e,
  0x964af500000c8182081df75000088806a0807859005a6c800608000a703130880620802f050022fc8036075de80048062fc80022071de401c408000bf08002e3087ba50058081e41b00008481260804e9b006b708192078cfc028e0272d0000e08008270118ac802a400a80007208033fd0021f4806a02bc9800440811a1f0002c0801e080dcd3003cc480126e5be0001c9f6d080048989b0800c60dcee4001e080259d000ed0802c01c4c80064044eb0009210bb1402d021e83400424a73e8004608002770079bc802608006171f6f108384080259302e55881ae08359d7000114807808011270073bc803e02af40009a0409bc0006d6da00003801f810000a22b83400540800c6138922c80060299280050374a3800460804d83001f2c8020023e6c00281fb00c00481fc95c001e0da6400036080013308002e700edcd0032,
  0x80110b04aafc838a08003293ee74081da080094328abd4805c0b779400be039258008608006f700fbe4801e09ca10000c09cbf8006658b674001c08000f100f294805c8f56b4004e08049e10262a08004671d180026080402500caf48078080be6f0001dc80d09987fc00f00800c110e9124808c0800bfb008a5c8030056fe4000c0800eb1002b0c803063e66c001e169cd0000c080e171000fc88040080022d011c588044080298f00de708136a4aa2c02b4401b340022177eb8009c080020b278ac0800e1973fc016808000c101379c8132080181d0058f0808a0800199045a0c80100850fbf00020480140800bcf01bcac801e080bd35000b088054080022d0dfff0801608115ff000ad4804a0801229081e3080400801e01002070802a0d1e8c005608000530fd9d0802205c8bc003605b5c0002c0473f800160800407797424806c8f4d2c00b602793800ee,
  0x4838c0005e080141b06fec4805a08005151d199080b40d8858003808004a32d39588082086ac8d00003c800208062db001330800a58c74c001e0ea360002408030790046088108080062b00292880022d5554004c0800277009024800c08300e50006fc803c0356dc0030080439301278c805a0531d800320800b3f00150480be080b31100070880140807a11000a00809408000a302dc488084080022d2b4490800c04444800480800b9301ba3880e408053fb000360812208c863500004c820e0803c8904350080e6080392300a874805a080152903e48080a0080004708fdc0802c1610d80058080462700052882c002286801180db9a800a8058068002604946c00040800049080013d0eb98d000e0a383e70000088042080161910c16c8010081fe1d0000b480440808ebd007784800c0801c27039cc4800a2195d0000e08095cf00124c80101dd2c4000eba61b80046cd6944006e0818d5b0001f080ee,
  0x8005ad1e24d880128a07ec001a07e800001e080150b000cdc800a0801ef70cadd08006080cb9f002c3480304b9054001204d760006ccb3148003c02c190002a080038b07641c80020800b5101bec880840800655a058b08004130b480084083d6000123b3cdc0006080013d080017f0f3c31008a080ce7b0002f481881c9894018408011f50e8a0480b608021950009f8801c0800151017b208026025a6c00301f18ac001004704c0006322b4800305cf268000c080f8710000f080cc0800053040d288050039928007c083e7b3000360802a080d91b002e2c802c097135b00001c80902f6f14000c0807027015f04801e08024af001f40806c147128001003efb800c605ae3402360a2b68f000010843802f6e0004c1d6ad8000e0c229c0024080774004022e6e401c403a7140090081c05d0001348030066064004e,
  0xf6758000c166ca0009a24713400300801afb00252c806c08067810044ac801830873c003893c9ac00460800f430071e880320af4740018039e9c00a69850f80030039d080002080161b001c8480ac0802e030026048026020c6000760800959006594802c0a324400820805a1100055880f689b46400aa11c4f800340801505190f5085dc2b68a8000e08ceed900002c800a08003f10190f880620826621000214803c12ffec000a0801229002178802620e57c000408010c90934ec80423caaa00012084564001e080b03f000180800e08004191e0a1c800c08bc5c700001c808a01c32800520ee53c000e080357d001e98805408170ff0001308066081275b000284804201b08000a04034400518080204d087e90800a1475dc001402234c000a0800125a443c080560816f7f0001cc801608008e106dba8800c0ac230003c,
  0x3d548800d0c5acd800085a94d800700800053080023b030409002a08020fb001efc8188bf5aec038a0800067080006b035751001e080230902786c8094020fac005007e04400161800003dbf240c0361bebd40006080103f38fec8802a08016eb000abc80025895b00040765870006009b9700006080f42100021c80969f96d8000c08df600012031e0c00cc08053ab0047c4804a08114a70027d0803408000250997c8803003b148003c1e30f000ae5cabdc00140804c7f006e9c801615e5200030080002b0b2bc080c0080a27900054082ccd0e508000a08021b501c6ec802a1b6cc000c805ed90002401a2b800220801a3505c5ec81f426569404200805689000b8480160801c3d0e9f70801408067030002f88016080652f00087c80302475fc000c02f0f4001e02c0580060080e97b0058388032080166d002d4c80180802ac504ceac807e,
  0x80002f07ce90802008020ab000f5080840808d710012088016062b44001e037560002c080384100cfc8804807cbc80012082594004608168dd000fa8800e0822b890000a4804803285401547a322c00e07ccf84009a01f1400186080047f01620c85b208198950000f080360803d3303e874802c0ba7f400340804c15001cd4800c2d5a54006608057af019ec0804a7c156c000a0802965007038800e22a71400300a029400300800a850152ec803c23854c0016082a1990002588020ac00d80012c88e94002a05b8e000d2080092f00679c804e61f76000280800b1b00249081220801b47000f1480e418014c013c0a4138500000c821634fe600050080909500c10080100a5a2000380606d001120802fd102c994801a75bdb800ae1cd18c002e5f2620000e55efdc012a08003c70083d0807476b9c80108,
  0x2aa7a4000a050bb000a808011810038408014721c58001e8ecbdc003a080008b08003a1045d6900603fc04800620819c1f0013cc8012080153d013c40805a02b9e40016083fa0002a0531cc00ae087630002a068574001e08001f308002d7012a21004e0a7e74002a01dd30046402e46800be080a649000b94816e0800b3f1563f08408084fc33000180801a5d28e400100800923001e2480120805bd500af688008023578000a0fce04000e08006c52b01988012019814003c08011e7095b94801e080019914ce108006050c8400900801c3d01091c801208000df080010f076de100584936b0000e08d467700004480100800407018e948056081f85f0003b8801e66aec4000a988458000804455800341f2540003c08000a308000b5028459007408008dd0e83a0804808003fd0069b08006080aef500842c80a2080006d026c0080b809f39002340aef18012c,
  0x147a7401b208040f901d3b0815408009a90053b8806e24443c0016080042702718080560c748400a20800047349910811419e0b8023429960000c0080004f044380801008011a5001c20804808010c9081d508030081da610000f080300813dcf000390800620ac0c007e039dc8008c11cfb0001608029030d8c24809c085c8df0000cc8212082467f0003c880f008022e1051f58800408014bd00468080a8080065300e01080187db8000024100001d08000650b7f4900360523440072084b2a10000a8801e6aa8bc000e08238870007108010042b700060081b6a300099080c6080344508b6bc8096080a65d000738801e071ea4001e0ebe00002a16ac9400180800d3f0017f4801e1000013935dc0802a0800647004ac4821e080384b0020f0803c0800a39001a988012494684004004e5c4006016e504000c01e32400480801169032214802c080146b1e308c800c08041cb001f54800c,
  0x81ab37001c10806a08322ab0005ac81760fde7000ea0800989006c0480700a0f5c001a0e94f8009a080013301992c806e522ed800464ced2c0060080321d0035ac801e08108eb0004b0800c080f305001cf8801209bf64007a01bc400006080015b037c3480700800269080060d008a0d000c196dac00020800fbb05d8a8804013d5c80018066a380032070de40058080011908001eb01854d011011c7bc00700800d13070824830c0ebaf4001a08023b1001ce882081403e802ca080359901148480c208004a90a4a8080360800bb9072f44806a08006bb77b740801e78cc3c000e08041bd003fc8803c696e90003c0800f470025e8801c080004308005db0792c100201a2180000602736400163e57880032082b9bd0000dc800a081516d0020d0805008005d107747080346b371800060800a8127093c814a0acc9800140837043000800802e080768b003fb48042080015102ac6080c6,
  0xcf22b000f2353504001e0801b9d0037f0803a0802897036ce4801a0813af30018c8805e080079d004b6c805659a820002e08012b307e324802a04dcd0002a081097f0001ec806e089d7b9000080810823a6b00066ae72d4014e3af24800ce08000df01688c802208ad4a700001880383beb38000c0802a7303c6a0803c08031390005a880a20805461005d1480042bdba4002a6d7478005a08031a900099c80120800dff0324908056085a7ff00002c8376084be2f0002588174080bd9b000bd0816a080064700370c80d0081bd0d00009c80269edef000120801727000d7c800408005f301aa3c802a08101590001508006080058f018f9c803008006f135883c803c0419dc001e08000ef080015b165b11003e08000ad080013d0907550004080095503a62c806268d868000a13c34400207b41ec004208018a701ed7083ca08012970ecf7c807a0802cb7016fd8810208000471d810c81080800565006d7c801e6454480054,
  0x801b2300311c8046080008b14652080c20a5cc4017408090070003c4801c2fe6a40030148e6c003c08013f9012da4802c0916dfd00002c80b80b57dc005a081000f003af8801408000432d14c0802a6c127c00b2080566b00af3880e60a8ea400b416caa4000a08001f30078c080060c339c000e0211a8002432f6b0003a080591700363c8134080493703990480fa08000715377808482028f34004c03cf3c000208004e1996fa0801c075eb8000c080276d00c510802a083286700009c801e031e0000b408007e103d758803c01b960013e080fdc0056130ec800063ebf4c003008111670004ac803a0805563000348802c083a439000040806420a228001808008f9018e58808c080012503dd3080ae04e18402441226c40116368c60009a0bc754000e393f70000608061cd00127480280b039400a817d624038a,
  0x2283c008c080a4d1001a24807608032b30031b08026230504001608055970008e8802c0800edb0073c0802208043af003f6c80422b2be8002c01c720004608025f90bbb9c806e2cab980006121a2c004c2e14cc00720805ea50003f082ba08009a900dc7c804e080197902026080a808013f3001d9081960800377783f3c800808026f504d6748066080b2ff00015880220306fc004a080c697003170824c0800493131e8880ea0804db100046c80060800a7b00bb588034083bc0b000090801208005113710f4800c08462050000548062080058f0225108028161340015c080062308c9e8805c0327d0001610aeec001205fa000062cd92ac009c08005b30075dc807808e2ad7000044801cb4c00c006008001a50412a4807437ab3c00c40800119063f9c829408005c9ae6b7c807208017411ecf60825404c2e8001c250d400032062344003c08000d3011a8c801608005cf01b2888026,
  0x8179ed000928803408149b7000d20807a0800d7908c074800a080224b008e98805a08001cf0d9b248006080887b001f0880540885645000090800c0813c0d000198808a0c84cc00382bf81c00b80800115054a448080615724001c0303fc0002080085f10e488807c740df000361355640072080e969000ba0801ec9b66400240800d1f01dcc4802c080058f163b14804e2d9628000427eb20001e1bd944002408024190a152c81920893fb3000018804e065694000c093f7bf00000c801207d0a0046208091d9010a94805064bc8c001214160801260c6ab400cc38e96c0306a87cd80016669aec001e0819093001bc0800808093b3000bb080300800ce300587080120b73ac000408007e1010b54800c08018d9015d5c8032b1dc18000408004cfbdbb2080ec080026504c85881320805cbd00503c803a080067921d290813208004190334d483146e90a40028,
  0xa3934000a115b78004208520e700012c80840800097018b0481680801df5089b748366080178d006510826a026ebc007a08436cd00045880120804bdf0251fc8028a411a400301f781400060801b0520d468808a080e1610005ac8006082a8b70004f8803c08004450588f080140b3f18002a39e66c00760802da10a9c08800240577c005425b4fc007e080040f2404008058261630001808000c108000c70728a1003e08000890ab254801e0800709003448801e08007e10261348012083cd80096193d0c003a0800cb33602b8803208000c7080025f01250d003002ef940054080020b01b82c81860801085002b10830c08068ed000c98801208415930000dc84ce08000972bef08800c03bc0000e40800329027a888040355128004215c0fc00300802dc505a6e480020800b6500181080040802011025e788042202a4c001802afb400300c14c4001a09db8000226ca98c001a,
  0x2ed9c000a0c8280000e081b9370001dc801e127ad8006441c8e00122095744009a080020902119880140804a450098c0800448acc80012080095f1ad89480026bb790001c20c71800320804b3b011404800a080dd5f0001e0801207161c0072046f08000c08048b900f24080f008d258300006081be080089f0b9a6482e208002b3018fa083ae080474d012f5c801808005fb00b35480060800c73046b6880700800be9137628802a047454003c080b3270023ac800e079940006601f78400760803c65007f98800c276870003e080028d010bd48028080ce8f000594800208004d50691a080040800071080011b021bb9002408392cf0003f08006b879dc005a2f0c10002c0213580046183fcc00120802eb1064788803e084c4570001e480400754d4002a08005ad0414d880a4064b50003c01e928012608013f902663c811428321c001c0801cf9002ba48020,
  0x802f7d01410080120eadbc009005e44c004208000ad080038b037cf900260801d8906f23c80181bf8d400280433d400500819eb3001ccc8174080b6e30038fc80d008003290088ec8006a5b86801e608013d513416c82f608005db004b8080466a698c001a080446f046fc08042080fbf30025fc80e45565c402a60801b830364e8801c0dc350005c08067ab007dc880120801aab20bd0c8016081908b001248803c0fcd5000262c3cfc00640f372c002a0800d85013e48801e08274310000b480d2080ac1b0075a88096028bcc0032080112d2e281881060801e4d0057b48042080026508004090110890162080033d0398948050080bce10035cc80100b7e4c00140ee1bc000a08006f7002868800c0220b0006ea7b0840004080281b0008f4801e0ac77000360601a401dc080f3c02e80834baf00013c82520801b3b05955880169530640056066b200124081434b0002e88062,
  0x80a4d500113c8016080183b016b78802652f6e40006080ce0b0004f08028080d211000ea0802408040a9007938801a108524005e09e358007e09011fb00003c800202b37800820807895006204800208002bd00f56081908b5f0000ea09cf9c009c0806e890013d480aa0802051124a208054063a78008e08000df0100a4808608027550052f080240802d9d00f4d8802a089416900005c80060802329027f088004081c60000c08004c1014448801408000f108001d3055ca1003a08055c9021774807a06f2d803760800059047bbc83e6083ec1d00004080d80811999000350809a080d745000a5c801e5d77a0011008022db001b80806c0304b800060813d0b00286c800601e190007608077b301718480a202f3a0001808008e15bf1108018080014b18780080249e3a7800240800761b34ed0804820a360006224edd4001c0800017080030128980d004808009ad58839c800214a790001e0800ae501fe5c800a,
  0x80001708002c51068010020080f94f001c4080100800d1300eb208018083249d0002708032080d9f7005b94802403a88c00780800fef02b4a480362c0428001c08129730031b0803c080fe8002a08012b9002664800c080dfd5000504800608001b7087b4081267504440068028e44018c5f0fd40526080003d07af40801e0800eb1006abc82f60253780004080017b04f4d080300856bbd0001b0801a08017bf034b648052080581500df988032045e0c00120800dc7188ff08024084bc0b0001488006082c9830006a4801608035a1007e308026080011910714c801c0802911078c54804808001390f7fbc80080801085007d6c803c08032cf009b6c80103374dc001e08006c50a519881d0080082904f6588040080289f014778814c0202a001840800fa7007cf880b6b9b51c002808011a70067a480140284d4009a39bb80001808004071dcd30810408009e30d4a38810c0dfa70037a3591d400480800fd9044e0c803c,
  0x8018a717505c813895ffac00745546fc000a08000bfccfbd080422321c4004e0801c2d07d6108084aa36e800f0022e7802840855400006359f84004209c6d00064083cbfb000078801e33336c005c0865317000134806003ba9400486e6824001e080107300165880700810edd0052388044080357700230080ee0800067a6697482126d9300013c0800bf50079088092085e87300006480480805aa30009f4804c08005abb3c79c80380800aab01aad4805e35f5b00002194e8400185d967c00120801ddb0213f8806a08116ab0000e48006080340f020b6880180806ffd0082988036080048b083034801a08015d703e57880100800a6301129880240800047080067903dc21005002440001ecada20806d8032e180046080244d0c86dc801208016750010c880380802e25000cb8801e0814f810005a48006292c90001007e27000124b6abc0002099c280064,
  0x244f001062a974400c008e71f9000024804e1d3a7800da06f69402c40828bd7000074806ad00b48001a0802a7309ef5c804e335828009a30a47c001a08003051a1500801801fa300034080023906ade8807808018b9005a18802c4143e0001603d3740012858330000e01a7bc0034083188900005480267cca00001c080555b012f48801e080121f04304482ee0249f0001208691eb0000848146080031d0229008096080042707aa8c851c08317a5000304801002bbfc0018083a0c70000fc801a080a31f00a7488010292d58001203a7c400807a97d400040800815289be4800e09a267f00001080c439f2e800380801380078080010f045f38804e08a907b00003480e208000fb957a98806808012233c8968804c5aab00002c618bd8009a0800287172cd4800609cef470000188042038544005003fb8c001008019b118243c80b4,
  0x800ac1001864802808009d903c9e4803c08005990032f480360800841107670809e080142f0011e480229a935000ae01f8e4005603b428003a0806dc100333c80248abfdc004a03e888000608071fb000904804c04a3ac001a071c00003a235a3400a208001a39bde58803e03169c006a0800a8100448880cc19206000260841c1d0003d4804871bf64000c08004bd0a1bb480720807187008b18808208003c70800551008725068660b72800780800c0700150880400801b910012d8800658a85c00840bbfbc000874faac004008185ef0001bc80320806b05004c008028080a129004710800808002813fa2a0804e08006a10063bc80243d073c002e08329a50005a0800809f1773000010802201dd3c000c08011f508f01c801a08002410f6a408036080016708004b1021c0500300d6fb4026408164ed00028480c67db6a00100689b20005c0819f03000578800a6b72f40032,
  0x80bd4f0006b48024c18aa4007804644c004e08003ad06bef88024059a900036080114500a95c802a766a100012080082322c8e4803808368f900055484b682a7d0000c064bc8006c8cbf40001e0ba61c001c4b26f40002080017fb57818804629b8b40050b0453c003a082e5790000a88090088f0b9000108804418178000460802a5f000a8c802c703e140120b4178c00de09a9600010080109d08c280803cb2a4a80048d8dde8007e048ad40014082d7e70005a4802212a7100024188b68001808174c50010c8809805adb8003a31eb940024080006d0a7c648282029ce803660fdc8c0122081b347001ec8807008c079f0000188014019970001c08001f302fe68800c08000c7080014b027b41001e08010250aa8bc803808004630ef584811403ea74004e161c3000127b80a400300800ffd0082cc80b4,
  0x82874b00042c8018080101f003b648002080034700b840806008001fd0dcf008022080035908007550077ad01620800283127c68802c0cb120001e8761fc00c621e3c8003c08015830433a080400f73e0001208176cb0009e4800207fb08005a0800377049ae480240802e970012ac804eb0936000962ef364021408000530338c482fa0298680024ae4650005c04cf18004e08178e700172c804c080029501ad54803804d42c0094693a740084080015d056964c0480800a7b00c3fc801a5213c0000a080247f0912cc802a08004a900a758802c0251800186080152b006adc810e08000b30161d8822e03fdfc007e08001f78b4900802a68e12400160800061080047f0a5d810024080149f31c63880180aaaa80098080006d0adee8802208002e300e334801e2002c8000e7fbd9400940800c5b00189c80260820665000238829a086182900028c81aa0800a3914e4c0805408020ab002ac88046,
  0x35c7e400b408022f7061ddc80320801ff300edd0805e0801247000d1480120820a95000cf08012088e3c0026080128f09b600815a0a21bc02ac,
]

theorem S0 : RSFrame.seg 52065093000000 52065093997714 0x410400000110500114000114100000414410014410104514400000110504114004154140545414455454510515514505514155555114544554555514555555514555105515515555555504515554155515545555514555555551515554554554515515554515555554514545554555514515555554515515554515515555544555544154515505515554554555514515555555154514514544115515554554555155515515455455554514515555515554555514555515515515554555555554555555515555555555555555555154555555555555555555555555555554555555515555555555155515555555514515555555555555555554555515554555555555555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065092991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065093000000 52065094000000 52065093997714 0x410400000110500114000114100000414410014410104514400000110504114004154140545414455454510515514505514155555114544554555514555555514555105515515555555504515554155515545555514555555551515554554554515515554515555554514545554555514515555554515515554515515555544555544154515505515554554555514515555555154514514544115515554554555155515515455455554514515555515554555514555515515515554555555554555555515555555555555555555154555555555555555555555555555554555555515555555555155515555555514515555555555555555554555515554555555555555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065093 * 1000000 ≤ n → n < 52065094 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065093000000 52065092991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065093 <= b) (hhi : b < 52065094) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065093 52065094 RSData.cov b hb hlo hhi
