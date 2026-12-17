-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065290
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:42.849322+00:00
-- url     : https://prove2.me/submissions/9b4655ac-2f82-4cf8-8740-6fa2759cd83a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065290. Every even n in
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
  0x801a3f00c438804808001910148f8824216bb54002a080ab0b0026508004080043f11c4a880a28f003400a808002c50b801480ce08009fd04ee68800a02a84c004208002bd19ed8080620f6c140036076c30002aa819e40040904cbc002a081468d00025880320800edb4eb27c808a0803565007bb0807cad2428006201d114039c080124104d3ec806409236400181e7dc40006ceb728003c58f2c00086080a6df008c8480ca08028d50c04e0846a023d5c00700803c43014b74803018386400300804d05004644800e08010b1046490802808011e7001740806008000b308001372a6901000208003ad0800509009fc5001c08007f7021f54801808002ef0116c48012024f9000260809e17007dfc804808017270a927c8012026690001817dd40004208032d10040f4800613c510001c3e92f8003205b30c000a080006503960080240483a8008408003fb0bbcb095dc,
  0x9b35c0012080115f01d440801608041ef0024548002080121d0211d08058516120005c28d0f800c608031210006048028080fdf30006cc803e7f163000a02631f0006c08001d304a44880182ef0c800122449a400140851aab00010c805a080bc41000728800a08000df0d2d74807e1b86280488081b22700063881c20801c270bb3e48268080268f002cf48068228b6c00180803e8100b774800c11561c0006080010d08d130803408000ad03b74880d40803c970018a0806c08023e3016768800a431e8c004e080162501f9c8802c08007ed004a008060080335b00e9c08028080e39f0004b080545660b800120b6e4400240800175080042700c3e5003e08066c5016120801608092ab000d748014a13b6c00420a6dc800160916ac700003c8012080040f5498e8801e0676a4001e2dc840002a08000ad08514c80d4080260f025c0480b2080398b003de0831a05074c00040800b510053dc8036,
  0x55ea60011a1546fc000c0829ac041e08007cd05c568817c02582001b432029800241846b00002088a9e300007c801201f798000a08142190000b48066055818003e08185cb0000ec803615f08000ea08012df04f86480120804e3500a3e88016080091d0059f4801a08005e71c70f88004080a2a90003608020089dde7000020801c09a0b69000018805a080624100162c803c07dcac0006080e9a10012908036080075104e8c4817a0805077000870807a067fe4000a0800d2d00e298801e056b8c0026080005967b38081260d6d8c04180812f3500011481ec03a62c0030080c32500020480081d2b94003c2ce8a40078080014b0d00ac80460cfdc8005c0807fed0002f0800c342b48001008000e503cd98806e3faafc0076080061100f0908014080028d01dd9880463becbc0002080144d0020a8805a08030ef07a1d480960800a57d1cf6881240802f4d000ab08026,
  0x969ec02da036150011008005d10037d08088080094302d360809201c22c001e080b7d30001c080101964a0000e6912f4000478987c0024019b24002c6db46c0048080877f001d9c8016080009701dca08056da98f4002a1afc20019808005cf069f10806408018130414a8813a02035400ac08000e308a72c8038080036d38e2bc800a080103f067638800e15bb4c0040080475d0029dc804208000a30cf01880360ac7f406e4080102b0d0a7c8030080042d00567c802c08093c7007cfc806a0eb398002c08000e3077e608018023d100006080597b001564800a0800419004ad08012080924700cc5480ce082be650000708052080028102fdb4803e0858d000244d3068000c080085f077ab0802a087838f00005c801015963c005c12be8400160802159028e48813806ff480042128a54003e01c018003008002f91b474880400800b47042e888164,
  0x1ed480168080039708d8d880b20cbf0402c00822a05000124803a080016f055aa0800c0801b31005868805008098f5003a28802a3229dc0040080824f006bf4805070693c00240532cc00cc082f6db00005c82f2089accd00003080a20801f0d0f6a4480ea097e18004808086cf00e448805c080215b0ee6d08024097198002408001b1038500801068a420001e08006830858cc800e086299500027880106fa24804746a9c80014a08024fb0193d48008080a3090029fc800c2842cc0058080023301620c80028e73300018bdda20004c08009f512199880320800b1b62f854801e080060d37b56880e41040200036085e9a500004c802e081da7d000108801a0c4a5c00224b04e0013a080e68f00023c810608001eb1d69a0806e2bb30400120818215000b6080c008003a90066e0802261262400420800565060be880542008b00060080010d080011b02c6d1009684551401a0,
  0x9a5f400be080314300051080060841b8500003c802a0459f0001e18ea3c001a3bc1e0002e0e5b54013e0874c80114080051b004f208138735c300032290f2c00a01b78e4003e080092b187330803a080025f01be7c8098184bac00dc02a744012809ade9500001c837c05c9f40012080012508001bb02071900600800095127a58801e70418400ec04e91c001e60b0a800720624c400544b53b400420b2565b00000880126aa5c4000a0801ac9169f50805c03bd8800300800751009898808a080007f0256ac8016080f58002a63dadc00620802905007a00809c21a91801240bdd80012c4a710800c66bab1c001e080b10700a020801e0812b7b000f0c80660305e8008669851c001208010a302709880100800bb9010038802408000c708acc0803804c6d0003c566968014a0803e05031114801e,
  0x40d6dc0018081222f000bac809208003f5003b90800c0800a210433288004080040900c9f080180caf2000c2485e6400940803e1d002724806618115801e0080009d4d8998803c0818c35001170802407bfa80014080010f080040701ed01007c0800035078e2880560800a99049acc8084080169f001a5480180626840004126744004a01d1b8000a080320900051c802008c32c0004080333502292c801e080a27d0001b0803e0802c77006c5c800c2a6ba40012080007103fea880540c3dd0002e0800d0f0017ac8044080b3ed000344806a080f155000d3881d00a649800f6062b6c00cc0310fc001e048fc800ea0800a6303d5bc801e325dc803c608001eb00ac7c81141ad19c00100800e5d01eb7c802a08071cb00dbc0801208891400022b1d28000a08000ef080013926220d001a01dcb000549a4348001c994170003e08a7af500007480300800bcf0c196c8054,
  0x8018550720008062080071f00c04481561d32f0017e08085a300a3ec806008db66700003c80b6080e61d002128808e0758c400060802a9d0102c080980803e57004af0806a08098a70008f4811a080041b07b7c881f222037400368e183800f0174f48009605e4f4002608c5a00036ccee34001c7517c400060800871002070800257448c00162dc480001a0803f3700bc2481680c2b54030608026b3002050800a594ccc00f80803491007abc805a4c970800400800407033bb88074080026b037a50810e14470400c00f5d04005814553c00148841a4001208023f307a60880100802ce10213d88032d5b7dc000a08032c90076e0809628c3bc001a079f400048080009525ff90806a09acd4001e08d93e50000608002a98f1c00700800d85001e848006247ef000544bacc8001208003b35f58fc814a1b8cd00486,
  0x800a93006a8c803c08162ef00033c8056080024100b39080220800647007d1c80240802d43016dac800c081c9190010a4800c080187700342c8050b88284003c08003d1154184803a080064909dc3880906d3098001a08c8ed90000148022019dd0010a082ba400be08003e5110ee0813eb8a9f4026408001af2bb98481f4235f640058080b69f004e9c80560518c8007608a5640038080015b09fcbc80060c0b5000300800db700503080280804601028080801a080051100bda4802808003595cf04c801e080142f2bd940800c75cc18006c080169f003e10807a032e2401b0080ef4d00028482b801fc6c0024081391500131c806008001c181ea5c80b40a067c007c89a69c00900c1b54003262c3e0002e081bbd5000444801a725650008e0b2d940006080771d00157880242db3a00042081123f000a8c801e8507a000780d9ad000e001bc700058,
  0x128708025e08006df03dfdc81a402c35c001c08125650023ac80620387e8001808009890313e88028080c221001668803027acf8000c0800035bd000080420807381000b048032062548002a2217a4007e29b868001e13c81400280827e230001bc80aa0440f801c6515184008008bc51f00008c80ee05748001620801d39003834804473e1dc00d60800d550013f882e2080a0b7000fe480ce08001fd08ef18802e080188506e07c801a08001bb009c68800408004cd00def0809c0d62180012080029501a15480060804b770004f8802c02b010005408003a92d34d8800602315c00240ea62c001e0807b9b000568802822f48800ea024da401a008030d100057482a6081c03d00008881c2080894d0003bc819208123650021408036060794006a4341000024568e48003ca57bc00018080276b0235b08170080a43b0001d0807608006df0102848048,
  0xd0d6801360801567003d2c8194080bce1000284800408004e1011a54801a0980c8001e080233300b044806c08020c301a224801e0a95ab1000008802e08001d3116f0481be01add0031c0800035851268800808151bd002d08801808137b9001d78807008015cd0037f8808641642c0028051354000c5810c40012080006b022200800c08012b9027a38801e081b2110001a480120801ad7001b18805a9787740002081280b002710806608032ed04725480dc16d184000601b24003560808cad005084804e03a6880048080a039000ce8804c0800d7901839081d60800119085ccc801e0df52800400803ee7038c88802005bb98001c0d4370003c08006f7003be8806c08006479f3120834a01df6c00a2138938003a085cf7d0002ac80480801ab9003e048006080388f000e8880de08002c500d26c80260800065052b70802808002330af6e080028b9984000a026f5800420800e750af65c80e6,
  0x81e67f0018cc800208001cd319e588036266ddc0060080020b03d414800401e59400320804111002a708256082ede900006c81dc080028716120c800a08006b9006b288032080d0330031fc8018080027707570c801e0809c5f0087b880a808c84370000288090083a7db00023880f0080028101ceb883d209175400782c596c0016080f6dd003f1880320800239077734804608010bb0093d8800ea208e4000471bd040024082d92f00090c8018080f13700267c801408229f30005ec80160803d850004c8806c080006b5cc3a0804268eb6c005a08001670472088042c3780c001e3ba048005646544c00400800f4701deec81987f02e4022e08075a7003570803c0801997219918802a082594900009c802a93b2b0000e46d15c0052ba22500014081f23d0012e88012088a7d900005c802a027290003c08000c708002870570590058050238005c053390005808008c303d3e0802c3301880210,
  0x8002d708005d5008821005008000b508002091cb44100b808001a3008a308060080079d0536d08264087224b000168814a080011b025e5480a408003974f187c80100805903006c0c804a0e2f580090077528002e08088430010bc808003cecc006a08000e3080017f1d9ec9000e0801993001904803008001a50ccf4c8016096fc000500f45a00078643850003c0c6748007e08042f1003c5c802216558800265c0e54004e080cd67000cb080040802f4b0066d8807801ce48046221432c004408003fd00cb6c804e080008b08004a30741d100040810e8b0008b88068070138002e39d14c00f60800d870062708336352d04003c08006df006d4480300f3444003e08001330190908066088854d00004480420805f09005f00802a0272bc001679d58000080980f0005a080276b003e2480420803d2100632880166c0354006208eda80006a1be1c002428fc94003a15cd80005a,
  0x802e07004228801808142870002d8804602e53c0006080085f0b6bb08090080ad810006f0803c08002e30db108803602b2cc009c271d6400020800d01033ef08028291e40001206317400140c3ac6b000004809a0800fbb0108c08026080013702a3dc805e1065780008052e980058b3125800fe3b556401d2080007108006cd032899000c0800e750162c0800620a0b4002a51d1a0002aaf731c00240459b40036080006708000835d886900440818e1d00023080040840c2d0002e8806808000950800265046d79007808025d9038a9882460802a97008ee481e40804f8700569480ec50ea2400544ce78400541648640078153ae4000408016af07f68c801a08145ed0000e0800a02379c00683488140028041cf4002608005030316a080be08012b500201c80aa01fc7000ee0800c831158cc802ad2d020003c08022db000bb8807a083c095000124807608013bb002b9881d4,
  0x23346c003c03fe1c0026080063d00c4f0800408003b32c59c8806e50dfbc0052084f47d00010881f20239940062080042d06784080dc08009eb8ad9c880446d988000040e47680020080e7050029388040019cc8014c080e98f0024e080160813e1f00165c806002478c000e110a980016080079d0098f480560800b290751c080a808000591463508010081cfdf000150803c086aa1500019880180800b3f298158801e409464008c080065b04b4cc811a08002590800623008a2101ec08010af021538825008037a30012a881584a7e4801f649a82c000c2437d400020800b112dfbb0801c08562b50001988042030abc004a08001b103cfe08114080139d0085b880520800af110b8dc801890936c002402d6cc001241c778003808011ab1d2b8880600800e95001dd880160800ffd00b4848042041718005c08000e5059f608144080015d2ef0d8813208000670800265035c3d037208001673ae13082dc,
  0x7e80400d2038b380042080c4a500023480920800ffb02c0008024080010f1edfe88216020bcc045c086830900006480c0260d1c000a0800f59092dc0807a0852c7b00005c802808037ab02849480180253740078b51874002008024dd02b5ac803a0cf5b8006e0ca66a7000004801808003df20d75480b2080028d234498802c0801b7f029da08028086010f000030804a04949c008e08003130f14a080de048d2c007e0800b030faf9881dcbd64300114063358016804c97800ee08005a7358bcc8024080c9190019ec806808001b10232cc80520b9fa0008425beb8003e080034700b924828e081ade30010c0801e0ebea400b412d2dc00ca0800dfd6606488050305e580028031308000c08012d1009780804808000ad0212d0801a091ba1d000014800a625458001203ab0c00320d32e0005a080733d00037c80d6080034749c440812208002b37da5248364,
  0x4ddb6804e40800281404a0081020800065080016f0273e5000c9e0754003c14a90c00120a174800080800a1f00bde880de0802975066f1c80460809887001d10802c080322900090880223e985c005c0804291001e64803c081315700274c803a08009a3090450802a2da80c000e080268f005bc0802264b30c002c08015250024ac801c080357701e924801e0800bcb07413080800bb25001b008000d3056d1080540800c611586f88022080642b001adc800cba71c4000c01a28c002a0800679138ea0814408003d709b86880a40d7b70003004de900094080061100bc58805606632c000a08043af00d0688030ac5f78005c701050005808000610800529037381001e0925c8300000c801e0836359000048801208000b30805d4803e0386d800160801aab00168c808c0800935009bfc806a0803bad01d970819880c160005008045c7011c8080401df400001e08096a7000edc800c86a7740030,
  0x703de8002c1f7ff000c40800c6d100c988008268f78001601b8dc005c0801e6d000f44803a0800061092040802008000e9080033501b401002801da90000c08001eb02d288805029de08004ed842ec001e1788e0002eb1c1d4000e3b2fd800b20800647449274801204ce6000b601f7d400ae4f34c8003a0800b154c659c8312086e7b50000c08434023638002808007c900eb38801a08096a900238c802a5b3480004808001cf037b10805408002931080f8801608012af227ff4801804476c00ce08005b303ecb08078080543b006860801c0801b91000af8801e0b4f6c005608003053bffc0803ac77e2c00380823d3700019c80180805b19000d94802408052150322fc800c062c14001c30ff6c00ec46bd3c003a02eff801220f8f8c00101ffbcc0212080230b002840802a08032750310c4800a1b3d98009008001bb0229388038,
  0xc8e544005a080128f00698080900800aa90018a080780800f2500c7908078080473902c98081780802d490005d0806e08037a3008a948004080bbb10054cc806c080077300a26c80360805b2b00ffa8806208006fd021f8c8102080026b0086608102080012508004e10106b504b6080018d0342d080300f0790001006c2100054172f08004e01fe3c0036126900004e08000e503a6bc800c08001675ca21c803208096fb0004a88024aaa820003c6c4be8012a40d43c001a083743f0006a0805a08029ab05263c804c5367cc00120800977021b70806e0b6b1c002e0e40780032700334003c0801d89007f3480640251f4006e080007108001af0291c9027c92888004fe07ea1c001e0801871183ce8800608015b500b18c802803fd1400126443280006080592100e1e4800c08001a306345c803e080f1a50036b880160800295748944803c0800a751e2874801e080015101b888803c08004bd003f908024,
  0x1de2c00f294ad68020a01c8ec00240621d40028085d3a3000114805a4fe2e8007e0f9ffc001e0800191014d00800e01dd6400a60800a210d16888218080a3b70004d8804e04b95c003c0b8314f000004802208009eb50acf080060801af31d8dac80788e724401e008026810006e48048087d5c00200eb7ec000a01aa300032080b5fd00014c80460815bd1000480803c0800be11188188002064964003c08021af000784802e1419f0005411cf58004e080059902ff34811408003fd00c09c82e8080060d1110cc822e08000e508a6d8802c023bc0005858d2b0000804fd80005e0802e3f00957c8068977fcc000a0290a00020030520000c080061f003448801e08131c500130480240800161443ffc804c0817f5100147c8026080904300026080246817b8000408a5e6b000090802a080127d000d8c80242fa33c006e08001258e00588012,
  0x8022a303985c801e08008690640408006080184903be34803c09319810000148018020d44001208090af003ba8801c020fd000c2080357b00104c804208000e51f736880840802abb01ffa0803c0a166800a00800a310040c880204bcfe80036080037100481480460f6ff0000608062ad00027c808608003e5027248807c0846831000120811a123e34000e2cd790000c13f67800042ecd10000808008ad10c46080340202c8000e06ab34000c080094f397eac805a1298f002760800593080067f00328d003c0802eeb04162c80ac08001df0c294c8050037094003a222180008a0801073012504800cccf6b4001e01c188004a25f07c00d8080034701a054816217599001781d68200020093cdb100002080c06b22a000f008038a701bc808010079fe000180803235003030800608007570bf52c802a0800dd52abd30800c1ec43800c808004e101040880d6,
  0x800f07010758827208037030315f48082080015d08003df01a5b1007e83e2e4002a08001330e2200809c01dec8009c0646b00074215cc8000a02f904004e08003b9005b38800c9db66000d40809c49002f7880060824fc0066080d6870012208064081ca030007f8802c1961c0009c08000830b5a68805845ce8800b008005ab00f7d880720a577c020a024e0003d20804bf10003948186239e90000409ab48001a08ad58b000034800a080003d10fb008036721e6c000c08008330dc5248008080018508a044802408012b902393c82520809e0b001580802a080a76f002ee480245e7f54004001b384002408007eb5cd7bc802a0266e8006c0a52d0002a080011521216c801e08002dd08004c100fa21006608ef0a50000248032220070000408112cf0001f8800c01ea5000a80847747000240809066a4a0060608018f50009cc80060811cf5000ca8807813e4f8000e,
  0x8033d303a5dc806a0904dd100001880ce0edadc003a0800ab53e0ec8803c08024bb0cfed0803207bea4001249de78001e08303e900024483f00801db703c43480220800277008e9880140800029080032905fe4100160801fff00075c8036123ca800660a493404be365f20000a053f1c00262add0000120caf9400341035b40050080373f00a2c4807005db1c001a08000710800139365241003481f55800a208006490190a4801e069af8002c08008e101a98080520803199028f8c804802bfec01be08080a50157f080b8080483d01a8e0808c080d577001c18803408000e50c60608026080b3cb0016fc8034080060d0d67c48092844748007203ac4c001c33c3fc000c19e4ec0036080006108001bb48a519004820c17800140d7b900022088bebf000024808c08003cb07c51c80d80807ea7008674803a0f13500084080059f0164b8804a4c883c005401e6d402da,
  0xce878403f005116400280810817000b94801a0800b3f098c0080360961c40046052518002a0800af33e0a3c801a462080005a080af090003ac807608008f52a5a6080ae080046912459c807e08037010662e8800e08025810027ac805854450c000c082372900036c80240e8b24001e080199703f7e0800208011fb00148c8058080267b0087fc8014080363b000b9c803c082899900005c8040080075701de44821c080680300060c829c0842ceb00008c8274080008304a4b480240800137075e3480920800b8902924880400b3d48006e06e464000608000e908003050582a1000a0848c4f00003c80ea15d33800080801237001c2880242cf02000de60c214002a0793f000161c05b400120800025080026912d381001a080efb300019480ca080006508000a3037ed9002c1b0d6000041f97b800380829cf300021880f47041000126080431f022fa4802609155bf00002880280800137016b48803cb8b960007a,
  0xaffa0004e080039701464480a608024a10042a88030d4edb800922eceec00900800e3b005aac80a0080b56900027c80120800185009c90801e14922c000248e830003aa7b3a400020807d3300867880940806bbf002a30804e08091030004bc803c179b2c024e080242901606082ac1eed6802881aa7e8005408014a1027050802208062650011dc805a08012d100a638800c0806845000f00805491009800aa59e9cc016e51696800520803b59012cfc80060801d95004338800c080006d11526080360801e130038c4800605aca80020216818004e81ff74016c6a94ac0036077c58000c08005db2487908018080115f00198080420800685147864806c08097b10041ac805c091596f000014803c0e47dc001c0803581006f3c805408014b700231c803009b49c00128d34500020080377503aed0800c5ad7d8006008072b3000448807e1ee32c030c,
  0x975900072a134540038a61b34006608095890015b080460801b4f00f3b480060a0908000c08036b9050820806c051318003c249d5000ce08011270024ac80420801dc5010db0800c0f3c88004623ac0c0066097d400044021ad80046081d59100015c802a0800bdd04042880621ddafc002404dadc00ac08005cfab8a9c800207ac30003a222e64001e0800737c65ac080de17a14403aa048fd00076080017f03dc14801e07b5b8002a080224f00353480660484080012baccb4013e080570500445881d608000e301201480420516680114033e50001608001bb03291c803208024fb021220806408017f3007cc880b0080142101fbb880881131d80014080003b308b0080180804d81000ef0802a08013f9023e9c801c2bbc3c000c08011a7002f1c80200804465005144800c02756c0028023a5400a402f6b401ce,
  0x1afe800a808141d3000168800808001df00cfc8805208031d50913d48030080072704da54800c829d9400200869fc50000a48034080051b00e36481e60800d030036d8805a0817c650000b480f208028d50a90c081240400f804160800df33c09ec8160082065d00008480a208036cd006048801488b9a000721d6ecc000c01c69c00720800d0107fc40803a08001150411e4801205e7b8004a08043c700388c80120800ef9081550807614dd2c0012080370300ca208006080107b163c5c801215c15000140879d4d0000588024080026904bac08006080037700cc8c8088116d54005c0910def00004c8030080ceed0002e4811a809a88013e64c954038408000fb033eb480847a9c6c003c16cab4004c7368e4009647ce500110080305b003a70812c0b718800340800100032080016708001cf01865d0010084b4d5000084804210a6280044080094d0068e0800665018c0052,
  0x80050b0233d081f40800b8d22e3c8810e080551b00038c802408018ad01ce94803a15f03000b408b9e030000188072080380b00993c8012080069d00d7a080320b6c9c01ccd0140c01acd1be1401920829ad3000118801c082be050001508018c06b400014087518000a178674001e081cbc5000c7880121f6e54000804c2bc002808003f5161f648038160e4c002e0802bbd0037c8806c0eb26000243b8cc8006e07e64c003a08000ad58aad880084936a8000c080c311000520802e084c90300039c8068a902c401ba080064101e84082480409900532b504f4000613eb40004e0800095126e6480480806b2d004d34802c08001af15d804804808189ef00062c8018080582700395c801e080008908001bb0b7a41002801a9700006080004308262c8014080013300f5b48022a808e8001a1794f4001e180308000a080027702961c808ab4f72000cc,
  0x80062300984c804e149a60000c083734b00004887dc0ca970000a10466400ae04d8e0003208059b3015cec804234a4c800040800b1100ec70803208008510e0534804008008ef0fd7c48014080cee300013c804c61656c007a0231b8006c070dc0001601e7bc003c115fbc00c808017c901884480400804bbb00348c80ba0800ec30143e8800e0807fb500575c803c080738100073c80120802c41000e20803a080112722d2ec8008080cde50003bc800408018d900702c800208000f10158908072096627f00001c80e2095854500001881463cfc44016808082d5001f548082080015108003ad00c6490020576ad800c40450000050080ad3f00ade080543c6a2802b80876e8b00006881ecba0310001e1ccfdc005201c1700006080161b0016d4804a0802383006350801c08001fd0de198803c080319f02724080780d809000081e59c0002e08006fd21068480f808003c704e3148052,
  0x80017501305c803c0804db102f6f484b608027a70311d0821e080467f00436c801e08000b5023578802a8b5464001cc9302400120458b8006e0800c4142b974801015d6bc0024080366b00a884802018ecfc001e083bb750001588042080486b00047c80423e6240005a0673940060045b1400fa030a9800d408000951e3af0803008000fb080028705a55100040817f21000108801e080276d00d74c808a080043f161748803280cb0c0064080079dda634c815ccda58c01d001db0c01ae0869ca70000d88224090f84d000010802808001851b4f80801e080189b236c4c80080802467005ce4805a08056d500de80803a363114004a0a97cb500000880640801ec500e910803208007e1007c84810208732370001b8812c08ac6990000508028be24e0006e084ad6100008c80304ddaf4000608059f30057c8804008d6c550000188006080634f006d14807e0805047001590800208071690007c480063eb6c00022,
  0x800c11945d04805840b8dc00060260d0005408034d3000a68802a09af74003017957400241e1e54001212f108001a080040700764c8100a7922c006008000c108001390bf07d003e0802ff50009e8808808005110132d8800e081044011808022ed013f2c80b603137005fe0802a730be7dc802008c7cab00008c8004080068501808480363bb080000201b10c002808002bd005514807240d0880018080293f003bb8815e080d84d0001dc80520802e3f0064c8802008003290715b8802a0b75e4d00000480b2081a9930000c080a80801079001ef0800808001cd00d6a080360803a5b006cbc80d008234610000b48050080089f030a0c800c02485c004cc82f5c00b608000df080049d01cb89003c080c9df000320801c08059570193688024080169f08c9a0801a166bc4007808016c30035d4812ac85518012808021a10b6f38804c080e7cd006cc080bc0a26c8001601a87400480800eed004be4803c,
  0x2583ec00286cf4a400200a374400060dfc78002214a06c003cc85c1400c208000ef020fd8838a0806bef0088b482e20800ab5001f708016ae62640050080474d0430c480040aa07c00200801a690d6a24800c08090410001ac80640c48fc004408ad0510000648064596334000e019d900132d425ec000a0800e1d057828801408000b5057670803a080055703dd7c80b408001f7080042d00ebbd002a08029110010e0806e0802cad00869c8004a4844c00085abd6400286d5474001e9808e000063d6a4c000c9dd42400de08002575b4880821851c850034206e764003a04ff38001814a67800740800089056cc0805205f37c001e080128f1b1860800c0b5008004a08023090053b48016080004308004a30589f9000e074fd4001208002a1684938804e12157401546c15240048081833b0000e4802608092e700af28801e,
  0x2a7e0005a082a52f0000e480060809287000c60803c549ee800b408049e7000a80801a027194004e156bf0005a036a34003030d414021a0800af10028f882301922080138080af13000c0880a008020ed00124881800801ead001788803609a4e5700000c81f806285c00a232c6b8001e083d53d0002ac804402d59c0030083efe300053c801e08037a301f5688078992848004e0800035080024b04897500422f32e800580807741004a288012086ff6700003c8026080089f004a9880ae080071314f0e4800a08001b75b88e88020593cc80060080d9510013d8809406e430041a1362240294d380e4000e027e18000a8aaf14001e0801bd7005e08807408026c301396080540a287c3000008806c080364f001d6080660c0cd2f00000480246f984400220800d8700cb58802026e8980040080006b05f478800e0800b51012f4c800c01a5240064043e6c0044,
  0x6f75000720803ed70045b4800677f52000142c393800040205b000140233780156080003d08005ab055d0d001e0809ef9000aa08084028a480006082153f0007ac805208003970124f8803608001d3b3e55480420a5d9800a80804541000c4881a64fe41c00ca08006ad008f28830e19867c00e208000c1114c488008840038004c0832dfb000180803805591000fa0bb1ac004e108180001404d4f800425113f4003006988c004c084b0fb00017480560801cf307cf9080a817d62000c408014e70fe2f8800211de9c002208010af0e829080322becf40046080004908000610577210600080908b005820808c08011a5003278801e080016f00d7b480364733e000402629e000540bef08003e08040df0014cc80c402e98c00c60801aff00196880020805261004e34801808005c9002df4806c081efcb00091c807608611990000f0800808283b50005208040,
  0x80da05001514802806252c0006cb14f8007208115eb003c6c817c02c5f40070084e4610000fc80e40812491000204801a04454000dc0800d0f263a788014031ea0000a080815f00303c803608004cf006d208020026920004e08018d1041cb480b208001251199a080260501ac002e0c6df8005008020b9010508804e3af1a4009c0802a6d00c11c818c0802e9d000b3c83dc080983b0003cc80800800f1701525c80c60800dcd0013e881ce39bb4c001c0830b6300024c800608edec9000018806e02572c0010080b309002cc480843c0cb4004e028c0800125075dc0078080029508002f902acb50036639288000c0b09d0006e0803c71000e148054138b7400100803dc90526bc801a08013d93158f88070024288010208145c9001eb480988c7aac002e0800f95009228805a01a73c00369fe3880038b2ae48018a08038c50368c481e809397c0022,
  0x1a460001a53662c001007e7bc001a0d8f6800040800493021630800e02551400480801e2b009704804e06798800c40800053080050303f601001801cb90001a2236c4004c08b1c1700003c802a0226b0003e05c2fc008206e3d000e647d4dc011e0865449000078808008006d901442880240801d75004fa0803008009eb03bf8080580d15b00020084c1a10000708088080a2bb00468081261b912c00f20819c8d00173080e4084c50d0000b88184080051b0d548080800800a7b521a80808e0803c9700288c802a2f3c70001a0807ce5000ac4801803710c002e0800449003450802c0803335005f6880062c0c5c005a08002951811a8801602e02c00a80250140014083006d00004c80160800d5500bce8802a08009fd02d06c807808361250000cc81140800883012a44834468635400b20800de5063b1080b008011c5011410806016ec5000288992e00026,
  0x90591100003c803008017e1029cc4805c054a2400b20980e8000229a7ac047408006f70f754480c0080082900de14835406ac4c003a083e767000240807e082beeb0004a480504d43d4003609e94800580800f0705bba8800e0803d1b016f04801008002cf015234801403df54003cc8b34c003a25f0c8002a0800e87001fa480260800823011608800a691c14005008012370cbbe48016976ff8008453ff10000c080629b0099a88024080139d0011d080e4080064103e7488024348cc000082cc6b0003a0815c8b0003fc803c080139f06372c809608013af005c58802603547c0028086d481000054800608007d300441080060804eb5003174800e54b038001c01b3900048080606b004980806c02d378002403a860003608013f3005544804e200000545dcf880501b45b800460802e9300bf04805a02a828010409db7000e808001b113dca085a0,
  0x800be104affc804c0539940002080348100425880280821d5500028880081259f8005203f6540012054e7000021d8c1c00640801b3100e334801e08033c1011a4880060811bc7000bdc80c82899dc0040082e19b00008480140800a9f002e1c806a0814603001e90806808007cf004d6081240804d81001458803608004bd00df8c8056080023b01c54080186fcf1000060832ea90001648040c611c4002429394c005a08001a300cf1880c64d36dc02d808029d70da69c86760808021003c6080121ef0cc003eb3f6c0003008e88c100002080121aaa04003608024d90128f080060801b6511ff44806608001e7008998803a08019c0008031784000a0809c5f008ee0802008008697f1660802a0809a0f0003dc801025f62c003608004430096c0801213effc000251a0a800240802f0b00e270801e0476fc006a08006ad8af3c0804401b368000c01c5a0002e,
  0x1ce70001c08082b1011058803c6082e0002c16473800040801ec701a1008048a9da300188081ce610008e0817423d4e80012080057707988c8070058134001808075e500237c803e02f648003c080013d00d9308004386b3800300800c5b09fe88800808035dd000758801c0814e000ea0980ac02460801b0507f740812008008e9143100821c08029050074e8800209443c00060803577020a088078080fb9300011881180801d7b001d88810208246a10003b480c0080a81d00756c8020082a83900057480120ce45000129b65c4002208005cf07015880500b06701000008801233708401683d2afc000c35d604001c08182c9001be48002d37620001c04e4f8000278861400961756480064036090002008002cf09785080dc07bbb800620803f3700325480c6080b4130023c8809a03569405728f6530001e04f15c0060,
  0x8000955d9b64c00e06a418009c055b2002ce0802add00072c80080800a7f00d1ec80169fe9b8000c08035990349b0800e05bd5c00be01b2b8004808002875acfa8c018b5fcc8006204501c001e1353c8002e01ba5c00200800a13060e8c802a0804bf1000b7885141b0d8000260d6f4c007c08005f38ac9e48038084278d0001548028b9d5ac002c0c901c000424e1b4009808045410003d480d60816a5f001bc0801a89bffc0004080164500114c80ba08000df1162508002080274d00268c80580801b470293c48198773ba4010a080385f0021b8801c074be000440e6438006608034af000ae48058080026502f094806c0800ec3006744800e81ee480052202adc00180800097025cbc807a08003b9005d208090080001708000e94029810196081f6750001a4849a08093c70021a0803c080159b00ac4880420805a010018a4800a1b19b00014bf76f8006c,
  0x46e700014408009350049a880e411995000e80229e0000c5b86d8002c080142f0019d08028088dfc500012080480813e8b0013b0805469ab48009c080020b01563080360803e2901062c859ad40f70001a080b9b7000dc480280203c40008a1b804002e090de000420831e4900009c803208015f70014388024080062f4ceb9080a808140fb0003a08070080002905f64080200811269000b80804203525400ba080008b08000fb11efd900120806607013d9c80762df8e8002c4c1f20008a0802c1700506c801608006df00b6a0803208026ef00d3dc807c02a324002a46c17000ae080c6b900563480ae08099d7001398802a07fecc001211b800001408019a30017c8802eda35d401ac0c8eb4007801d26c01c804a0e404301a16fc00126baba00002b516fc005e063d200036b931cc0002080003508002a112a571000a0868d1100021c8054,
  0xb8deec01be02a428000a04083c0078084a5f700006c8072021bd0005cd769c8004602ea7c002c0805363006e44800a08000df013e0080320802ce90024c4802ec29ac0006c0807a570065e8801810eee80042080783500d38c803e080254b00101882b608000f101a04c80680803d4300118c80241efd94004c0801d9900380481565d5a300032109964001e08048130345b0804c05956800480a5e88000c03b190003c02770800d42aeb9000725f02cc0052080025708002b30133f9042216081c001008200ef00039c801a0c1ed00078020260017e08038cf002ff4827c03989400380852f3100010c802808000a30800599015ad500382077f4002a08001cf0088488034080059f067c8081140959e80044082edd10001d080240414580060222478000408008f5618e408018080035b049dd080140850a59000388800c0827af9000f5080a8,
  0x80004708000c1cdf4b9001271d72c0008124ae4003a25a1300002080b4c00280804193017304805c0809133000c64806c080094f534094801c096974700000c805c080485b002e7c811a080ffa9000d88802452f1e0000a081e229000204802408004c100492c804403077c013601bf90012c04315801020ca13400360800ad90015d88050080067901e478813c08017e116f17080488d2d6004680803d730004b0804a0800d4f0022ac801808006f11b2b34802e08072e3001650804408008f500ef988010080177b00b328807a085ba4b00006480406ce694003813b884004641638800540801d690495f080060804f63005f64800e24f1e8001e0802047000b848012044d38000c08035ef0297b0804c22099800da08001a31204048004080317f0040d480786ae0cc00b0080531500478c807e080045d00f970806c082f9ff00005881680801655003c8883540809da9001e20810226839400c4,
  0x114720006c09ad329000018801e080296904103480683d3544000c21f4640040086594d000024802008000ad08000c702de7500300216d4006002b0dc00d8080009508a91c8066080036d0ac168806c080041b310010803408006f70603a8803208036ad001b0480125c5580001808000430bffb0802e0800aa90d587c810408007db7bfa3480fa139728006615564c02f008014710394c4807208002690258b881ea08001070800167018d2d00b007956400ba074cc0008208000c108001010894cd000c0394ec004e080015d0ecce8804423548000160744b4000202d2500070082051f0003f0801202313c000c0400d400602a95f400626217300118080003b068580806623a9240002080c34f0005308076080658d0086c4800c0801aa7000dec80ce080013d02621080a6080618b00c4d4821208098b1002aa080cc08251c300083881ce2fbafc033615eb0000160801bc50010bc801e,
  0x1e0d0800060c4194001e0800805002760808c0800d011ff888801e5ee50c00160827427000ae08012061ecc002a080023308004e100da89001208004070112ec805c08aadd700005c802e0801bf70051f080a4080024b0d57e880841ff2e000a0039720001808064a30005708024033648006008001612d1338857211f644009608048f7012fb8816208000ad028cf4819e08002c5005198802a0a894c00040d59b400060800d8d05fdf0806208016090033d48016081001b0009c080240800b110021488084194c10000c733f3800180806ccb000288803e1ad7cc002a083aff30000b88034080079f6a31d0801808001a5ae5940800608023950066fc806ca51884009e680420005e0808ab300275480da0806d990009708066080833500046c80b208004253bdf00804e076a3400d20227400374080f877000178806a01bd1402780809cc00280800fd15d306c80060802cb3001d28800c,
  0x8000d30891fc806608011c3062d608020043de0026a35bdd4054c0800fe909f79c805a161cc000162fa9540030aa0acc00060800f2500f1988006084142b00003c80d408061130140fc80305c9f54000c08037a301342c804608000e978c45080121bd884006c5e2954001e08000fb0747d88024080165501fe3080060803161089364803c0804bf100030c80360800223b01f00800e04f7b400361c1db8005808001d3007c38804a080071f0d2af4802e4d91a8004eba738c003221b7c80384080ce51001150860419186800243db4800008020e100010080a6b50025b08018080041b0043e08056d9b8e40010146ed4007408100a5000f64801e080032b005870800c08efd800a808000f1c711b880340800a310800a080080800ce35d93508028080003b817e0080140803f3b007558803a080023b1367048054080df01001e5480140800e6b001eac80104c49ac0006,
  0x19f40000a08097a500050481d6609d00000a60a2e4005c137bf40022100001d0a5e70802408018b3094968804209101400b4c66c5401c21ef348044a0805b1f0133ec802c1005ac0030078104001c081a1970018fc80500842047000074807c13b39c00e408008f90ffc6c8026080040f159bf880480800761044818800c338da0004208195590003c48004080045d008cc48020080062b010db4802406395c005204b5e800d408001750bbf00814e033bac03c208016690055a0819e087c1a70000c480580802d9d004a1c80480317dc00f808004070082948034081e03b0001748030998a0c00ec0800329030ac480360803979063068803a3280d4002c080a2470068bc801808004ff03eadc802e497070002c080a0c900024880402800003b40918817a9bac6c0050080a061001054801c080193100fe6480147e013c002a08044590069508004055ab8007e,
  0x4be9b00034ae3618020403d680003e31d6e40034081c06f000ccc803808012b90490ac80ca08080ab001188801a08059bd00302c80360564080048080008308001b704d8a9004c080056503a2f081100800301004a5083000802d49009fb081620447bc01aa08007c3a027888004080122900a6b0801e0801f49095cac80500bb0ddd0000048022080048106fff080060be43400268c03180082146db4012808064f10002fc8040082b9ab00006c8060cc957c003651f1c801ceab4c14001a08622a9000118800c198e90001c0800191c7ed68803608113dd000114802408004a94a649c807208038c504d220801406432800940b055000b00805ffb00149083400dc0500228333360005608003d10247f4805abad78000420801a230026b480460801253024330801a0801697083e64809608142a900131081800800a7f005b108024083b34d0001b88040403998003208111ad0010248012,
  0x80153d002174801608010af4bc8a0801e081215700056480860806f83004af88030080ac9d00303880100b1a38002c024bc0003c0806a9301fa78804c080044f006750802c08009850e78188076080006713b744801808008db067794801e070500004e0800c8303a1f480740807ded007b6482a49481d401402e9e14019e43b178011ec1f7340026056990006c179b4800960804eb300114480fc1af7740174080115911c1bc803a0800239008d78801202b8cc0050080038b013bdc800c0201140034080514700096c801e080d4a500091880240802f75003cf0804e16583400600819f43000114804e080022306e9b8806c100006504560082e81e3c9003001aab700074082bae90001288024058d0000882d285000184bc0c0001839dbf0001a0ce9a4001208025e10026c8804e0acfe4001c0801393172d4c80aa2b40b0000608026cb002654808a,
  0x8026c3001e38810c1b459000c208000c108000df012ba500640801e01028d64803801a82400ca0d1640008c08010210017f88016d68bc4000608008690c76508086023d640028080078b0030cc807e08001e7066918814c080422f00608082a008020fb082cc08180080004f08001b10322c10010080006b08000df10e3610030080017b00dbc08116080042d01778c82c423176c0064080392900ba0c800e08045c7000f88801c18c9f0001e0e883c00360801813046428806008002e30083b8801e0805f4700d3a4804808691eb000144804802043c002c087279700011c80700b4e4c001208071630012f08006086defd00002480120326a000060801ee300de3c80020801b2f0801b08018087722500002081f008034e100078080a808002950fa3b0825e4d52e4000608d850f000078804e0855b4009808192af0022c4800c08005c906e504802a08002b3006b50810808004fd151420808208043ed0025a483c20800503041b1880521862040074,
  0x22d700140080154103e5908066cee9e4000a03ba90002c080a8c7000388807c0589e0008a08000b5256ee4812214a118016c04437002180800c7314e240805e0800a7b01f884805408024a102c06480b0080824501523c801c0802d6102805c80060801e2f10618880144807d0007c0858bd90000a8801a5970640066358478000c0800c1100d5808010080704f017be0800c280000750bba8803eac5944022c080011b01d6c48128026b6c00e22eb8a00084080fe5f000be88038d14f2800221052c400567a9af8016805720803360976efd000014802a01c4c80010080056501d148807e080474b000594805a08170ef000378804a42aad401aa080352d0021108004180000d674d4880320800cbb05ff84800401f614006c0800ae5012f84800c03ff9c00140801733003a6c80520800dd3046f8080ea08002d7005934802c083750b00013480580800a49421314803e,
  0x800cb57be048804c080029303984080d2080359900204c80b4050d3c0066080de3b00034880020c24ec002404e31c001804b16c000cac5034008832292c009e0800a67181748817408092750083e0807c538c080014897800004003a380004807f710003e1c38bc010c160c7404288fff8c015c45985c004c08003ad0068348006026d30002c05bd4800282d5f58005c0800011430c108058080023912bbe0809608002e300c00c8068082b0db0007f480280a989c00481f6f5c008c0805cc300ac84801008010731ad7a4802a08005c900ec2880840800455003bd0806c9d52e8005c080c1bd0072a080820803c290004a481043e524400300800af3009a848078058ed400640800be902f25c80440800f4d00418c809a2ed9400012081ea0100036c80120819729000258805c3377c0001064ea20001a02c00c02ce,
  0x80016700f2f480aa08047870004e880cc08008ef01d980806608023ef057afc809602d3f8003042530801cc22a6d0001ed0fb8404c402f88400a6080073715be80804208004e100453c80380805dc102029c805811c0ac000287cd2800047c2030003808000a309b5a0800408008f91ab81880680814d370000e8803c081314d00223080660803d2d0283ac801e0800bb7677fc880180802d4d0085188022080059f275acc810808091db00a1648042080068303bd00802a080130d00201c804a0808f690011388018a1f12800644e546000481b765000780800f250088e080180805abb00da10805099f290006403b5f80006080045d01ded4801208003fd01f2188036080119b014a9c8012086fc1d00016880781626780008071798046210f2340096080032b0084f88384087acbd00005080700802507000cf0802a080017b080023b00de8500180bfb8c003c0cc3b4000608022090008588008,
  0x8013ff3a0cd4803e0355280040076d88008c03bad000c40815a5100010880cc080f5d10049b08174080082301c818806805eb880126080065504f87484920800175080035b04e539011a080159b000e24803a089100003e04289c003408a6d5700006c800c1f3adc002608095210006c880580819cc3001e78800c9641d0004408010c1116f98802a654544004c01f6ec004a2135c8004e089864000a0502f8009801d3c800520804bdf01041c8018399d2c002408002f501694480308f5a64021c1498a40002116f9000540863719000148801008017e10079f880a413d14002f401fd7802862d8e44006e080020b080028701bc1100300a9270002a22abb400a20801ec500e5788058080008908004c70362b9002a082cf750009cc8026080092f1c2b1880183f812800b809ddc59000018802408012b526f94080240800a9f0723a8801e08018b91be43c80a8,
  0x77122801fe33bfac012009a524003e080099b03ef00807e455b0c0016080156b26563880440982700006083f04700005c817208008e909afe080080970243000010803a561954004a0566980024080022dcfdf00804e045e6c0048081649b0003d4800c0801d4b0221fc80660800a9f06b6908024080d5370002a8801e08581770002e4800c09e164009c0806ffd00073c804c1cfd1c006e080fd9f000fe8801208aa4d100002c8172c78f60004408020ff000848804e7dcec400600801a170038bc8040990b6400500818cc000629c690002208336ef0003b480420801fe70022c880929953a401e00932a030000148280080109d016f448086080155f1914f882580806e7b00ab98807c0801b7301a370807e08001c100a74c80800802fc3007eec8010088ee4001420a2e4002a5de008001c08616b70000608018030e100048180000d2fd4208038c181d00016,
  0x803acd003b748070080a3090001d480a80804ea1017bec801e08000c5179ee080140824d2b000a78807608005db13cd7c80cc01d424002408005f302163c80020467f80058080038f08005cb00553900426d014c004a080161508fea08064080061f01414880aa0804dc90008a4803c01b7840088294bdc0054d70004001a081f2c1000160806a0800c7728d30480e630160001a401f47803220e7d5c00020d0af00036077554009a0803c17000f30801e0b60dc006c08001cd00819c800e080026b0149e080dc1efa08012c0f03f002400805c05028b908008082300000c7095b80058080008323e578803e592ff4004e913820000608016a903977c804209b0f00054081ea9d0001a8806a08000654ac61c801208000c5080010f06fcf100181e6b400032233bf4000c080119b001c0480100800641003ad48078080006120abac80480810ec50000fc8012080004908001c9039a810264,
  0x3bf688000cbd4da0005a1c44b4000e0803c89015e908028080002b080007109e7c1002a080015b037e2480120800f6700a458800c08008f9011670801202975400740205b4006409c3e4003801ca84002808065c500029480683928ac002425dfb4005e080addb007a88801206bfc4004208002c502e3208020080055d005e6080b25b130400c2082a455000088823a09bcad900001c8426082aa190005d880f604f40c003608006a37716a08022062784002a0801c3d1978c8804e4655f4001814bc14009e08036ad000640802822b87000668f5d64000c06d0bc007208006230222d880ae080011b080075500fc25005608001c90390a080100800283006a80800e08193a500020c800c08002510127dc800402daa4001a08003b91202f08064094638001e080ba41005244803078996c002408007cf0c22bc8012080014b0b55c0805601d3fc041438194c0210,
  0xfd744002a8526d0004c08007cf014c5880860eb9e4016e08037f3046190807c0808735003d98800608a804000e0802f6f01bcd0800608006a300391c813e02b2e8002a08018d10017fc80040f19d400420801a210064c8800c08027c50161d080b6080a6b5002dec802e080083fa97bf8819aae473c00dc0801b370b45dc801e21dfe0002a08025cf0049a483f808020b900133480c406a8840236087185700002880160d5e7c006c338c7c004a0da870004e080060d2eaca4800c080102547e624805e08039af002be080023c5adc00540800049093754801e4429b8000a08700b100002480903aea740018041f04001a08095810013a08034080013725528880320adaac00ae081192f0000f880280b98f80024080f21b0001e08126c8c70c0030080107b006e4c80260800fa70082288360080222b068f788492386b6c015a05aa50000239154c000a,
  0x397f0002408004bd366418801e08cbae500009480460801fb5008ee0807e0ccd4400480929340026053bd8005e080ba7f0018cc80720805c3300616880e6818174018608082070074308036177964019808052c300d96c8214542cc402300802069001f4c800a08002a552a1a8806613ab2c001808080770017c48006736a1000502f167000a608001f3019f8c8014b4d28c002208060730135a8802601a99c001608215cb000a8080ae13056c002a0800779013a1080620a1224001608000a701ffe082a2083acf30003948036055ab0000408bab8005c08036d1000470804002f3100098080065500b2c0805e089b18f0000fc8038080a1c50003d4801c01be9400661527f0010826e68004ca0800d0f00bc0c805e08e3f95000030800608008294095848014080552b007e2c801c11310c0050080010f010d2c802860461400240800e750013d48044,
  0x5970c005608001250345c8806c08006fd33d3a080a610b69c00a208029bf03093080f21885fc0328618654037208012d1002358809e27964c000402deac005008033f1003fdc80100211740048080009502fed48080043abc004608011e702d9d8802c08000478cd100806c081520b000508802a0804a0300311c803a0800097080042d0274e100f08a708000de08108f50041048038080059f00ffdc80164f3f680032080092f016eec80880b973c0002080001d75e4508066080a83b00631480306b2d6c001eb3dff800361e2624002e10c9800050068560039c031568030008041ef000b48801c08002930800449019231001208005bf0ba3b4801a4436d8008208005950079d4808a08000c118870080260800df30e8d3c800a0800a57a984e0800808000a3015d908052080166d00918c814408000e508001a501b21d007e08051490009d880540805deb00a2c0803608018df00c5648002081b9f7001c708030,
  0x34cc0800444330f0004608000ef080016f01638d002c5db464005a0804d510009e881cc080008b074c408032080e63f002b1c80a806580c001e0805d79007a50802e495a14004208015b50085b0800804e560004e080e0050002bc80120807267007e20807008002ef03c3c08030080a43b001920807e08017a5001efc8012080102b0039c0801a37b47c00be0801813000ed080b008036bb022cf0823e082b7770000fc83d8361a1c0002080006710dc8080420802b3100454c803a0841515000228802abd2d2400a80800a2100296481500800ffb008d0c80ea08007eb0091b0800208005ab09865c800a0b3ad8004491789000b80802a730116a080126e7c24002c87612400068e44280018576238002402f4e0007c080007f11b6f880080252280016203f4c004a080404300b7388006072a840064093b66b00000c800608006bb0062e880500239d80036082ebe30000a48004,
  0x9a70c008a086ab00030084626d0001d080160802b130084e4800e08026d50228c880ea0801ecb020c54811403d4bc029239f2b8000c04827000241f7c2800123f8904003608008690a9068800c8018a000ae23f1b401a00800dff001bac808a0800ffb00c4f0801008002e3024ff0802c356a0800ee087e7670000b4810401d54c00a83ee1cc00160801c811cd838803601edbc00080822d0900011c804e118dc0011a01b0d400f60801d9f01af60800a4a10fc004a0801741059ac88042a7707c000a080031d08b6e0803c0803f670040c8807228f65c001207c920001201b87c000c080103f00acbc808a0890faf0000908060080727f005fd0800608002c5006f5483560809e2700d168831e0800e35009fac8076080089b2ce6b08008080df37000760802e08006fb0022bc80920825c430000a08004592ea8001208025cd00299480066af3c80018,
  0x7366740050081dabb000b8c80100801543002f7c80561b76000094080008908000a3149509001e08032b30042b4801a081e199000268815408004ff1308c08032042664001e02912000880485d0002608b66c002a36b050003c08221e9000de8804e0c06bd70000048036080247f01dcb0807802830002bc0764b802c408005b3493e00801408001251a18c8801c0800b150025e080241897980014080bcff006cb08072022cb4001608001191393e0800e0818de700064c807c08249f1000174800e080a9c1000950801e0800a85001ab4804c0810903004df48056080063d002a70801216bc5c00064e52c0008e080310900b5a4803e0234c801ba09ca78300000c803008046b1000bac803e94d5d80082cebc440054080546b004b248014d7f0fc007c0804207005ff480f8080c73900071c80d031d7b40006080187f1d3f70801408013eb063748803c08197bd0004d08036022ff40090,
  0xc86c5800120b12ac001208010a5000ff08014080068330eff881121f24d40036182cb8004801b0a800ae514a4c0018712f44005c078014024c080ffef0038fc805a0808f8d002848800402895000320abf5c00640800bb90aebc480140e9b3c00066f74b000c403edd80008424498001012bc88000c080013d0169e0801e080198100227480545b7de400140872b40220c277ec02f00800b991244548048080a5c100095c801608012370591188042080f87700300c806e0802ba5008638808e080080f003dd480260261b000c605acf400e2034c20000808000470a82308006242f44002e70e91800e40800a8b00fea0807e02dffc019a080626501d1d081e4080a4cb0003a880020800a49605a5c8012080658f00b84080100611a0002a45ec6402ac28191c009c0807f4b00ce048096b228700012,
  0x8071fb0008fc80d6080071f2ad2d8802408000430875a0810808032a702b71080360800b2d0037a48048080575f0010a481b8080286700993480b208001010ccc00805429a228001a0535f40072080060d0086c0809c263fc800400800c770f1a2882a8080bdbb00056880c06f8548001e028774008201ff98000608044ab045e34808a0b6b0800320358b400100fdf740014080b37d000a3480363b62c0001e59584c00100814d530015fc811c3ec054004c1e4b6c02100800bcb0240e4800805b7fc003a080062b906f30800208e82f5000014806ccc07b4005a0808f530009e0802408005e7079f78805aa728d4002e08006530128b8801207923c000e08032f9000ab8800635056401241f56e4005a08001f7adbec0800e85ceac0012080429103b800800626700400360804783001778808e0800641056c7c801a080a651005bb884320dfd0c01ae,
  0xd39fd400360dd1f00008053d400012080bcb7000fc4800a05a3d800842dac8003541a28d8001a080009d08006df0327f500c0025634005886ecbc00506d1eac00820770700038088acad0000e0801e031b1c008808000590800139051b1d003e2074b8022c3bf1c0003e0b0e64003c081370f002fe4801e08005170a235080e41e5c780024152f000046114d2c002c09e20c002e0802c35043d40819808000f114ecb0800207229c001237c0b8004245c3ac00420809887008720801e080dd3900167c801e080251300d0d8802408000df08002570208a10018080101f00c650800609a985d000014800c08031f705ba9c801e0800da31f4f30803404543800146fe18000600800469024f40808a04bc3400180800c110057748024122e340006a3e808003001cc580066080300d0058c4805a0a1b963000008807e4ed054003c,
  0x80a6df0029a0800e08000e51074048010087b94002a080060d1191308014177118000a04c2fc001839456c00560802a5f01fbf881900803c890082c8830e080166d04c40c81780800aab017d6c820a05629800ea0800281013c7480360800409012be8804208239e90001d4807425ab0c004605208000260802eb1000b6c800a08011592b04a08006414a2c000e043138001e0325fc006002f2b4009c08011fb0782448022080130d05a1808008373ff0001e3d1354004e0ed0f8003008045610105e8831c080013d080059500bd01005619b9dc00400801d2316916480c603295803080805dd3000308807c4dc340006e1268a4001c08004450184d480a4080055d0032bc80100800239007c748012080a765001320807a08000c104969c804e08018850014b080060822d6b0000ac804e294ff8012408000891148a080542accd8000e0804bdf000b8c800a08000ad3978788006,
  0x8165470007488016675dd4008008174190001948052050b080026b94c3400120e4a480016021b0400440807ebb00044c815c4e80e401bc08013f3004b1c801633e17800600804429001c98801e4b07440002043d08001c080004308003c7146b81009017e320004a081b3dd000134811e7f8750008a0800125036474802627f29000720819aef0000f4806a1fcdb800960357b400a202ea280014365c2000520800883003144803873c5940040080b8c006e023c50006c1d1458017807c2a80056090b0c0004d7253c017c0b9c84032a08005951d7ae8816e080291100073c816e08001eb0315b0806c0804e950018f88010d4317800325f3e4c0042027f10008e080e17100483c80060802dc509cdf8802010d8a800dec2fa8c0016080b5ff003cc0801817efb00042080025f046ac48036,
  0x39234005008006fd0e0da4803403cf0c00080807c1b0002b48010080139d10bb648006080102b03d038801e044b2c014a08003cb00a368801803f3d8007403392000060f63c400cc0508c400220a2c4800681701f8001c320eb00054080003b080009d2fe69900060fe8bc00080801c270037fc804c08007f7dbb1e480c230e3b000900801337000fb0831e0800cc703785c830002bfdc016e08002090740a8804c08000fb06f54080440811eab0017c8802e080007f088c448012086165d0000488014117950000a080260b004bfc80069e283000200800fad2e5e50801e0802c590359bc804001b84c00300800059b490548042768510011a027dbc00f008000b3080011b01802500b673d590004c020f28000208004490044d480660468b8006414ee600080080080f1889e0805e0802a8908349c82705a3b34027c046b24004a0859480018,
  0x85554f0000b480bc084f9ff0000348078080de3b004b04802208016cf00edf0800c0802e33000b288042080398b00549c8020080032b018af480300c045400cc080016f03cf4c800a297d380030080015b080017507ecd9002a1350e4000801f9fc0048047f8c002208003f5039c30807a01d7f400587566b406b404625400e4378f9c005c0800755001ec4801807afb40024081ad490000c48036356ea00010048d8000e656095401f8052694000408c0ff70000248008080059950cf6c801c08043c7028944800c08021730776dc805c0ebf04000a080160f0083d0806eadb2ac001008d4aeb000084800e08757b7000068803c080007f024800801608021c712f30c80380801bf702c36c805292ea40001e0805d550048b480260683f80612080089b05fa7c80f03efa5c003a0800c2f494f40800c08008ef001b1880240c576000120fa41c000608004630a62f08012,
  0x2f024003609cf88500000880c60806c05018b3c8474080017b0800293011fe50046080296f011c88803e08009eb27e9cc801e080015b02ac8080b215264c000c5d117c001209d620001e03e2ec003e08015911e6998801008001c1196c08807a08010a5021f5c80b208001c909009082de08002ab01cf6480244b5804005a5758a800360802e3f005cd4806a080a12f00019880362b191c009c081fbaf0001148084455574005a087d383000078833e0800dcd3f87d4805e0828cc90001208096080116902d48c808607a858003c08000b504f9f0802eaa82cc00140800c6d00d8bc8004080138700c30c805c30b3e4000c082dff1000254803c08283450002248066082bce5000130800a080501d02a53480260a0d029000010800c08006f152cca880048bb0300048080026508002e3022ec1003608001df3e2a9482060804fdb0018e88034080009d0b1ae080bc0c5498058008003a9032a78801e0801b59001a7c805008013930010cc8028,
  0x80055d1451f480142108cc0072080349d005890803611d38c001e08006fb3a011880360524240034088c92100008480800ceeac006c085f50700017c80700800305080035f01cd950462080007108000add6744901ee1ad4f4000a08001cd007c9880209d5d78005813cc08002008001eb08e2388016080038b080059f005a0d001a0851b6b00009880360ebc3c00124a0b28006c4cd4b00018080019902ebe0802a08018fd1eb0ec82b00804e4f00450c805c08015cd00335c80240802f41010d9c8046080038f97cf2080184a7a5000b0019c3000940801f0d02a258800c0817cad0002d0803e19a7ac014201d8b0022498e7d800b2080004f080009d02ea7d003008000b3016ac480140810f5b0002d48022080ae4d000858806208078790038a4800a080030501f2c0800e04b8440022080004308003710370e1000e08054c500038c80460803b2d0009a880960804789001adc8012249708001204989c00380ba25ad0000048018,
  0x6b784800ea0804c6700d5bc80160268680102080031d0431648092af832000060800c9d04435480220804c1b035730807408025f90555c88066080204700154c8042082327f000148806a0806971006b4c810a080006108005c9038bd10064080013d00dea8801876747800080800233026618805a089335b0000d480600800dab428e0484000802e19000aa480aa2d72e000460801e2f111ec48066070ed800ce16498c00183548540046081d8b5000510803ca2748800300f5cb8001203a94400540801faf001ca481d4080075134cc8c817c080065b09b734801608005ad0582c08080080aee3000c40809c080568d02a178803613dbdc0058022e8400c26c68d800243dfae001660807051000aec808626fa3800ba761d2c00340719940144080191501ae2c800e663b780010673758000e05ccbc000c9bcf6c0022025950001431fc2800a6,
  0x27f8800400800b51004ae8809c08000b5013830801401cc28001e080e25700067c801610d3a00012031ca4001e080003d0985808066c353c40024212a24001e061d7000de09a704022a0800065029d2080ba080c311000dfc810e08011a100113082ac09fea6700000881200801a1701ed28809c281ec0001e081d55d00025c800a08006f70070508090393570008a0803afd0204cc802a0800a7b008148801a080392f000e44801008002952217cc814404e114001e080d30001e082ba8f00060c805408053230271748026cd65e0004eab4ccc001603c5280036084c11100027c8074048e2c009a08001c197ec90818c08191dd000528801416c3d0000c03d43800c6080183523233c810c08001e7a4396480060808a230041e8845c08000fb16ac108008080008b08000c185b2810010027a200018040710000c0801ec5005118802606310c00185e15fc002a,
  0x89f1900044080155f033d8880280816d2f002aa881bc100620062a0b418c010a02fa88001663d74c00140806983000bcc800a0800175020c108066080023b13818c8012049b60002a08b3f170000848014080112701c79c80120800199033b808004410ad8003808001154cf928803c0806b89000230803078aed000180800071057200806a0800cfb009aa4801408003c70b7b4480be08009711c3998804a119ef40010030c54002c080997d005b6c804c080033b05c2a4805005920c004263a7c000d601adcc01d619022802d6aef0bc021606ccd002d00832683000430804008070bb00f570803c08001af0e4438802a080699700587480180e22e4001a08013ed0322408004082399b001128800208d8479000014802205bb9000060831c5d000294804808018d1063f6c8044080044f2ad604806c0804285018d84801e0511d80004801ed0002408039a700cc788020,
  0x8085f9002d24800808023bf010d748016063eb80024080011b06e2b0807e0804bf7002124801e561408000e08000e302fb24801604fdd000960800f4d00657c8008054c5c01ce08011d10207888004063cf0000602a4a4002a431670003204d54c00340ba65400ea0800cbb003a50805601f0b4003c0801b55000824827a358ff80050081b52f0009e880c40801c09006030800e080153700133c800a0801c45000ae0804a08000e9a0b17c801c080535d02063480b4063f9c0072080296502ef0882c60466c4028808028d5031534803a0800fb3166db8800e08a55770000ac801c08167b3000864802414f3f40068020fd4006a658338000208013af0bdbb4802a08012d1004520807608008410bde3480300800bb907530c8024080095f3c537c8008036d84003408011a107d37c806c080004308002e3147aa5003808005f3bb560480540877e4b00002c801c3eb32c000e08019b1002b3080d0,
  0x801c3d0018e4800e0ddd40001c0802b3304ee588002080204d013e8c80a6080a1c300b2688050088a857000038806008000d303cd28803608035dd003fbc8064021ef4002c1164c4002a081825d0008f88202d5d50c045803a0ac01ec0804bbb000844808e1f74f0000e046dec003c08008411722a480720a49487000008805a080127902a514800a01d7300002b2342c000a0800b930031c8801204a3040048080047f004c14802408002cfd61d84810e080001f296b208072071d0c0014080044909a96c80b2080010d0cebb080e604772c003c114bb4011a0801f97002768801c921b4000380909fe50000108136080817d00df2c80a40817ad3000be483b418c6bc00480800d8b016394800a5dfe700024145cc8002a0800209010a0480360800b11006b88804291d82c008a08003d136d0b080f60800af3002334802408086b70114cc800208f83c9000038801c8aa2000066,
  0x90ca800380343e800360800d3d1710a4804c07e47400c803fdac003008006cd48181c81420807ebb0024008044080013d4ac348800a0e06ac028a132f70051a08007550e5794800602c490004a0afc0400521173a8000e0df1fc002408005273baf7480762b83180060080035b09b388800e08000c101390480240800fd90024bc80400802ba900b9348024080848300197480360b63700068021fa0001c8f0fe8003c056310000808003fb00d82080180800083047c90800a636eac01342149cc00e409011a900004c85ac0809b2f001a2c809a080062385c3e0814008c4200010080002b08000f19bfa0100684985f0011808000bf092d0080061a214c007a080016f0c3200802e0854c4100015c80140890ab1000094800408000430872ac803c7db32c0024894d8c002c0891cf700001c801c9133a400540803e870051b4808a080009d432dc88006,
  0x22c32c003208008830425c8805a02747c003c0804289002dbc802e1e8580003c04c4e8009c02b2f00008080094d04f6c0800a08067e500027c80a208000e908001af09b989024240999c01da080008b05863080c40802903003b588048080013d02bae880140801d87005230801c0809463000eb8800e08043bd00412480300da5840082c74868002a25df4c0066095b08001a0807d530071fc81ba266df00032afe52c002e0675f0002a080001f080009d0d4ea50032874cb800ca08669400b01af4bc000601d008002e078b040026045050002e086193d0000548054080004f066114804a080f077000688844e6779dc01ca731d2800484c355800101b5058005a0835b07000294803c0887d3f0000b4802608035bd004a2081060801c190017ac803c377d3c00140504c4001c080c829004a348078080401b00ebbc8086080cfef000380804c,
  0x365de4002a080112d004578805a081c591000144812e81c268013002bc38047a05810401fa080006d080013302878100460802659006aa480121fe210002c0800c1109f098804626d984009808024f7000634803a080a80b0020b88032acec8c0028080055712a86c80027c477000180800a3d007be0802e08001c1017f94803c0812605003ef48008080026900a11480a204281800180807b350001d8801603339c00080800fb508a8e4800c0800cb500bd748052080319109633080aa08003f500862c80a6080c4990003f080541de33800800893c800c6056ddc008e08046b100b5e080180800067080008bc51f910096080329f002d54801e08002ef08003f1009799001a080180700283c80fc0800bcf003334808e080010d08001d304c74100ce077a7401540802051001f2c80b60800199025450806c08007b5002c3880ac080348100afe081880295f001fc080e0050012a8805c080ee630011e0801c3e0ef800560800469cb76ac8028,
  0x80022306fae4801602c6a0003c0800557004b78808a080170f02657481dc324d6401f8147cf400040b26d400260800c25012188800c0800097018580801e09c524002e124e780002080955f0034e480180811791000134802e08003ad0441d880500800335010e28802260d0140042080004716f8f0804408025f700734880ac2b755000723dac04002408098a700120c80c00d233c050008f12c000c999214000a0825c2b0009a88008080492b017828809408001010af500801e0800083035d54828a08005fb10e9b080166e1ce400380804c8d0030048022210e70002008001f30297d0801204d984002a080092b00c518802e0802ff5001fa4806208020c504aca88018c6d598000c1302b0007c19b6780074ac1c30004208007cf00544c80120801e710501388006080144537f814806a242868003c0809da50002d0802608000b308001b1022fad00600801b4100d394804c,
  0x31cbc01a013000400a6083029f0004c880aa6de9ec002e24b0580084216c6000d423c7c800220ab8dc007808005ad7325348072081c1b70017a081dc0800f4f01c9d8804816d488003cb97ee00094080f2ff0005e8804a2c719c009c08004810068cc81f00e306400926451b8002808006790bca48800c1717800012080010f308004803028f1c400920226e8002427e6b000820800dbd0101948014080a49300024480d6213fd80146080d5fb00166c81800800cf7092494800677db20007c080004305f658803008040db002358801a65d8ec00061662880076060b4c001a08002ef004e2880246a8260007cbd4f3800c2220064052608005031a4708802003f0f80070a102c80060080012506f4c880300979980002080e76b0010548004080061f003bf4801208295d300010880b408010af2a9480801a,
  0x8001b10227088028080025102e1b8800608000c70ec67c8006153c300042092d9c0008080ab4d0004b48046080485b006cf080021cc3fc0072236eb8004273f94c017a08004e1006190804c022a5800380e616804800416d800dc0800e7500957082062b933c003403858c000c080049d0040a480260800de7001348804c19d2800018c6303000380829f4b0001608024080156b0ac7c88076081d7bf00141c805a087e3d700004880240803299007110802a08027190008ac803038f0c40032bdfa2800160800ed100567c804420481400281fb47400f605992800960801c810171b48012cf5808001e0e6e2c003e0803a2b02e7e0803653ec1c036608028810090b880cc1ba4f0003c08001bb03cbc8801c080022300c120800808255790001f0800a07014c007e08013c3004e0080ba082188900021c803019b9840038080b9630002ec810c,
  0x5e175c003a04ea980090080028d006198801808031450369a880de0800a6302a60c80500802527003dcc8058085cfc300006c80723eb428003e089c2710000448022080375d003168812e08021490cce5c804e08000ad05e76084780922969000030836e0678f40036083ed29000568806c08011150111b080167dc49c00180807bfd0022d4803e08002a102195880460815d9d0000b4802c0eb70c000a080006d576cc0800e3334b4002a08121eb0043d0800a4f4dcc009e08007cd077a80802208015430460748062080541900dc288034045b10005008695a10000d080ac08004fd003708804a3589f4000406743400305355fc00f0c5718c033239fa28055601b81c00260802335001960804c0800529041a48800e08006b9008d1c80060870c1300002080168976b400122d5970004801cd40002c08092ab000ea88076033d44001408080db000df480100803a87001c8c800e,
  0x80183b002b50818801c70000580808209000c9080368eea5c0056080a9130006f880062fc384004c0802fc3001464800c0395c400602267c40014b781a4000c352334004e05d9a0002a0802b6d0017d4810234c3e8004008007576695e881460809faf0064848010080354101f404801e080068501f6e0813e13209c00d20806a87001500809e03f49400a2028880013808007f78f533084a20324240020082a7a9000704803a0801a6b0a88b88084080085d0da3d080020802867001904800608012cd014f00800a13c20c00121014d8009c02361000380353e00012427d74009008001df06622c801c081939700189c801e080268f04d8c880da08128bf0009d48112026910000c072c78004e0c65c400780801565001c1480140808fb3000a84800609ff080130503388005c01c82000280210900038080227f140e60802a,
  0x801ce1189da4803608c976f000060800e0310dc00d60802a8b001b48810408006cd0e1a90802e04b1ec0084080e0b7004fec80fc082452f0010ec802003cfa400e273b450008a0553bc003ca4a69c00f20a99c001cc08002570153d8809e080321d00379c83362c6c8000340805ba300b68880120800d1300b34c8044080023b0dff04802849068c00380800cb500310c811ed44f9000180800c6118a14080c844d170001e0c4d12d0000048030033404001e081d747001a08800c08422710004c080d6080017b07413c80cc0810d230019d4803c0800107130314805a32d510000c37a65800627afcd4016608000a702ccb880b408000e5080011b26214100fe080188f0011a481ea080001710065081e8081ab4f0003a0803006acc0001e0800f290dcc94803a080122b002e50807808002cf016ce08020156260001609c16cf00000c80840860dc00263244a0002a0d8adc023e,
  0x545e5400240b864c0048082ba7d00080c80a20800a7f006350800a08002951f518c802408001eb027cfc81e208029d70822d0801281f01c002a01bd280298080bc1d001938827208015410398b48070592efc001e5111b80032742a6c004c080175d0b3724801408029110011748046041dd80002081228f0000dc80042bab2c000e09138ff00001080180899a010000808076080050b0254f48062cfbdd0001628044c002a50d5d0003872aca005e80823ecf00019080280623400030080be0000c080170f13acb880485c42280008092fd97000028803c08004692208d0801e080465d00035c80de0802b130006c8800c1c5fe00022047b1400f008157a50002dc80180805047010704806c08194950022ec802a080181d000ea08014c83df8002404a5300016080153d06b364804e248ec800720800599589554806e080a7590018b880600800bcb01eff8808e,
  0x80018d01ef40801008000530800107040621003623a2dc007a055640004808004cf00ee3081fc032988017c08002bd00e740854611df6400ac56b2b400480980e45000024801a0725d8001c0d4220001404151800166c9ef4001808007f7036ce480540802ea50009cc802a081485b0001e0800208d2bb100002c801c0801d4b06a7348068080025f8670148018ad359c003c080c623005894800c0800a7b1128bc803a080591700b16080189f2550009808004a38260c080941b2a180042080074f002b14805014a10c002411355400580800d0f01c014810201b828014458833001441e7fc805ba3bc6d4002407100c00160801433022f80801a08004270057c4802e08003470068d0800808857350000e08010083c8d500024080180618300038080105103fe20802208003d70f5fc4801408004d50366ec80ee0e0ad8003086545800200825fbd0000c88066,
  0x800f6701f16080160a8ba9100000c804208004e1021750800804efa000665e09fc003608206590000e8803ab9d09c005608053ef0007b8809a0800c9d0461c4800202b37000b20800175129d5c826a080650b003048802a0800f5300591c801e081fa0300019880020815cd70026e4802e0811cb9001518823a092b43b00003c8432085d75d000030800808003b907a740801008005570f4b60803207f7cc0022080004303fbe88024080008308000d31151d1001a085f0b70000348024080abf100814c800c08006f130a6948024080a0bd0019fc8042080283f007690801e085620300002c842a08013f3000b408008b093f0003649e5cc002e080066500a368804808000f100f8e880180ed228002c2e0ab0002a01ad4c00120803eef007bf8800a080110501337480020800b1193ddc08016082a9850004a4802a0336c000b0096e6000940e5e18009c0801445001f80801a0800bb9044f84800c23498c007e122338003c,
  0x2fef80038022198007e069884001e08004a900c7108048028a60006c0803b2d0024b880360802069004cfc805e0800ce304eae080de02df3c002c080d54900059c802413fc04002a2844d0000a0d797c000208005d1177d8880c4080763f0087f080360801021000e94800e08009c70dee38802e08533c50000fc801a3c6568004e64cb64000ac0e178000e0c3cec008e08040eb038910815e01cd8c040e08000e90ab69881000800d8d0028f8804aba621400c4080021d008e1480d2081000f0001f881e20803d79004b14807c24be14001a0800eb7004c1880be084211b00003c8014080006d07222c806c08115b10027648004086628f0001d4803c7baf2c0012426378003e0800e870406c4808e080293f002a90800608008f970c9d4806208000b334880080a00806d2701a34080e0cf970001b408018df000b888284059d70005a6e1cbc001214ec18000c,
  0x80127d0309d0809008041ef0021b080b208000c701cb3c80061297e000180801271004e90804e08009890d5804801208000290a9890803e10c73c005803ff9c005c2c4944000a3e63b8005a0765fc009696ac08004ece754c007808009050208bc8038b831a4003a08064c101fff880120824ca9000b04805c0800b1176c00480420842aab00006880100814813000558801208040250090fc80f8067a0c05f42bc73c00ae080023901a29081c80269000012084e8ab0001dc802e080006b0a3f80800e0800515005ef4801c08021e50044ac803208060d9000488804608001c1058d04800c03615c002a09e730004208111ad00030c803ea8191000280800047601680806608016d3003a14803808003fd07786c80525d6de000061edd4c0042d585b0003c081270d0008b8800e084883f0002ec8046080019907bc30824604509c00a2080050b044d60858e2810340036,
  0x409cc00a67a13480026109364007e08007f7004ae0801e08013df0525c4802e4582f80018082b441000228801a0809b1d00088c812c9fca6c006055387c001c0800fb502bb3c80fe085455700006880f6080020b27484c80cc081558900083c81ea0cc8400408080210d0b85308006080004306444c805c72133c00100800371af0c74801a080009701a90880120801a350058dc801605e8d8000808009d9024a488052080166d003114801424d2d4001008000f1027c5480302ad9140038080334700074c80100800481006b1c8026081066d000890803c01d1f8006608007791926d480b8080cf65007a7c806e080015b0aa980802e08036bb001554806e3821d80118080017b08b0388080087f08026408a2d3900005084d8080055d004560807a0800209013c6c80060803e770006a0802408043390006c8803c08025cf0110608010084c2590003c0804e0fe46c001829ff4c005650f978000c,
  0x8003d1479d84805c1bf43c001208014a100de0880ca56847c054e080044361c3588028080020904f998802c082f647000160800408073850017588014080076ddaa19080340814c65000168801205322c0086080517100033882b00802345000bb88012bf9a84005c08000b50800371028ce500120800ae52435f8803c0801e8903a1c080540a2668006a7c215c000e0800d0f00a2e8800608008bd0066dc801806320c0042023018000a6b6d6c007e0d5ca8007e080024b006f5480260800bfb00b0f080727a52ac0010203694003e03ed50004e03ca34002208024df00a77080560973b4000c080b495001d2480e445f7fc006408010c100161482d601f83000ba08a2dc00080c5944006006c4b400769ce70000d2034104027c08125d1000f9c80322da600001808000ad07a6b0801c080019125bf48807a0801fb500494c80ac1085dc002c,
  0x800445022e28801c04821000b60345d4007e0803ff10372b884b408d120006c08018b306de48801408001c11046e0800a0801ad7071b7480c80803a4b00114480a2510cc8011a080229103fa9c804205a500001e034cc40040092870b00002480060262c8000c01fda000240800bb730d818809c0801a7d0086a080ce1d19740028587244004a08008590629208010080e8bd001e0080140801bd7005758801c0806a8d0121208032080febd000d9c8070b78bbc00e6321590045408310a50000a8820a26030401ec08022850012cc803e3cfe8000a0157440002408007550061088036457674000e08009f700289080040b6f880042080319909249c8020085c2f900008c800c080102b1e988c8024080132d12e71c800608039fb009668803008003fd01a168801e0801529001384800c09fc1c0018080082700af1c804231b2b0003a2588f40056237310008e,
  0x80006d080012507ed0d0084080023b9a2c5c803a0800b3f01fec080c008003fb9324c0840a080f035000fac80d6042a80002040b14000340800cf1002748842c08021e9007080800e080438d00043c800a0818b4d0023d0800808008e9008bc0801604d82c0008080630d022ae480520823c6f0003608008080983b000970801008002dd0e4db080201a6f30003a05d3b4008c03a504003c080947b00112480540953a4001608003ad0aaf588026080076d046fcc803008321fb0001f48004080096b4a5b5480080807ce500860c80349d947c00da0d80080052080205100507c808a080013d01488081a427d8d8017ca825c001b60dab240028080085900e754800208af69d000080804e0800bc300268481f20801e4900fd008078080036d51541080242fb748002207523400020800043067e80800408049630003a8804e080085d0735cc8030080109d00918c800c095ebc010e08072cd0002b880240800647002a00802c,
  0x800e3b007e3880040377a0000208003f10800599007545000a08000d3065fb8807a2275c400309efad4000a0800b992dc8a0802a0800097021294805a19a53800120825f910000b4802a32d360001e080035b00504c8006031fc8007e0801e130047648122090318d00003881b40258f0015e53d7fc00160800d2b05f7d88026060a7c0004068d54000e08055f3000698803408001cf0735f08096935a6c0012080144d006de080060801381001adc801a36c0e0001c0800dc9001c68803c0840bb50001508054080015b080052f00fa0900e687325c00520733c8001408022630b6bf080b80806f1f015780805a027cb4000c729354023c98b2bc02dc081c6ed0000bc815c01b4240028080116928b0fc802a0813d8001a08036e9000974801c27408c000c0b403c0014082fb5500017c801806bf540040080244300159c80200800955008c3c8078080d7cb00053c8030,
  0x9bcf54004e08012b900121080a0055b30008a09002f500003c802008001b18af5e480a8080188f04be9c806408003e5073884802a069f30008008020c30048d0800c02b0a8006c08002390137e082e808077b30051d0800408053db003e8880140219e0004003e220003061ddc0003c08014330a0fc8803084dea8002a080017b0c132c805401eaec004e114b10007e084962d000054842e2f835800a00aebb801740800d01052ad08044047f38000a050bd4000e0800c0705bc7880420803b450005bc80427921d000240a8188002a0819d170005cc800a226620002a035d9c0006080e747000f00805c03d1c8012c08031c300559081f20805f1101be54804e080a5dd000530800c1c62b80066080dbb90053cc80ca08002bd825d08808a7c9d94004208008bd3085208018082a2d7000210808008060650009b0802887582002d2c1dcec020a,
  0x82a66500049c801e555f5000720800611002ffc80a608000950cc42080025f98640010048ccc00180265ec003c050e14001a08002ab0138208004080007f4fda48803e080018504281480f00d61bc00c60fffd0004e080813b00134c811a0801cb50097a0821c33c0b803185cb238001805e46800040660c000600801cf30c9a8080aa01cec4020ab917e8001e0b5d74000a080007f0242e8800c08002bd3a88d0801e08044ab000e7c801e01c4b800241a78d0000c03dd88003c082997b000d20801402910800220800f4f0044dc80120802b330b913080200801d5d06f230802ebd93cc004e0801645000a0880020841ca100026c809001a81c001008015b502621480bc0816b1d0000ec8048080194900763480520800745d5133882a0080023902188880142c08c000a006f300001806cab00032086529f0001b48318d8232c0108,
  0x800c5b191ef0806c0a9163b0000088096b41bac02fe07ab500074a6416800046775e0004e080009503aeb4801e08008c320ab88800c0806f9d000930803008004b100bcd0800c0476b8000e13562c0018081ad310000c4820a0e7de804180801ab100091880505d0d28001c1b70b0000c6d47a8005a080399b006dd480980812f35000de4800a0819c810002408008178690005a08a664006a080115f41a4c8800208002ab027ac4800a085cd6b0002d0800c03f888007e080017513bc248074045854004e0801d7103d6e8801009f43800360b39c4003c12d1c40038945b2c00520802a6d000d20800c100001d666558808405724000780801f9100a290801402c7080096080b9150001dc818008034550424048592080259d01525881dc080094f0217a080522421e4002a045378003601f1c4003c08012470046448006089f66d0000488056,
  0x800f59006cfc804e080438d000c78802a08203350001a480bc0305cc009015a2ec0046080065b0dae208008042310004eca33e400060b11351000008806a08007c3384924802aa69a400030067020000208002771601ec804c0e115c0036080c6130050e881b8c220e8021403c84000420802fdd09d74c804408012b300c8cc80240806f6101127c80c6080009d03c6a080ee022d9400e40803653006aec80504446c400289792fc0072080102b13e19882d8761a380036098c2c001e0342700022080210d073b3c801a31b8a8001ece3bac003a0802e1f00217880384b39380066080cd5b000b54845a0b0868003c080010d239400800e0801c3d004c6c80160807beb000438804a0bd6ac0012080067f002f0080422db26c00340800a49001dc4804e08182470013f88084080ea4d005af080488f1a200134085868004608000ef0cad64806e,
  0x80043f1175c48066036138005c08011d10020e0809c5ac9b801720805e0700b8ec802608005d504d03880462086d400c20800443381ec8811a08039e5019a0c801c0800eed327bdc8006c3a170001a67f5c40010749334003c080601100038480140e08e4010c080269b04c2cc803208012b50025c0810008018c11a91c0823409cc63d00001881d608004eb06c26c814e3fe190001e109cd40006080023bab35b8801a2ccbcc00240826a950003ac800c0800b030e1934800a08005110055e0801213ffec00fe0cdd000136081bfd30014ac80ce13a7b8001808c38e7000098801c350d3000a8080c6550003c0806208000471b42c4802a080077909a178801c082ad490001b080180801fe710a94080268c11940090081e0e9000afc80585ab91c0030080009d8a1ca4808408039dd004224817a020d7804580555e80012202b640076235cc8000e2368dc001c,
  0x8012cd0245b08132ad18b402b868dea404ce1b1c0000360800815025fb480220fc570000c4bc3780030080d597000318803c0838e6f000060800208032f3075a6c8028080014b080015104b0b5003c080009703f0fc803c08005a700279c8026080048b003bf0800a0801e0700e09480560a12fe300001080d605c9dc0042035220001201e264001e08001c108001e702c281002a0f2b2c00060805873003a208008039a1000700863d00002030b2c00780800065080006d11d56d003a0801edd0007f8804e0343a4012216746800165b4dfc003c0869c6d00003c801e0674580036054a5c004e08001b71ab200800201badc000608009eb1443d08022080143304493480f6084416b0003c081b808017b90610308496043e9c0006082ddaf00007880200805093023e788028240768001e08018131c3a9480260800283091a00801809d135b000010807208002230a592c809a0800f670ecb38808a,
  0x80dc31000418804831de28001c081762f00051080aa38716c0010989bec000c08001c103c99c805a08011a5011c1080620801b23000d24802e0a0a1000060808bd5006c0c801e0b4ca8006c080a26b0003f0802c102fb800161df3c4007828554c00500800ae70b1afc8006080043f00bdb081cc08056b1002c8881ca0803dc9007bec8216082483b0000e882081543380030da680800e00dac08000a170bbc001408094970064cc804c08000c10e2c5c808408229630005c480a2187cc8006008010e70c7d58806c0650d0001e225d5c005012740c003c59129c000641383000060213f40058080134501bcfc80560808ac1002a6880c4284100001e4aed7c0014c42e6c007008016a9002c04803008016c3007d6480a208006df002358809c080685d01bba080742050d8006cc88220002e09da06700000c80320828ccd0007a08078,
  0xac3820014e080018503201c801408002930183ac80068d3830000a03d98c05b8080019117ca0c800841cfcc000a0849cd90002888114835200003808005d10806908006080074502c4ac80480800bdd0014e4800c126ab4003c2e0c24003aade5f000020800d01052afc80367cbb80000c0739d800ee9180e4003608001d31c64a081680df59000c601f3ec001e081084300034880200835963000088802a0801349000c4c8018a23ed400060261e8003c08bf75b000040803005ede00024084b3490000b88048080025102f288802808005b3008fe880800821a090001a880281e24a80032094c9400704665cc0008080fb0f0000ec807222ad5000a003c7b001ca08000ad176aec80e40800db7067424819e988a9802f40800bb70cc3b0809c043b8800400800511040638802408003a90a0fb0807808033eb060d8080380a5cd0000c,
  0x80020b067118803a3911c4002c15d8f404000d770c001e5551b000240814e750004988044085383d0000408058406410004e0801e8900606c80063d3b48008072806800305bea7801b60801ec502b12c81f8220f7c01aa020d88004003da58000651d0bc0066080078dbaf1808014043198004608002f500bd24800c0801a8700decc807a3c7c400006944cec00340801c2d0822fc80060803835002ac0804208000bf08fbd48096025b90011c0801aa705b348837c0fa6e0003c0803cb50065b8801e08000c101dc7c80185159f40008084aa9d00007c802a605c78009a080700f00080480500ec864006404c674007ed22e80006c080085d21bce8801a081b6cb0000f4807c0800d6900507c80080800a67006acc802805c8140012080c56f0037f8800e080046916efec80a8771eec007c0800773008b148186a8ff180074,
  0x86d80000c7976080046089072100009c804e08304000320cc614005a08b87a100002880580800a61199f6880aa0800eb105b2948040285b64002a5719500008086f59b000040804e080bbf700094c805a080468d00ec90801602841c003019b6e4000c054fb4007e080045d8db1f0800ed48da4001c3fb40c00e6039ad000480804e8b0039a08012080047f009fec8028030804007208001c9080026501e8b9003c04b9f000180803d97000420805cbb131804e40b4ea00012080089f0031ec800c124d940080080024b00b5cc803077301400a60800071025f6881d60808fef000ecc80287fb14400260605b0001e0c6cf400463485e8006c0801d8914b3b0803c0801f4b003138806c080004710a100c0560801bd9048c5c807e0816f1f000668801201c9dc00e208c373d000030804401f9d800ee06219c00443a95640036,
  0x800c8900a83480a2cf1460000a03b004003c03a6a400380db10c002a083578900019080184e7760002845d4700030080406d01c3b0803043ca100030085fa25000030801e01cc44000e3c4688000c0761c0001286c33c005808012470129e480262c2be001729fca4402e8083019100044480b40819e890000cc80080801e070035fc800c35a5cc002a03d948007217b7b4019e7a90d8012a08032770006cc806e080045d43bbd8814a08008ddae3d3c805e0c5268007808094e7005c8880361affdc002a0800b510280c8801e080006b403224804a08016ed0057988030343778008e0800f310070d48014080b5fd00023c803005ab9c001c01c41c003c080139d0a4fc4800214b510002a0815ce50001c48018082aacf00030480220801c730049f8821e08078fb0056bc8558ad90cc00fc031c9c00240802267012854801e,
  0x1aef5c016e0800f0701795881384561c80038081c4930000b88072080654b0008bc804e3160780004080150503e31081040802d9d0147c8801e2137cc001810b97400340fce04006208000df01909080240800133080015b09cb19012c0802a5502717082f40801849058fe880f408043f10304e08044698e8800248ce67000220800bc3864f2480aa0270c8001608003a908a1bc80141743ec004c080732b00c8dc803e83755000160265a4005003f134000609648800fa0821adb0000b4801817c124005402301c002a1cbfd8001808033ad0046688072080931900057c83180827e090000b480208367f40480080052702f02c801014d624006241bdf000489d2e200048175870001c0800269019848804e0800c9d00f324803e79c700004e0800bfb15b45c80222c1ae0003c0e20080008080103f1a8df8803408004090618908026,
  0xd0c444001c687804006e03adf001d40f61a8014aa94e9400e408013c30019e4806a1d434801fa0808dc5003a8480040802a6d05856c80060825d7b0004b080182fab400038080042510ddd080280800065043800801e0279fc0030080014b03c4148074053e34002e08011ef3449a080a8bae85000b008353e300007080e402f75801d8029cb80014080229f0015d0804e51db44002850b4c400de080d4e3007a2881f202cd0c001436e86c00820807cf7002e988092460e3400462542c80018963be801e608518e100009c8002082f0a5000118812c0828aab0003708012128f44008e080110b009150809e0801c2b01cfc4800c080016f83fdc4803c029b1c003608003d100f5f88054080cf650046d0808843c3e0001a27cd4c0136cae54000720803bcb052374801808021b3000dbc80202fb214002a0800ab5001ca88052,
  0x800e59003f2880242c36e0000a11d7d4001872ce1c009c083f05f0001bc805608012b50114b8824408001a3399630804a126974006c0825087000a34801c0e273400bc08741c00720337d001f67ab914006820300c0022080234500d950801e1b656400080801763030e44801c99d08c002a08002410440e88030087f8ad0000488078080016f013398811c080248500ddf0802a080062f02744c806ac7e8b80188161018004c14f70000664c1724002a073fe0011608001cf010b948112d3d25000b408002bd0942d88056080ad050005b4801c08009c70c8724803c080fc650003cc80e093bfa401fc14f67c001208088eb000210800208008e10d7ce4801c080033d080051100e37d0038409a24002832d3fc028a0805a5b0112a08010080062f4e78c080140828cc3000398804e157f3c002806b3f400200636dc00de08083dd0078708066,
  0x8085a5000e3880a8da54980022022aac045c08000bf017ae481261905c00186abacbc00140e82a400e8af962c00bc0807877003d6c804c69a3ec000e08079af00e9f0800c05321800040800175023310800606f69c004216b2a0002008091db006ce08024080008908000c1067dd9004208018c11c4be4803c1bb82400d60a8450005c18869800b4080b9e7001310812001f210059245e34c0018d558d400021c54a8002293ca8c00060800509006e2880020807db700163480120803bd7001b80809a080246b0bce148080080aced0003dc80a608014b1011400812e08000711ff0cc8016080c99d00037880140800f0700ea708010081f4ad000150802a04f0ec004436212c008217af30009c0374e8002c080dd5f0014c0802208005955904248056031af001a8082dc8b0001808104080463d009ff881c006a8d8005a01acac018e,
  0x95cb802760285b402e2080281f0a41a8807a2e64a4006c51bb3c0006087f74b0000b080280801d350820208050084576f0001008006080016708005f300da5d0004080074f15a7948036080017b00dc8080660802b9701046480260800f5301f988804808004a3010388809a0803a13006384808c081b217000194812a16e6780032080e327006724804c050a0c0006080076d0188108068021620001818575001140298b801c84349a8052608032b30260c480060984600002cec8f40076c31a10000612fb1c0006707808001408a110002209db70500000c804a080112710b7588006c10b8c029e08008dd2e431080380803bad030520800a327abc005a09fb280014150ef00016b8e7bc0048080103d057c0c80aa02f360010c09cbb8003814b85800060e293400422898f8000a08132f10005648054080007108e05c801a,
  0x2c3c80001208000716ad354800a08c958005008002230813b88048baa0a8007e08073f3018f4c801c08034ff00978c800208047a500a460800403a60800ead2f33c006e02f9a8005a7cf4740046080d7b1004ba8802c194db002fa024e0c034208a9adb000088808e08003fd0e52cc803c08fe1b500003c82fa01f8300056080062f009b84801e01cb98004c508bf0001a0800cf100472c801c0806ef9006c3c805408043eb018a2c80243a2dbc00020fe6f0008208032e902f90480325376b8000c0800e2f0faf1080162615ac001808010f30064bc8066091a2800180806f2f000738804208055d90007bc8008080582d0006c480529b5e6000182de2500012082cf7d0005ac80ce09092890000108028a0c1a0001808000fb7748d080b4066c18001a08001a39b482c800c97adc40004566a5400240800ad9002184804a0376780010,
  0x805441031f20809c08003b36e7a68800c0800101023550800e0836481000044807696f46801880803d7b01dea8807e9bcf4400400804ad50033b48014394454034e080467f005f78804e085481d0002a4800c0215d40016080004704c218801208000490dbf24800208011fb001850801c081cc51001158801e034a1c005a08001e7080020b008a4900780815c31000168803608004b1065fac801a080d29d00057880ca031d64009275e440018a080002f0561cc80480a211f500000c801e08001af03432080140818875000128802e0c4914000e02c140000a08032d1002e5c803c24b91c003c08469d90001d4812608c6d0000c087b013000168809002b4b8000e50a34c0042b295980010080030100985880fe08092d7000b248256080178d0051f0819204b624010ec50c7000420800acf08ab4c80023af198000a22ff2c00140800b8d05836480160800da302d420803227736c001e,
  0x80187f000a8c801e08001d300b0b8803e337364001c080044300d764811c5eee5c007ed8c02000460cb8a4003e087fb0d00005880ca08054fd0003cc819a0800c6d007ed0803a706404002419fbfc000e084796500006880520e331c000e0691e80034288cf0000e67d02402ee184bb801f0080033d00994880181f0ae800907918f802123c2104000a08004eb0274b0804a41f9bc0028406c74009c080013d0d48448006052cc800741cb1a00030073040002a19b554000408324df0005ac80a411a44c005e08005ab01f62080500800029080016723fec1008a2655d40112080708d00fb28819408006470536e08010085d3010000c080240800115011418800e080348b02b8ec80240800af31742748276079fb804300801915021438802a184a4c0006027ee8002008004270652788006019aa400340600cc002a,
  0x35cf4002608000fb6970a880040878e1d00003080187ec4e000c20801a3f1911c481fe2e2920000a34f08c001e080215f10d610804807dd000056080297500088481fe096df2900002880ac060300004808003b303ff30804203f444005a080023b080059300ccd900361f337400060648c000149060280028037938000c0486300008601ee000ee02daec0164080ee7b000b8c806408008f519911c80260f8f68001c0971d000e652dce40052081d7f7000fc08038047d50000c08023f9002e1881d4080014b01d050800a435804006608050350068108044080edfb0000f880880246d8004a080ff0d0003048034080148d02d12c80c2080010d01ead8845408000a308001370a94110030080005308001c9080f7100180800af31a1360802c049a18002e03b5bc002408002e3007e548012085f9d70000c0801a080052f211cb48082080e2c10002288008409c58003a,
  0x8001b100adc4801e080079f150a5080ae080051700768c80240801f7500600c80327f635800122a80e40048055f0c0030a5470c00d208015d7028c7081fe126b74008a0931c000ae0802be7003344806a04be10002a080039701fee48060080052f0044dc803c48c24c024808035bd000d5481d4080064d00b02c808e080084100e73080620c7e3400544c446400420247c0000a0f7ecc004e08030fd001410806008000c10b14b0802608075890015c48046080001d09e5c8807e080018501341c80c0084f32700012c803e081939700020082820801bef0023548028080260f00069c80900806d6100153c802008bf7c100001480123a6568000408002590085e080600800a630acaa0806008005e702b0e08230086685700004083660801b2300e0a4802808481670000e480560801ec10fca58801e08003b3005924803a081c5df0004c880180ead68000608002f501599c800e01bf70000a08000f106105c803c,
  0x80037702cc6080d808006f700af90833608012b31502fc81d408008e1c17a4c8016222f90005009fb500072080683900088c808808001df00819c800c0806e75015b04801a08001cf03eed08088080062b031500806c0441a8014608004ff00920c8022084d9870002b880129379d400201ba45c000cd106740040273c0c00021000029455d08801c01f020003c18b17800380808dcb0007e880280800eb9140b988126087a101000024807a0801163017f98807c0800aa90073b081d00802ab902629085280800a7fba99408028d98030001e08f1b400021282700018081a0fb000e00801c0800e7506e748803808022870006c8802227c69c00b608016cf006c88803c511b10003a03489c00064147b0001808000fb15c780800c6c43f8000808042530094b8800c86d1400010080011b5b3920800e080cd9700023c803c083d92100010c800a8c7138003c4ca100005a,
  0x80015d014ae4801e080018da52f8880320802bf300c994801008017ff00626483660800a8b001698838c08016130e13e0803c01c6a8018407eea001b2b7564400ea08000c505b2088010080015108002390150a90006080109108901c804a0dc4c8002216917c001a080089f020590801208012af001dd48010060ec4003227c0e8000a999da4001e080205f001548803e0808f59011b3480368b67f000040311b8000c08002bd05bef0800817392001ba0801cf30015cc80180801ec102769c806008001f734dd84805408010f104e1d4816e07a8c80122080219505c6fc80540e2bac003a9a6d28008c08008213266c08280185ac000c008191ad0015c08006080002f277b6c802a3b7c60005608003e542ecd48006054cc8004c08000a709669080540808609009c48809c080015d83e410803e08000bf0711a480b4082e1bd00010c80840804fcf00397c801e100aa80004080a9bb00378081d0,
  0x80277f002e1c8094080228701a9dc802a08013c30245a0801a65275c0082080c2ff0041b8800c080187700a230803008032cb033030800208216af000f8c80820234d8001e0800199a89ef48030080a0b500e5d480b0080033500cd34801e0582b0006c08033c1002bd8806603d334002e08004a900663080141f15580018080615b0007d8809408003d1009090806c08002a5832ea8803608002870094a480fe1726f0003c0800af1003a788090037e68002e034f8c002c08018b300f0ec838e0805701000558849a04845400467e13c8000c080002908000970f027100c6034b0c002a08b408f000030801a5079d4005e08000ad157e60800608016ed0014c48038080f413002dac8022087631b0000608020019fa00022a5ab3c001a080399100edf8805a080a3400120805a13022c10801e080fd19000374809c084a0c00960c3b300046a01e5c0012094ec0007a78d04c0004,
  0x2d06c014601ac30010249ad34011808042290087fc81ce080adf9009e408080080008908000a71972c100060ce4f4002e01e10801f408007510f2ab081d43a128800420803b1b00de7c806a0800517024e108086089cc9500001c80ac0803d0d000924802603c7c000040800ae5070998805a080068503f81c802a01cbf0004289b2b400440a7bcc001e08003352215d88016080003b07c95c80506ce47c01ce080013901be80826a04f09c0052080698901c87880481939c801820de3dc00b404fe34007008005d56a080c80420801ead040848803c0801bbf028a108018af3800001e0d344c004406b15c000a080642100778880488cb488003c04002000600809ebf009ae08014081b179001e9880061f3214002e0800de7001770800c01dd18002a08003b30fb67c80140a1d9400180c32e6f00000480ac08019a902763c8102042c30040a,
  0x228800046081886b00099c801e08058f10009d8803e08004d503038c8012035818008208012cd03f78c80180805b25008de48024058a34002a080085f007338803808009856a4f18800c0800851003340803c6de598000cc80f3000600808e1500dab0802e065c94001202bb30000208005a7c599e480463ca86000140800a670032088022c346ec002008000c709761c8046318a080014c8d20000580802e1f0024f0810408007090598b881742a67a00606081bd4003408026b3000c54807e080016f01ce30804e19dbbc000e081de9f000298800a081a8f90010bc804208000e5080031d02226100722e380c007e0800047080010f079ec10072311a24000c08050c9003aec801408556eb0002cc8018080651100182c8072082cccf000238804e01e3ac00ca0817a1d0009a8806c134e80001e223404002c082afaf0001c4801e534ef0006041659000ac080010709a488807e,
  0x3977e00078080d76b000f508018080035b0c658080060803c5b013cf4804608003d70a462880b4080354105f2808084084a7c500022880080800125249c588028220c680104062b1001840805e2d00154881dc507b9000d608002a102487c80c011207400180800fbb07eb04801a0800049147440803008001bb0784a08016080348b000a8c806208014e3003c108106198ffc043a0a0c5d9000010801078b7300038080b105000c20801e09f56c00ae08003b901715880400f34380044114f40002a080568f0013fc80fa50fe98004808073f3007db880062cc34c002a4721b800060e26a4003e09b0000018080063d575410805423a53800060391c400360802eb1000c7080360800d1f01325c80dc03d884001208037c90044e8807a0885fdf00011c80060adadc900000887fc080005908000a7027cf100442516d80004080240b000f608006036894001e0c3168008c,
  0x1938b0000a0747240024073f8c000c0423cc002408007cd00816c805a147900000c08005ad00ccd88012088b9cd000054800c0800c9501c8548048217cec001e0800773061fe0800808003550063b0801208a4f8100001c800a07bdc800d20c459c0114185c3403960823d9b0002a0815e02585c001008000bf874b84800e056228002408004ff006ca08048728f30001e0802e97000a648048080a91b00198480820ff30000240837f1300049881560800935022a4c80ae0800f67001530800608001b701dc7c802608007b500fd88801e080aa7100098c8154106554000e08115d90026f8804e08019970210d4800404f4c4001a01a180002a6ef47c02d608006df006c808136080fdf300045c803808009770ceac4806a0801471082f50801808012d1231a2082660807d7700ad4480600800f535a58b48010708f3c00481e16ec00240800455003abc80200800329006c5c801e,
  0x3deb400d20800f25058e30821008204a70003f0806e0805c7d0004ac80061b4a7800240c350000520821bad00018c809e6478a0003a08101f50056c4800e024c50003c14f4080070074808002608027b901240482a4081aa40296023708000408016ed012f30804a0e0b34004208003e5003f388018c68788007808163f7000bf8808808003f527dea88054080032b2f9e8082160800067080006d176b75016e08059210008b880140801f9d000df080160800463005b2c8002080632f0056208034080b3110014b8804e7d1d5c002605e1f0000a0802a4f032a3c8026080013305c9f08004080c5db0001c880120800be10021fc80263cc0c8002e0802f2701a63480a803e55c003e706bd00054080061f096338804c0800cbb3693f0806835f3c00006a3256c053a34c6c000d805045000f60800409017a4c80b2081a915000240806e0848f3100014c80a80808bdb0090c48252,
  0x800c070024fc80860800065094490802e080006b039edc8060085256d00012c82fc97d794006c08051a1027f448142080571f00030082180801a690f019082b6080065502610c8008085171500002c80520620d000c608000a7016f74807808a31690000e4803c080078b002c9480060853b4f000030801a081f79b000b4480105fb824003c080954b00ba54803e0a0c7bf000008800c09126f7000010801208005ab01460c80100804b590337a4808c46a8f4001008007bb00269480da0800f43017960808a0802cb30269e482b2080edd7000118802209fbded00000c800601c90800723fbea400aa083a6fd0002e0802e02ac9c00660801faf00f7c880f8080132d0b33088220080073700244880420801b2f043c74804a6a15100018080006d08001af128d81004c11c98800862a9c1401cc09b95d500000c800c79d1b40002201a2800520810f7b0001bc801404f33c003a035e9800020c2b875000004803c65f474013c,
  0x6c660004a0800f5956fccc8064a6805402d80c5d5c00ee08001078cc058823a0809ef50001a4803e12bcd8001601d2ec001e6e2f2000721674b4003e08021b3001f40800408000e50a67b880300671e80024080156b129330801408011d1016c18801608008a50c21b4806608006f7014df0801e0a34d5500000c800808005930082b4803a080016f00beb0806e22b9ac00f006139c020a9db3e000a2088fe2d00001c80641a178c00c80800d8100419c800601f5e802e8080243d07d698827c08021950015108022ac63ec001e08004e102ae70800c08005930539288030080efdb004728800808001150800295047e79002208385cf0006248042080003d08001b13f85e1003001d7c00014267e4800700c145800120960c670000248002080121f1397508052039d5c002a08199d5001c6880380aebc8003a61ce540050179d7c001008019b10031bc8018080177b0015848024,
  0x2cf074003408006112424cc807a0802e0100d030808224d5fc00503b563400c401c5fc00a4122c14015c0b1d24008e05d528004208017e10318e48008085cfd10002a480060807f5b0026688058085b519000198804e9e1bdc0054193f14000e08718b70000388064080051b14829080720be4f4030208084a90047a882f40d3ba0001e081de13000fbc80284e0e04000608003fb01003880260a048c00060827c830007f080282867a000480811269004dd08014159f280064034260020c08a2a79000068824c1dfcf0005202346c001208000c73881b88012493af4006c0800ae70ea0e4802c08003d100447480586f903c00120805b0f000d808050080033b0c1d60807008006cd0366008018140bb000260800ed14c26948024039f4c0046080042508006a1007d7101880801e25000820801608087590012b4801e229d88002007c7f8004c,
  0x81bceb0009f88060154648016ca7172005340800503011e68803e0804be3039794800c080cf4d0066048096112e88003a080a31f000f6c801e0800a7f0b3d788026080d5c1000424800c034f7c00120800065159a0080340625f80012963d2c000c0afb6c001210c638007a082ea2d00011c80280801cb701a36480021a2cd0003606388c00be023aa801101a93980210089ff9d0000e8816c094bc5b00003082a80709a000420c232c007e0998199000020801e1d17c4001c0b80bc0008080260f0172b4802a07ea78000c0690b000960873bbb0000c4802e112f38008608002774d9d8c802208011a5002b088048082f02d000168800817c09800100800bb9077e088060080128f012408800e08006f1038f6c8004b18214003808021e502e1ec804608029d501cde8806e08002cf88450482f80802ba303150c8114758c94014c2c84b40030,
  0x801a0303bdb880180a3d90500000880460978b6b00000c806c81423c003c0800ceb1316f480660800d4f58a5508008080cd1f008a2080be075864001208000b501ca40807a86c6bc0022080008b024558801817b848007e0807825002afc815008001bb630894c0b6080041b00b4b0801e02fd0400101bad4c003852331c006408034970039b480180264cc0042080327b0023e880720420e4006008016071c95fc802c0800883002bdc816e05c9b000f008044830008f08166080395b0309cc82760800047080006105452900320b7670b000004806a0800dd3017760810a08d3fb500001c80a60829cf300078081d4080f9a3000378801a0801a110008b480120800ac1222f80801604797c003c213bdc004208000ef02d528807208003d7077514802c02c6a400220c8448007411b330001801a840006c0372f8000c08339ad0001308046080a2af002f4c82b835973c001a080551b011ce08054,
  0x64e07c02a60c7628007217d224000a54ad10004eafb00c0074beafec0046059be0019401bbf8002eb37bc40054057bf4000c0800de573194c8012305118003008021e5002d78801e027ccc002c0ae8740006134548000a080c8e3001374800c0800511008a2480d243c6980038062ff8004c0c1320010408008150293f881fcce7ea0018e08b323d0000148022080103d077d0080603c654001100272600052c8c40c00060ce13000480803dab001020828871241000cc7641a800ea01d16c005a094ef0004a01a78c002a082de5300021880180800905559988800c038180010e080031d08005d500966500840839fc00160803bad000e708006080005908000fb16757500080844d890000c480840a8494001608002dd01722080740800185028a98836c104360027c08020e3051fb88030,
  0x806e89002f90800c0802d89031948804e085efa50000948018080452b0323cc801e1be690002a7b628c007c0800cb52710ec806e50928801aa0a0ff4001808033c10007fc802a0805ed901dab08046d8a89c005a02cd3000e6080846500067c8004080035500612c80440801763003934804c080018d08003a901704d00060800a97001bf0801a0338ec00040800dc7488844802c08011272e415c80fa08001b11b9348801e0814bb700018c80a2080055708b4e8801408000df77b960818a04af1c036e0807ced001570802a028144000a0800b9321ff78807e08029210006cc810408000b508003fb01fa2d017a080045500797082400800f1700e7d0800a6a4754000817f7ec00b2080e1350025f8800e080013708e87c801c0801bd702e674804e08028070d85b8800e080445304544c8022140aa8004a0803d03008ce480100803cd1001524800208006110204408034518e380066126e1c002c0a925c00101a71140350,
  0x5dd2200028080025f07f71080180801b73049ce080080802c57017f5080060807f43004d14809cd5fde4002e0800223017f70807a0f7a8c003408001150aa724806c082b351000414803262f378000c0f0b80000608125f50000dc8018087ed6700001c8018080d7570007b480240de9bc00280806689000354803835d8ec004e349d90001e077a1c0006064d7800ea08000ef01111c819c0276b402280b46240032081a82b0004b8807e52e8bc025e080118d05aa70800a1493dc00080801a6b00182c806c08000e511f51c800402ebcc000e080247f004e50802a080015b02bebc8022080975d004758800e0803379000a2480dc0807e55010dac81fa1bc6d0005e0804e790038c4807e080119b01e3a88012a2998400480802875004dac8114080356504725c82c4080003d203f3480cc08038ff0245dc81f2026778002c080048b140cc0804c16ae68002a08004fd0035f48092,
  0x801b7f0102c880600b6d4bf000008800c0825d93000190804601d7cc0048082830f0003cc80b00fb72c001808015cd0025c481060800493005058806228d104003008008832c414c8022027b7000aaa163ec0010080002b309594806208165e5000188800a081a083000264804223934000ce080019914350c8004080ab4008c0804451004fac80044303a400540800e950017c4804808005bf1874348024080007f02c13c8066093390006c0cd8480032080177b0958948064080097701f6bc85ca08000fb08002390190f9011408000b51c503081c84b1da000080420b00012080229f00161c8004088ae9b00008480920801a5102e900801c4d0b08002c0808a41000770800607801c00226e35e0001a0804e35000874801808564f700002c801c03a41c00c808e63f3000014801208012df001490800616de34004205e4c0005e3762540056024928000c982ac00030,
  0x80042503d95080c808037df018100814808002d74815f080900804f3f02a810803c07bd38006c0800029080004711d001008c0800bdd1161388030568418000c37ca3000220cb88c009220b0e800700803f0b018438801408173830004008006080e80100388480182ad1d4001638917800266eb7e4001c0429b40050080030503030480b28ee6f000f608008053d8954818c080189b000b7c800208001fdce4e78802408002330083c080fc0a3598027608cdc750000148180080130701a0bc80105e7004000204f078011808005c922525880f60845fdf0000fc800c0800e8f131c9480480800fad1643dc8026033c98003008024170024588018083328700009880523254040062080151f1697b08006080a331000d9c805e0807c8b0011e880c6080006b08002d7051edd008410919400320803c53006970803495f95800120b28fc0152080026b49da40803a59fd3c009c080038b017b4485c6,
  0x27d82000d60b6c94000c093b8d700003c804807cbfc00ce020cf0025e080472f001084802e0f91c80072080247d00e61c800e0bd5f8014e08003ad2ef1ac81920816c87000c7883b00800bb97feb68800a01eeac000c01c9bc003007d1b4008c0ba38c001816729c0096bb32c80010080fd9f0005e880020800fa1014d34802808000df01ea8c80260810dd1001448801008007610074e880242e36500078080004f0e9ca0808c0800e7102f3c8810c08d7500002091541b00001481920800529005c188178080e68d0011288032080898100a5c480ae7d969802e601ed1401f24eca0800500801625006988803a08001a3009f9c8084d78e24006608016cf00fc00800e08016151b9e54802e0801115002a4880b00806a6700b7e8804666966c000e0802291000980805a6c06f4004c0813e4000e08001672800a8800a0800097080029502202d004e080003508003fb063b59006c,
  0x8100c005a05ec080122085efb700020c807892e66404aa0800a7501049080882a25e00024080017f0ee9688012080198100fe64801e16c5a8001a03b69c00420827d8b000380803c047cf8004c9e8950001808001bb0be7408008080529301a470805808026ad004380800e0803b9b00578c806a021b10003c1b4068007808054110273a88054cc5280001e0800409be9fd480247c1eec006e1ba4e000160804c55000714810a08d2161000020806008060d9002720819813f8b002d008011c5031f9084a80800035080003bcdf8010038080079f0311f0801c0800d4f76e138803608003371c799480240904bdf000024800c08009ad00657c801e0653100014067228001c0803c970098708036029754002608004cf01ffb88052414c24003008005cf4285748008873314004c06762c014008143c90001dc800a0c3a3800240800419123bd0804e0805cd70007ec801a,
  0x8005c007208012d10135f88010080a4ff002328801e088a51d00003c804e082625d000090800e11378c00a001d76c000622e79800e0526f18010289928400640b53ec00141bfb0c00220890e15000030806008149c50006908018049b00003804a51003640800a390b84b883260d3cf4004e085194d00016080120801543270ac4802a080346d07b508801e080e33900019c80109a8aa4003602df60004469f89800160802fdb000f24800204d848002201cf8c002c0806fb500e1ac807e080013708001e700cdd100163a14fc00ae34cf0800080801d3900711880522dfe0400061878d8003e0800409093f1481c274ed38017e08007450046d4806008000670e2b6c805008076030119cc80040bbdf40042080006110572080200a3ae000100abb40005602705c00360800b29a401988034080017500dd40801e3fc924006c,
  0x31e3b4000201d218007c08000c71290008006020db4000e08005770974d8809c03d720001c7a97a8002a080051b0083f480207ddddc001e68afc8001608007d3020a548030080319100876c804208271f30000a8802c0801a930132508024048608001808071510002c8803001c22800300800f170848388022076164009608007e1ae523882120800bb900925c804e081a7ad0009388046033aa40008302fcc002e01f71000ae17ef8c05b4080940900246480b40806e290015bc803608004c108ae18806c083b3090000a080520800cb500bf1c802a0800a67001c08801e08b04ef000024803c0800841052f8c803808000350800053173a0500460821acd000078800c08004fd19eea0803c0800ddb044d78802a0800977001b0c802481612c006608001e702b440804408003591d89188034080af33000990807a9d1974002408395ff00008c8076040968000605e3740006081ef290008708032,
  0x818d730005fc80401770fc00d80965fd300000c8054080025111b2e480a208041f3001158801406743000540804f070009f8800a0bde4c00e4080095902b02c8048700e9c000805009c000c156b5400046a10ac000e18bb100012080135d0a4984801c080024b7f65e4802c0802a1d000824803c04b2d4002410d32402aa0800aed0985f883f6080045500590481da08001d300aa8880020800017080032b0fc10d005a05663000a82b01e000ae080158f12e834800c02d7fc00101364c4004808000c70800649018e1d0012080e5a3002e6880260804bdd011834803c05836c0090080bc3b000134802a043360006c0fe828000608aaf4004008000fb01fdf480120365880054080014b02fa90803619efcc003220ebe0000c083a4c50000c8805a081b1550000dc80d6affd880014080547102240080306d95a00208081410d0035d087460806cb30038fc8004,
  0x8001c1147560800a02aad4000608016390045c0801a0852e910000948030080045500394c802e080083f00c39080980c90e0004e06e29c00fa165f900056081e71b000ed485e20801c4b007ee0800c0278c800280803899000978800608001190193bc802a08000e30800455031309001e0803ae1004ca4801e0801faf00096080440800dd30030b88024097741b000010803c127da8005e056f34008404d88c00189cfa74000608004430306d8805a080249b016fbc8036b64c18005408000bf080016f135b71002a080448f0007bc804a0801b2f025108800a1489a400d2d8d4d0000808009a91b3f2080340b9d78009637faac003815fbbc001c080011508003d70137ad005a08291010005d0802a08010c9007c74800c08005b30079bc8056080762d000328802808060df000738800603cc2400300801c730061ec801e57be200014019978000a3dcac4003c2ee57c00fc019a1c06e0,
  0xaa2e49000008805a080088300452c80360802c3901233880340802e9d025e90803c576e580008080082700e9788010118368002608098b9000cc4807e08c478f000020829a32e63403e843200c000808014b100275c801008abfcd000024802001bb0c005208048cd0014588074080223900346080640faf38004281ae9c00aa08007610374008024067f48001208020ff00497c82260800acf027378800c0800277080044900a9b1007a080013d0d33948034030ccc001208005ab19cdd08030c28e90008a9578dc005c080247f00100480cc06a40c01a25aa7b800380f17a800d25ba0b4026e103f380050080305b0010b8802208030010052d480f6026a480096080a9b1002f1c802c03b914004c08001eb00c774802c08334ed0000748022155f70006008002e7066ff08008080d483006260802406f868007c021ea0001a0850e4900028480ba220058024c,
  0x2fe8402b00802581003c6c8008080026b00682484c80fe26c00600800427029734801843d7140030cde044001608017cb26955080080800a636dc8e08042081cb9b00007c80160e1e1000900346b0000608002e300846c800e0ca68800060800281005f3c804008059f5001104808c0800f07025f9c8024081d11d00060480a05bb7ec0020080187d008b7c801e0807807016cc0801c0b2ea800a8080013d015d9880140eb6f00054081d3f50001d8800c09aed0000a14b76400cc080175d00183c80060806c5b0010f8807208007d306a7f4801e080676f007368809008001eb0800281025849003c081645d00012085121b2fec01fc106b540006080481d02deb8800e1190e4001808096d3000664801002b554004a168cb8006a08002cf009f8481620de7200026080a1ab0001f4802a01c4000006080062f65d44c80be080153d0157c8800c0802e9700ea608002081c6870006ec80a2,
  0x1220e8054c08000c108000df01b451001e085e841000144802a0800f07022560805408025190054188024080079d007e9080262bd32c000402daa400140817513000124806408006f10580a4801e0c987000020809bdd00455c8030019eac0012080035b703bb8800c09c0b00016c20364005050eedc000408032ad0009b48054080064736545480b606728800124b1f64005a079670040896568000b40802eeb001f7880cc832280043805687000180800cb502416080580800305007ad08030c59f100006080abf10018cc801403187c0010084323100012c803cb5f11c000c0800277007674804202d858003c0802b97004d708018080006b08694080080847cef00005080d034a970009c0594d80018080221b0015a88066107f34005002df8c00040566ac01262a4188007a08003f103a35480225b90b0006c0a144800b6,
  0x8043eb0005048074af80ec00040472bc00aa0947c0006a0801aa70019a48038080ce7b000334801208012370178d88004080363500723080120800af102c2a4804e0800c9517487080200475900036080001f078ebc807208007370e6600800c0df9a80096083504009401a754005008005db00648480b408060cd006244806422a8d40020093a695000014800a080614b0013b0815e080015d01007c81b60827a9900036883527e8cc400420810bf5004f208006080009d08000fb3fe635007208005e738c6d080b4080006108002950456d900c894caf800120423d4000a0813ceb00090080060e8f74003e2ef92800460e022c008608027730189e0801018eac0004408009eb00b28880540524300030520490007295d40c0088080031300945c801e0802ed3000f0080440c2c0800a28dd6b400a26e9990009608023bf006d0c812c08020e700128c8052080004f0492488120,
  0x8004432064b88004026cd0000226387c004655fec0002c08068570010e880281e2448001e0863b8d000024806e33f9800060080162500364080040bf5c80014363550000408004c1023ce8801a035b640022a76550005c080015100e548801c01d76001520842a670002bc80721920b801f25c68dc00160800da31c71d88068080321d00c2c8802204cc44000802f404004008018c701865480a808dbbb3000024805a08016070e76608042817e6c00ea2a817802a81b82e8005808022bd01c188802a080567101d2ec8038080163d02045c807208017e901bca0815c30f548010608000df2ebbf4817a0800647060c48804a668b6c00060820fbd0003e88078080018d6cb218802206774c001a3d7de000a008000e54d0b20801401e4d8001ca21680008c080913d0043488010649608003208030a3078f0480460801a804aa,
  0x8026690059b0801c0f748800180807e430155288008093d78000c080099b00ef20808a783df4004665b800000c080029307f4288020080139f1d8868805e08046c900159c801a0826f510000e8802e080050b04f434803c080007104a754807a0803299015f50834008008210125d0818e08157c7000bfc832a08006f10ea50080940460c8000c252840001248fe7c0036290910004e0375cc00bc0803e2f0047cc80ae0841b4b000340807808018710f5750800aad463c002c59dd940018080c205000c14801e080148d008d88800a0225cc00384ebad40024083e0c30001c4802819386c00182ae814000e0810339001250808a08001c10992b4801208000c7055538802e08013670042848030cc876c004e1000005080008bcc6601000c11fec8000c08003e50e3790837416e758013c02ba1004700801391006a90807c08031c7001a2880c60a0be400063ff9000014,
  0x80037308004cd00864d000e9b9b10025c081fe47000b28806601ba440084082189900015c8042080078d08a060820a0800fef0d7d0c803e08008c3017d7080e8362c4000ae080147518402c801a03131000420805675000f64804e0f8470008e080214f005424804e01f0c800c831a34800841776400058080052fa354508092085e56b00014c8222080151700cb4880ee11415c001a080041b02e22880100e6028008c0801c450303e0800c1384d8007608003fb18ac2c8032026278003003d7d8004c08008ad051f0083e451c40800140843d830000508012d96db40028080020b26670c801e080016f00b520803607ffa4000c080462703333c8014033de40010085d9c500003c805c0868c4000c552d4c01ae0962c23000018820c0807705000bb080cc08008530249f880e43a38b0015470e888004416bec0002e0800905031b6c800ebb78e8000c,
  0x45e7780012080204d008db48032080009708000d30eeaf100340800dfd00a668805a03960c0002039f500016aeab240072080a1c50007e0800c08003c703ff48801e60ca5c000e0acc9001260800aa90016dc802801b114005c0802ee7031934803403b604000c0800883012aec801e0946e000ba18702c009804c58c000a080002b05a1c881e0080044508004a90035b9005ca6d9f0001008021c10013b08162bdf234041602576001180805d4f000690802c2afc28001808414a90002c88010019b7800260800af10038b4801e080009722490080100c50a00006080030500717c803823c6fc003c08038b7001d2480640ae27c00440295e4002a02aaa8005e085a9eb0001bc800e0a429e700001080248f9ed8002205b2b4007e01e0a800f8061d1800ee1d05ec005401a274003203851000821d2d1c0060,
  0x1a3d0003808091c1004840802208031270008c4801a0805c0f005d38807008000c502fb98803e080260500658480de0801afb0137f0807e088694020a15e3e002a6391f3402520800a6f00437081f8037cc0005e0c68ac001e08008dd167958801202637c0002080118d09c020805208b5601000024801e976ec0000e08075fb0006ec80340832d55000294801820f4fc00060805b2b001680801801fe90006c08053e90031f8801e76d6f400068774d000368b6c5c01ac08035c300f6f480a008015b500d674800e0801e95003490800a2b66bc00088003e4001c080006b080039702f725001849703400180804219000c84807e08170530016c8801203552c000c0847c05000054800e174500000a3d9284009c080bee7000174807e0800e6b054ee8803008004c708f9e8805001be0800c0049d1801445398d005a6bb024c003c0818a7b0002e4800a,
  0x80878f0100d08042080556f007bac801608001c9012f008008080007108002410237d100300d937000fa05112c0032080038b0800407010e5900420800be103632c800a080350901ae20832608001e70fb6bc81300800f0b20be3c80da30094001600804c99002b808038080004308007d304baf1000ac4b42c001e08000254bfb40801e0800347130fec801e08002f50108d8806c08125db000150801a572bf400300804643004214801c145974000e0800283040bb8801c0800a6179467080081859c000641be74800d40a2f2f70000108096495f1c001c0801e01015504802cc2a1e4001803e6140040080074f02085c809603a1e8026a08000595a04ec839c08025f700117c81a4039ccc0060080025700c9cc802c7b007c001008000e3074d24806e08002399fab50802808005e7323e80802c08001f334f9a88058750c18007a08002e30050a4803a0824d2b000630805c0803b710026c880046b4b1000861ce434000a,
  0x2e56c002c1e379c0154090b919000024803e37bcb000240260980004080004708002692eec0100500800b9b006760810c08042e301e1c8805c08001910bba50801c080006706403880200b2658012a1930a4001208000895762a080c0080003d05676083626af94c020e0222c0009008004cd0130e0805c0bd9e8005e08054e900044480125e1e0800420802ec1026d2480200ba02c02320800047afc4a080068fa3b4000ed683e800300f5ac800180bc5b800100801d9f0779e8800e0883cbd00004c80360809ca3003800803674a86c00e2044550007e492c5401440806e7b009594810808207a90010bc804478cd64004e08486f500017881aa051e74033a0814ed50000f0800c08061ff018048802a080003b0800067c8a96d00120800be9266940803c0800959084618803e0800269080035b01d97500040800eed001d3480200e548400180dac5400c4094c8c000e,
  0x8006ad007e248008067bec0046080011508002e3010c21002c0801ff3015088803a08569650000fc80e403c1a4015e1d407001cc697e1802a808001b7248df8800a0800aed068754800e0803cbf002b58804c080003b26d360804e080db5500062480b6080f38f000de8835a8c34f40006a2a078008202e25400081b06f400840803d33019dcc800a1a79d8001802314800200862041000208800c080395b050720803a244a64000e08001994f92d0807c94ff380002a04fec000a0804f0700078080120814b010002048078a5834c0090080035f08003770045e500308d7d04006802392c018c08016f71b4c0c81c215bf80029408154d3002b48801608003475c4954806c51e6f4001e0800191098aa8802c083576b0001c0802807c5f0000808026c902d22080463ba33c015008003df003e7c805a0810cd500018080240802add0574c8801408006b965ea30801208002ef01076c8010,
  0x82894b000564805c08000670911ec84a8097b54001802c58c0002080af4300785080de850a240006082a05f00027880700800f47005118802c09c79000060801b7f018b8c808408030fb0019fc800608010e7008fb080045b3b4800383a03280006234af400180da2540046638f1000023a5a34001cd910c4005a0803bb9000ba0802408002c5051b2880320fea940012083922d000470806006fdd000282d90c000b60805a7700dad4801e23eb28002a08031d500667c80d80482d4001805afd400be0825ec50005b88056080035f00be1c802808000c708000e30e8d7d0068883f6c017808c40c011c422e3400c608008050b6d2881801fcaa8013c08000670856b08036528c24001405951c02700812515003f748112080010f896a78805cce8520005e08008e10bc814801a023a1000280400e0000e06ca7c0004,
  0xd7d2c00220f427800b0080093500198880ea12661c00ba0825ea70003a0800601f304001c09aeaf900000c8048080582b00081c802479d22c0030333cfc0036092705d000018808012a5980034081d86f000150818608e92ab0000248020082e19b00005c80400801d890010ec802a0801051009e708032080dbeb0067ac802208003f10038e880f01277e805f40800d8700a080804a08003d726369c80820863b80048c495a8004247f5a400c8080189b0098e4803c0800757007774800a054588005c080611b000700801046962000500801ae30703c0800608ccec0010080025108002c5014c9500200bcfb40012080035f0073f0806408410d1000078806e080027701b83c800a07d988005c951a40001c088b811000078802c70b4f00036080238f0234ac8006080033585aa2881020800ffd3ea4b4800a2f352000080800e17041f5081d81fbde001b008000ad0e850081aa,
  0x8005d13afdd082fc08068ff001768802a2c6624000408000c12cf5448032080034702624880280800641363618807201b0b401e0502c2c000ca2d404003803fd040018080392f001294802e0800bb700f2d0808c2000007c4e5788030020f18004208026dd01a8648028c0426c01a0080c6cb000a3c80d201aea00136080135d0218f4800e080fd7b0014088064080050300d0b0806c08002090080888012080004708007bb03672d00146875cc0022080015d9f11e880860802273000b9c81f8b7ddd401f2080040f040768813e,
]

theorem S0 : RSFrame.seg 52065290000000 52065290997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001115511144455555145504145555555155555545514455155150554555451155455145514155505155455555545554555545554505155551145514555155514544555155155555555515545555555545554055514515155555554505555555514555554554554555555555554555555555155515545555555555555555555555555555555555555545555545554555555555555555555555555555555555555551554555555555555555555555155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555554555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065289991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065290000000 52065291000000 52065290997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001115511144455555145504145555555155555545514455155150554555451155455145514155505155455555545554555545554505155551145514555155514544555155155555555515545555555545554055514515155555554505555555514555554554554555555555554555555555155515545555555555555555555555555555555555555545555545554555555555555555555555555555555555555551554555555555555555555555155555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555554555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065290 * 1000000 ≤ n → n < 52065291 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065290000000 52065289991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065290 <= b) (hhi : b < 52065291) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065290 52065291 RSData.cov b hb hlo hhi
