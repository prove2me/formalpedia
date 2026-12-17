-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065323
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:54.837694+00:00
-- url     : https://prove2.me/submissions/b866b18c-2132-4a4e-a30d-197ac2d478dd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065323. Every even n in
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
  0x553f5c00322e55e001e002a3a001722802e4008c05f6cc000a080051b031fb0800e09230850000448040a475dc00d80802fe704227c805a0801e3d04b57080a43c9368013605f8a403ea080010f0190c8800e08011c50101a4801e081b98f001cf080940fd0f800bc080025f0c44f0800c08388a5000128801c0800eb9000f00800e08010c101af8c80641ede9c001e08001af1c896080e6085204002401b094001859df64003c080153d000bec80820ceca0010a32f9ec004003666c00080800ad90164d4802408001a30570ac801e36ca58000a08ab7c000e081af69000868801008015b5013668803e08012fd0091b480660803ed70017e0801008004a3088ec0808405cb9800bc08002f50056c0802447ba98006008006d929772880c60800a630244fc807eb211d0002803bb20001ecc94a4001808014750147cc80660cda281618,
  0x8029c3000570803c083cd910001f88066084f84d00003c80960802441076200804a08503410002a481440667b404d480845c002eb53ce0008a080675100069c800608000c10372c080960844de900024c8030080059f00351c800608008ad17abb8803c01b750001a08006411112bc80a8d39a0c005a08000531b1a088042322784001808023d5002c2c801030d7dc001e0966c5100001880740689800018080052f004850807c080035b391218811606133c02202ff70c002477f2a400080807c3101178c8048080149900ebb480a808020ef003cec806408d348100002483060f11a001e6026ae400ea0acd4000240800175080028101d7a900140806ebf000fb0801e080020b00946c8052049c5000320a61e400460802fdb03570080080800e5d02d25080180407c000482a2cf0005470cc48000c83d1f000d60f2d5400140728fc003608067850112908016,
  0x51ee8000c39ae900018ccd5600006056acc00500804b770290cc8046081c0550003488020080d021000148806a0801ea10017dc817c4060840054d2d52c000c083775700059c8006080521500041080b4884b18003c12f25000a008001df01581082be3d527c001a3ff100001008ee6000600800b9b00d020800808019990039b0800c0804fbb0200a8800a08029d5000834801e08002f9733bd880020b7603d000004801607e078000806f488003408017ff0129008036080c0f10002f481ce080230b01105883d40800b7b001810803a080094977f1cc804834dc1c0008080276b004dec802e0801885022b608074080010f8480c8800a080010108001b1035b750008026a1c00a2080037302e45080360805b6700095c804208ac0450000a0804e0800bb90b737481920dc5a0006409f498010465fef0001c0800397029d78804ad9a3a4003a01a8b0002c02e2f80004,
  0x1cb14c012c08072110032cc8018059f6c001e05c9f800e86ffe28000c08019ab110fa0801e0805f6300d9d4803009039e700003c801808006fd209a848056203348001e09ad5b100001480280800abd001c5c803c08001f70e4d2c80082632040046021ac8001408f7979000020804603e4fc003605adf8004e0800293022164806608003a903204080ce1bc89c03580803275083a3c809e08017f303fe98801008003d100c9a8800c0802c59000f00808408007bb11fb388006019bfc00b0155ffc00d608183b30017a0810a0800347008474807c0803f67047ae480200800a992361948162224ab000d01a6190006001d370007a3fbccc000c306bd400301686a4005408007d30024c481d208bb3b5000078805c080089f02e6008034080503500316880260800761004f34815406e904001e0e0d180038d344c800be8bce54023608000c11a7cb080f4,
  0x5915800c60b1b2400583ea6fc0030438ffc00540800d813a598482c408a246700003c805008000a708001990638bd004008014b100c534806e080077300c590811201bc3c0380080043f47ecdc804005c8d400500810337004dcc804c06090c01261f50a800ba080622100042c800601bdc8000805c12800400ac638002608012cd001e8c80300806791008194809c0849369000044800608484510001b88004162de0001a08000ad83f93c80e80800f4f03791480140833065000254800669f8f801a40800eed11d26081b408e3f803420803e090004448074085c3570000ac804056733c005c080052900472c801241ecf0002e080169f02412c805403ef04000e03d01000a6279f6c0020604e740018024f34002e0542b800660801aa7002244800c08025e1047d54813a0cdea0009a080027773a6c480b0ab4814015606806004aa,
  0xe69f8010e08023dd0084ac81aa04da6800f608000b305026c819c08b727b00002480120800fb3005cd0800805740000220214ec0012080010108004c103adb9004408018eb03515080540821ab7000788801c0800043132f9080085997200016080824300dd7c80120bfeb0002a08019fd07ecfc802c080004903319c8042082b9870006e0801c083356b000048804a0801d9503e95c8246348818058205338c018a1b60900014397fb8005e0816e9b0000fc801ac5e0a80022080b687002de4801e04e34800060815c190000cc808c5e8304001e0800c5f0fac88802a0805873000c94805a043030002808002336149a08030080b62f00048080480807f5b0002d0800c0801c4b198468801208025f900120c800e0809557001e68802805e818002c24887000340bfb08001805c628000608007793b9cdc80320800f7f0120e8805e0803d0d000d8c80380ff3d4003c080692900044c8036,
  0x27800008e088602100012c805c65db6c00061526e0002e05c00400360b5548006008121b10000d8804a0c28f400a60d39980062080039702de3c800603e638003c04b9d000220804a230005ac825a57dad800580800101080082301225901342c236000be08002bd00ea9c8030080167509f12c8050c04f24045a05601000ba0800277027d8c807402098c00060804465008a98807208442670000348010ca9c5c0026080026527c3e88090032d880006036814000c80ffd400360800971035eb8805e3cfa5c0054080952d002acc8048080092503840c8030080103d03531c803041e77c000208003cb02f8d08060080065b007250800c081538004608b38690000b4803075d9bc00b01cb8a4018c88a4dc01c66f889801be3b845400340859635000054801a74bc70001608005a70a73648026080143b0764388078,
  0x9f7e580042080430700217c8016080020b080060d01123900da081a95d001ed480d6080062f041f88807e08002bd03fd14803c0c10740020080013350986c80180818629000464804e13307800640800b2d087390801a02b43c01fe11746003522485d4000e0eef60001c24e20800180800d21031b18803004b948001a08069df00022c80de13b7a8000a08236f30000b48026100008307f588804c0801709015510808c08027c10047c8803c2e94e00360080061f213fa0801008006ad05844080260810cd500230c804c080772d0023ac800201bff8000a080075703258c80d2080279502ec208072535524000808024cd0035cc80160800af1003180806c083c2050001f8826c0802ce30004f0814a26d47c027c6a810c00164766e8006608087a900690c8042130bd80032098914002e08000710a1d7880ea02963400fc08016af1d4ad4807a124498000c080092b08d8f08018,
  0x812ce5000118801259710c0022080160908f1f0803805ad0000b8080006166cc3080aa0801471203c748100076dac01760801c1900cd3081c00a203000b63afb8c00060801b6b01841880f40800593003b7080083a0660005873c110005c080bdbb0066f881bc080ab9d0003808018082e0750001708022059ebc000c0a0d7c00420800287029e50800870e3e0005e01aa3c004808035c30008048056b3d238008e0801945000f2480660800a97173580810e0d65e405b2080065b009f00803808002b3039890801e16233400160802a6b07b048801e6ce09400142fd604009626b718005208000950d629c80261e2eb8006c0818f11000a70802251d8b40006056880002c02d06800780b26e800d213471c000608100c1002fd880ba0800be906f55c802408015650df0fc80ee08003e500ce70800c08000d308004a902fd79008008036cd0016e88018,
  0x8006cd0289bc8068080069d0077b48010200a24000616d50800da08001e723ca04801c075684000e530da0007c093d08018cd2e8b0014007d7b003a60879619000174803842a9840082080003d2c57d0800e0822af300052480820319b0000208047b100085c8022083346f0003a8801e083d0070000548030080056526a8dc802a085232b0002288036081209b000cfc80b40eebfc01b00800139030804805a0805ddd00375080260b7dc40018080157f001fac803008c0ffb000014801e02fe18006c08054710004a0802463e288004213cbbc001c080136d00b79c802a08021f500070881ee08001a5434a6480640800ce30517bc83503431440070080050b3a923c801a0844fcb0003708034058a28006eb88dac00c6080003d08000591d3da100640885e0b0000788062081180d0000d4802e0cb5f8003c04d040002c080049301fe3880220800be1001974801e08013d5001a888008,
  0x800257b0afd88018080001f08000650a111900960f49a40020985e14003c3bb2f40006080014b01277880942094c0000e080043f106a9c80288d867c000c08033a302706c800e080060701562080280801a2d027b70800e088b549000034801608017950022f8806c08000170efa30801208035bf05e7f480a8d360a4019a02a838041208003ad06cbc480540800acf275afc801e0801aa7061e0080500800b1101dea0829e08001614b2bbc803805300c003a08016f70381c080382000007ae4990804c08045ef038748800c062a600014080023b014a0880160800b511af09480084e49840048080353305726c80dc0800d8d0136ec80080800b93005cec801ec561f8007601feb4005c191c2c006c0347ec001c08001c100d17c80480807cdb000c6c804e094b9b7000018801459ac20004242b5b400880800bc30080ac801213282800200802e57011ff880942f8800029624aa2c0058,
  0x800905377d8c802a0803a1f02e34880e4080f4c3005d20803408d8e80012080003d12b7cc804e03df98001a080059305660c800608021e904ae48801e9e078c00ea08000c10152388010080073739c94881d0157018005a08018ad01602483d20f1430030c08152ef000f088016080055101337480382ccb6c000c02db6c00120806b410006e08016080a4ff0006b4801204be10000c5ebfd8004808000ef01216880060802903000dd4806201e1480082095b78b00002480865d3808008a03889c001605ddc8001e081c1450011048008086e435000064803c0e598401d40801ba700836c80180809c2f0020a4806422056c000608077b90003a8807e0808dc5007d4c80181085640002080c691004538807010ba6800a2a5dfec001289e92000240800371007248802a080058f0b168480f2080788b01642084e008ad9810000a0803c0801e4f0043a8800a02f2ec00c6,
  0x3d4a00008030b500084aceec8003a0405fc01440802eb10094bc808001ef8c002a2b97080006078d640016b8f380005c148b2800d80807d4d0007d880cc08013d90045808238bc2b90014c01f61800fc08263470009808058ab15f0001208000972d362480180dbc2400680804f85013e148004021ccc001ad021d0001e2a1364001805761c008e26deb8001804b918003c286140004808006a30031b080080894fe700002080160808c3b00c8648036402ca80086035bfc002a02b2c802fa97baf4003a0800061080023904c2c10068080020b1c8ad0804e0e12d4024026e11401722b76d0021608420cb00024c807458cb4400c4080011b2795dc804208002d702cb50800e123c04000a16a5200006061044004e0800aa902fa18802c61bce00010080055d5526008002,
  0x1a9f00064080004f08000670aad49015e73a7440082080001d23d7c88026080405d00262c801e080085300dc40802409d8d650000088018071af8000432c040007e1d46cc001e08062e9000b88845008007d304066880660eee54003c08158b1000c0c80267602e800300800883126da88016034a4c001e08003fd00e4f08074da0d28003604a71c01140db85c02800b15dc0054d745f40078317c1c002608002b32dd3908048080465d00056080ee6305c400c0080020902d7a480620800653037f00800c1bc78800240800dfd06512080060a4e54000406e994000c2c9cdc0020080065526ab14807803192400420803fdd000d4082d4080038b00b148807a080220f0d99c48136082f04b0000a88030080b52d00a878800808074890042b8807c080b1190006f080780800e9b0044a0802605ba840198081666d00292c81de086373d000138804a09f20c003a,
  0x9769c00a00800617003594809c08006fb0031d48126080de3d00012080de1946640002080201d10c46080280295b0001a0803ebd0083ec801608003ad884550803ebc656c002403fb140430100003b3c092481b20807d7501794880640800d792562608006080421f0021848032080083f09ddf080661ce9d4002a0802197013190800608036bb01daec80e40811fc900469c8082080085d11d9488032080285d0006c4804c153bc400560801c5503ccd080040805f350004f88026080094d0552148078a34924001608247ab0002a080ce0422fc00ea033eb0001c080241901e0d8808a080001735613c800c0541740042080474d013938802a080033d0437c480aa0800d1f004a60859a082853d0000bc806017cec400d00800a3d766d048024080084105d63c80620806b27001700802a093adc00580f1704000c08023ef0b4c84805a5001300018080177b01110080480800b110147308044c4dd28000c,
  0x2fbcbc0048080099b01a964801e0800a49070ff8803603e7e40006080fc430002d080c0080133700501080560805e750049b482d4081041b001c14806008001b100a58483ba01fc3800383d0778001602c5ec0020333db400940803599002454800e736aa80030654e68001682f0a400140764a40006080312700110880184bccb800a60803d7503a3a4802017d9a4012a08018e50016088210034de800f2081b0a1000b54803601d10800b408004630190c080120801e890765a4808a0f86d800120b6264000426c5bc002a0812323000a38800608005b301e6cc80320801fd3005488804eb4ffac01b0080266904d60c8210081933f0006dc81ecb8de04000403e2d4007208085a3001008800605e56c00082175a4000a0801e3d00466880020800829012e5480e21e03c0002008002395022808082085f91b0000fc800c080552701d2d480e0,
  0x476cd0015c080298f0207d8801e2f637c00180803229000e64801ed0d430001a080f48b0054ec8094093bc40006082261b000588804408000d3c14a20800a69fc84001e9558f0008c035d98008e10b32400381584ac0066080c6cd003ce0811a1a29dc00120a6468002a09d034004222ac90005204359c0006080399b037e00803234b9c401803289c403ea8cabf8047a02bcdc001c0f935400240801e2f005cc4800641ce6800320816b170009ec804050316c002408002cf20fea480084f721c0028080f5170023f4801823927400124221d8004ed33014000e0802fdb00391080160800fa102549480780800b3f32af0c801279f6b000806598700084080dcf9000778803c8bbe50008208001a30191348038305894004011e1ac0030354e7c002a08010c901624880ba,
  0xe1a8c0102759a50000e08025f70006948034080a331000ad48018081dab3000c0c802a080042700430880680812d19001cd88082731304008a29ebc001880801ba70037d080101a22f000e0055510000408016970487c8801e04fbfc00020800251080049300b8d9000c0802b690010d080160a311c009e081034f0022b8847413262001ba080015b0fe61c80da0801a6b001808804208053f502872c802208ab1f700003080440800a630057f88034021240002a027a44000e0e52b0020a20ee6400ca081ec7f0001c8801208008bf00a8fc801219b7e0001427efd8002e08009c7054834800608010e7231db0801208019510008c48002080010f1076d880120800443006994800a4089f0001e0800dcd05adec8014ac13ec00660838195000140807603fe4c0090080041b1b2e7480260272680064082183f0005a0803608003f102e4ac804208000ef04605082f608707c036a,
  0x165d6400a001dc04000208001330800287014021009465fce8017601ebfc0072491de8003c08011270024d080040802683083f5880ec0807f7900cd9080be080d945006e7c800c0800cb900927c8030080040908005e700a02d000c0800ae5002f948036081381f000fa8800e0c2824006a04732801aa07fbfc00e608083e7000208807216ddc400d808261b900024480ee0801faf004c98816e5dab0c000e0800427013be080ba15dd540024080020b683b8480123bd1000028171e1000aa0396940106295d1000c2052c540018080032b009adc80040e042400780e307c024e1cd398014a08005093760dc80647098fc001a0819f4f00233880103b86f80054080045d146070803208011ab001d0c803c0801ad700200c80e208001c9299490801a08000d3025c4c80d00800dc906690c838604ce50004e1d8a5c00044fa9940066a16c400006,
  0x23a20400860803e8100efc080ba23c57c01bc216f940294080ecf30002b483b80a32e0d00000c80422fd9d80012019d04001a0800a6104f7608004080a1fb000a38802408012fd1101f0803008024a10012308080080010f015b308030080738500527080044087f800260800e950196cc801208006a3004598800a092eb8700002480200821bd50001cc80dc0800b99005c1c825208000b5080023912bef901400800d8b03bd888058550e7800060801741063a44802008047e102266480040800fd1165bdc80120ea90000aa3f869c001208006bb00f898806656f24c0030361f6400a80c0e0c00cc08000ef0ea104851083401c001e08008f5006d48800c08002592ee50080040b1df800540697b0003603b6f4001208008c308e44080bc0f4e6802442652c000560926205000044802208000e5039f90800e08015d700fe6c804608003c728d7a88008080397d05a57880461b62dc0014,
  0xc188bc002408024b507b05c801209fc687000010800401bf48003c08003a9080047f0051f1002a081bdc100018c801208004b128a0e880420801ae30c93fc80480803a6d010af4804e081e911001368800c01c89000b608034a5009fa48094080011508004070212dd003c98565c000c080016717427c801401d284000c0800a2100a09c801e05cd1000600800a13cf5e908046080c179002b5c80de0801de1025128815e1cc694001608026dd0b196080c6270f0c06a20800a670f96f080080800ceb005680804c080fa3f003df880441ce46000300801723013100803008048a10004a0809a096a28100000c800808000fb00e09c805e0803d3700bbe0803699b46c00145d5d5c002a080128f3286d8809008002a105892880061dce64001c9d94c400720800f4d1df730803e03ddb4001808018370ecd2c802a080044300a4b0804607c704009e2b6e280022080e2c10002c480384a6d44005208023950c12f08102,
  0x8000b519d52c8006080b1310001e0803c08001bb45724880861d7c140030142ed400fa08003b9080041b00cb29017c080e7c50003d0802e0801b7f006b34800e08012d1002ba88030080990d0011f8800a080046335cfdc8008482cbc00185960a400460e1c1800e40287d0004a080002f080006729f4a50006075cb00036080458f000d0480460806689004cc8807e08095ad00f12c8126080004908003f114ec51001801d2800476080003517429c826a960c40004608015bb009aa48024080082906c6cc80e60808f1d00f52080120808333004d74810e06caa0001c080c0d3001068800e0800a8560ddd4804c08009f5097cd4804e0773b8000208ff9f7000014809a0801c4506cae0800e080341b0149a4802e0ba19800d8080157f02b818800e03238c0028947c34003c224514003c02d93c0060080015b080016f010be500a408014b11670cc863c38262400ac055cd4001208017770916e080960810ca9000c6c802c,
  0x800d87003afc83cc080142102fd0480060d7170002e0800e3b686afc801808013df00ce1c800c08abc4001e0803dc9008070804404e1b800f008091f1006e38818c166870007e09e0fc0210080096b06c1f48004d01994003c117d2c002030a04c000408006474c0a1c801a097238001c080013305520080120b1a440018115c2c0018080a04f00020480060800655ad3610804e08079ab00033c801212c0f001200800f07329c1080c8529f60002a0800b570155cc81ce725990001c0804f81000348806c080609d00042080ea49739401d60500200052080baaf00125480245b5b94001408039ef00b374805808003df01758c8002082050f0002f880224a8e6c005aa9b06000aa0804d33000c048024062b2400222184c0003208116f500100c824c344164035e0386880018082c5a50003d8803262d19c006a08012370650a0805a,
  0x6a933400340804d830007a480080800be13d048c803c08001df02df148082019a28000e2dffa4003603b3e0000c666c2800643b178000300800071080013d0a52a1005437c1580080080101f01c95880763c09cc01a6080012521cdc0839085e860002a0a3a2c03c0080013908bc34801c06d8cc001208009eb02e590800c3c60d80044ccb9b0002a0800e8721517c806c039f1c003c31a2cc000404aff4001207398000322b7594001c08486400300bc40c000e080022d064dc8804c01c290000208011f500ddcc8004080250704121481205ad6a40024143eec007a08031390021e880302b4c180016080398b00d3a4801e01c9800078081267f0000f080900800c31025fb08044163c480028586938005a0a5cfc001e0803fdd01c998802408022390326a0808403c9d800f0069d980212,
  0x80092f00b3888036080ce93000d7480a801f704001a08007c30e88988028045f7800840800025086790802a080385301bffc80080bbc4c004008010a51185548108082604700006c807208073c9001038808001a338056207fcd4011c080017b073d8c801c0dbeac001e0801bc50039a880480802a55011ce8809608002d7175bfc801a0eeb98002a083eca5000604805208002512d67e0805a3b8554003854283c00183f1b04001c0800dc9006dec80666eb488002a08061f1002c6481580205c4001e0800bcb00a3d8805408002f912272080580359d0000e084e60700004c804eaf067800c408052ab00edf0803808000110d0000801c0851a39000108819a0bbbec026208000f14f095080240800517083ef8800e088f7070000ac81660800013156c60820614368400a606a8a8014a082e7950006b48050024d6c0022080029532e3508068c01100000608020ab002674800c,
  0xc4098005c0888a7b0000b0806a0800a8b0a94ac80f26611f800240808923008f30804c1118e8008c080f2f90001a081300801997000fc0820a08006c50605f4806c0801163011e74801e0817bcf0005b8800206f0f4005e08023dd052128801a080068501192c803018feec00703a974c002c0641bc006a0806cf50016f88014080149f012d90800c08000fb0530f8809604ee140060906bfc00780803a1f000bfc802e0828ad10000c081220862f330001b4801c080f0e30017c48014a81cdc02227f688802ac2a1a8002b8080137b001850808408060ad0015b8800c092cfbf00001080120801567007594801c08000a3023e8c800c08002a518f72c800808231530000d4802e080033b0070508006080015d0a7cc4804a08000fb0291708088080650b001860800c080060d05a318807408148ff0003e080700803ebf03a980802a01ab140006125e20006608000b30dbf2480140950f8300001480040503dc0006,
  0x14dc6000320804633004f0480166da790005408125ad00037880b40800aa9004e00855e0800d550058748032080006108000ad06dde100c429a6180012080d355001ca48002047ad0000a0d79dc000810f864001e13d9b0008408032cf006ad8800603afac0012020e880006173294004698910000cc09bbc8002a080038f0dab74804884a2e4007e0929e802160808af5000684811008475d500018480040801777003a14803e080180700d4f8806c8a48e0002a3c600400160800283045d20808408086210009a883a8269e68002027fc98008408006c500cf40805808000b33b55908014080800f00d678803c6c41300084080083f022dc8809c080002b08001df300111005208787c004408019fd1528cc801c0844ccb000054802a080018d19cd288030080015d0e3fe8800c0802a8900780080320fd91c03f40801b6500bd3c80200948ec00422207900034,
  0x800125080033d02d90d002a08012c1095538800808000953a4038802a0800977001dec80a00361140020100004f1a4134809c080184903047c8250024c8400b608001cf050210806cb9b5b800960800175012d7c8022080004908000531fa50901da0808015004e3c801a086a6c90001c0800408068b1000c4880320814b0100019c802e1179180090083b4df000108801a080081525c4e4807c080153701932c801a0801fe10037588012cfc73c009c441bec002a2ec4f800ca05613c005a08015d700198081200279c000b60814033000ed485b2080007f0b10d080ae083055100004c800408020ef00942c804801a70c0002080ed5b001768801c1f7ac0000cd8e388001e08017f50bdf6c808c08001b100d0cc808a062d40001c31c1e80036c7e3b4005c0c0784000a05c7300026082f7c001c020bd40026080195100128080c0d3360001fc0801d630c0ac88018127008009c,
  0xc88bc00e008009fd3d52ec8006083358f000520802407fe680034080038f1c6d10803e670f4c006a038220000805d9b000061899f4007208002699dab60804001dbe000382d3c10002a08011d1002b8480b208243cd0001c882e835adf8016408007e1085ea0805e1534ec01aa039e100074080d4b100014881e4080011504ce6081f40800239009b08800608290930003ec8012561188001e0800f4f00523c808808000ad10f224801e080642b0008408018080004f162b10804e0293c4001808191dd00009c801a0800503073870802a17ab4400ee08037f7000d2081400800ad9277d608226080e789000384801808000bf684d8c803c080432700d80c806208001eb023288813e0848eed000064821a0800f4702fb6882ac080a37900102080560805d5b0014d480068b2398000a0493ec00ae030888003c080025f168300802c2f99a8001e21f02c00ca0d88e80036,
  0x8006110c5c00807e084b8400840800c910f98d4800a0800557076968801a0801093003704807c080146b003dbc80a801d574000201cb9801d40800139010cc08432100007f292abc834635781000440491d8003a114a14007a08013570042e080401af160000608065c5000e4c80200800a9f7f495480660800cbb0014d8800a01c86c001a080094d01450080a001a7c0002c080ed1f00092880228a0864007e0800167080026506dea90012280cd4000c0abeac00381df0740036850c7000300cb0f00028082119d001620801227036c00320800095049598800c0809eb300c7c0801008004cf0ba8a080600800313016f2081260458f4003e124e6804b40bcd30002c0814cf50000f880700802f290019c8806c81c1200248267c50014808004090a2a8080084d59d0004c0803ae1004de8800608284ad000c6c80205f79ec0060b01fd40010,
  0x2bda140016225d3800060802513005ba48020080c76300014c80160cbaf000540801159002d488048a42c98003c2aeb80001803e3d0002408690b3000078809607be1c003c0805d4f0113dc8012313d4000206847000016082af970000cc80d408032ad012814803c080009702a0d4803a08345bf0000c08038051f7000164300bc00021191e000824cd19c009601d67000320806e9f0025c4801e080023303c8f0804c829788010808016130016388008080179f005c08874808003fd0253688132080f5d100416480020801a3f001520802401d2a8000c4e0ac0001c0800ce53e5fc880380801c99002678805e1817c40006c95af000241fb91800360800fd9038814809e0324a0001e08020fb050a44803a08000ad0156308026080393d003644803c02891c0024080079fdafc44806409c1fd700000c8008487e64001c084d03b00003c804a,
  0x801867001194808608002ef0aed60809c096f94b00002880046c1aa0000605b7ac00ae4182480024080266f0264308014080038b022268801c080017508002a507c23100ae688a4c00020801e170617f080106355b0002a0800cf70d13dc8006098c7000381bff40004208001a300e68c80540800b6f08831c807e080013304adf8810808000ef08001e710a0a9007e08021e500bdc480760802b7b0269a0802401b31802362fd08c000a08000590800089032899023a08031c300693c82a0082f09b00033c80d8067af4005a1c07400042080392f0005f4804a0804b1300056880241599a00046083f6a7000114800e08060e901cee880722ed7bc002a08055d90008008046080022d08d684804a0810c69002a2080040800377010c6880060801d89003fcc806802274400300806d7b02038c8030080380500043c8066080115f05c03080180800bfb247dc0829808031c7005790803859f4a0045c585ae801d40b0fc00036,
  0x8006ad0701a48006080585b00de988022091fa400ba0435f000f608110f5003474806c08003550846cc80268d27a000fa9f225c00440208ac00402faa14000c080bee700033c805a368f28000e08020b10013dc80040c99cc00ce0801e1300bc78803c08012533b7f20802a4039cc0096080092b06df6080a806809004d2080655300cb948062b63ac800223365c400320800655d97c008030081460008e0800f4300fd8c80360816f6f002b088042080033d01785c8006a597680026080c70d0006348042c92888015c171e00001608008f5013c14800603a638004a08023bf00962c801c0803235009354804208099950088f880182cc238021e080025100616481200b96da5000004803004ed54007039e6ac002a08103cd0001388128cac948039001f078004601b9e4001256c868005a029964002c04e16c0010,
  0x800c6d003e7880b401a110004c094b231000018801a080e76b00040c8004081c6f700015c803e0800955003200826a03ece40022091176d0000488042b9f4b4005a0800053073e30806e0800eb901c6f480c008013933d034c80460800097183cd8803c0800257097950805495f47800ea107ea400fe9258c802c8032148015e08812e700001c805e0809cc10006f08018080044f01fda08066987c9c00263bf33800280807e35006198800c4eae600044175258002e78696c0018080f2230023c48092034dd8002a08002415f416481f2084726f000070807e0813ceb000e8c809003a16c000606c008000a080035f0190bc80420800e75122370804e08003fb007f5c8006080973900fe28801e043bb40024090ed7300003c8030086336d000144801a092f50024c0802e790040a8835829fb3802360dd62c008208000b3080038b037e79001208006559e2c74802a0801e9500f9008026,
  0x17569402c401afb4004c041d54002a610f0800300809f7d007728800608001b109972c802c24b824000421864c00300931d4001208f7435000018800e0db7fc000a080033d06c8e880381ee9f800040800241026130808c303238008a36928c000a03273000c8080019111cce0804e025f84009c02ee34005e03b430008402d258008601d60c00ba5f98a80034080068339f06080120663b4001e0801e4f10b3008036080047f40e15c802c086305f0000348010080023b0ce58c801e0800f4d005b20803c37b2b8000e1d7314028608000bf080051b019741009c080079f0110588044b7de800028818730000e0802773000d6c8010081e40700050480060803b71014a488036086fad9000174803c080011922c29c8018051f3c04d009746f500002c80280802c39001a9480540b993400200c9cd400520802b2701e4988050,
  0xf8f8400d208021f5000730815c0f5378011808008bd121d88803c205dd0000c08000a70f16f880140800b5700d570800a0515040062080018505ae0880040872b33000030807a08105cd000364802e0806ebf0003c0800c2d0978001e0b6034013e0802e010b6850802012259000524b9ce4004a35ab1800420800f4f0108ac84a217d810026c01b50800180639f80072069524000608065f300e7f880600279980120065698000c331c60001c157218000e04b2d4001c080007108000e304a4fd001208000b308000c70279f10014081960f0000988022083e5c00060c36d8003639254400260ba2c000403ae540003003f1e0004e080003d03b7548012080068503bfa081100801c19000a00803a111c6c000608002cf0397808024029dd80030081a07b0001c88056055c34019808045770065d4829e0809ba700024082d2,
  0x8049e700066c80ce02fc6000dc080062323e308800202cb6c00640800ed500a8cc8012080bbc9000258803e0c64cfb000004801608029e900525080148092e800d0722f28000216ca4400580803109001b2480d403484c01360d800000ae08008270046a48072d50e40003808d6c7f0000708042080803f00900480580806ee300e6ac833c45b67c0116084b89b000268800606659c00222cfb08002c1711d0006008095890003b081e40805615008478802626058400fc0850bb700011c80340b3f04006e124f4000f0d9dda000e2080006d08008f902b5fd0012080078b23b188802c01b9200034225378008611fb1c002a08002d700f2f88046071124002a0898f6b0000188048213738000608b1d6700003c820008009ad001cb4813c08006d9842f648054080a27d00050480e608002cf00ad3080060801e8f007574805e0800f43023b9880020800287008bfc82b8,
  0x8422e70003f4800605cfa8018a080cb350004bc8062039d40000c0803bd700a018805408025f900cb8080cc146218018c080116924f250804c087c189000048803c080079d10c440805062956000ee0808c810090fc80060800f951071a8802c0879c910000e080700809a91003f008114252588008c3046c0001c11719800540801cb705ec20803008047b1004380808a08000c508001d302427d01fa08037610008c8805e1a53bc0002080006d6598488012086545900003480186968e4002e08005930064f8835c081be350004f0824668d09400b808000d31c79648036051738004818000111ef0788032080006115b06c80040800f6b004644800e0800923002750802214460c00d20e1918003c080217d013710803e0a82240028082c2d50006fc8026080050b026f38800a08019ed007c1480840800e590168cc8042b751d800a2028ddc0066578778003294565c0010080083f72af748054,
  0x80043f0087308002081e1bb0000ac80640803d33038dcc801a08000df08001af026571001e4e1984000c05200c00120c1c280012080007f025ebc802415ab74008a080062324bdf88024bfb7f0001e0c98a40028080bb97001f8c803c085a9530002f480b4080048b08006bb0043a5000208006c5a30de080220807f4b007fd48014080be750091048004080028700999c802a082ed800980887ff1000038803c05377000c008003b904b71083d808003b30800755004c01007202aa8403cc0811cf50015dc8028080238300f0cc808659ff18004008018fd000b58801e0800fe935dc24807e08002ef036e10801804f5c000740800d0f00d23880a008079cd001db88024657a500056374a4c001e062f4800340803aa5015a80801208004cd081dbc8008080546b005d8c801608008ad001fe0800e03ead40082080298300270080f608077ad00623480c0080021d674f34813e0800aab155928803c08006fd002760842c01e2280092,
  0x803b89000494806608c487d00004081a8080c3d1000f9080900802ac5000930813e080159103ef94822808928e10000cc826a08001150964b082ca09bc3d300000c800e08b8c91000080800a080eb010000fc802c080083f12becc801e080068300dda88042059d4c005e0800185451ae8c0747fd1100070080013908002c501aa9100140d2a280052cadfac003820da04002a08010bb0ad0c080360429ac00400806857007e9c800e0b2da8000608000a3048a7c800c080006515755c8046080013d172fc88026081a6630001648004c5c214003801e584000602e918007e112894005416f4b400cc0802c0f0020ec80068e489000420af30c0018080546d00704c8036080c8a10087d080c408001c10098b88252080013905badc81da3d9470016803792002943da1d800e40c3690002a08001a302b0a480320800f070f5db8801205fbcc001e08009770b36c880780807669002d2880ac,
  0x80875b00123080b06f6f100168080165503b840805e03884401a00411440048603f740070080115f003d5c802a0da8800036084c8d100014480660800a610deaf880501d8f580048973a98001ead8864000aa02a3800060800d2d00750c80061b97500054080038f039048804a081146100040c801c17df540152085b74b0000f8800c02648000120800ffb005eac80be083e8bd000060818604a34c0264063024039809ff74009a0923e4500001880082105c800700801e0700a338801ed29ffc002408003772aa6d4802a0810dc5000f60809208ab6dd0000348016085026f0000f0800c0800985002c58801e6fdfd40026080038b0f0190807208004ff383c5c80426612c8002a080bbcf0022ac803008005cb21e5e4800c08011f5138fdc800608002a500a1b08054140ff8004609159c0056024d7000240823e57001048808a0630dc00b4,
  0x1784740030a170bc006008004a31013ec80d226b78003b85db970006e08cca1900008c8058080b26300134480720803581000660801a080082900493c80060801093001820801c0807883007d888102139fd4037e1b7ba80030267cd8001402ea2000240800cbb096148804c0815e390000c0803008043b50016e0808c1c15480088080568f001ae8800e080654d01a6848030080d7bd00017c8046c4c6b0000808001070284e0800a08007bb00ce4c803e0228d000366404cc002e08189c10025f8804408006bb080078d002d41007208000bf0a6f64804e08001a390b8c08244080004f08002331105090144042c90004a02e82c007e082750f0007a08018026e10001608005ab004344803c8b149c005c01fce4008a0805aa1000280802a08009770e9f9c8034080312d0007a48024080109d2d9c5481b20800b57015d5883000203a8008a2ce28c00460800cf70d19e8804802b938003c,
  0x524a000180800427bc53508024080063d01ae08800608000ef080011905595d003801af2c023e08002e32c59508054080691700d0f88006080005908001b742ff3d003201f708004e08044f90015448058080240b0b88e480d2082cec3000708815205309c016c86d17400661b2b20007208013c31054ec80027f9b58002a080025908002e3047d1d012408005770952148198372ffc010421899c00301efa64004008002bd0092ac801a08001c900cad080120804609010c6c80a2083158017a0852ec009c07846400c40800985d666a4801208045a300beb0809608a384003c0803127001bcc808686fb6000340800ce500148880ba080009d39b034807a081c2010001d080a817c8c000340800133080024b04d629006620000030800097c5211d00507216dc009a081101d00067880a4b2b77001b4413b980140cd3a7800baaf293400fa100003513c260800608000c71b2574803c082652b0000b4802c,
  0x821073000878800a036cfc000c084844b0002f48056100000d247fc080482301700016c32f0400080802467001a14801608001df00d938803808013af000c088052080074500b67c802a084f27900006080600800059080028d03a02100305ebe4000487c35300026529e2c00a6080051502512880f00a52b801ee080f40d0048a4809a080044f0c81a8820608017cb0036ec808a13abb80036080d1590007c48070080080f036f0c80620800d01505da880302c846801b6080631d0045f48174174f44000a06cb10001ecc45fc00a208040eb014d3080840979f470000188038026cc8000a3a0764003005d8ac004236e640005408379910000a8805a0a08b40032755c000028023c70004a08082df004d5c80ee3dfa40003c072858003008008e9ad3c8881d007ceb8015cc98e70002a08025cf01e3f48012033ab8000a0bcf340012,
  0x80092fb1fe78801004cab8001e082fa7d0006548018080047f258504804208026b300886880140802db5000550801808030c701a5c080b40cf38800280804fb7000858810aa4bbf40030080010d080025903f965007208001b1080026b01dc310114ac1f08013001f638003e080276d00f86c8036084ac0025e04069c00f602735800280802ed3000ac883ce05380c00b406606400240549340016080014b02c550807804c320000c98425800420803c0d000a8c803013cf4400665140c8007205a48c002c08da0c008208000c708002cf012b59005a026d3c001a054cb000120b7ee83000004803008105e90003348016080e1bb003b40804408011f50bb0a880580818dc900022880360800595024684830208000e508000e90499b901aa085d65900002c815a04bb10010a0812095000f14800a0253c8029c0a7390007c080c4010001c88002c61e44000608159970002a88048,
  0x800623005b348012080087100e03880040800b9b03a560801e035a9c00320802905005240803a08051f500095480a803ff8400020801e0b000d788048043f280012080141b000af4820a08001c908003fd00b831002e0801c99098ea4803208007b5004b508040457fb005600814e2d000cd080344ff7e8001a22636c00520802d1d0116708012148704003608005c9282060800c01c84800180800595019428800607616400140804ad500190480d6080008b080035b07d7790042080010d01c77c8014080035908005110069bd007e0801aab0ebe10800c08032f900be188048080048b038218806c302ed000ca0804541003f2481be08018c100b9008052031914000608399af00039080c20e7a3c0084086dac006c080295d0005ec8334081033700063c801e1beda8018808189a100053880280800b8d010db8801a26c3d4008a080ad6500152080043fcd68018608050ed0048b480600800eb70c144c8050089888100002c8042,
  0x3337cc0058080035500d554801e645a6800fe0acf240178080026900f2f4807a6af838008a0985c400160800095024f18805a5c7ccc000e080033500aa3880040a1010004a08cdd47000034804e49c280002208082c70061a4804e080001d08001c133c5a100625e0d44000a0803d73020f58803208012af0010cc805a20bf70001808000a708000c703c081006c0801feb000d2880e42e72a000780804b0d00929081ea080015b2c6b2c806c1adaa4003c03c3b4003e0801e0100aeb080540801777028b28801c08006074a661080442e4758009a99bd2400420800599004830850a080019108004a9022165004408071d100587c806416e18c00780815133000204801e0801a51029fa080728b7994003e084f223000340805453ae180036031edc002408003d700842c804c03138c000808012370078ec801208009852e0c4880120801d750030ec8028081c07900087c80780800b1b00219c8194,
  0x5701a000de080010d248aec803003489400040800101343914800c29993400260385e800660c1f0f9000004801c16a0c40198084653d00003c8026083e31b0000e880900800905345368800a0862e3900009c80da028ff0000a468ffc003e0800257051920804e085291500024480128e262000f6082f4410000f48324091be7f00004c82404eeb9c002e7b6ab0002a0800fbb2cbd7c80ba0801763000fa8804a0bcd3400460800f1751eb38802616d384000c02e4ec0078087e727000034808a080521900fc8080be6077dc002a081dad7000db0800c63e9b80042100008970b96c801e027948001408001c100a730808201b42c000208003a1030a28801cb134b00068bd9e20002208004195cd144809217dbd80028537588005a90f47400e00b5a3c044e3c81d8000c0357c0006e03e164002808000495d81548080,
  0x804f91000c4480ac02d2dc00f28bdb28006c080107b002060804c025278003211beac004c625a1c002408023e300120c81fe0429780648083c2fb0000d88014071210008e0301ec00120803775003d508020080c4f1000190800ab511fc002c6cbe64001e05ab7800900800b650018f880040800269108780806008009fd205a40806008002f9022800809c0818101000168800208008c300277c800a0800ac1027e10803207a5cc004e024770003a0808d85000ccc802008000e33f4fe4804808341d500023c8102419218000c164530003c085f1190002688010080096b00e5c880380800b890042e881c2080296f0008b480060394180106080a2af0012248020a4660c002e08005950096f080bc08001a5080028d01878900ac08003e502e2c0805a08007cd35af0c80360800dfd5cc460850a2061b4008a0aabf8003e0b973f9000004806c0802969004804803a0800089024db08008,
  0x8000b501d628804808032990438a8805c080092b005980805408787390000e88046934ee4003608108ad00312080382d5ab0001008013ed009930800e0800905019fac802a08003f500ece080300801d6307ca80839a080130724714c808c08184df000f648064080154300369c802602a0e000280802acd053010800c1a3718004808007e1001de880c856b74800100811fa50041b8802a4ca07c00080c4296900000480a212e5d0000c080056504160882d008004190093b8804c0800e87015d808188084481500037080660802681001984800c0808fe10028c480100586ec00180800d811ee94c80089d9cf400160801f9701e900801812b550000608010691349c48018c5087401083cdfa401dc080191b098ca48232080128f23df4880fc086cdaf0000308012080139304ceb480c2080a2d700afb88022454c2c000e082298b000568806c2244d0000408005990047e8807408001670901a0801e08055850013c48078,
  0x1ef7d0003a47b8cc0038098ee40054080078b5e9724802234a1000038054ad00316149c1c01e208008bd016c608136027c54001ec0ffa8004e080002f06cf54809c0801807032304801a0800d690352f0802a08038d7000efc80060800c91003530803c06195800be8067b402040a7bec000e02084800361ea444008e08039af00cb1080380800b6f1e578080181d401000460802e97001704817a11a810016427ae28002408069f700e140806403b05800180800fef030ac8802a03771c01e003986400620941f0011e449fc4003846a74400e408002d7018f5c802a01e4d800120c2764002a0acf300048226d60000c6ddc78001c08001b105661080020811e910007b480be07be7000140800ae5004b68809c0800aa96a4410848c02acc8001c0800a218f11e0803008001d30800209008ac1003c,
  0x806c7300087c803204f750006008001a50800443010551061e08035770167bc817811a33c00c2038740001c080229d052578803208091ed002bf4803001a66c002201dd0000620802eb7001c6480101477a4001e90d6e0005a3e1dbc002a0803ec3004038800208145f9002eb48060812794002a0a7bc00022086938b00014480080465f4001e08011a7013630803a0800a5740b474803c0823eeb000474800c115854000208000f100fe18806c0800305009e50828803df40028c3e560802780801a051e0238801c0800049046800806c0801367003a98801408124ab000500800a080068317d2348072080056586ee1880080263480150049948007807bad8000c080006b05b090803a07842c002a0805cbf0057a8808c024130005a080019106269c801c0801da500cf54801803098400a2080bb27000bd08068080015b9746c080161083e4005a080020b0686a080c8,
  0x80c1030032a08012396bac0074080230900168480e208001990110d08156a73a9c019a0a3f90007e0325ac016067a3f4001808004d5104d6c801e08098410030d8801a08002a100931c801208000e3010d50803408012530c8c5880980966380052080062300324c8078080058f015a74802603c8680082080195100113480383a184c004c080229102f664802408046c9001fa48018c9876c004208004fd7a11b080809a49b001740a3ef8000c08021130f4910801e080076d00370c83dc080000b18be7482a20807e730004e8810c080033b005e20801a786e6c0024071074001e084de5d000058801203a1e4002e078fd8000c01ee10007201f1ac004e5620b000fc0db8e8000e052e640010080078b06693c806e080004717fcc0803c382be80040718ae8002c0801051038930801c04f5d8014008018ad002eb8802aaf1c740028,
  0x803b53000480805c080758b0001e880100816ed70009d880c0080102100712880060a586400ec0800a97bad55c82a408000fb019a648102084256b0000d88032166a44005e080069d013cf8800643935c00861fffc000603b9800001e0859767000134802808300830001d4816e08307ab0000a8825e0801a870936fc80360802581000990807e081daf70000b480d408243a300007480300811b0d0000dc8012070268000c0e1f500040d2ccf000380805803002e40800a080024b00a08c8044166acc004c080009d08002950271d50044034b7c01061951c8006c25fe60031201e714001e7c17c0004a02152c000a0d7c88003e0800683556a6c800470626c002c298054001232f4380036100001751d94c80060802ac5042c20804e08017f501873c833a08018c10225f08026080679100115c800a0800e4b002d908008080006b02c060803608c33fb000044822e080016102f8d8801c,
  0x1ad60004808001c10109b0806008000b3492630c02408675f5000048822a081262b00011c81c8080611b00a88c800608030290006b8804608002f90b1d1480260806a750002c0804011c34000126e742c002007555c000a080063d02ff28806008047050036a8801a6d9504000408012b51a217c80500800107013694800a17956800420808a23003fb4806003609c000c1408bc00020800bcf001d18804603f6e4001838883c003c12c95400427eed00007808003a11ea0b0801e021ccc00d2035eb0005a08034450009e4803c21f32400260885735000088827c08003136718c080520807bef003b4c80c8080214100114480660801a7b03b3c0831203ecbc02dc081a6b300017c800c6a8b2c0042706df80040080099b24f258800604bc0c002a0800107080074b01a2990050080681700b7e880701ab8d80030080ad3f000d9880360236c40030080003d0ae0fc801e,
  0x800d2d005418825e08334b500008480321440e8005a08004c70cc99480124dd0b0001003e4f000742382880054226420004008018ad0017a080f23d6ab4001808000e30800377036f7d008ed12d100062080b23f0013e4801606ea00010ed8255c01c45728040352051408000c080036d0719a0803608066730080048078025104003ebb3d48001e0824b810000dc801e0800251055ff0803a0801faf0f798c8002080091d00e3a880540803d0301b470809c080095f025468808a08003df01330c80107c560c005a080012503d8f081b22e9d6c0244132e940158081f2bf000ee4804608023c50011888006055b24000e080074b0034c0800c080fc43000328802870ec7800140804bd90087d080043ff018003e470284000ab68fc8004e08296a1000414807e0800f6b15d500808608021730f96c48006080041b084c6880aec3655c059a080128f00fad8801c,
  0x383f34001808002c517757c80480811d4f00231c8038080817d0027ec806408000950506f4801e4a2860000e08016d9000f94803a08015bb097350803c6a3608002408026dd0008d08038d2c0200036080a7ed006f1c80c008003cb061364815c0806f83005b4c87a4080121d01fc04804008000470f59f4802a080116f46e7e080020800f0707fdfc80820803bd701aad8801a0800eb7067ab4804008ca840048084ab8100039c804a435ec000421955d4004208040b1002a0880180454b80028043ed8000e02fb04001611cb50000c08009710030a88006080d19900630c801e0801a35005f1080062bee1c0024786054006808084af0005ec80c40804dcf00756c81b2021c8004480eff10002a0803a13007674800c3066e400064cb5580008035df8002e080018d04f1f4804e01cd70002a082920f0001d4801e08019b10028e0803808df14b00005080840801ca501aed88010,
  0x6a3d4000608001cf0753188014080891b001fd08018080073706d0c0802a0ae2fc003608006fb003e00802a0aba04002208003f5aa5308801aac32bc00580800869704fac802046d5fc003008062fb000634801008045f7006f0c806e080071f633c6881a215f5c40006027d6803980aee919000008800a080aefd007644802c089a2d300001c809608001df03a5508268080010706420080ae4f1034000289e7e000720807a650093f480060804357005930803c08003a156e73880243272b0002a02ba74002a11de18007608035a10553a4804208001cd92d5b8801ac3c52c004c08005e72e386c8048437514004e0ec220003c080e615000168800e0b4754000a01fb78001e1db25400d823588401ac0800be100269c809c19243c004e0800de5009ee08304080049d004c08806e6818bc00069af5100004080d9390011e880c834bdd80022,
  0x19e18003807c898002e0812fa30035dc805a0808af50044588038095a6cf000028819202df7c00580892a0100003c802c11a95c04660801bd100267080803653500004026118003c05d45000660596c4001ec6952800240801c55017ca0801408031a900435880b40801795000eb0806408000ef00f8e88020bb67380034045ea0004e36582c00660801ddb027798808a080878f001fbc80de24a3c8006e061bc400060801a11001b808040694e00003008003d746d760801408020890024c8808208c56e9000054801208003cb019f5080c008009a3030270803008015c5004650805c5af0e8000c080050b002fe0801c0800f4f002598801a0e8e8c000408025b1000ad4805a08056e7027648805c0801ca300214080c6050fbc02bc08939eb000024801a9231b800b4080316d0004a0802808018d700e13081ec0a98a80186084124500003c8248080116f03cefc801c,
  0xa4b2e500000c80242a5d9c000608009ef00507080a8080909b0017408026082db1b000154800a0800101012a208044080078b05783880220802bf9001a1c806208018371d0650808493e9a80012b70e6c008e080293f0013c880305ded7800180800137199938801234d19c00d8085443700009c800c02dd5c005a2deda802ba1a68fc004608221a1000be8801e0804f070028bc82960805bfd000910820a08001a32e605481981bea2c00cc5a6fc4000a080040900b10081200802db5000540800292d8fc0004080963b00026480200806d2500067c80040800eed009a8c801a043fa8002808012290740b8801e01c494000c080795d0048b4801215c39000d40ec0a8008e8306c4007e0199b0005c0800b890222f880fc0805135001100824a3ad3c4009608022870012c080780804483050cd0800e080010102275c80280800805005f4c8092053d40001841d790001c,
  0x6c15f000080aa8400064080074b0042a8802408a25cf00009080a20800fb3001a0481860807e9b00bd60800232159c001ed02b20001608003374011fc801a880cc0008a080be790001c4801803a42c014a08002ef01acf881e0080050b0059a8806c02fb70005208279cb0000e4801a0803eff03471880d60800347bb734c803808015371341a4803408009a31e2bd4800808000c1035e4c805e0e75e801ec3f8c10024008001cf014910803019ad3000240200e800d210e7ec006209f8c0005202dd440038083a325000064800a080bfa100043880da03e77c00be0e1768000c08180af0000f0805c3fe4f80030080157d00b9c88046b0598c008c020ddc0148080008b02cacc80e608616090000b880c0060068002a229e74001c01a70c005c080399100243484b00c194c00781c2734002a0806c5f014170802408117a90048f88052,
  0xb8bff000480800c61082bc0800c24b4d8001208018f5000b1c80089aedf400660800ec32a28d88052528a440030080045d1286c481b00424a4001e0802fd10a59a8806cc5a57000082dffa00016093f59100000c815608031b108b5a8819a92e454005808199af0008f481640878e4002a03bb2801620bfac4001012d98c027808f8a2b00005c807808007cd02f1a480300800e750084bc809408040b100a4348006080f155000cf0808622d234002a2e13f0001c0800115080013d02e4590056097d69d00001c809a187008000c0677a000860bf7025000004805a41516000400803d79013aa0803208002a10b0a9480102764a4004e081b01100018080420801b310065ac812e1a2a2000b20801d630315fc813808271c90004ec80680800db727ce44810008004c700dee4826c2dfc94026e5b41780024080007108001614e4201001a08015410ad18c80a00a56db900000c801e,
  0xd7490000c8097210001c080010715bb088096100001308000716a21d5003c0812c1300246c805008003d103070480100800293029f1c802a0809985005280806e08011a51a49c4803408041210361a480380480ac000a10228800380808f650006e8802e13ca0400120224280024080876b00048080780fdfb0001408002870473688088574608006e086f4030000dc801c084301900006c802c0800c11013bc4802841495400240acd98500000c8018080ae050002ac804e081a2af000d98803e0800da3037e2c829a080d4a5000628829a0808cab005b6c812c0802abb000f5c831e08008f9005650803c0801e3d181c78800a080128f0a54d48006423d6800029736b40040080034739567c803ca2416400c208000df0800119016769007c08000b31e2700802a7d4054000608000250af320804eac00d400060841c410000488054081db250003908054054288001ed3e1bc002004fbbc001c273ad40012,
  0x8005add26ab080921db3fc0052080052f2cd3a8805c0918c1300001080ba080003b54cf7c81a809d428100000c811418efac001805190c0008082734f0003dc804c081a0c50002ac804808011d707b2dc8008080d84d00078480061684c000b80b3e50004a081770d0000bc869c1cb4e400b8019a04001e01d5f8003cab0de00002b16d7c003c7c3cc4000c068aa4001208003e59a6988802a081949900079c804e080008901a60880e80e5848001aa336b40054021a240076080555b00f5a08020080432502ce60804208001b7080033d008ce500a201f478000ab05fa4003c4cc7dc002a0805c470014e8804208050030012b4800c3e15ac006e7d99c0003a0800295079944800c04e264004a0801f1b0074608054730628078c08d5e0005808004253137d0800215188c003cbadcf400221070100060080009705aa508018,
  0x806209006fcc80fe08007c32cd4c0822c08096d30093a8800c1ddb1000120800b230237e480080f1dd400480811e1b000dfc80400800445006894804227fd08000c08071950003f0800c0b8638004e08032b3065a9c81101c5cc40004041c64000208004ff0047908070080551b01e390814c70176800a808084a901511883a8035e48005411f2d0003a080159b001be4801e4a11e00036080013308001f706c18d00620800f950083b0800a0801669085d948026022e700034547a2800380885fb70000f880a626b11c004a080a58b000c38805e01d24400f8080065b00382c80e802aaa4002a029f88007208001cf0d1e8c800613b378004a113c8c0040083617f00033c807e08015cd0f394880c8080179b00eff884380e2348006608ebbe300001480e8080136d1c7e8c8006084e553000360802408001c100cac8806208000d30123ec801c0800257080029301188d002619b1900010,
  0x1f4dc005c080236b02a57481663ed00000028995b40288080586d000cbc8070080501d0101c4802608002dd02a1c08018030a3000120800397004504802e08020ef0270f0801e0800c9d023ea480cc087a3ef0000fc805a0806c9b01c248803c08c9f07000030842e2149fc002801b804002a06e2b0002c0800c1100285880640800773007950803e09604fb000014800408001cd120bac80183907a4007a08006fdbc0c788016080099b006fe4806008001f7030d5c805460a584004e045a38001408000bf080016f017cf1003a08001df503514801a0801c73001fd8806408000591f2180803608012970213b480ba0efbe0000808007576b06b0816808008f50641c080120ae57400940f96cc00e60802beb028ee880540cd60000100800071039ae080780d0170003208091c1000364805a31fd7801fe0bf53a100000481cc62301c002a080015dd2e1f080120800c6106240c8036080152b0015608012,
  0x8004c705cb20801270f674001408003a900ac24801e7ca8e803d6080051b078474815611f040001434f2580024099a2f90000108040c9dd1000c8080030103a640801c080156501ba0880027d7eec002e0802cad00d218801e08028510074ac8002a94bd800460800c2f007e54800e080003b08b0408042080095f00aab4821408048e5005f4c825a0931b61000020803c0801ec100ad0880104bc558000c1d0610002a0802e070215dc8050080a2f7000824804c080009728a85c8314047674020a0800edb2319c880040d03200026081ad1300019480100ec034000c0800d2100a08c804e3d9a40007a080097139380c807201bb38006a08000250800167c1df7d00082d9c14002808003b300611480025de5d0002208037f10104ac80140801bbf0780748064494fdc00500808c5300df3c800408005b30071c4800ebe973801602469d80006208f14001408c611900006480a0,
  0x80181d13f140802a080101f0264e4807a2ac77800101b340800e031b688019c0804c73008fa0803008024df00900080020800b8d00e6a480c60800df3002ef0801c08001670a6d88802008043a5018338804808009ef07d7b8802e06a914000e08015cd2dcb30812014abb0016608001e702216481a6267458002408001a500b75080701c6dd0013e08002cf01c8e4808401a874004a080197900b528800a08003a1045294804a5f6e90003408007dbb334188032080006b1c729480480802c1704d9b480522a1f500102be89b400da080006708000d313cec9010c0804a4100342082d6138fcc003c0800089031dac807208005e7006b88800e026a64001e08040f9002c80802a0546a4020e0800293763b30800e15bfcc008a08002e708004a300a9a100120800e8f0082b4803c03ceec009408005a70070d480860801877001b7080e4030098003a0800d01009b1c80ae08b400700001880482829d80024,
  0x800223080031d010b45001605af18003201c40c00ba24a990006004d7d0006008000b30c733081546f565801340800455019840809c25c4a80024080e705002bc08018080006d0800115023651035808017e92176e082a00805aa302ef2080442089d8007008007510f9af8805008046d50041a880120801999008174809a08004bd017dc080300800089080010d312961002a080004308000950af02d003c080fe9300108c803634e2b800a208002a5005c94802018a88c001234328000d6080134900147c8008080086929e90480a2062080003c38fc7800dc0808131003a508006080c461000474802a080020b0800335017f11003e0c810af000004804e080b993007b0883180845035000298801e08003c7280dcc809a08004c1073c9880180d50a800da8076f401c00801387054a4481e20820b1f000190812c024dd800e408005270078708004355a2800240802065001b60802a05f7e4000c08093b3000234803c0260c4007e,
  0x13cff406c00804043001064805e39caf800060800823c613ec802408000710d646480260800b9b002f68802e0801543001c74805a0d486800900b15b80024694020003c080517100ac98801a129c8c0082095784100003080263ae46c001208002d70c5440800a7e48fc003c6870cc001208c43a5000030801a4a794c006a084aeb7000078803e87c6ec0046080000d18ae008050080051b006f20802808000d30ce970800c0800a130020b880540d2d500002ad753c001c3f1f44000e080016700ef48803c080025f080040901b281000a09ccb4006208715a300002880ca0452dc02d022f38c0348080fa25001b548030080357d039684803c01c7dc0008080aac900691c80340801d9904b30c8002080dc61001fd0807808055850005e0802448453800a6080351d02c7fc8032145aa800885b9cf8001202affc00b60800c6d053a988046100006b08000ad046e9d0014,
  0xcda2300148b5fce0001a0295340010080013308001f312f625005c09dc7c000c564854006a9f85f8006e1f7f0c002208000c108000df04705900088e6568004609cabc007809465c00060808b93000330801a080146f03c7cc8012081893d0000f8804e0800ffb35238480040800a971317cc80720801697068cd0801408035b7045f28822642afec0002080048100ad98868a0990dc001008006b90060cc800e12c0e8002208001bb0c90fc80140893a810000348036080c93d000430801210001a3017584802808013ff001c5c8008bbaa4c00160802bf9001a40806617bdac003008016f901ebf4804e08ae2800a2080017b07371c80305066ac000e0d929800340cab30009c080079f074748806273bb8400160e63e8004a08023ef0dfd44800a08036bb00c480800601feb4000c04c2540062082399f000118805a080009704935481860806fe3002fa880d2,
  0x80325d00090880609b4448012c0801021000e60802212a79400960808dd9000cf080f6089baa700003c8012080101f0011a080065069ac000811389c002408010910021ec80101263840030036ad40006080011907e7b08078061e00000cccb208001808005cf444a3881860800e8f007adc82060cda60006c080043f0221c88070080848b008928806c05cdf0007a0809fc100184480520923409000048804208026ef02f454801208066e3003ff08168081a5af001500803c0800ec313e2e8836604f47c000e2427e0000c0269480006032744004e087400b0000208006080217d0697f4804c08001af0dec24806208020b1007628840c0801b250020a08042d7553c00720800b1165d8288006045984006808085fd0057748024296044005208003f57d1750801a08849fb0000ac801e0805fc5004fc08036080e5a30053bc804e253a78005e18222c00261fb5500300,
  0x1f3e8800a898ae18001e20d9c4005408048310061dc802836990c001e080100f009ac880180801fbb003678800c08023ad000a50808a08754f3000144805c01ae3c006c0802f8102546c802e0800ce50634b080082b5bc000280802a83021ab08092930afc006a0805dd3002538859c0813d93000140801608015c1016f14809c08015bb0014ac8066073f50002a08012b506bfdc805c080103d003d1c80d806df24016608003df080046300b209000c10fb30000808302fb000760800a080411500de24801a0801517050188807602066400060e44e0001e1d8c2c005408009c7001ac4804408fd6d90000148090aa5b3400280a27a5300000c800e0804b1f0379b88006080b1d300055480180816b0d00032c800c08043cf014f8c801c0706bc00320462b8018c0800b6f0158208558a182700024139dd8000a046a9400060805b1f00c8588036080161909d074802c08008712029948066,
  0x800acf0230d080120800d2b60225c800c080156b09738c803008008590046ec804e08000e3080028d010d89003013c278000605109c0072080189b00e77880ae082c93300008482f0100001d75a21c8522081e6fd0008a880480800cb99274a88004081981f0004508062037c7c0028080160f0018cc8042088a28000c713b80003c080036d00e268802694e0d400ac080ad0500954c800c080010f080014b3157450014086744b00007c803008004495404fc803ac83cd0000202d5b40096dc32a0002208013ed18b82c8056080094d2ea8108064028b180156080062f0c7a048020041854004e087620002ea40d0c037408012af0147ec83004fe6c4002208fb07d00001880140801a350469f080401e53100018030d80006e0804e79015f34805a8e2af000423308cc0034080332b001b6c8014080191b0d811c802a080397d026c38803a01a9dc00cc593484003c11f43c0116,
  0x1444380044080c941000230807008051890003f0801a08000890ba83c80480d75dc00960829b310000a0800405bea8009208005090037b4827a01a1c0023408028d900439880180800e9b5b86a88006080011b080017523c0f5003287f59800160fc68401f8080da050007d4822e090840003206a1ec001208002a108003c7012ef9008e080064d003984804234eeb800aa25205c005a080521f034610802401bbd8003c029e1000100a9dd0006c080092b25cc38803208354730000948004080081509291c80428032c80038d0e428007208002a508002bd03b0fd01c6080334700a7b882ae02564c00100802e5b0038dc805a0850fad000198801a08089c300b554802a46cb1002e2228044017a4e14a80006058454002e080008b7e20708026080240500f5a4800c073dfc003c080047f004e34800a08022bd00654080f21007a4005208040eb000798805a024bf4005a,
  0x800c9500177c801e21d800002001f04000dc11b27800203019b80010c63df8002a0800aab1a7e1c80d4082ca670008ec803c08001af011084806a0800265026ee0800e0801e490104748006074078000a3d86e4041408086090023c4804208004cd3e6628807a0578b400120800a39001a60802e06891c00803ddfa4001008035650758ac8024082e6b100011480b00801f670014b4806c080568f0002a4800a0805dad000570801a08003d104f6548018146cbc000c0806c2b012d04801c038c7c002a053ef80116096df403a65c4c900012062b74000c0800959004dc4802a2355c00038080006505e330808a8526c4013206d9d8016203de2c012c08011d7002df4803604969000d889b4600010994e0000065ad764000c080bd1d002ab4800caf274400420800241030fc080300362a0002008000978a38608034,
  0x802f75003bf8808e0258cc001208040b10005b880380804ac30069688042080040700f6dc801e080429d00038880180800cf10664a88022396a8c00d41a8d1400360801b0504af50800c30a9580034111ff0003208000b3017bac8046bb70a0008444a6a80030baa8a800840806cf5004b90800822b9a000300800551035fc082d408003f500f288818c2094000366080094900416480903ecc1c004408057d301e9ac801e0861d0003c0807c37002d588030881be800220802c5900810c8008d47be4004609ebc8001e080715d001d3481c40800ed114870c80d208000e30aa090800a0b5b84000e180000d39a400802e0fab0c002cb08f84005e08fc703000030800808000a71e8980812c080035b1b4f18800403ada0010208006f7a1d1ec80560802cff019130811e2ae73c04f2080006d08001a502e7710008080010d08001cd017e41006046d080001c01ffc80006,
  0x417210007a01e2d400164c5b7000300b2dd00020119030002e08046f9000384808631f7f8037e08064db002e64852e1384d000124f80c4001608000470e256080381218d0003415d9380038083cd6f0001888018080267b009ed8801e0b348c00100e6a6c003c14aa44002c0800277a5ce0c801c082596100099c80cc0988ec001286bb78004e08002bd41f424801208005292ace588018613a8800020800071080026b065705000a080124717460080120241d400122777e800300800161071508801808015250176e8800c08548ed000030803808023d50055a08016084e41b00006c80140801c9900dc94801c0800851403e5480a2593e5001380802fdd01ede08144080035b0d37b8802a08012df2b5f8484ee4aa728004664e924002a08137d5001e4880960afee4000e01c78000cc2da048008208ce8c0042a1c460002c,
  0x4d9ff402fc081d98d0003a4827c35aa840022080df01001488802402a3000032080178d000c1c8096061c10006608009eb00335c803408005cf2c504480420835621000528803c16ddc0002a080087100342c805a2274d8000c0b29e00030080046900c9c08006080059515528c803c41d2ac006008003e511543480180b0d6c00c808000d3016c34801608000ef1f8ab08224054818001e43e994002a08195850000c880040497d0000e100001d1a260480400801f9d061a34800c7ec06c001e06bf40001a0527240012084ca5d0001288034080145902b200806e080085300844482ec08164ed00017484700800481005054802824a5e400b00800a9901cc3c8012020f68002208007b50116f4800808b02a300008c801210cc60002a050bcc0034080006102cf94803e0261b800420d4cec001208025cd062cc0804008014d5093fc0807e08082bd000a2c802a,
  0x8000e90147f4804c080bbf9000e04808603ce9000e8089cb690000c08044080013d0136b880fa02e404002a080096b0191d0808a08023330009848026080465d00f9b0800403a8780018080119b003d98803e08214190007e4802847697c001212aa88005043eed8004208001250465ec838a08040a9024b30822e19cd54006a88b00000e608058bd0095a480b4941f14003a89f7a8001408038dd0066708042080e3270001e4802a080403f000988803c11b660003a2f8404002a08000c50190c880aa01dc5400220800751002280802608099bf001294801c0457a4004e59cca0000208003c700484480220d7808003001f9680024080064d0800853002c710038080006d615e00806a080092f006a2c800e02be5000760ac3e2b00000c801e7708980024080022d00f420808408001e7586a888084022d1000122c202c004408028bb00e2848004d56fcc0030,
  0x805a1100040880a8438078001808008dd12a3f880c61b38640098270ee4003a022008013408009590059b0826e0800e87009ef4826008181d50029a4801c232c2c009003048c006e16298000100804c67010020802a080e6ef00021c802060aa9c000a04cf38008c08002e30f2ea0801ed0812400280b2ddc00120804c15000870800c9db82800ec080006504ed00805201a5a4001e080493700a32081340800935064a48808e041c94003e080585d001520802e382ac400060800161604458803804d288007c051a50001e24fdd4004ea5c1c800020801df9005d7c812608003a903179883c0b08f1800460800c770a6fbc80320800137090b3880a022b01800aac35d44004c08024050127448042235668002a678d8c000c080222b000a4480060dd310003e6703b40082080077301d49080300801c99001590803e,
  0x80510d00072880045238f000120804bcb00c06c800e01cdb0004608007cd002f7c80380800779005bf4800a08044d7021c00800c0801843016c08800608003ad004a64802008033a103175480040801d09037734805408207fd00009c801808000bf0e50d48066080085d5421f080d208002332d4adc8014080629500099481620800d2b2481e080520801b410b2584800c080bbc900020480c04805340012080007108000ef31d1010024080353300079880c00801b05001068802008f2d8015024686800520800071041d84808a080d6870002a0802a0e14740002080074508624880104c7e380186ae9d8c00b621ecb0031e08067450036dc809c13623400f4088693f000024800e08017a509bd68802a1815a4001c08011d70828548020b5b824007c080002b05c964802a08028df018060804408071e1002f18802409cc6390000108078127a2000041a6da800ec080067f002680809a080006b080028109c54d005a042c780018,
  0xb07bc004202d398005e01fddc001a8577f800780b015800120e72240066080033b00b9c88016080618b000f6c806008012d100b46c800e0642e0000c08035bf001808805e082508d00108c801a1eecf8001c08004093f7fe08024159b28005c08007b508c3208016080362300cfb4800601d59800cc080018d080029505b231000608005275a5cf4825a0800e5d0a48d083886df68000ec08024f5003fe880e8269e98013e6ee434000e0802c8700f74080120805b3d0024bc8012022678006608461cb00028480520530b8001a36e264001208e76790000708022b99d84004e019d70000e080173300393480220461d0005a1414a4007411cb5400361513e800463fc7d400740804681001114809a08011ef05d3c080f60849cb500015c81b83c4054016e080129700629880c04f7ee801b001fe58025208004fd0d912c8096,
  0x25b66400f606747800122b07a4001008062ff0042e480240810843001884809c0800125049ee4801279dd90003608010b10010d48042095fa0005a83832c0050080412100047c80d6082f1d3000720806e114adc003a0800b5d0080708018080774100b5208006080044f02de4c803e0889c2f00005880100800851016ed88128032138005860c82800b609995c00b408c49403b415f82c00e40df19c00de9d50e800b20b0ff4005c40fa5400ca0803c5300673880cc08068ef000db08018080033b00ffc08044080000d22b6b8801c148c80000236ffec003408023e302cd54800808c2825000014800402091c000e0800af105c3608046196ca40006368028010808004c7006af881940801cb7014ad0829208007ed005d0c811c022abc00605f797c0058491db4005002f2cc010008004e11ac1fc81ca08003fb165230802a,
  0x800e6b00da0c8012080bbcf0003688046080390100057c803c0801afb009354801e23407800600762a8001202712c000284e8c000281d1570003011853000da32030c005408081b30010ac80724750d0000a0811f4b0002648018568f2c002408002f9005acc807a083bbbb0005f081a20802543033d2c820c0c25729000004818c23237c001008003b90263c480360803ebf02667080d8087ba00032080079f009cec801ca17ce4001208004c10041a080440800a7b01467880a00bd40801082ecb48018c08018eb0041d0800c0801ebb0a5f78801e084d08900003c804e08000e9074d00803808b491300007080360ee8bc000428119c003c08005950080c480b034836400420803e6304b44081ae0819df900048c83021317e000060500b40012061310004808919070000a0807808032290005f080cc0801b9d0039288040966d6800681b32c80132,
  0x51be8400f0080003d0de1dc8006066dd8002e080116f0058ec8036103c2000741dc3f800120806e75007c0c807e080018d01c798805408e2349000010811e08b02c016e080012500f76881140800449a0eab08026080035fa2841c83400801f910336e48206020ee8007c055fe00024080013d3743b8801e080062f2b7cc4807427f5b400428246f0000c080521b0202188028080044311a3d88044081100009008007c90393e0800a03b00400500815e4700025c801802e6b400240677d40046087ebb30000a88026209e540012088ab5700011880460844f090001a4800e244cf0005e14d47400ba080060d095220811639f94401e00c9e65f00000480e808007370077f48018080042d021504803e5094e8004e2ca03400ba39cfc800e208000d31160ac804e08058c10121988042321f0c00ea080013701e7b08098080009d08005b303548100f4096b280146,
  0x2bc72800246148e0004e0adae4001a08004c7052e70801008264a900093080143a2d18002408332210008c0800c055c48004608079c900de0c80d201a7780098031e08029204163401b6080032909094882c6081d50d00067c8094161a2400cc084204003208cf98001c03c87000080801345000c408070080812f002760813808bd70000c1a6a18001a1711b4002a1f097000100801b91005d9080020807d9f014dd4800c89848c00780845f590000748078080832d001774805a080962f00080080700802e0005008002f91ef68080dc10a598016e0d6c2c0026080021d5eb3a080ba0e245c02fe08012b52c5fb081c2080003508001a551327d00621ff408000a71679c0038778fc400100a3584008c27be9c000c8a152c0052b423700018082b0730009c080540803c3500a518800c080236b0058808116,
  0x9e0280036080224f03bb448050082aea500016c802a08006531c2b18801e0800b2d00cb8481da08018670c7988801e080150500f6c480040259ec005052166c0060100001708000a75b4c3d0022081231f003270801807128000420801a35001a64817408056330157d48008080768b00040c867e0801307000d488082080c6cb0004ec80020804fdb01ac0080100800af3044d60801e9149dc006008015b509bcdc802c0c08ec002a0800751b0c548800408000bf0800295069ed100ae35496c00360801e2500814880120811617001c5c806caf2c84003c0800095080017b24663d000259beb00078080050b11c6008036080a76f000b3c801e8f59b800040e2f50008408016af023f2880f2086d6490000c481360801565000df881f408001bb00b8f0833c080227500ca588004080010f0540908014071a38000a1ada44000e080387102de7880be02c07c00960800335004770808c0801951001b888072080007f032e3c814a081ac35000200804c,
  0x803983002fd08018080263f04a3a08056170944002a080fe930011e0804808006fd00493084ea077e2c01be080147515b90080100b0460006c0800269008fb88014080011504672080521e58ec002608050ef000850801e096274003c5f7af4002e080570500e160800676026c0026080abd300351880600885177000158817e08797530001a4800c0228cc003202c7700100080133708a7b080020804b65000334801c430524004a080154300c98080120805989001b44803441bd7c004404487c000402c784006c080bd4100063c8030081d9530003fc819e080115900501080a408003fb08005810068a900242f156000ea0806779000914864c080060723d9e480668a37f8001a0800e8f018ff48088236db4001a3f4a300066080121f2f392c801264b7c00040080011503b6408044080ddc5001738800c5d2860000a0488f4008a019ff8001a08493f700011c802e,
  0x3b85ac00240341cc005e6b8f0800b6080232f000a1c8276080005908000b311a64100d0080041b013b6080fc081fe53000378801808040a900073880180e1dc8005058ead800f6080f7f100548c805e02a90000c808008e17997b0803c08cb6f500005880fa0ab21ab00000c807e08045bb00aae8809808002bd2212a880c006a4f800b2042fcc00e0080041b0092448082080303b051ff080180819331002100802a08020ef132c84802608178a30006a0800c08356ad000118803005f7b80024080d9250009a08076080060d01995c800c0801073080a24808603e6f0001e080134301666c802a9cd100015c08088d300bff8838e080033da77ef48038080869900136c801c1333bc003808007c30b115480a21a635000de0803a31000574803a08005090862e08036080cd57000aec803601cde80078092208000ec3268c00ac080ba4007e0802c4105fc5880aa0801087001f048070019ddc0012,
  0x800a634a25e0802a8f54a4004e0491b00076062934000c080013d0a7724802c0800d4f003f0481200800bfb00c194801042ce7c00aa08164030000e083e2506ed400560807771001970800a080103d00ab84802044a6c4000c019edc000c080973700070c804608006650060608080081bec90009a080a80800281477a70803404000800020ab64c00124d1580002e2f022c012208016f900256080042d62b8004e03fe1c00140800107015eb480040800a810150b4801e0800b6f001410809010eb10002c080010100e378824463369000f60800469005ff4800c080a529002bd4801e073230008c6527c800520543cc007a01bc2000e2028b540212080014b23ec188154080786d00087080123251ac00d29fc408000601fe54001a080392f001388801208dc8dd00001c800608004250055d880b2caa9940062095830002a,
  0x1d0fd8012a0b337c00d2080002b053040800e0801a35003e74877208001d38187c08176082561300019c801653863800120804c8d0003248008080099b0b219c800a02b7a0000c066f48003e0abc4c00280800371005fac8024081e9ef0010a4800208062ff001cd08012080079f00bcfc802808049b5027114802c08010f302953c808203a1a000144a59d800b80802ccb00bef8806e0813adb00092c8054085a10f000184800c19545400467685a0006c080007f08560880080800cb56d00d8802814fd48050a08000c50800641013ca500de569088028282d3940096cc39480008098f9800064055fc00ac0939c7500003c806808024f501e11c80120800ddb005800804c08085e10002e8800c080011b08001df02c7910008822a400006375b8c0046080958100310880184337b80032099e61d00001c80ba08004a91bdba0801846b6700004080076d007b188030080023955a1188014,
  0x818841001a108044080c8290016b8803c089fbd50000708034503478000e0809e5f00580482981e25a4003c0854a6100009c801a2616d000480800043193c00805a08002330a123480760251a000380801105377f908030228bf000a2080752500e8fc801c08151c3002a848006084e3790000d8802a2165c400086b5bbc003408cfdc002607b290001e0de16c001609f0d800de0398ac004e08116510000f0810e0829e7500029483e611b62800fa080017543a25c82a00c0c9c006e08007e1001f188036080044501cde48010080008306999c805c8f07440016080326b020958801e08012971a0664805001b074003a080092b5471e88002083abdf00059c806008000fb0e473c800a37a0a0000e08002e300ec248036080055dadc9a8809c081174f000b60801c0b332800601abe7800200693e8000c080042506f9708048086b0fb000100801e62a3440006,
  0x80016108002ef03d831000609a29c00620517a001e008000e91b01a080f0051140012c0801597000fb88174080006b0800101918b01009c1587b801bc08001bb16f5508028080001f0fc0008006080004f08000c765fcad00327db45000040801a2f106458801e081c6df001c448018080085f00296480480821b45000744804803e0dc001acbfa68000c08a3111000050807c08013f906a84880600800a390cf4688084bd2fd000de52e3b400360281280056080398302318c801e0ae5e004d808025430527d0807e0804d5100bb44803e075938007608168f10024cc80140807663000d3480fc0800841002be4800c08011ab0037e4808813851c00080809e8100a7a48114da8abc004601ddc000060810d53000384800c5fbbcc005042aa8c00103e82b4005408240ad0001148050027e8c0006270818009a0802029028f74801e03343800c008c238011c0910b3d0000208538,
  0x8179ed00009c801a1392b0002e08011a7004cd480e6026038001c1e5e5001d6ce1244052e1ee0f8017e0810da7000384804806a0ec00300afe240014082cf7b0007948022337ef00012080028361fc2c8026262b400012080015b2051e480364801d0006005aa90011a0805ae5018344800475c1ec003809b365b0000148016082405b00046880060773f4000c0556a4003c02475c004e0800b8d0020a0806e08184270002a480ba0800df352813081e0032a7000cc080136707ccd88252080463d008b0c80be57625800c60825ad10004ec801809471cd00000c8056021890007c1c30980078080120d0021d8801e123174001408003e502f30c80040802cff00405c80860804ce1002110801208002e70052948082312a68006e8c0a8c00e439d0e401300800c95574344806e02e9480010684378001a08082610003648022,
  0x1228180034080224f00591080780815ed1000b4080020889bb500002c801008005290441b4800c085aac008608722c3000068807c0cc3000018083b73d000150808408099470021a8802444b38003b00801e6d001460813c08001373f9648801221fd14007a080016721e170808a115cf400648e39bc000e485b18002a08010e700223c807c13f2fc00920232b800184b2d68001ea2f4b400344329fc001209364f500003080242ed478001e02cfac008608005b30036a080340800593538c98817c0852eaf0001408022080ed3d0037a4802c263aac00a0080006708001330561b500c2080050900856082b008000df080033b055c8101800805ea501f98080f80805fcf008770802e0829a0700042c805629c668007c08022030104d0817623072c016608021c100a758803011d918003e08023f9020a94805408059f500845c802208001c100def08014080013d080016701a169000408004ff0e5da0801e,
  0x802bbd001890801e04b60c001a08061c900050080180801ca5177bb0802e6fdbb4001e0802911001ba880a2080008b02a78c807e08005810a9068821e15852400040800d2d049d94833c08005e758e1bc80380802b6d04880c80d221cf98020403baa0000a0efba4001288eee80012950934006c0891d05000054801a08024d90009f880c444df9000320804fbb001d2481840dc0ec001a3d7db000040816ef50000d8800c0e4930008cac53c80018082ad49000998846e2b819c008e080030102cb50800c066108008c0800f4303d600804608011a10480248012675ed0002a08e164003208005f30188d8803a159d5c004e035148000e0df3ac006a083773b0000a8804a05b77400965dcc68001e08006fb00202c802a080022301827880120800c83002a34805a10001cf253f1080a651c744003803feec027c080194500f6048012,
  0xabc2e5000008806a0800bf500ee44804a11dc7000d208d603100002c802404b944009408025ab006d14808a080329901afb8819e08002c507893c81640804c99005974810c0ac62c00b608006fb01612080ae077194005a0a38565000010801c08015110415f8804808150df001908801e0801d39072b1c8032b76fb8001ec3ba940094272e44021e08009a9370108805a081f69100016480040802c590016d48038799bd400901b8edc003c595cb4003c080002f080008305c9b500ca631398005c01c1c000583840f000260388dc00280806b0f00033c80b608022db001d3881f208012d10502cc800a08035c3000450802a07dd8400b4080009704a574807a0803d370131e0817e080a0b700525c8224023f44001e080159b010b2080286698d0002a05aabc003c18c1ec004208049030003c080da278a5c01bc083415100031c800a01da00000808007bb13dcb08040,
  0xadb640006056ca80004034500000c603d98001a08001fd0670348048322aec003a100001d24bdf0802aa1469c006065ecd4006e081423d0004c0801e0807ef7002ac4804810000954b931c81060d033801a4213de001aa57977401c808001b146296c80800800191016cfc800613fd9000ae08007cf111db4801c080023948dadc80aa08001af031f8881380a4e28015608005e70084c4806a08000ef06a428802c08001df0078808012081be150013dc80f082054c002e0800a3d02df60800c0802467006c4880c0480348000208134bf001e1c802808001e7a6cf748050083256f0006dc805808001fd011cdc80da080141b19b3b0828208018d900122c8096259d0002ce85a8a4009008002410829bc803810e71c000c02a77c001c0804771012174803002ecbc005a152e50009c08001c9014688807e958ddc000c0801ab100789c8038083c3d3000044801e,
  0x6279000de080043f008e4482060800d0f001118800604177400900800d5500e17480527483f8000c080012503078080020ddee4001c699924011a08000430362d08092080b21500026c804608013d9003de08002293be4046608006df003b7081f40801d99022c8880101342f8001a080107b00e09c8106080299b0235f8800615c474004808001d317b59c80e4089d1a50000e4807a09cc7000e40800be101f53880900800089079d48804c043770001808032290009c080020cd3a1300000480422b86080034082f36b0001b08006080029300735c80e00804be5000aac801008118fd000624803669f678001211fc4c03480801f51018ccc8014d96b74004608001cd12c87080540801307049a2880620800e2701f1d4801c08447a700021c8048080288100342c83482cba940210080336b00f564800802c05400242c41fc0072080233301de30807c080013300f3a880207538180012,
  0x8005930258948048034ea400de29db0800340a4220004e033cb4001e0ba6d803b41a112001ce0b4bac002a08007f713fef0801e089a7ed000024804408141d90010fc802a0807f330002488010080775d013c6880080809faf008b188006080c14900023c807e2d0460003605a4dc007e08b309b000028815c0800029080009548974100a0100001137e18080c8083ed0d0000d0803c089531d0000388028080ae4d0049c8800e260894012a08002f9084fa88036a7901c00360800bdd0115e080660820bbd00012c80620989409000010802a08002ef627e24803c1bcc0400e4082560100079c80060807a270024b0807e10f234004e08072430003f880a008029c3004f088036480264007a08030df0344d8801c0456c00366536acc001430d81c002a1b5108007e07592c00482ef484003c0802d890010ac808e9c9b28002408018d91527f0801416ce98001c,
  0x8010b100736c805e18e3a0003803379000100800f0b0815d080180f08a000a40828b7d000068802408000470800337062691002e080548f00179480061181b8005c0806593000590801608008ad3845f4801ebb09f8003689793c004801b60c0072740e980018080416b001398801e0cbde4006073a34c001e0800259492c00804208019791330bc802634d590008201b114007e050c700270080009502211081a4bb57f8017408013f33548a0816a25ea84003010b31400120c31d8000c096f5000289e84a0000808190510000b08096081bb2d001754800c080325900a3ac804e080e819002bf080cc0aad23d000008801206d4d400340800c2f007d34802613e200001209d024009a084cc9100013882280ddc88016e0800aab08918480684b992c004e08005fb0069708010100003b1f79108002080346d04748c80460800e355f53208026,
  0x9f2a1900000c80320c6cb0003cd86308002404e230003c0801e170b20588090c1997800de08009d946459c80160801f6705ca90803cc1195800500800b4700f0e8802e13b0fc00200801e6d05c7c480340d1d0c01aa081a07d000180808c08001a5c792b8803c0800fd1008cb0816caeee38004891a0b8053a0803d7500b5d4800c080069d00306c803808033b9017674800c0801ba7141c4c800c080139102102c803c115844000608263330001b880a8562e9800160800115b7f354801e0800d3f64c9e0803208001013e8564800c080701f002dec8048080469d0089ec805a0cd120003008000e908003df06cb01006a08007453282e4802001d524005a082b04f000848805e110ed4000e08004a303d060805206c8f400020804b13000fe8805208018c70093cc80e63890d8029adacb04025208043e7017770801204f814007e06823000a2080123103d8ec816201d7880036,
  0x8000f10257fc811808261400b0080c917002e048040080dd6900165c805a0681d800c2087605100002c81680c09cf100000485fe2d715800301034e80018835de800080854d800340e26500008080048b020ec08028080384102f130801404194800940802965001fe080c20933bc001e2226a000040801c1301ad78806e08236d500052480289d7e1400060703e0000e1210fc00180294f401de68e6380072083dc3700008480080392d4001c0803c1101908c8008463fcc0036055c1000420801543013f7c801023c934006e08017950039508004080052f0365e8800c0811aef0000f0802008010f31633f0802808025bd02b440800208023c5012be480f40802a6d052f2c80ba08009250076e0822a173d1c0214681a8c01e00805ffb005a3c811a08006850062d08024d195f8005c6b4770006408003f50895f8804408003470246a08046,
  0x80013905e638808408014e3017be0806e04c9c40240116e9400482250940084080d2f100833c8010525c9c00ae08001b119c9b0802408000c50146b88086791b940012ce5988003c080235300fa4080d008009f78c40608030038dc000180802bfd00a17080bc3547d8006c03a7c003b8080016701eff0800808807070000408066080006d0206fc801c08003711440b4807e0800125012b40803c0801147001968803636cc3c001e080031d0c22208054080550d02a31880321ce254006a08007c3083ac0802a080015b0e6c9480de08001610616b080480800eb761416080120800cb562a7d4809608010a30689d0805c0800257979a688004051ed000f00574b0013808042910030c08054080dc61000d38800e114a1c005a0800abd0076b8800c0801871002530805408035a1037f5880060b872c000c0804d050002ec809608000bf080023906dc59001c0800053058980801e18f09c001e08006bb00c738800e,
  0x27a4c800060809031001ce4800a0800ed116cae8801e08000a703b3f4803608001c9027c30803c08178af000378802a13374c0036080077900a21880060800f4f007404803008002930216fc8002149d580046080019105742c8072080066530a7b88024080169f001950805a835824008008006ad1b647c802a03b99800a0118ed800020807dcb016a8480ac087968100006c803c0531cc0008145c7c00100802b27002e5c80420a5ae000ae08001df07f53c80d4082442100076c80a0029e8c00a20800c41011e38822208011f50094ec803e68ff3800520867db10001d4801e0800fd12227f88008587f7800a806b7c800280806601000e28844433edc0013e0856e330000fc802c24c734000c0a54cc00060800191080021d00c2d90036082fba900039480540830b400600b6c840010052b84004408023350049cc801002048400140a05a4004e08017c904532880a0,
  0x342a9c005e080800f0091688042080b3870021848014080089f0921bc80520800d2100274880b01160680090021cf800fc01ab00004c09a7b8003c080f0350017708002b02e4c00a608051cb0022e0807e0c525c004208001250230a0800c0800f5b1f15c8800604638c00b00262ac007239b9d8000a099b94900000c801a741d100090027490007808120d7003460832e080013911ed7c82b2080cbd1000120801a25ea1c000a15d788001a041fd400420802813002260801c08044a1008dd880c8ce40f80042081411100029c802804692c00680937b400040cf99c00120800d2d3cb6588032080bd17003764802a059d70000c042b18013e0800fad010c6c813c313a4c00420802f0900b340801e0808e8d0050048030080011502483480300801345001374809e5aeac8002a08006fb0210d484c80801c13005164815c080b0cb009a3c81aa,
  0x80103f00cc0480be0803b0302eea8803e081672f000adc804e7bd60000c408357970001c8804e0800c9d0028ec80f80800bfb001b4480c087bb7c005808013f918dddc8012080481d00b508801a081212100061c8040080269f01074c800e7534e80010080097777afa8804808006f70db768801e03d2fc005a1b208801700800071080007f0357f903a8085305d0000688270025a7800f44b7650005c080032b040838802e080028d00f8348066080015b0170d0800c080c8b70060a880380b42f800040803daf0248408096308a9c000602faa80048082c35f0001c8802608001f7ab5eb480540c3f9cd0000048018040db400060800c5b3d7a888010080018517a4f880a40800959008fe0801c08009c7001c08800c0804273000bd0801e0216b4000e080312d00083880dc1d6100000c410d4800300838d770000d880aabba494002a080024b00fe60809a080d9510006b4818e05cbd00340080124141fc108146,
  0x12403800500800af101aff8800a080868700086480320803c1703f920801002bbc000240800115329358802a56fba40038080065502dc8c80660800c89001a18818a11b5e40006088ffd7000078805a1228d4016801f0a4013ea7fa4802840cc8c000a80347b00028080044508aa20803e0803dbb0077e480060803bb9021aa88028022758001808b7b8700001880b4080007108000e51280110032068c74011a0804115018c28803a04e924009608115070004f8807e0b721c00208d1c4c0016080130700885080080805cd10020808054080184d0009f880c408000a708001b701fef1005a0800a9f01ec6c806c62cb74021c0800407178fec802a01f6080066052b9c006c0800095455c7c808c09d1fc00520a429800b40801d89024750843a080052f008b04814407d32400160802d1f00e718800230f134004808017b9001cc4801e080cd090001a88042022f240030,
  0x6ce988000e5022140016080beb70030c0801210a2a400a208003770108d8800c0261c00044076318003c01aa4000480edc700708029120021008010a3092680809408d8f73000018801808001510ec5f880384bcfb800068d2924007c08020b903890480ae08016d92aa038804e080016700d41c801e080058f004380800ec4c8ac0018233524000c08013f300215c801216db88001008003130117788012080b03f008a6c800606a5d80096080b70d0019a4801a08026ad0006f880101af298000c080084100789080020804771004dd480c40811ba900047482dc0800509024ad481160ada20003a1130f404760801a9301bbc0806c0800083020528800652b67c01360800b3f003db08096122394003c08000c5080047f01f8550044060934000608011a519b7288018be4c48001e0800fb500658480108a5f1c002408126490002c48006080022308002dd00a5790030,
  0x2114c009608000250b83a8809a0800e4b27a92c80e0082d4f9000bb481ea0806a7b0002a081460800ce3011ad4800a08002bd09c84080146868b8002e2c2fa400323b0fd8005e24e9ac0026085d2450000b0803a0805623000d5c802027b39c0052034368005608016cf035e94800412ee8c008654359800825dffe4005a080001d781380c10e0805f5d0002f48002068560001808074e7002cf0803608285ad0004648034251dcc000e0b59c000580804eb50058508002416d640010080013914a12c800c0f70140002080059316e7d0805a0e929c0042353ba8005e0804fff00437480ba0800b5d040128816a366e0c01fe0801ad51d199882fa9ac1fc00d208010a538708080460801bbf00390c8102cf939000b658bddc0018085afbb0001dc800a0801b65035f4080060800283005b44801a0800595304300802803d3b0003202fe040022,
  0x2806bc00140801f97000f448036080032b0827508366080163d0a843c8132046ee0030011a4a001b0080024b080061f006d010040080010108004a901fc810086080052922d0848010080254f04ebac8020772c0c000c09fdac0028089c2e10000fc8002080b705006688804006d6f8001808022ed001c68802a0869c8b00015c8006036498009e078fbc00040938a6f00000c802a080001108002e3107401000601b8640030080033b1a279480186dfd6400020800035084160802e7508dc004e08034af01dfb8800609d974001a38ff18002ad3ba54001c08029a1000bf4806c08023bf02e3448042b0f1c000ea03ce9400180ea69c000c04368c000619192800de080009d08001b70aebad00440265340012080824f0002b0812408001a500958880300469c802523db5f40122080a04f0001a081c00800355114ae0801408215cb0002088064080016f01ee10803e0801a6b0e97048030,
  0x5aa214004e2eb9e0001608110c5003b64804481ad6c002827d1ac00260803335000470802e08009fd817bfc80062ae47800082af89800166fdd94000805e9040010080d4b1007674801e1da5400060cfbe80006608005150052d480a80801de10013ec80a207b120003008004c7044340807805d39000440688480016080b23f0022ec848cc6dfec002408019cf01edd4802608015c10487f0802e08bb8404025a89d0002c031568008a0841fcf000074800c08000fb0e5d0c80042e8b4c002a08058ff001b308032048904001eb1c3d0001808ce02f0000208010c3f3c0000c0800427089118800c080049d0097b0804a08093b5004424800a084ef7100004880660800f430029048020415844000c033db40018060574002a086d47b000140804608005bf18324c8002080091d0fec3080fc01acf8000608133690011448004,
  0xa9fc80020426c88004898fbd8006a522264003e3eba98000c08007db008f808010080017b0b08e08042498c9c0036080011901e750804a096934005a05394801f21b7ed402740a35e5f00000c82e402cc740082080006d714cf0800e08001df0476a480300808e1500085c80180804ce7005c8c801009245a100003c80260801cf900d858800c080016f08002e300ad21005214d1a40006080085d006ed080600f30f0005a1c98fc00860ebe500052080068322e084800e080a5e3006e30818a0f93b400aa50fd68000a080138b07a28c8084199bb40026069b60008e48df14001e076098000816202800400893307000048806e0809fdf000cd4803a0b4bb803ec08003fb0b04d082880806fd3002480804605169c0042033d50000c1dda080068080026508002e700a5f9004061cde80002053c1402160804bb3000338804e,
  0xc74ac00320801ac9131528800a6f3c54001468635c001608008050077708014055658000c080065b0bc9b08018080031d2260c08054083fbcf000038800a080026902eadc803208152470031a0806a0a95e1100000c800c08001cf080021d092e150018080576d00f6e480147485d400306d259c001c08034c9007ddc802602fd68002e8347ec008a0800a99427ff880448c6900005e1eef34009208005bf0037a080c0081bcb3000f2080a208001df00dc2480ea06b038084403240000320800463034a54801e0816fc70000e080040801c8d002c5880180ad8980006080800b000f5480600800cb300225c803001c194001e082ef790000c0801209fc54000ca165d4006208001e75512c0802808081af001950800c08004a9051fa880241b4350001408070ed00a4a88034080067f00bb8080140213b8004e08020110026a4802a01a608003c085c2ed000190800422d0880018,
  0x80417b000390805a08092bf003dec817416b1d4001418b95400405d2fc400840802cff058f5c80080f4124001e060a28005467b370006a0806053004dc480923f7fe8007c507a20016401abb800c40815f530000f0803e31cdfc0012080543b00f0508034093528005c02347000460803e0f00053486c8080d069001b948058ac6dac00980a733c00480805171004c3c80461232b80012052cec001e08028c100dae8800e080014b0734fc800a080078b008bf880740801acf0346c0800a7f72a400c608075e50008a0800e0801591001844800c357464000a0800f470e7408801e99bba400900405b4000e08000250d9ba0800c080f8470001a8802805d648006008051df001158800205287c00282903dc008c0806467000e148010080035f08007bb004e6d015e08003059e71f0820402b62802b60558b400eca6c06c0394,
  0x7c25f400a40805345000f2c826201b708001240f23c001e625e1800500406b800660855ff90001c4800a0775c80086084b08900005c802a1ab558024c081a3f500076080b8ccce10000c0803983006378800e702d0c000a08000a30800119077569005013fce80016085374f00003c80906d7f640044080ce65003614800608001f7018e6880340800047032dc080180802e2d00b5b0802c0b4288300000880460800eed09c954803c0755ac00b60e14d80184026dc0001e0802ce101c7c4803608003a90ee60880380800d55009988813803d3880282080065b05a28c800a0800b5d03a620809208004b108005b30047e50052d8e20800120f20c4006eb8bb9803a80845643000188805a08004cf0aaa5c8018039d0c000a0372f0004802df00003c08079c9001ba880026b3e7c000a0313b00032271de40070080022300903c8006080007f080035f084c610048,
  0x8003b31374688064080007f08000d308aae1000c0807b4f000ca88012080a4ef00bfac805a0a6890003c0800065032358801e02f07c000608001758d75f0801818648000ae08026c3000d44800c08004e102747480320800445007f28807c057bd000c80801e170022a08334080263b00c438808c0820aa90006208018044a10004808011fb00b66080306fad80012002fbc0019c0800d3d02fef880480800b6500469880260801241000d54811a0800e35001e9880541857700016080d03300030c801e080002f080017f1264990068c0d5b800b22000003a0651c8096080118d0196c8802a08176e3000eac80140800c2f03349c805e1f1d900168318d8003ae0801a87014334800e0d3f48000abd842400260801a0300177880601b8218001e0803a3105335c802460749c0010080e2190002948008080064700416c809608056ad007ef8805208a3b4f0000b4823c10000e912539c8048080062f1ce07c8036d32df00016,
  0x8069d30164bc806c080120d0137cc801c02ef74002c08097f7000914810608399f100066081200804f91009960801408004cd020d88803c0801c8d1348c08034080052f04f4b8816e25263c018698da500480080032916eed0801a044d64004801f57c003001ae6c000c081698d0002e4801e08002ab04c888801c0802c9f004a40802008044a5002f80800a10fdc4003e08010210013d08084080047f029f38802208001c116cd7c802c08007ed0028fc806629bb800042028ec4010e081068b00032080280800061080017b1012b10026080002b08000b31c9e95002a0442f00018029840004c0802bbd00f8e880720806d4f000d74801406083c00041f3c8c003c01b024003e080069d004ba08058078c90002c080a1a500102880a25ca33400360802fe7001bb8804808097a5007468801c08009058108a08024180000b2296c8807422e6b003ac0333d8008c0de80000402c0280002c,
  0x97630900000c80140973e4002e0801b7f0516008036088d7eb00009c800208003770685f081000800e710044708008080019947f38080100d7160001eae03240162081205b00192082820800b8d0d193482069e6b10009c0800f4d003b788058080247d01e7c880200e654800100801181002328802008004d509c50880429b23e4002e0805e0d000af8804a080130701b424802208005b30238b08080080060700541080960f2c74002a64d410002e080268301041c800c0e6d84000e080004f074000807208059d1009dfc80c020000075e485480580802627011e14811a0800a6f0026e8809620565c017402601c038002a51401e00846f3f000214804625c338001802a4f800240801c330338a0800e08071ef0003f4804c3a0194002a3fc708000808001a5035d98805a0803cc70032d480042efe0c001408006a1c31a9c805a081410d0000b080a8080096b0406a0804604a40c0020,
  0x8003f51e733c803604f028003a08002e38b9b3c80260807525007a088040080efc3005d78822e059a0c0354080def100627c805607bd1800220b637c00569b9c68002a28fcdc002e08872230000d880421fae2c000872c37c00240fae64002e080074b00390080f00400e001040808c6f000968802804d478001a285e24002a08001df080048100df4100100bb560000c08030950147a8803e0805e9f0006bc8024080d0ff00320c8024dbe0540006b9d110000a0801c2b005b2c805a0801db3000e88809ebb4cec02d611d94000c408046a90016f8815e080011508001a5021cdd032a0809271003278805223f30400300800599007404801e080399102a648800e0800a6700766c80a80804a5701493c80e20901083000018800c067b60004e1808f4001a080080500b3508042306b14005201d5f8003864493800280892f800240800bb9005e20804e,
  0x800a3d0c6ad0802a0fb7bc009c0804c790396d4810c049614002008081c700c65c8040080041929ba64801e0800c074c9950804a08001d300d694809a069d080024688c20000608012c12442cc803008029d5001f8c801a229a800006069a84004c080011b017ebc80cc08031b1000b6480260a1528d00000880100e42e800246cde3000240236b80066026f94004808015050028bc810808003f5081e7c82a8093298300003482fe08003c7044d3082b801f86000140806cb3001a68800c08004fd104ce0805a07c21c0046080046900ed608026033964000a0813d330003c08014bf31c80084080595d01fd3080100228f0003808009a900b08080100801271024ea0802c0bdae8007808035e7024fe8801e15d58c003c0806d9900376c80402835b4003219b9800010a731600026080eacb0002b4804e0801a11000d48804e0800409080042500b1d5010605aa50024e,
  0x80194900baac803c1a459c00040804efb002e44806ca58cdc00a4085ed830000ac800a163ce0001e04659c000601ebb8002a02433c00140803a6d0006dc8042080094d003248804605519400360800f0700432080300369c00020061100005a080174100360480d80bd777100000482e897cc5400ac05e79400420803b59000c3080c008025f900c7508062080a3d5008ad480dc056004000806475c006a100000d7bcf90804a83cdac0010086c1c100011480240800827007e54803602ef9801800800a1f00289880c00800aed041028808008002a50091d88040088500d0000488024100002908000e307656100428e872c00721152780054632f7000080806c1900154080900491e0001e08005570057f4804e08239a50000688078059f78002808005cf049878800247599400544e6b2c004802ceac059a02b2680072080011b027b5c8072,
  0x8000670234c8801e1ebb7c0066836ad0000a44c2bc00680dfae4001c08011d7071e74800c942e0400300712a400ec0608b40018080440b0003f4807e03a44802e6581de402700805045002a9c80060800b6fb3cf4080084f67f00064089388010a01f8a4024c0c776c003408000f10121a4807208120f50001b08032085ed77000034808e08000950e1ff0801808008bd465fc080900a5de000060802a9700a47c801a08e4e00016083632f0001d480200842e4009c1660ac0018080028d404aa4803008002570800905006015000a0800065086b38808c0801505001700800c08001eb016fb880600447280258909f98005810000ef0ae9a88048054fd8004408011ab00c01080520800ac1002094805a0800239080028d018a390054080092b1ec4b081220975eef00001c8090041d94005e08014e7009ed0838008016db0e857081c6080ec290007d4800808461b700008c8030,
  0x86b55400902a747c0042081744f000198800e06a02401000816c63002cf4816445977c013c080032b44459480aa270f88039a08001c910404c813427cbbc0012199b680024023ce0001c08003df003cd880020805f630005cc802e74e6680026a6a44c0054080071fb9cce48042055f70002a08003972860548004080e161002664804a0865a00048080019900a0f0801218355c002e0800115012c9080182fee600074281e18000a080059f0083c4800e084726d000128804c7c8570000e01979c011208094e1003d50803c08023ad0a4598837208000df4f130482cc08002e30069dc829e125ac0006c080085f00211880560802a9d00065c804c080062f00650480084eabbc0006059c98003a0802615069e7c8042865b30002c0244b8001e080267b000e2c803008009f59f61f4804e0869247000200800a0800593069ffc80a407e95c0006,
  0x809f37006f84804a08001cf10fdc0806655b52c000c08046a900640480ac080908500096c84020800edb45c900806c080059500418880900800f590020e8822808004bd0c7ae8804a0808119006ed480240800b2302747c800a0803761000c48806201ed240024500aa4002abb6b880052184794032a042ab00014b3c8180012080a0db0004c4802803dbe4003e0800107094cb88042042c64005a08000a3024da08066080082139727c801e08043a9001388803608024410a417c80f018cdac00f018260c0076c2430000de086f4c90001d480741000047301d44c17201b55800d242e3ac0020080068304bc74801251ae50003c03e558007808000531ff2e8803c0802f110007308072080481301ff94801c43305c0024080063d9f44048032081a0cf000388806a01ce54005a08009fd07104080c81967f0001208ce54001208005ad005d98800c0802f8300e590806a,
  0x184e28002805da380012080ac5b0004a4801a08053fb000e508064048c18000e0810dc004208058ff0003b8801e0808b93005494800a64153800147492f000101706d00024080098f0072d8804808017231dc898802001a4b8002e29b4f400f2082ba7d000188801e026c84000c82eacc004c0b9d84003005370c0036040080018e05341c05e8081268900253c802a08493430002c0800408046010006d8803c080078b36f8408096080007108001a504f0a5006809cb7400ee0801a6b00994880e60801e2f030f348052095dced000018800c0800049080011b03b8e10006080064d00300c800e080b27b009e18800402d8d0007208074ab009bc48008083f1910005b4804e0822d6b0000e08004080422304a988807808003292f1ee880ba0e60f4007a053fc000460802ae30170ac80800a163c00b40dc6b400700801f6700137480c60800df30070e08002af42f40004,
  0x8002ef07e810808a90adac011a05f9880354080047f03d98082045fdb280002084586f000064800a6688200030080064982a400800e080003509359c80960d49c80012080017f171efc8036083313300006880240803c4f001ae0801c08000490800779036d9900682ee4280034090570000e062464003c0806c2b000f74801608000bf0b9eb08032650c840072164e580130133cc8014c1462700040b3e1d000083558200256271e24019a3aed0000f01f892000a26b4cbc000a039138003c095c70001208021d70363e4805a09b898000804af6800900803b0301d258801c082c8730004b0800808037df00a900802a083f653000064800c080463300b7748066080006504be488058041508038c080059300be0080b408001c100b018802a0800fe900740c801001a01c004203fae000ae08263f300020481a60740680360,
  0x80042d35d4f0801e02dc44003c0674bc00220801fe100817880385a8368004e061604002463fcbc0010707754011018b7140042479e00005408034af00353881e6038704050a81d588000405c9100042080203307fb3c800c20df3c006e027f38001c09c3c00032082ad1f0001ac804c081a10700072c803c10c4340026080388f02b400800a08002a51ad714801a0818775001b98805e13a28c002a09e5c8005a080363700b2bc803808175f9000c4480220800301046bc0801a0860143000154800a04dc88003608c92ff00006c808c0800e09016654805e079f0800201146f8008e2c4bf4000826695c0028065acc001e27aec00014245b58000a080f0bb0029f4806e08001010afe38803408003f5023ac080420d689c004a080f4c30004e880ca0804a8902b2fc827242c110005a0800f170045c48046,
  0x20134800060868e1f00021c815e080037711ff808238080009732e1d0866e03ac0c0006037f78001c1a48d00014025c180024272c80002e0800137080026b0142bd002a08016c30b5d70800c08059b10005e880920351ec000a80e0800020080044f833540800608000ef0800269023ffd002208228e300027080483407a00012037cec001208003a1239e98800e0825caf000754815a0f72d80020328988006008323c300017880be04401c000c0800959007404837208011a500225081200802fb30780f083840214f80008080cb030011d88010664d58001a1b1714004e4e3268000c080264b003610803a080098f457fbc801818e484003e08011a100c6b080c404e5e800123599ac001402cf2c001e12ae400010080026b01b1e080da5cff8c006605a1a00046080014b03d5b480320809ba1003df0801e08c572f00001c8130080474b0157748002,
  0x800053208bc080021c88bc003a2babc8001a080040901ada4806a08000c503e64080923bccfc00180806745000f44803a0803e0f04324880200800c0b001e58801808007370622d880060800e9501ae94806a320d480014080014b071200804007ea80000e08011a5089f14803c0802353003d34800c0a0d2b10000148004080102b13652480ce09817000e408165e5000c3880b40801b9110480081f6080079d00279c80440802159108ae485ec01a55c001804931400720805c7700036080da080005917e2c4807004434c003e0ec410001008019b1003ed0803055a970003c08000e9080032b018289003e0801d8703c17c8004080299b09ef1c8056080df690002f880120803085000584800c0da5fc003c16187c0096080025f2de3f8813e0822ce7000184805a1a3ea800160800b9903d7348002082a935000878801c080006b08000f10ee891000c080092f11d79880120801cf900155480260805cc9017c08800aad73240006,
  0x800125011058804801a8c800209426e8002e080162502be6c80180800b6f0013bc802408001f300bcac800c22d0ac004e027f60002a66828c0060080527301f1ac802408010c9003b7c80f00801433002ba480380800fa305e18c805221885000ec1ee938013c0803a1f01cec08404257758027c08001b755594080fc08002ab022da88046080180700524480a2080051525f068801408002c501ce5080100802267015c30800c078348002a6d427400020813dc90002c0801c0e7138002a08037a3016dc4803018a5cc001e0800853008208804444831000786dc360014828d970003e080092b47773c803408015430683c4808a1fc728004a080201b00086c803a021bd0009603c354016a0806bff0050b0806c08020330345c8804608013ed026724805c08055c9002dd483c488adcc005a080917b0001c8804813a718003c08020270bbcb080860806f8f00089c80b2,
  0x800ffd004800805a0801f0f16c35c820a08007e13e83f88486080957500068480060806ae701bd20806e080017b784d0c807208008e1010ba0801e7bd67c002a098b30004001ce90000e0a87ac00ac0da7cc002c40295c001e7d3bb8002e415be4009c080546b006f5480c66515e80018080134f003108801208051170043448026c2c72800c4080005908001330cc00100080801b73004450800602048c00062728480010066828000829e4780036250f7c002408011ef0030648022084fea30000908050226ed0001c0800cb50023288050080058f0098f88264037030006008054df0003d084080801aff00c26081201de5a00022497364001a01a8a80028080064100bf58802c08002dd1a0840804cd05468003e4743ac007008e061b000024801a080959b010aa8802a080739f0182a4800ab17dd00026080042d00ac84800a0800e95055bf0800c,
  0x31158001201d754003c083760300029480620899f370000b8800c080007f080047f06b6c100180b67700010080087100cd5080620801bf700faac80420800269080029300bdb9001008061930144d8803c080135d001d10800224ba74001c080567100102c800848427c00c406f02400e40801c5501e624802a75fba0002c0517a8004c5a333001340eb19801743832a0002e6e90c4020c08097b1000d9c84b6080177b029e0080160803f3b004974800c08001cf07905c8054aa532c007453d494001208082cf009118806469d8c00006077a8400606aa3dc001e08006f1009fa88024081fb7d0000f0803c0e896800088ec9280084083e1050000a0803c037d98012c8ca73000a008098bf0004b0801e5d3054001e0bf0b8002a08011c50213fc807a080026b063ad0807608014b1017dfc8044080c07f0007e480360802c9f073b108046082c9090008dc8012,
  0x83c1ff000114807808001df08002a5010c15000c08000f1080019109b61d0006080002f41dde08032081e6610011e4805412a7d4003c491aac018a08000c1034ae88078229a5800d801e1f80006080258101be7c80fc07acac00382f1e840040092b84500000c802401a2bc003e0818c97000410810208315c70000a480d8426c7c011201e2b801b802b178000402f8e0006e0c184450000048292030de0000e05540c004258f840001208107ef00034c807002b14c006e080003508000670c12a1001cc29328007a19452401420cb730015604b864006808e24b3000034805408003f100d39c80101072440006080068301dee080140836c230006988006098c2400461f0c20005403e3b8002608002510f2d3481cc080040701311c80060801a0307a86885ba08d072700005c803025d714001c0803b7100477c801408000712de63c8066080149f000d588028,
  0x85dff400021b1af8000a08008830d94ac802408053ef012924801406031400220800a85032c4080420818b5300171c801424b48c0036080082303d708824c3720d003f04608b0004201c504002e0a36b00020032330010e080016701d774803a08002a500ff00805a0800e952f097c802a08002f9935118809209a3cc01c203b750001e023e1c004808077cf00887c80b808795350000248026027638000a0805afd001134801e08100b70006a8801e5379cc00c00a4f040006080004309dad08012080033b0096e480ae0803497020f708012163dac006c08009f503d23c802c0ba814000c50a7c4001c04a64c008a080003d08002ef0bf29940181362480008080010f01dae8826a085084006408004693aefe4803e08001cd080021d09c1a1003c95e6a8017e530db402900804e67018394801802057c002e08004b1110d00803c0426a8002a,
  0x80024b009514802808003050800925004ddd001e027d38001e0800815027d74802608034130008e0801e8380dc003a2eca70000c080020979732880a82ff328000c02d390005c080130d196f58805879b9780050637118007041aa3803502fff6801966d353c001a080501d001e3880460285240036019710002071507000546b99a802b808a945900002880e40801ea116a39080100bf5b0001a0800f310059248012ad4098001e79de640004080013900b88c803008024c5000bf480200803e1d00448c80820802a8b00b370806c16465801560630fc00a212c018000608001af0800653015fcd006879039400420800a6f5d4148811a080543b000724844e08c49bd000018803008f3c2b000018804e0c50940062c40a0800160800a7502439c804408024df005fbc8070bcd414006e0d4738000c0800eb91f53d0808a08003ad0767b48118,
  0x3d11c008c4585e40018039afc00c4465744008c7ed27c031e10000610404d88060080eb85000658809c237e90006408d798000208127130000d4801c0813969003bc4803c0800a99008034800e270788001c0c99c0002a080089f00c08480d2d50eb8001eb8406405000250cc005e0800f470188708056b6569c00ba66eb30009a15ac2c00264b30d000b208007515a10a480326eaa78002a05dcc40006080031d06b1b88004080014b0639008012a3c53c003603fab00018080065500e1c0802a025a1c0102daf568021208089cf0049248078575a74000416104c00500800407056e3480ca02b5d8010a30c33405160814db3002e88801c6aa5e00036080d4dd0039248038080204702105c800a028b900020d29670001057645000067a3634005008f30f50000348078,
  0xd68fc003c5b72ec000608151db0003a88018080062b0028f880080800b7b18daf880165240c400062cbf20006008039cd008d60806808008c30f2950803c0809c4d004c588046080068307e1a4801e85eb10000c08043250044e88014028c3000340806f9d00082880968450f400480269dc003c25f2e4001808791a70000fc802abc15100020d19090016e0335b4016c0832e490003b4810e08059bd003d208096082446300006c8006031908001e0814ac1001c8c803e0803e2f01cb1080ee0804ce7000bdc80cc081503d002664838008113ef00086c80060801cb70008b080184277800036080fb4d000364800c0534ec007c06f78c002c08022bd00070c80100801e2500078c80420c06d8002412f0c001100800d8d2ec7e082c208006f13ec07c80200801421002bac8034080bd0d0001d4800807bcdc00a00810d3f0016bc80260801475062d9880048238f00012,
  0x5c31180072134e5c0006087075300007880a215b4b4000808000df0800287029aa5005208006df2c90d080b0080076d4e35b08196100b840116126848019208000c503a70c841e0800b650824b880140800fef007c70801e18df84010e08020a100e4c8811208072d70004d4809608000b51991e8800c029d90001416dcc8001c0801b91001830803c080267b0255d8803c0800be900a2608008080015d08c050804e08c924500002c80240800d030018d4805e7b22b000020604dc0066080591b0003a080660b8cfc00460aa74800ba422fac0026494578005403d8a0027455be28000e29a14c00220801247019878800202e7840016308c2800140e12c000fc0da9c8020429c840012607aa7c03660b68d80010080d4e7000348805a080018d1209e480360404b8000e02041c006ac55ed8001408274c90004f0803a,
  0x1cf8f4005854399c00200802273026ee4802208026ad031350801a855a34039608006f100637082222bb6ac00c63e19e00030086c3d3000140800437e73800c8080556f000f88800a11eac4001e032838001408021fb003c10804608000e501323c8050081bd1b00032c808818f9fc004808059e901e2dc8002a6c9600012147bcc011e080098f2b96808090080ddcf0022208014080614b028c4880708503c8000e554fb4002208008dd0263888002c7610c0082080028100f150805004f370008822ac400084080116914bcc880f2080127100487c808808002e3039d8c81ce08104ad000948803247ffbc026a1171f003ae22c604001c0807151007ddc802c181e9400361ff318000408b14990000308006080f8ef00219c80021c0700008a03dc4c0016080007f506040804402be98001e03cf7400040820831000e04804e,
  0x80184d174f6c809e08083ff002c50800c03a4a803d608005f301b84c805c0d65ac0028138a8c006e0801d890055d880220800a6788c134806689992800a852f75801e2080e4d300035c804e8eb15800222bd1b4003008007cd5474648044080132704c124802a0801cf9000b68803c08100f10007d0800a15d0ec004a0804451007b58807e6e684c00229a6068003c27b8b000264027cc0024080004912b5fc80281042740072080103d02d0d8808a080163900111c80028bc010004c080e8e1003768819a08038e100165481bc1a1ac40118409b0c029a08016db1e69d8805c080e3d1003f7081ae0800d55002ae4803c08011830015548066081066d000ab08038469f0000d808009fd001610801008006172f4630802002bf30001e05f83c001c5bece40086084bb0001e0800b6f0014e4801e08063770015c880243dabd0003408028610154688062,
  0x43c6b80010033c18005a29c8bc001a09e71d5000010801808006f7029f60806008005954b4be0809c080f3190020f8802a0802fdd0130e48010081e42500078c80f20d6150000a080746b000834801e7d8d4000d40802a4f0009c88016080176301ce3c804e22ed50008ac090cc013e08002a13d0d4082d0b8b8a00038038a50005863a8000030021de0001817085000ba0819cdb0000b480444370140042107950003c0800d870463b8807e12b61400701e4fd4008c080002b080006b0854b5002a0888700064d07e08016e0800b470042cc81da08005db014148800e083df0700034c801e08000e31a3f80805e080023b20751c801a0a48bab000010802e0800905006834800808020b10063d4806608006b904bdd8801e08001c90b0b9c800a08095bd00b358800e08008f92aef74804c0803a63002bec808c081a797001ccc801c08033eb062bbc812203e3c0001e091c7c001c,
  0xadb950002a05a084006208026b3002888804e080e43b0049fc805a0fdb38013e08005b30084ec8042246b18049815470800ea08102710044ec812c076d3c001802fa04001e149900002e023a6c00540800469005b44802a156a08002608032c902f3ec814a02c5e8002e07e984008a08572870003188030080008b07f96880180800295017bf8802608dc18d00002c8024080035b0057c480520802fc3002670800c08431810000a880960806cfd001cbc8030080033502fcc48018084062b000084800601f1d0003659c75400b42c62a4008a38a408002408001bb0b14808014080bb430070288024080ef0001c224b98006047da68000608029bf01fe0c81760800ce50100a0832408008411ec4e88100080238000ca80fc000020c43e4008208000c5012a08802a059f040014072e2c01320b24a8028e08000bf1150cc8012,
  0x8009ad07a480805e64a184000208029f303b6c08060080010dc46d008022080cb71000dbc804e26f3a0014608002ef0359d480041916c400920800185033d28807001a928004a06ba8c0030037d8c020e04dce800d408002513cf9b08106230dcc001208017b9079c208062b5463c0070187e3c000e08003d11610608088769710020c0807b17004d4882d0080290500b1288004080007f080015b03663100060800175061d1c80060800a67021f48808068ad880022080930b0002c4806208012b31dfc90812a080169f002dcc8002080001d08002ab1cc3490036080098500fdcc8064080a56d000234802402ac9c0014080015100c5e4815c04184c018a080007f8cd288800c080009d04c2308038080058102b52080940893055000018804205762400c2378fd0000c113ca8008208001f7168d5c80fc765c0c0012039be8000808093ef008a28802a08266f900042480460861745000078800c,
  0x8005c9005804805208001a31d6640803c0801b9d0081d880780800083027fd88068171ea80024080010f038540808409c1180024100001d2a5470800408006d96732d88104082345f0001a08012057e54008208011c5001ab8803e5afe4401007e873c0108dbafa4006c08009251df9ac80142f0224001c080223908568c80328127100202082e7b7000084845613b3600066080013307ef6c816808365f30001748068429a9c000c0950ec00360429700006078ab4008a04973000044d3da8002a094cbe700000c80420806187001b3080081e2ae0007e10cd14003c08000530cba6480305e7e540030119edc00045105ac006c9fd9ec006608006a3282480807e080020903690c809808021e5000bec804830aa3c00280802c2f02597481fa02b4800078088e6a900005080540801607001bb880cc080025f00c97081601b07b00008,
  0x9a2529000014800a08005bf5a27d8800e0f2d9400780690ac00220880e73000108800203d414005a0800ab50b18008018019d50020e08009071cc4c480c2080299b004af0813c0806f11017e08806c080012500dce0800e0831f2b00005c808a0804d8d03bbf080b408002e7004df880360832fed00048481d40809793000d64829410402c004e0809e23008b108012052fdc002808136f9002514803603aa10000c05fd18001208008c306944480669ee6380030080373f0097f8803e080279d0015ec80fa080041980fc88801e080a39f004134804e080005908000fb1162e10032081c265000b8c8184080000708003f5368185001804593c024208002331cb4408082080062b987d2c80140b767e100000480300818a750001f4802a0805f0901fd2080120957a40054648ac40022326d900014080188525ef0880280805d31000cd8809808038d7000c08819c25c95004a417f7780008080122b3a170880227a69c40038,
  0x800355060dcc809a080008323a060806e616a8c00700801e07002c64815c2a20dc040e08001e730561080260800ddb0733f4800408007c300b91c805093bdc400283c5afc00600805e73002874800e5ca6d00034080aee3007cf880e008002a50089d880a03b2b18019408070bb001120804e08037450038a48040080004f080014b04ebdd00069fd4b8000294be3c00666ab178009004db28000a17fb140048037bcc0062cfb0e0005a2a89a4006008009f701a8cc803c080037352dfbc805802262c00243b8c140506080015d0867b0810c0800edb004b188030031b78000e48106c001003f5ac005c18c4fc007e019ec801d805ae8801082a5f28001a0801bf7006a7c80120802659000dd08096080468d025b74808eae26580030c51ee80024033840000e0801d7b024b3c8018080058f00b65c801e679268004e,
  0x801d890210dc818a09414000140806785000748805a38abfc001008009eb00eea4803c7a76e40006084f8310000c0800808000471bdb70808208000b5080022d10bf9d006c03ec4c001e080103f00eda88032030df4000434b29400240802795000bf4805a08000590310b0802c08006cd00e7e8801008005cb3596e8802a080314b00194480022c64e0003a024774005c1c0e2c004c15a4dc002c080481d0091c4812a08e3725000030802008001b1019f30851c01fca8030017432801bc08000710800095080d81001cb9fce8000c182a30000e080057701d7dc801608009354222c8803c0efd30001216e69c004a850a18000a08000ad08001153590ad001a1207100004b3ce380024080009d05eda080780c64b0003e02d2bc0004080b1f5000f6c80ae0800a3d78b070801408000fb0a6238802e08152bf002b44801e01c47000ce40c7fc0022080089f025e30800e,
  0x87caf50000d080301c14d0009c021a58000608001bb08003b9030ff5012cae91ac008a08b5d39000040821c08008bf01d40880d008039fb055fc8801e0803c290003fc8068080d7b100014c8004482a6c001a85f4600046080015b00c99c801e01a5f800180809feb00a4e88024084509100006080b4082c3a50005b8801a04269400660806c550021b880b411e250052008002230104108006058b9c005408009f50904748068211a5c001e0800071080024b034271002a08003f51a1634805a0800a93093f5881f82387f800c408254d7000c308048cfe70000c0797b80001a1914dc0034080024b00b364801216404000260d0d6c002a08036f7077f6080121143f4008208001b7018108802c294da0002808088030009f0800c0f85680072080431f017de4801a0c32600082097eb4f00000c80ec04a2cc052208002a501c60081b60805e490081048016031968004a,
  0x387e04007e080167509715880621240ac004004d70c000832af64002203f6000038080f5b1001310802808000b308001c1018241003c0800035080044f057fa9002008446b9000248804c080287502c4308038080047f12178080c611b8dc01980805b1900060480341fca0400064f7d9000c0126330025806e0a000ea028d7c00ec1d908401b008ecc7b00003480dc34c6bc003e0f1ee000a008024cd026b208032370f4c005a0807673001aa880120801b9100f0bc804c08028670011ac800c08018c702547c800c080e807001b2480482c0cdc0024080074b0a8cb48062024a00005406f8080084085a500046898fec00500807e550001dc800408383f500006c805c038b9400040df5cc006e01f480003c08038b7001358801e0207ac03fa0b0e3800c8276b48004c0805d9500783080600198900038080597b004d808018,
  0x803cbf004adc802404748400561c39d00024080083f030a48807611d51c001a12026800040800a130525c08038080003b04e8f080d0080804b0002708006081bd51000d4480ce08050d500042880b8109c6800b608006230a837c802aab9bf8000a6759cc003202a320001c08029d500ba18805c08001370800611020831016e0b9c48100000483a8441184010823a49401ce08052130006b880460800de7004efc801e08007d3039d50807a080017502ca5c800a0318780014296d20002a0802da9006e2c800408007c300354c80020800e5d006f408094080016701345880360849b400c61c5660001e78cc24000c08011050042b48002080060784c0588046080397d000984803c02ff6400ce080202d0995488004131d600018080038f0336f0807e08016cf0590648248080d1d5006a1c828e136d0801f208003f12ef5f48138080317f00064c800a0800089442da0803c0851913000108802a,
  0x8000891664dc800c0218f4008008034f10080e480900800eb100d394802e287808023c0a618000520800b47002b8c802008009fd7d0dec8096080a39700025080103fb970003e08085a301472c803cbd2d2c006423b314008a0800955016f808012080727f0008c4803e958c60006c08006495eb0688018b459c8009c07946002ee080157f0010ac80ae0800b110e4c08801643cc8c003c080f2a7001df4801e08021dd0e37488026080067900ad2482321c4dd8003608030cb007524803c01c20c00546fae9c005c1352fc01727c521000ce04d7c4007208431630000d0805808003df009a808024b8ed38007a080153703be34801208005db05de608046419a6c0002067f7000160a596c004e08005fb01c9f884824b7bf4026a09af90005208040eb00159c80620818cc50000e8803a0800883074d2480300800685031dc480549ec31c00b4,
  0x201b00064082b7ad000918802ab02194001a02af80002a01ec3400960860cdd000200800a17ce5c0024190584003208001a30aed40808487eee8005e0802b8d0213fc8026081f21300011080be0801993000dbc808402d9fc0800035164004229ed38000c08044ab03a1b08064080c3bf000258800c0800ae7bdb3d08060083105d0006f0800c0866665000078801208077b9000594800c52bda400140237bc00180800de7001244801c080009567ecb4806c080062f79089c802c224ccc001e6e26a000d8042310016c0802e9d0038e88068039568000c0800f250d9df08040087a52d00003080140be748004c081244b000ff080620b7259f00000480660801c13034120824c274448016808042e30190d881600800607012b88821c0800011080003b433c81008a08005f3004a94803e0800095080036d0418710052080138101be9480200804e3700046c80180804807003e3c800a5fab58001e,
  0x66a3a4009830f5fc004849b8a400429277b800100bbc0800181d401800560801aad000fa4801e0801b0501a060818c4a1398005808016eb003e88800603ce64001a080037700f1b8808a08017a5007ba48004080df6700015c81dc080602f001ed481740622b4001c0a0404000201f36000480802a9d0027d08058080ace70005a08054080a2c50065e880081f3708001619386c0380080017b0800185035bc54034080818900f48c809e025fa8002a0835b21000404807605cc88003e068b9c00160800727002730801e08027530102e480180813c2100066c800e08013d9014d68806608025e1030adc8046800e50006c0800b0300ed7880140800a31004d50801c0803a790019c8806c4137c00048b1fb700002080279b0e2f9c801608007db002e808008035f50007807c580003c08055d9001588803a08000971dc0048096080000d08003df4e81a9011a080bb6d00042c8032,
  0x8baaab00003c824c08002a508003b30185f5002008012bf058bec80660278d8002e,
]

theorem S0 : RSFrame.seg 52065323000000 52065323997874 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414114500115515115144101555514114554544554555041155544115515154105545555455454554144545515415155155551505155555554155555155554555515555155555145554555555555555555545555145545555555155555555554555555555544555555155555545555555555554555555555155555555555555555555555555555555555515155555555555555555515555555555555555555555545555555555555555155555555555555555555555555555555555554555545555555555554555555555555555555555555155554555555555555555155555555555555555515555555555155555555555555545555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065322991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065323000000 52065324000000 52065323997874 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500414114500115515115144101555514114554544554555041155544115515154105545555455454554144545515415155155551505155555554155555155554555515555155555145554555555555555555545555145545555555155555555554555555555544555555155555545555555555554555555555155555555555555555555555555555555555515155555555555555555515555555555555555555555545555555555555555155555555555555555555555555555555555554555545555555555554555555555555555555555555155554555555555555555155555555555555555515555555555155555555555555545555555554555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065323 * 1000000 ≤ n → n < 52065324 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065323000000 52065322991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065323 <= b) (hhi : b < 52065324) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065323 52065324 RSData.cov b hb hlo hhi
