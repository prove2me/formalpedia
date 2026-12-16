-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065131
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:11.018311+00:00
-- url     : https://prove2.me/submissions/f22dbf8a-cf1c-47e7-96b6-5889d7955db5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065131. Every even n in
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
  0x8008bf69e6dc808608001b10800265011219001c081e1af001110802611b82c004e0805f3b00acb8800c080012501abd0800c03000801847f64d0001408022390011f88082085439b0000b4808430cc5400660803e3302b7d0808c080028108003df020e29002e01eb04000c088d79100002480060196c800140805d3d006df080600800709002450805e080042703819c8002180d300064041028000ecda5240054054fa4000a08019150008d087b8080033b006920802408019510667d881d82426b8002002d5d8001c66d8f0003e42727c0004080abd3000cfc802c4621040034080010140188c801a0ef7b8000c080cec9000160801c08794c9000078800808000c1080071f020459001e01d03c00060803c7100c9d0802208008a5002304800604b9c00008081eb00034183258006c08004ff002cd080420801bd71145dc80060810f19000420806e080c07d000764801808083b90006dc962e,
  0x14e8f8005a080065b015824812ac359a0005c080185526ddd880305ca488000c06095001600825b05001050831e08021c101287c802025b614006a2e64a0005c080044500d4088022081228d00018c802c08003df07a89480062320c0031008036e903a6208002833d4400280803401058df4800808035770188d48018080041b086d64801083bf8c002c0800b6f1672fc803c138eb400a802f15c003a080006d4a6628800e080121d0186bc8010080ede300024c80060802c93033870804e082bd5d0000fc802002002401448ab644003676b7c00070081bd7b000120802608003b9246ebc801c08010a5004344803c0800d550a698c803e591c28001249a9e400b408002f9006c5c80222f5428000e2e81e400460e09d000e00802acd000d1081360805afd00095480383c62a4023e08005d5002928808a0807f870088a4824e08001a501362881ae0299dc003c,
  0x80000d12a734805a080013966570080140800905013508801233313c002808000d308001fd04464d0072572e800038080019900f7d0805e05f43c004a080f2930002c083ac03a7880168080080f01477880c217072c00760802a13003318801808036530083e8816e3fe10c019a2157c8004e09a2bad00001c802808000a315c45c8002081ad800280800805ca8ca88054081836d000300800808001e703a490800608494bd0001c48070bc78ac005c1390dc001208000351437c8802a080bdcd000194802e029238006608001af48a31485fc55862c000664c7780010abca080078080346d019ea880680801723005e28800a0809a7500492c800c08000b353ecec802008004ff57715c806609afd000dc0456a801a4080004308001150880b1012026da50001408004cd37dcf880280817a370000a88042621c240020039634000c08cd63d00007c806401f3bc001a1a5300000c,
  0x8004810ea510801202e22400185bee34002057c214002408005e70178f480d202a710006c080690d0134a8840203169c006008001cf080028d06980d014a08016ed143480805e3932340012080248509e2e0806219819c001e0800359025120800c02e0e8000a082be6d00006c800c08098090007d4809608004270081f081080804681000420804802553000726d8b94007202188800180622680014080ae6b0006d0800ac3dddc008c036a84003407893c000e03734000720800287561df480304d0c7400840800c730e00d481321b0890007292cbe403ee08000471c1a3082d247d4fc00ae5d311000a80e0200007608003fd01f824800e035848001c080006735bd40803c08019ab0c40088024126000002c6d1d880010062f280002274a5c0054080244300122c8004080371b01d6ac804805238c0048,
  0x9cfcc0048080035f03057c80ba198a5000e03918d0000c100468016e080279b083c0c801611e0b000561673ec00163f5ef80012080988300078c801e08003ad1cfe78800c08000f16febe080480833d49000270807aaa98f400601ca0d40046032eb0001208ab1c00360798c0001e18c6fc008c11672c00de080045d020950803c4f2a480072075bec02c808009237c077c800c5b39a4056608004cd6cfb208040037da00048080017f0e41b080141c68f8007208000f10dde6c801e0c0028001223e9dc0016080002f18b59880720535740024080059901266c80e408008510043ec809208012230048e0800a165c0c000e62a310000c5238c800420800b570b818c80180c0445500000480820734a0000e080186704a714805a08009ad087ef0804009be50005001b3d0017ed46bbc0042,
  0x801c4500684080f20ffb0c01ae1dbb0000fe080158300325c81d808001f351ce9480e0080c6cd00016c80b4080220301db24805a0802ce1000a88800a0817ff90010bc803c89db9400543bb584002a5e6b90000c08000e3080039701f189004408000bf10c6108066080813b003b548034080118d00a3148060080267b001284805c16f8040006439f28004c08000c5080015d01920101520563e4002e0803ab7030300807208c80db00002481280800071028bc48162384c9801ea21506403a2a6221000240807c19005928801a04f58c000a0800679271fe080300a770000da2055bc002808000e5045bdc80080347440052080007f29290880500800ed1009bc88028080a7c9000258801209099c00140806db7016b4c80420800e57004078808a0809c3500016c800c08a87db00004c80240808cad00085c80a2080092300803080b4084bb4b000068808ecebf8c00ce085661b00005085160805ed90007ac8058,
  0x7cad800703fd848005a909e34000832c9a401560800c9105b07880c008010c9229648802e8a3d74003608044ab0057f0801e0804043004b6c803873526c00480c1f7b9000004836c080150b00190480101a4444000e113d80000411ff28001e01a6640084080543700bcdc803205ccf0001c275058005a18198c0062080014b080028d01996100409cfd200006b7a9bc00b4080e9a100012c80180800f0d0035dc84400734fc011a042aa800060800ceb016954808208018b902dbb880128dd1ac00b405d2f4002004b53c002808019c70285b480780856da900003c803001b6e4001a1e9d78002e030bc4001208015110a31b880ae080113943932c80421dde2800024dfbac00c00803469009c5c80b203813000500800b650181f0803608023bf00262c80180d43a4014a08002c51a948080700800ce5050be081b0,
  0x12446c000401e3e4001a0b7508000a02a054001218aaa0004808003710172b08042080049d0d0674806c19be9400020800a4902dcd080f4088a88028817065801f20800061080006502798500d4080374f006434806a0815d930022c8800208005a7002ef48090083398500004c800a021ba00018080cc2b00021080ba080384b00c6b480780802597000d4480e00800455008f3c811808005fb046434811a080138b21de78800808002650f39c88042080011900e4c480120999f13000010806c08032b307bfe881081af40800a808008bd6278f8825e06777400700800f592337b481080801a3f0042848062080100f007b5880240252800042353b7c006a080082196ecb8800208060df0040cc80160802795004b488006b0eb54001202bde8000c01ce30011a08001a508002a5020f3500200867d4100004c801cd948d4003c08193bd0017f4801a0801e1300515881c808247a3000a1882f20802b4b01ceb4803e,
  0x80015d23ff6480480800925074f34814a149df00510083b7bb00009080360804fa500069c8002c965c000063afcb4003a0800241b1b1c0805608018a70128148030088a14f0000748030270fc4001c0800b1b19539c80e005a7ac002e050400006e0850d9100016c80468981e8000608080bd0009548036196260003262eeac001e08000f11a3c80802a08059750079f4801e0807075001130807811a8000016082434001a08008ef002020802409ddc2b000008802e08000c508001eb0a493501680802abb0ccbdc81ee0b4a9000d81f9be002d054970002143e095800aa081359b00032c804c0802c350005048006080001f08003a114d7e100080cc5f00034d25838001eb8922400060853d250001e0804a0800c6100182c808204a9280054080396b007c20805a7d24dc002c129d4c005a1ad9a0002a081c83d000184820e0802f510004b0817c08003b30800427005ac90072,
  0x800e95006518800c0802419000fe0804e080b2130037b4801608023c5026b9880c8084d88000a0a261e900000c801e5c49a80060080023b0b92c8806808015c104ef08806c0856eb700023081da08087a9000ea485f4186d9c0046080052918fa08807808006a10075d880240803139022e9080380806ca1000280804e7a50cc005408005ad006ebc8016085be8f00015080360804625000b94800c0d5e1c00a20805b4b0003188008084cd1b000208809a08011d101326c805a0800d4f0049b0802408002f908f2c880080af559b000008800a343d9400180800097048bc4802ab323200008080422903c110802a0dff6400120801d9500564880120805e9f0010f480300820ee70001e480460b37d8002a08001cf00bf04800c05871c00020412d8002208032f302ff64802416e90c0044204584004c0800a6716eef48048080158309764480666fb5b000200625f00040080085f180270806008111d3000ed0816e,
  0xf0ce000a208003133d9b7c8036080008b08003ad022491001e08008e903f20c8040082bb5500006c816808ac7db000024803802c3cc003c08010b10b120c806a2fb1880294080038f2e02c0800808001a382fe5082800800a7b0030f0804a03e504001e6cee600070081ac0f001b00800e6a2724007e081888d000b4880120803ae10621f48046d06d28007403901001500530f000c40b4d98003c080214f03b3d0802c511a1800589063780062080f1b700017c804e028c7800421f1494002815ef94003817429c0016082604b00010880e6082be1900068c804808000e3043acc8024635bb4007cc7056c00c203fb68000408002874f599082e4082d011000338815006ce4801b408001b1080047f01e06102d00800209369b40808c0801c4b008498802208008c3035e14800c0800c77001a7c8048023004001a08001cd1310488016030084000ebcbac00024,
  0x8837fd0000a080c00804043000ee080105f35800036080096b00a7ac806e05abf8003a08003df5823848068080032ba1be1c8004d9ebf4008408019a30ac65c8036081d7890001f8802c20e46000a2036f74001e0800115554420803c089d8e9000028801e08fde4700001480522f020800de08252f70000fc825e23cc1002e40801e25000f2880587d57280054086c33500003080060866c4000e01da58002e04605c01a027a8740024069884002a9d2190001c0801b910023288062237a84002aa2a300002acc6dcc004e23627000ae03cddc007e11523800f40883609000030804e06dc8c001424ffac006408000c5041d9c800208005930e7d4080e40848cfd00041880160806cfd00059481d401e2dc001208000e301ba80804808016a9002f70803213175c003c0812c8f0001e48016082eb13000318803608834f7000024824e,
  0x2b43000660800ce301268c8106080033b1da4f8802408bbf00018505ec0008c3be8580010bc3bf8007885c4880026044c8400fc071c1400e8080010d030f3c808a080341b0874b08108081013b0019e080427b1d1c019a212e88004801fc5800160802f7d00117c801444b234002235850000240800cb9454428807e080044374e974803e9b33c0040e0957a4006c0fbf14001e08026c9033d708034080062b128568800c0800be909bb508012048fe4002014f24c009408002bd0de684803c080015d0bc55c8008080056500f92c801e080a3a9005240803c50c5e80034080076d00f960800254da9c0064098784000c0e6f34002c082dac1000484802840e06c008c080022301afe4804658deb0022a0363a4006a2bc1e8007e080030163771c804404ca74010e0800d2d20b01882bc0800b8d00e25081e8,
  0x801a7b003df4801612ca38000c082341d000ae080428b572c00960eb7d000c046251000121cd25c002a10987800129ab03c004e03b2f8003c41da80000c4f4868000e080a9c1007f7c80d21895780088070f0800120f221400c0080064109ab3c80c2762710009008005bf009530824008004cf84ce50803a08006650706148002d15898001c08004551f692080060e520c0020025ea4001e0809257001b08809a0342fc0036060708002003d1a80142080c9eb00186c80120c8cd0005006a310003008001c108003b30086310028080321d0432c0801e0801a0300b1cc800c04034400124677a800180800de7732708804208284ad000804802a08001b11b3b40806e0445fc007c080082386d744803808eddf9000014803a08008535ab23881e20f2b34026e77695800aa080099b08197c80e20500d00020,
  0x80013d00b22c802a080005310dcd080c80930b3d000020805e0800ab528677c800c081392d003ad4802c0800a7f0f6ebc8088080010d0837fc800e080045d357e9880180476d800041c6a70007802172000840803afd0014b8809e0801dd70032a480e40800b2308d34c80fa080030500e6a0821208032c900143c80b43923bc0442080138701fd10804e0805ebb0011f4800c78f4ec00360804b070003f08050a783d0003c0801b3703c32880580525780014182080003c0cb888002e08117a9000c9c80921c39d8000a060ccc000806ddfc007008000b31df544809632d94800900800241008e688002080a3db0003348090080013308007d30147f500a888097c006a079fb0002c89d56801a4124c30000c08003a904109880d2080a5c50016dc801c0800259007a64833e7cd720025808008f50262d0800c0800a630060e88058080050b00c228803809d2c4900000880160802a650053348014,
  0x76bb4402163da67802760828d09000164802e07b1e000909adac00090db0720017c080214f0074788042041d7c00400811395003c24802008000710244e4805a0800527003310801c02fa1800260365ec001608008f9002880814a08017a5007bcc8114080052900660c800e08030550013e8804608017cb0029ac804408c2c4d00001480461e598800f02de628000e08006fb01682c805408005cb026d5c803c0801c8b000b74800c080091d21c7e4803a080003d0ee92080d208004d510140c805608007610022d0805ebd6144024e0800f4f04f8b8805208000a3d1999480020814a6d002050808a0adcb4002a1b828801000c9228040a12b1bc0016145ea8004a175ff400546cbfcc002e08001d3087810807401f9b8000a03d34400085fc804001c14d5ac001408013c300229c81e0080006b0a85d481ba0804d9b004e90806208018d712401c8034,
  0xdc910017411c2d802440810f3f000180805c081b497000fb8825e0802aeb0ba9648172080035900f43880bc082d70100017080160805b490024cc809008011a7003ccc807208019b10d6f80801e1702d4000208093b50026c080580802dc701d4f0805c220c180004d887f0001e46d2440026ad4628001e17de440048036424005a0e7cc8000608fd1f3000014800a09f58800300800167080017b11b879002a0800f4f1b3fb480b6080654d0005388012318b8400a209ed200118023df003b607982c00823b748000ba0c371400240667d4008008039eb058d5c80ca04cfb00072af4dfc00061068c0005ac94254001e08008c3193050806e05d16c000608001fd438668804007ae08000610200c008c6ade340096080017b5329d880a0019c08001213faf4004a08007e11a4b6080600802d710011208006,
  0x802bfd001a28805c0800f31292c6080060800c2f1d63fc800c08018c704461480d0393ce400869737b002580804bb50024208036080147502c48c822c52a2d404b80cefbc001c08229510000b4808002143c0036069aa800c4081c8c10002408002024f7c005a03d568001c0e0bb000185e0c20004403c4d80046080933b00c51c8018080329f0051b480300800e570043d48204138ec4003208217810001d080b80800a1f001ce080564045240060080275500186480d20806c7700cc50800a08004cd002e7480080d9234000608004d5404aa085b8098930005208052930052ec80120800a85004518800813f718000a0801ab10a143c8018081a07d000f848018080068500b4fc801a165f500004080164f009528800207123c001c0807c0700129c80246aa10c0006611958005008001bb014b188052047f64002a08002e30ed3c080428f8be400e6,
  0x885fe500003c804a0800e6b565208807e41e2f4000a081e71f00016881b2081ba40648080003d08000a307b555002e0800017080010faa0ef9403c0bfbb0007ab7181c001807118c004668a5400012080444b011154803008000c101b774800802f374000a6aa5c8003c0825d390002a0800c6c9558000e19bfdc001208002a500d948801e0af2ec006a0802051001e48804808041cb0165a88014024b80000a0800029080027734cefd0054080060d00de84801e052d5800300804c330135a88024c254a0007203c984009e08034bb0260c0832408000df022c2880d00800f4d03c408833c696ae0000c080020b053cb8803808001b7010418801001bc1800121c530c00060800949025188802c08015910012d080a814b220009a080224f00098480300800de51340dc80f802d4c4000ca8b2640070304ac4004408007bb0a6894803a08042850293888002080ac5700160c8046,
  0x8012410016e08002083af6d00008c829208034af06aae8803608003fd27131481b00197f4002c08016ed001424802a6f8d80003692f33c0010236e140002080069d003e9080120801a4d055dfc804808044170005fc80520804229008dd880da6532c4003a080002b40c7708066095a0c006e0800bb730e398806601bfdc004c025c74007208033d3043980838a09fbdc002cc8cd5c00cc02e60403a60806ceb002af0804e055a6400080839e6900059c800c080640901c0ac80940e09dc007408169b1001f9c803a698658006e377fec001008013450051fc80980803481002044800438583c00540801231004a34800608002770fcc0080060808ad100065480a80800905016e248002080018d02422080400812e87000120800e0801871001844800408074dd0027cc8002033f88002408005f3237350801e0805855014adc80ae1cad28002e035a8400a808011ef0028748048,
  0xb9ac800120800b5d00835c8018ae6c5c002e54b86800600bc47802ca080cc89007104800e14bf2804f208011d110adbc80ca24e190004ec0650400b0c55f4c00240cac4c004e0803b8900e4d08054080006d08002591b87e900124645c400300d6f0c00040800943005994807e080014b340c808054053628002008003016a6958801c08088910029a0800c083796d0001088042081be2d000294801408cd32b00001480400894ca3000024800e082846300020080220a4214006e0807d63001a20810c0373980014080f7a5001d60803408008dd8b6968800c03d9e000142df5680012b400ac008a0bdec0001c080405d00571880020802089095ac4800c08000bf03a6dc807e0800c0b008230846c080035501060880085586b8004008008150986888024080a9b1000840804a722d14003408195d100009c80b0958e2c00dc08004d5011db480900800c2f00efdc8036,
  0x806fb5000368802808000c103a6c8806e08039bb00166480720804207028138801e080c28f00410c807808006b9a0978c80660800ceb007030801608637c100006c8048080009728a5d4801a08002595b1c60802810b7b00008b9ea00001608003c70122dc800805d4240004080574701a37c802008026c900269c802208b3093000018805408dba7f000030803815fb60003c229ee8002a124a6c01b60803a31000a48801e08140570001ac807c0800a8b05868c8006082b2f7000198800e0dff4c0016d2e4600258082d4cf000210808a08119a700051c80a80800ce5008fac80ae0802419049650834248f96c001421d63c001e08587bf000058801e8a2e0400060428c0004608028d50103a4803209d025b00001080f608006ad04b06480ac0ac4fef00000c80980801bef00cc0480580804445035b8c80f6080384b0270c0800ccda5c8000e08ac94003a080083f5fd888803e0802f810087d480780800fa100f0bc8042,
  0x800685065680809a081b37f000084808a0870c9f0001388002083139d0006dc801212c01000241a6348005a01ab64016c6db2c4001e08006a309d200801a08eb0400180802c57000f94806a0a054800560b871b7000004800a02aee800140803b5306d4608096080003d1e1ed4800a0805afd00e3a0807408003df126f8881180ffbb8041c096890024626536400060800871003f9880ee082af2f0004d4806e08000a3119c00802a08007274fdabc800407f6bc000601d8f80018080008901d7a880180800199c161b88002cdb734000a02ec200018342690001e06392400aa15a3a0005a49e1b4009a453048000607a214002c0803db500200c8010026964001a0801069019b40800a080628300164480780800dd503906c802c05a8cc006a0800fe9020670820a080834100296481aa0ddb9800023ecbdc00b407ac740432,
  0x43a80005812e91003fc08010a3001998802a080026b03c30c803c080008302ff94803208533330000c88054080014b00f20080780800481004450802408025b11094d8801802aae80030080135d28f138801e092efff00003480640800607063fe4805c08211a50001dc811e1d0c4001380954cc300003083da217a540024081c50d00088c8012080004f08000c703bb11002808cdab1000060803882a890002e492c8400620822dcf000470810608027af05f16c822e0801609001a28803008105cd000618800867ceb8005e080080500f60c80200805a67005a44800608a4531000050800a08071ef001a04805c2bd3a40096086f98011408010f1002bf080e2c40bb4001a08000a30320c880b80440b8000608016f900201c800e080067f026e408036081133b000394805e033a38003884abc8006002ad18001c0802ecd013ad084f4ac44c80046080083301d574809608040df0543308044b1cf080084,
  0x88352b00003881d808b9b2d00007881a40801d87001c208144080277301405881b62f09c400480802acd009cfc801e08001750115e08026080015101fdbc800c080051b4da004809c15edd400120934dbf000020802a0806e7500579480128fea38002e08016150176648006080028100ce408008151f10000c0800eb9006ab880040800287009f3080380800059080025124676100481cbb3000300505f001481d0d60008c080119b0a1de880540dd560006403307800c01ba848045e06ea3401c808026b300178c800a597588007208000ad250fd4800c08138ef001efc802608020c5000a70806a08004ebc0a5cc8018083b2b500006c8032080d60f0001588034080a0bd00d560800e141cf4001608001af00ade8819a1a203400c0c56be4002803d38c001208163c9000c3080663df0bc0020080031344a54480125b49800100080066502ef8081ce0d9cec000c08034f1004b548026,
  0x1a25c053608c525500008080360800167013fcc8034080142139d17c8014083e4dd00026c81b007d33c013e08002b30800517008cc9005408013d501010080549b59b80022d47b4c001a1e91600042080039708003c7004f350046080060d307830801a04f39400400916ec00545b074c0048080172326c85c802a080021d08004430215d1006205bc84001c081387d000e348054146dcc01463a1fe000d60800e35033354801a0e8280002ec3342c016801fa34021c08086410026dc81d408001af00a0d4818c0812d0d0025ec8126d02f30000276c6ac00062d5000003c01e4880036083cd130002fc801208001cd5dbe28802e56ca3c003808002330299ec800617246000e40b13cd500000880600c7288001808010730012f880700800035080006718dff9006601eb3400d819a63401c40800cb300346c8058080031319d7fc8074080594d0038ec80420b466800a8,
  0x8818d100003c800c48029400140294d4001001f29c00780800581008724801a03dc280042854f6c00b25ccdc0002a080029340070480320802b7b002008803408006ad007aa0815c0b6f5800140cd640001808004cd005350801808006a37887e0800c08007cf003598801c0800a134347f080200807fc30034d080ea11116c007e0800067424f0080040811a3d000d68809608ca9c009e0801bd112191080423f1a5c02da09a84870000188020080040700d408824c08004b14cf780800c0459e8000a0800f67009bdc802a081198d00150080262beea40094080028704afac81b2080085f0023f880e20805a2f02dc9c80de13d328001e080061733c8f4802008015bb2a220c800a080557900514881320800449004ee4801a0392800046081333300087c804a61c660000611b274003008023a7003914800a2d40200002082e4350001fc808a0800043080009d216569001008080ad0005b880de,
  0x8065c500163080640282a800780800b11008d1880680800cb30d0288809a08008ad0072e4807a080be79001040801e0800bb70875b480340803b4502f64c80260808717002f308076020f34000e0800d8700e018812a030f84004a080042d00d4e08078080031d009410805e025ac400c0084b88f00021c81e20bc4b003220800955036ce4801a080006119b33881ce08028d503abf480ee0802065000f0080de091d87100002480260801c55009f38801c0363c0000208002bd080033d01007d00ac0a6b0c002a08065390181b0802c5dee5800248d4510001002b6b000200801a6b0011b0805804a6a00030060f00001e08034ff05709c805008000710cdcf4800603e1b80054080c21100493080160ae9fc001880ac6c04aa08047c300054081dc10f9e801b408000971caca08002080335f0025fc8102080071f0f9998800408f4f0004408002dd00501880580800ffd0b9f28805008020e71469c88046,
  0x80933b0031188112ada7ec003e0b2d3b9000008801e8ae03c000a080006d03ae48800e2dc934006ab82b28001a04cb1c00520800047076740803028ef60000892fa50000a28500c000e080052f0e0020804208008db0bc42c801805ce64000c080010d01a76481540a1a34300000c827608000291e63c0818607d3c404a4c370d4003001e834001208008334e20b88038039ab8005a08005290951d4806008004090203b48030536eb4005e08025430fd12880260818b530001548016243cf0004208008cb0062dc804a080274d04d8a8800abec3ec002613d0f8003c2e4f00000c08000b308000b50b00d9007e26362c0310030d44006c0823783000294804a1683a00028080413b04ca708242088f78b000034813c97df7c00e00801a350096bc80fc080443f0057dc80300b88ec004608005c99c2490804e0800fd300279c80180800b5d0959dc801a,
  0x80554f003a8c800c091dac00260816f39000ce880840802159000fa0804607202401b066843c01140802dc50713948014080125f0ffb748022080b04b008220805a08003d70dd85c808c0801c3d0058cc804e08024c5072bc8804008183970028988014348fd000be0803eff00258c842208007c30c3dd081e608000e9036d04803c04defc00040802755000aa4805008010fd008554800a09115d1000030804e0800071047f7c800c08ab637000084809c080023308004cf00b935002a0800061080033b05d7510068c47bc000220800b03023c34809808000b502e96480a8080006d08002a108f07500b4082f8cf0004fc80a23bbc30000c08575950000e880880287b800180222d8007a0800bc3099fdc80466bf3e80018196e48001a0c66640130089a315000084814c08000f1080c8c81f60802ee7001dd0800cbc30880054080203302a8d08036080063d0c057c80660800065085c9880260800139080016f054915038e0758d000b40809e810061688038,
  0x80050b1896c882ce08114b900066c803c2958fc0006080ac63001d588042080644f00026480624a4410002a2a1a1401f87740ec007c08005170082448012943950000c041508002a0800f4f09a9a480264efc38002e080db25006114805c080024b02231c80dc03c474012c080d1770005dc803c242f34011a08007b59701e880d80803055000978802c38d8e0002808006f7002010801e08158930006fc8080083c78b0002bc8012080602f0025f08042080a18d00158c8030087ccf70000ec802408b3dc00ae8e83080376273f3c007a5ea1c80288035978001008012470024788074141d10005208006d9019b2480020800175025c5880640800fbb5682008030080b903000c6080240894c6f00004880380b190f1000008809c08194890012708058080c3c7002700802c085cd8004604695c007e083fa000ba9c5304004e0804d6b00baf080020804ce7003c348040,
  0x679898000608019a30b471c801c080345501ccbc8024080033b0066b480420801145004a88808c080055d02bfc0800a0f22740014067e1c001e08011590a2e68800a0255e40054057f0c00a80b0c4c00420b7a68000603fb34006008000b576d34c801eaf14f000bc080006711c5b880486545c801b6ac89940688080055100d494805c080462500149c8016080ffd90003d8804408150b50014c080340802ab90193c8801e080048b00bdfc8026784d9000480802011025b40804008002ef080060d005ac10018080014b3ea4508038080e4470005e0801003eb800054080491f002d18800608040a902abdc8042080607901cdb8801214ae7c0078080250100ba3c802ad34be0003e25f474004208035e70006a0802408036e300be88803c08017bf0135a0801c0800af3098bf8801408002f9609ac0801c12c618001208087a100078c803808012b504c95480e44a3c0c005a080377506836880c0,
  0x84d4530000708076d9b5640066a1284800321bf43c00b20800089026cd080b41092780038080037700a7788022221a9c0354080881b005e5c81e608001cf00e6a0808a0dea8c002a080397d0025f88078080232f00304880144849a0000a08008a516f92c803e3c9430003008003e5204e5080840a1a38001c080013d08002830379b101f20805aa900abb4804808061e101af04803e035a800030080120d05f5a0802a72bb640006049540003c0ade480072021794003a11af3000180800c41014ac0808c08005bf8723188060cfe15800304d0b5800061e1ccc001e3efa400022987ef400060809e0b00105080900336f000c20800a21406d54812cb4f70c013242c7d00196080590300060c809c0b8524003e086999b0000d0802e0a488c035c081564d002dec823e080594d000420803208b173900001c800a080138105a1088020,
  0x800dd5184fb880720483c4002a01c9a0001e0800e5d0035bc801c081ffff000084805c055db404020801cf9000af081cc11bf98000e08233b30012a4802e080b173008520802609682c003608001cd02f2188016305f7c000e0815adf00022080540801543001e08801608007cda7780480060805a3b001e008054089f73900001880264b401c000a14f7180020200b58007c08005090ca8c0802c29c4b8010c084a90b0002d0800e080166d16c12c80b8088972b0000248072085e147000060842e127c4c0132080b8cd0004a0827008579fd000040802a17e08400280b460c00500801c2b023cd480460ae1b0001e080c82700303c806e2e93b8001022567800200d7818000a08062dd001fd4805a035a30006cad0b380018272328005a080228500081c8024c9831c001408021970018ec802a0800f47001070800c080105104a578802408058ab017cf08090,
  0x88393b000158802e08099850018248012080042d4fc098804a064c3c000608dfc1f0000688034080179b009e7081ca042adc00420c3aa804ce16837c00129ec1c80046080011b03ef0480060802f0900fc6080b00f14800010080002b080004316f621003c08009c7015a6880500864aad000028800c01fb10001e08031ff0061dc803408008f90048fc81087a40b401221eaa6801e408012b30f141080421093bc0024080080505187c803615d57800480297480078c2c838003e9ae1f4001e0804e7901850080a008185d1000240809201a9d4045c75ad440036081cb8b0000e880b8c5c3b8005604e9dc00105a6bdc001e7c4d00005008001bb05eb20806a080058f0080ac804e080771b007d1080b01474f000280800bc30149408222093ef4006802bdb40010081cd2d00012c8084250a6400243d6d0400020f6ce80030,
  0x2d1b400ae08be1000a63dc464000e037a98002a06b534003a47bb600026693854001c01aed40128083744b00004480240800151066b84800a080010d1452308068097bc0d000020800606f5cc003a08024c5004fe0834e0868d4d0000248008183004003c0c750400ba067198003655e9c400840801f67001b2c804609d34cd000018800804baa8002a0c874c300000480760802a1d00466880140805efd0008f08012054efc001808070bb0168ac80060818edb0005f081f21dd0d403100803a6700051c806c08027b9011ae4803c033054001408012df19765c800a1c9260006e08002b3012fac80584ef8c4002cc513640028080013d080028d02d4d5000c038664001a08004b1080067f004ba100300815a430030808016080f01d00012c8050080017b0800565019eed0018080966500092c809a08006d900675081c808003f10180c0813a046d9c00b80822ae9000c9c8002,
  0x81b00b000a6480660800f170014d880e81330c800600e6e38000e0e06cc000626ba60003a080050300942c80560801c99000d00803608021f500239c8028082f29d00008480c20844bcd0001c08064a12fc8004208002d7009b7c806608008e9002e6886080802ce300e848804208051e30029cc80be080a6ab005e3880020bdbeb1000004817e046e1800c807e48800365610ac000c3d53c4000a71115000202633f0001e0cc92d3000004803a080015d034f8080121087140072080018d032b088002c65dd40010082dac0026261e68000cc219b000160800bb90059f4804e0879d80054081386b000180801a2e54dc00c6080b58d000340801602385c000c08026b3000c8480b0080205f0043ac80d2080189b00d0a8842a08008adc4605c833caaca0c004808067bd01c20c802608000c149973080c40800cb3233838801808009eb379788804e08002e71bf6fc8008,
  0x806a69003bbc801c080391d026244806c0800e75097c5c80083054a40016080b41700043880a20e9f4c004e080004308000e9115009000c0263700104081b34f0006088024083e6ab000100800c08000ef3c20a8800a0859bbb0001a480fe05189800a6080023bc2478c829c0a606c002e080fd19002808800602d4ec006c088bf69000024801a042aa000b20823e8100020480244b65640024038a3c00d208001f301093880240800e8700e10080960805e210045248018092867d00000c80380800cb500eca4800424b934000e08001670213b0800c37f0780030080010708001b1064e09000609373c000608001df04538080706ca9e0001a1549e400180820fbd00089c803c08078fb0008bc82224ee3800430080364d003de08066080016f3a419c801217aed0003e080083f0053ec8012045dd000ae0807a65000344804608027b3000c4880120801f4b0049bc8030080468b00099c8054080007f17ec1480ec,
  0x8014450fff5480423402f000060800e350014c4802c0bd02c009a0803ec90038588048b4bb68007e080906d0006cc8066080135d1f9d40833206d2f400580805d0b00027c810406db5c00040800a670abf9c800c08035650008f480180ca62c0020080042d014d5c80b20236d00020080384b064ff080ee0800a6f001bcc80860800df30014a8836408341270003c08068152d500010069ff000364cf6d400446ef3b400103ba99c00560802875001c9080240801f1b0086d8804004b768000e0834dbd0004fc808803bae4002608004c700431082040279f8009c17a950014a0cde1401840801dd7041b44806e5a7b38001c07bde000542beb88005627a63c00280e8ddc00120800a9f2251f8806008011a50052388090184c08000e2d938c00340805b1901a37c827e3b091800d808012b90223b880400873261000048807a,
  0xa978d4002a082529500024080380800cfb00a4b083000804a7d0150108138080009508001b10f31610034080c091000a6880780388080030700f0800e6080016708002570a148d036002bb5c004c09c1bc002c724a2c0012933538000a0849739000174804e081f8cd00034880125d4cd400141a428c00342c3e2c0054080c1e10001ec80140ff82c01360802a9d050448800e08065fb00334c800a0395b8003c080059f52ca4080020800713052274845a28f728000602493c00180800265008e2c804a3158180004228c9000240802f750033d880ec0800455022810807e08037d5017174804e41bb8800600263980046087fd9900002480ae0a323000a2080019108001a315d705000808008410fcc44834e1bd3a0004008058270082e080b6569c440040080055108b92c800808003d127719c80340ea684008c0e97d4002208001c904cce080327488340004,
  0x39df400d6080152b00220880960ef91c001a085ff0300005880b408000e5080021d02c3c101f60800ad902e3ec81b8091b7c0094080074f008e14800c103ac40020033c8c0024080134f06a74480cc080999500524c80d208041bd0070a08064506718000c08008532fb500806007a1c0000206dae400e808004930046ec800e0ea8b000ccbe850801f60801c8d01e954801a0801885245d38800a0801ec7001d4c8072080f8770002a0807408000a70800151016be9001c080024b0c2280800c3f694800184b23e8006e22e3d402ee0e0c80045c0800059060748800a081e7070000b48014080004908005f304eee5004e0801a89017950801008003dfdb6c9080240825345000078803001d568005a0800c11004674801808000ad0be20c8006045438003208005ab64d774802a4ca180000a0836cbb00012c80120469680048080103d027ee880da083f9dd00005c80240801b4713730c806008e19c10000148034,
  0x39d8c00320802b990028788400080112d00a24880440800b6f00c320802808002570cabf080380804df90005e08024081416700014880ae0827b6f000734809c08017cb06d03480360800fd30b6e48804c080c0f10001808032080133700289c80120858ce7000178801002ede8000c173f4000da086b8df00009481360290a0019a0809e81002944807c087b6c10000fc802a100001d080004964b421005a4db404003608005cf25f5008042020ab400140ef3b40030080096b783194815c0800dff0add2c800a3e3c58000808002570585c880701450c8004408004a908005e70087b10016080060d00e4fc800c08010c00260815daf000460802899b3d0009008006a35a7890804a080100f001c948196080af750077d0808c0a8718002833d6380062080fb750003748070080292107a3c480306103bc002608003d71aa5688036080d69d0001948102081ac29000088802a53651c021a080048b542c40808a26d48c00bc,
  0x80bf93000bd080060803a6300828c802009abac00460983e8002008016eb079e9881260800fb5014dec8316080010d0141c0816408006df0028d880360a49e40016080222b0259e0801e03555c00ea080042712b850800e0561d4000a01ba2000d408002a112c4d8803a020c6400360823a430005e880840954d2d0000308062080a9850008bc801ca7a9cc007808000ef0eb53c800276d42000d01a400000180823bc1000ab08026080358f0649f48094080080f544b24811c080c7570004cc80d8bf05cc01f2248ff0040008007ed631d10804e08030550004ec80500a1b1c001205b930006462b338000c08062950096f0801e08061930147e48026080085f01587880220801b37087d8c80bc0808e7900067c801c789714002408011d70270548008080746b0113d4802a02808800400800cfb001398805a07554c001a1c76c0004c554718004a08001a30b1ebc80c4,
  0x1bd0400180810979002734800c08046d300115c8018b035f400220803d9d01afa0805a08233b700062480f0083722f00069c819203a6f80186080268300381c83aa082df1d0003b880ca080059904731c80d808001990fefc4802c08010c1000f34804c088e4990000b48026d17778002401f580005e09e9ca700000c806e4c6a3800240f5020005a080486d000f1c806a0803541002148802c0805aef0028408012253b340048080074500bad4806008007cd04ce14802805b6bc003629aff0003808001c9acdd20805223deac001e03eac0003831b130014e0844e7f000084817015708402500800851005214838c080008ba1462c806c0c3ecc00600b9ad40072037120003408458b900007880620800fa115eaec8072081efc10002f0801c653bc800300802867019608800c6e65e0002a0800115043eb4807e0806f8500a2f0801a0800cb30023fc802e0805ffb0061808018,
  0x66360001a08001c12aae2c808a08006bb0059c8811e5535cc001808baf4005c5ba5cc000408055b7014a24802c13466c000cd37aac00040411240122574ed001f003a6b002f006aaf000e82113e001d60800c9d00827c813e080048b12ffc880f69c940c000a0800eed082cc8800c0800b51678ae0804a050ddc001003c74400300800035080016fb13235405c0c03dc003a0584a0002037a6e000120801a4d000b0c802e08001fd080031300b0a1004208009850060cc806e1c868000f00803bff00046080220801a69008f04803808011c500e5c4801608003ad10584080420361d403cca588a4005c080503f0002d4815a11bed804268a97740032080b747001978801e363b8400180804c9300037c800408002a1079f5c800e082eafb0002d8800a035d24002002cdd400c608002230242f8803403ae9000140801d3f0037a88036,
  0x8a315f0000dc803a040d88003849b4b8002e080186701aa54800e28d8f0001c080273700df0881220848205000364803a080049d0a3b6080086d9e10001006fc9000cc1a54b8002a2eda2404f8748bfc000c0fbd840026115330004e08001b13d5dc481d8103bcc006e02be68002a080089b112acc80d60ae168000e03dec400642ebd5c000c115ca4001a2c3b4800180801723001c888024105860005a080092f013aec81740880deb00014c80d0080009d03f4bc8002080055747cc20802e0806ac90139a4807204c7a0004e08006f70388ec826057be9c027041cb3c01ea042ab00078083e3a70002a0803c08009a9007848802a0800b03005c64801e080018d080035501ffc900240800bc33aa070805004e6b0004614a8340014080db6700080c80540285ac0054080909d0004dc80820d82b80018340218000c,
  0x3a0878004e080051b071b74812c0801c13000d5c804e0804ad5001848806678f0b400140801e250c5594802203fe100032860cfc005a473698047e15ce04001e08003fb0057608042023d0c007a08005d54ff6a8803038d8f8000c7459d0006c025238001e494abc001e0f51e00018250430002213f764006008003cbce6d9c803801b29c0012080fd6d0001e8800608046e50003448046080010d01668080240a6f68003010001cd0dab0880200802531001748804007db98003808142610034a8804e01abdc0106080006b0f960080120d5bf400b6635dd0005468fb5801c6080149910b26480e68ebcb0017408003711f434884440800d55114b00800a0f90e400060804ea1001aa080242f1ac80012961704006c0800dd31f59b480260802a9d01db30800c3d7368001eb11cb400be08032cb05a78080aa,
  0x800a13a13d0c8026080564d00039880580800b1b008ec8800e08017bf0f256480ac06161400902a7134000e08003df2d0bd880288fdfd801320800727010ecc807497f9ac01b608021130d8a608124080040906076881700db4a80024080010f0da2d080044a54580008080b48b000cf88274080010d013ad0802a08000e301ba448002080955d0050a8803a080188f00ede4801477581c00780800a850082b480181667d4000a0232c80102080004708000532155150030082600f0000b4800208013c3095fe0804e083621500008c80220809a2500018083560ca43710000048016080004f506748806e0a27c40228273c4400f64ecef000224d3cac003208012cd006e9880640800a570518a0803e084df590002d4806a0801acf0013b0800e68ddfc00040800b510027cc803e4be47000120802ec300171481d8128ff400fe12bde000100800ffb001a40800e6251b4000a08008cb2452b0806c,
  0x8028c1001740800603452400180801d9f118f2c800c0802bfd02c76c80180a80fc900000c805014347c002a0800139014bb880cc03dbb002940a580b500000881f00800c6d029478803e08021970086e48012080048b26dba880520800599006f0c805a0345f000305a6090001407c088001606e5bc011408003970b3c348068ad7a0400120805dc7025ee0800c080088334b8a8810e08015f700662c81420814e870002b8821208071c9000344808208000890ee8008018040d70003643ef9c02046cc66c003e080052f91a5a08048041030000a06288c001e01b600001a50a9940004308a8400240a30ec001407600400220858297000030800201a09c006083c32c037e2f281002223f50fc00c6080d15900698080d808002cf0fbed080dc08000c725d0588030068b08006c01fc20001e249b04003e0800821c64478800a,
  0x8007c90053a48330080164f01e9748028080017b02cb8c803c08001bb0241bc8062056dd000e80800db700168081741ea6f80002082527700094480dc0801d210014f48008080de0b00211c803a894b580014081b5c3000410803608fb0c01ae16eaf80120080078b002ce880bc0803af3041f50803008168970001f0804c08029830aff08803c080006111dcc081be1426fc01e411fa84004a9b80a800c40316e00090080043f09e7c08144081843f000d38806e5bdecc001c0800125120084801e04dd78004e081156f000204808c26f8e4000a08010f10b2ce08020066ee00054558268007232ab0c00a2081ada300037080a24ab304036408002650084e480e0080135702ac94802819fcec004a080300100a120802e0ab0e5500000c80ea080082103ecd0803c0475c80020471a58005a0800925008444806c08003d703d7548466147720002608002e71f8c94800a,
  0x3af7200058141cf001dc2a765802f404d69002881a020002320eae9400241b4b6c002a035d00000c080097700379880600801a1100a2a88050080013d1911f8801c08031db029490803208024dd017cbc800c046334001608044c901bc788020092c0800a80824f5f0004a8801608006d30045b4801a0805d41000398804008003a1167ec880120557f4003c088ccf5000024800608137c50002108018094e600014470ac8001e0d2914024405b7f402ba118f00003a049524003c8c2fec019e0800acf007c98802606d45c01ae0800161025710814408001cf097ed8805a08010e707e69c800e02e76800100801615001c088086029e94009008006110395cc804e081f3b10016d0800c0806673004e58809608036b900043c8012081a30f000988801c058fb00024019db800500800b2d007118803c08112e50002b0803a080224f008e2c8020,
  0x1c0518007e34e6cc00e008021dd001154802808015c1280854801208001a5012e58803208000fb080024b026675003008000e5080015b151d5502fe0b96e800140399800268080026559f5b0816a0805e21000d6c811e030ea000021141940004ae213c00e45d327c0006c492c0005c08568800220800d3d004ddc80720800065080006b328aa100020e6a8c000c06fdb40070080013902730c80620809c67000620801215bc240048080152914980480e4085cbc9000104805808000bf14f5d48284064c84001c0800cc7016404802614001800660805beb019ab4804808700a500002c80a808f0a8100001482e608001a501b390802a0800dfd081e9480540221f400de0800257015888801829ba8800240198c000a4080ce99001768803a0803c890008c48002080758900430080be0802dc500a8cc804a0801597000c1080100800515228930806208017f5016fb480e895217c004410759c002a,
  0x80184914e704800cb39694002002653c001c0800f5b002b8c81220800355601c58821466fc300038181000003a0800f4708e1f4800201c4a800767f347c010a08012d10036b881f008074e700061881d60809b170009ec80120800095330a28818610358c0046649a40000c0864f25000168801e10eb7c000e0800af140e590800608011fb1f2df4801c08042550046448060612fb400560806fbf00956080ee050784005611a758002852e85800b40803bad016e6080740809bb1007f58803c7f058000167eb2a400600863c1f00006c801a914b60016c0808329003288801886c4a8000609c95401be08004fd5cdc70827a08361d50002dc816e184e00005a08001e70159248080080bf8700013480b2080038f08005950051190030106b78004a02869400e408153c50000dc801208ec27900003880420614e40030144b44001c08047a5000384802a,
  0x3056400c208006cd5bf8d0802e6ff3cc005c080004303bdbc804051d26c000e8e16000048080e3ff0010908070080100300a77081220801d3505eb7c83d608001254ef8a0807e12a764001e0f115800a2083972b0006e480141000067b519748058419a24000e176a50001ea623dc00105e680c007a080031d0274a0800a01f9bc0098089ca4007c01d8ec00e088bbec000a507bd0003008049ab015630806c18df9800063791c40030035154006e0804633000df08034084d72b0003d8814008001cd02219880fa0a2e64001a0804eb30008c080121fdddc0016029a90005408014710b1528802c0530b0001e2b7a5c023a06034001325bd294002e0802beb05898080c0080025f018000809608039ef02e854802a066480000808009a3011bf081aa080e8e1002a4c819c080003508000e5087c6d001e08013933bcb08801e,
  0x18ff48007e6cdaf400080224ec0066080019920bca080a85458f000a20269e401fc04ca34001a08045ef002320802401ede8003c08002ef00cee08018a8a0f0002e08001c90800427007b8500320604f0008419ee38003c0801e4f00173080d00800d1f001b3080780800d3d32bc20808c080063d00c7888174059a2000763a749c000e0801ca5000cb8800414a270003c0be4580018069e58009608029ed000804809808001074980d4802205800800aa02698c062269a6b0000e0e1a94006610000d301f49880601d099800280800e59470568802008853df0000b8800a080009d08000e303aeb50006080a3af000b58800e0810f61003c5c801c0804f07004164807808006a10abc0c80260800a9f01d8e88064033000006809c0a21000010801609b904005408539f90002ac802a080644f003318807208006f100d254806c02007c009e0835e4b00023080ee,
  0x84abdb000114801208545a7000138809ed47e0c000a0800bfb0028c8807a0ac5c4004e087436900002882640847a370001d08102052db4008e080004708008bf0392d105c008009eb0049d080780f5fe00004083c0fb0001f880480800101418728800c03c21000560806689000d9c804015f33c003008040a3006f5480080800b51001a44801e167a080066080102514fec4800408034e101947c8006081e8bf000708800805a1d8002a0800443009d6c804008000a3b14d34800e29d86800460800be10286bc8042080648d0136088050a56ad800b2080354100c1a48042b1dda0007401a73801e40d49700050369d100034749028009808051e302a42880c4a81b9003cc06d5d8003c080006d02166080022a5d74001e08089510068208052080009502073c801e17a0000060185c40029608079cd0009a480120800d2d357cd0801c03043800063f8e74005a,
  0x80072702b49080820216b400429a62a8001808025010de49880240801b05001d10801e0800ce330a50c80140800089062fd4801c080501b00be7481da080275300144080080acd500018081e0c5000380804c0800337009c18803c09cdb0002c65ffd800f0087455b0000388154080ba61001a708194080116348cec88016080315d0008ac812208ed289000028800c06dc60001c08115070012488044080797300b3e08016080029308003c700a53d00140807f390011e480040800259659de4804e24304800f208002bd03cf7481aa0800b15001e50828c08000c7045d6880420800f6b0040a4809601ae98003c08000b3080018501d9d101ee02bfe4006c01bdb4000c08798c0178082f9530001bc802017c2e400ac04d9ac000601f530000208121d9000514802a0833c3d0000588010088eaff0000a8800c080042d03a5c080802324c0000408259870004688008545308001278b3cc0072080118d0ef1e08052,
  0x8007094cca1480d808c785500001480b208005179c79e0801a08075970164e480460800f0700516080140804445000da880582dcc18003e080dd23007e4c81fc081c919000f5481e208011d111eb5081660804c0d001b8481b8069e4400f004cfe400600f845c01ec080289f090c04800a085f98002a2a80040038121774001008000c1049734804401f7bc001608001a3011550800e082341d000ff4801e41f00800344c6170008008006a3c35cb08022080030508003290149ad002a61f5d8001e08085fd0008f4801e08001150a3e608096080b6b3005a0c803c0883bc008a091369b000018822408003d129c020800a4419840078080005308001af02c2a50002d3b688000a051dbc00020bf60000280801aab04df1080a8080043f018a20821208004c10129d4833008000e908000fb01384d0130ab725400120800c9d012318802c08049e500250080284dec50002c08006fd0064588016047e14000e,
  0x80749b001b6882d405859001bc0800d8b469ab882b208c36400060800581011fe8803808008dd025c4880420764e40052080170f0464d0803c0801319025248801e59117400080801b590715fc8018083bf570002a48082080855d000888803c0f0c00000e7e2bfc000c080239502326c80360802333027fa0802e0b6ae400323f43a0002a056df4009c4125640066084ccdf0002f880a80a974800ae473af400700804847025e6c81ca60f358003c08003fd7619f0801608062a50272ac8018080094d00207c800e080004f2016b8801e1000fc000a0863d7f0000d8806e08073c9000634804c080094f0079448048080b6b1000474853c07efa40004228ce40018080040f0069fc802c5e852c001c080018dbf4dd4800c080004788b96c8186083fb77000180804408238e50012e880b20711cc001803e58c00560800827002638800c1455a0000c0814863000508802a,
  0x8108f5000b2c8016081646b0003188044080298f006680801e8cde6c000a080002f080006b18fe710026199f64005e1b9a98003008000c508001a301dcb900087b84b8000c08006ad028d20801808062ff00d6d08058080017502b44080da08084e3000974812c080074f00eb64801c08007c9990cfc80360877027000030805601af5c019e10e05800120801c1911e57c8034083d0c002465abf400061c237800563a0a0c002208749990001c880300800c5f286e48804402db900070080067905f850809e0e644c00b20800af1010890832c808a180112080073704046480920800ae757d730813608045d90005dc80d40814a1d0016dc8076043350000c08082150023888030060f180026cba97400240800ce534bcec80063f29d8000408000e5013b3080141a8bf8004e080064100b51c8016080141b002040800e08a7fc01720237c00078080121d0cdbf080fe087b4e500004c80de,
  0x82f6230006ec80243cf52c001808061f10076e480185e250c000a08007d300e9d080240545e800920800e2103e20c8094080061f17e3ec80a8080048b0800527007e550026506840001e06292c007c12b034009e029f90073e080d48d00064480120809a130072d0801608004a31a94b4800608004b1004c68802a0805e45003ef480020803afd0036e0803c085b85f00005880941c8a8000146f0c68001277abb4005208006fb2f6c70804e08081890003fc803210000c5124d5080280802b7b08afc0800c0802267000e5880260822cdf00026c802a080302301b908803a0800a7f67f14c80020843100070408ff000087821e001480802c57000c30807204286400442a5894037c08007eb00314480120800f17004a58803c0933e650000308026098d8c0012081045d0001608052c8b2fc049a08019a9082cd881780806901002268800e0803f3d01531c803402f79c00480c8dcc0008,
  0x802fa501428c802c085334b0002b481ba0813b3d0000f081c20801a2d00369c854608071d10014a0801808006b90279f08026170fec004c22ba44002cba98e4004e0a8ef8005a0800655009ed4801c01ec3c00060800427005d608008056e1000840815e390006e88004061740015e081bae500032c808408001cd567f34807008005990b136c8044080038b0cf22480840806ceb0063f480c40801231073eb48048080059f0a0884802057b254000c0801471010d2c80360805a3b000e50801e37b62c00220804fdb00c330802408056b1000dc880900802f810184f8800638fba4005608005510ea91080040c607800ba080008b08001c106f535025409a0c404720800eb1002dd8800c08008db00c3f080aa08144e90003ac800a054b2800180800071080025f1fdd19001e0807051000c0c807e08050b70079e08020cff0e0002808001b700c390811a333b04006012cf3c00de055b6000080dab100012,
  0x1b4de0007008000c5012900800e080649f00281c8052029040032010000437e5e0083e208000ad59dd4481b60800481278310800608039e502a5c48056022708001e1089a400240811bdf00105480120800a99a9ce70803669e954001e091d7e5000038803a0801f01047d9c802001b164002e079788001490095000362a3dcc0030072614001601ecd80062334474000c0c21c570000048052b1e4d800724ed8cc002a080074f0212a08002080597b003f8c807608006cd7ea1d08036080114700537c8636586c3802ca16095c000c080095501b1d480140197bc00b85d19ec0018576d14000c0834dcb00012c800e093f51700001080362031ac00160803167001ba8800203e83400960a4f980058080dc610006188068080003d4e269880040b1de000380815d930001108024080033b0985588048243608003008006490d7168805e,
  0x135ef4001e05c370005659620c004602da380050518108002808006490400c881b8082e2804c00801efd00139881041fed30009c0627c8004e46fad400360355f0001e081449d0001fc8012080152b0048d0801821b5c00004081d3050000d88006081a1010002dc800816960c000ad6c638007e13c29c00180801a51007bcc804408002f900e2f4800a0816bcb000b40802a0800a2102a804804e03cc30015e08017cb00c4f4800a0800c9100348080fc0fa518022e080007186075482881c3ca401f41fdbe4007c080599f01b2048008094cb40112080534700abd880140800593364be0801e080abc5005954806a08000470654f08002081c7d100019c8034893bbc00060df818006c08036cd048d80800e0b5334002a080154302a5b0802814bd40000e0839e650005bc80240802cdb020b9c80a024795c0090080378d00ad1c800e,
  0x80207700a8a0800a08052430007a4806808096ef004234801c01c14c002a1d6e5000ec080f4df0014a8800a0c35f4000e2dc578005a0880c5d000044800a08019cf0012608002080a561000874804e01dbc0002e0821d55000594800c0e8b0c0008080fb9300055480820fbd48001e08005773e82848014080285b012bfc800c08009770bf48c80360819b97001570824a18b67c0014080df400480807027001d0c806608011a7067e38801c071580001e13641c0060080075124953480200801cf3000fdc802a08023bf02465081e61c936c007208074dd000f4083c03184c00120080021d114b808054080033d017a38800408000e5080031304b2710054080b11d0007c8800c080004704b330806c08021b3076998800c08007db002160801e0800d0f007d7c8012080336703414080482948100078080017f00fe40801a093e0a1000014815455f26c000c020a24000c27f95400ce0570f80016,
  0x80037701db508008083bb01000520800a080410b0080f4802a9f6f78001808c819700001880ba4e000c0048086c0cb000024813e02a91800cc084c50d000090802403ce8800fc08004cd011f708516080095f00de24800e065758000c088120f0000508078080b31d000820802a0801b470056fc801605526000baa4192400260803fd30368608060080321507f820805801a490005c0d9a380006080050b00e114803a0800ed12195b8800c0813157001c20804abc8d14002436d4a4005801e084000e080052f01b4e880060800949009a9480a2020cd800a8082c9b7000178803608008dd00e50c8078b6b7bc003a0886c6f0000788020022d68000c0800d13047ab0802e368904000294e3b00042087d76b00002c80241fe65c002233348000b008005ab0081a0800408000a7128e98803c0373e00056873f0400420c26f000120776840096,
  0x80650b015d5880180853e9d0000888018080094f21d118806a01ebdc02c65b73c800ac0800191080075100a411000e0800d4f00a6248028080490d00c7a48012090540002a0800b473eeb9c8036080127900bd008014194e18000c080003d1c00c08094080011b08fbc8800c01f680010429e34801f230ec2c000c080562300292c803a080089bc4267880b4080080522c9e08086086054004e0804511000758806602e9f4035408086b7001bac80e4080187d2423fc8006081d923000f108004080e0b7002bf8806001c008003602ef5c0048080067f060d4480e00c3be40028080051b098cf480d209a66800ba0800a810cdc14801208000e32630a080261e332c001c4c1334003608021f5001890804e080463d001374805a08021350c4c208032080033702533c81060800d8d153ed08002080150b0368d4805e0c5730000c08003b3011aa8803c020760000e08048ef008c9c802808001190ae75c8042,
  0x1b3e8001c03c780006c08005110195488006cda7b400380800e35003a34802a01a36800a00c5ad8004237eb4c00ce0804417000628819608000ad14be3c81680915aa100003c80e611a670001e0823da900044c801202b510002a0d1c540162080020b183338801c0800d0300150080603c234000780d7970001a3c383c0006088c50d00005080b808006fb00846080860ddb64002270ccb000d205810400140c766c006008014a12163ac81b4080037300e994806812e20400340f0fb4006e0806ae10181788064092b80016a0809ac3000a34841808011a5068ed4800c0800955004e6c802605b6a80004080d7a10045908006080db3b00605480260838021000418804608281d500060c818c080d12f0003cc80140811d3b0000d4803c0ec044000427230400961434c000020fbf2c001e01d600004e13f814007e,
  0xa038f800f608001eb05709480900c13240010022434001e58c14000080840a41000070802a08000970800277153075001e0800dbd030ca0804008000670800071232ce100120840c1900005481d408bd8ed00003c803008002a103150c804a0800581036f20800a05dd8c003208007eb316d688012080250700544c803a0328b0002004213001f80626e0029203279c01e608001cf080023300b01100561ed15400220817eb5000cc0800c08254d7000078805a2bc80c00200800c0b03a70c800c083082d000254803c0655fc0060080018d01e62c801e0588b800668c43ac00164d61900056081009700035c8018c19dfc003602beb8016e0801021039a8480280a79abd00000c82b80b79e4018e0256d000160800dab002bd4803c08003cb1884cc802c0805363000c7480f60801d23001a18804e023fa401d203cb8800fe160144004609a50000a208001c901818c8002,
  0x10e1b000060804739004bfc802408029d7001704802408000c1318c24800c080006b1b41ac80da08028210a4a3881a808011592593f881ca28a9d40006080708d0176f8805238a8c4001807f11c00f80800b7b008eac802e080094fc8e4b880020800083080019104d2c500120800ae5156410801008477e9000210805a08010c100186c80960801565088a7081080800fd93cbac082a008000710a4880819245f41400ba0844c930002b8801a0800e7501f09c801203a090002402d838005ebdfd14002a0865cdd00010882a808368ed000248801c1f5b70003208000df080033b013f55003c211b34011a020ea0001008000c508002a103b881003c789768002c04d2f000901726f000a20801777002224834023631c0096080016f0245a0802a0806f850012e4804a026258003c08005e7215540817808ce86100003081aa0802267000f3c8102080280d009d988050080dc3f0013188004082eab9000210808003bc900054,
  0x8099d7000a38809219acbc003c080337900c274801208066b90003c8803c08002ab009bc0809a08133cd0000fc801a1b14380054080689f00169081de080006508000df75c5c502c609fd58002a08012df4103248010d0c23c0036090e8e900001880120800b5d0e946c80122aa14000c2040d74043e0802717041fc080040800409032e68801e08141370008f4802408040f901f32c800e0800277013ec88046055dc400060a2600002a081e0f10005dc80440803cc701bcd480480920bc3000014806401cdf4005008001cd08002f501dc55001c08003fd045f3c801804005c0074080006508000ad2a3c7d00a00806085001434811037fc9400540801a0300239c8132084c81d0000508474086a0ab0000c88004080002f08000f1212b8100420800c830b46cc802a8313180062b71a24000c076db4004c05b8b4003631fa2800380758f8000a08000490800a49030c9d00380801e89083684806cd53bcc002e0804b6d006ba08018,
  0x1ab5800400365b802729b10f4017a11476000f4357d68008a0800a93073104803e0804b1f0343b8816008231530001388180080b04100178880ce020e1c000608008dd0314c080a8595fd0002a08093ef001d74804608000d30f59108044080463d018d488010157de8002418bfa0009808010af0010f08084081108100323880060800af300c92c801e0ba0e000940823a5900040880600800aab3f5ec8806c08006553f5fa0818c02e99802b20800b6502427c82b208008a501d280801408625eb00008880060808cad012f7c8046080016700bac080c201c40c000c08007b516e9648066141ed800660803c710011748030080091d1725a4800c54385c00ea145f40002e080015b080024b010a4d0050034714002e08001df0354a880020800af107e14c8016080998500031880e60811015001a6c801c0630e4001acac780002203da94002a58f5a800386fe0780040,
  0xcf76c001c0800287007d04803c080043f6f818480241e02ac001e0800029080006b0b404940b408041330006c0802008011590291808036080018508c24c80221a3e500042648ec4000e080188f280bb080fc08044c90048088004080017510a67085c4080003b047388c0620aeb24001e04b5f800225c8c2c00201025a40022038be00098080006d029b308030080095900347080060801e07005e1c807c080d591000324800e0800e713cb650801208005d1093364800a08002b35c4888800e08154f10003ec80ae0c5c80001808014a1027710801208803a5000064801808352b50000bc803604e71000840800fd90409e88036080127d09eedc80180800d3f00322c8072081ec7f0006888028034f68002089af68003002f678000c08003b900fd00806c20c708000a084151500009c80020759d0001c0800dc9225f488084080120d0079508032080ff49001afc80300802f6f000854806c97a0a4001e,
  0x80122b00c780800e01d74c01c2080051b0058a0802e85f73400e613e7e80064024d50006802e420000c08135310001e8807c0800869007ef081c40791a800cc0309700010c7fbf0002a0803833000b34815208060e9005ca880d2080f2b100053c80cc06365c00d8080017b080019100b915000a7d08980018305ce8004208086c3000b0480e4082368700036c80205810ec01de0804207001da080f2080718300058c8016080062b09a77080745eef2800ca080083f00f56480d446244c003a60a158006208000493f667c802e31e0780042080138101881c806208001f73d6b50804c0801a870138d882420800be9154b34802e0810f1b0005e8804203fbdc004e080048b726eb8810a8456ec002401e74c00782457ec0046080215b0059a0831a0844fcb000094810e3806500006080edc5000b8480120813cb500166081cc08004a92987e88042080074b002c048074,
  0x805cbd000b7084ca09e46400f6080004903da9080e405a178002208021590016ec8012080001708008bd09b0a1001e08003a913a66480180809af700dbcc801a080089f00280080900803127020de08030795f8000280800455168570808a05d084000c0fd7f4003c01ec0c00480f9ef4000e0921e8f00002080ba0a9c6c0024080263b000f64803a080006d24d6b0809208003f54fb25c804008165050002648024a4592c00120f9660005aa4016c005a08027b300163881ce080017500f4bc804408059e9023d74807013b39c0012089aa2700003080260800dff016ef48160113c3400e405751c004e0335a0008c080db430006588034051ea002f6086832300007c8084080251300436c805e080046932d2d0802c0813e7d0004e8805208007cd002904800e0800a31009728806c0803a1500068080120354940046230af0001808003370134a080561ce97c001609794af0000188024,
  0x80991700970c816e08000df08000fb0192690060136d48023208005c908efd48020065bdc000a15c7200042060a2c0036082f0450001b0800e08009f72af254801073515c0006248e9800440801c131c42a08010080038b20f400801a0f0adc0028080003d08003df04a575006604269000420800313080045500660d0474080467b01f0448018056e2c00500f3e14008e0804bb3014a18807408071c90045b080480800d3f043a20803408074a701a988801e0801d5d00093c80e60803fad0100f0803c08db5f5000038805808022630a50d8809819b0c8016c08003fd0bb14081a00800955053b00801002d1e0004472eed80006080a1ab00034c806c1e8fb40012094bb0001e080313903747480540801ab9001c24804c0fed6c008c4a7644000c09e7f4000a0872c730001b0800808011d1001180802a0800b1b03eaa4800a033678004808004c70436f8802408010b100b040805c1491f8031c,
  0x76bd30017a0802a89001b8c80600800359791f74811e08000a729a720800e0802ea300d57c800a08b41000da0800407041584802a4f5db800604a9b88003a0676bc003c080022d080051500faed000c080084101e8ac803c03b7cc0012202ba800aa04fbec00e20a2810034e080254b000dd4805c08001f723e8348178463a9403900670d4001e08011633295b0800865b400005491cda80034080009d08005090219910038051b80000c082f273000418804c08004eb05409080200800295396110800a08000bf02565c801205b6c8003e19459c000408353e300009c80141f0ec400180800a75004724805a0b6ac8005e080035f0b169c8020080227500829c8072c295a8005a0c131bb000004802a0818b57000fa080483858d0013e1c12cc03060800a97001a7880540801e170a6be08034080c857000708806c14a660005008030ef01114080660800233076da48120,
  0x868c8003202a71c0036080139d102358802e4e9e4c00380cb20c001c1ce26400120827feb0000f0801808e0e00018080003b0404d0801a05701400a80d9b1c025008b61df000054813407ebec005a336ef000521d39c4002c0def74003401fbe40020b1c35c01ea0800175043ea8811474415002400282f0004203b2a40012090f831000018807802c328002008000a708000ef1408e9000a1492a4003208003f5112100800a0873c810000b480120804bdf0067c880660804ec1021264803e080004347fd80804805ca50007e080280700170c8070080570500216c805a71dc60025408e99d100006880604168b800784865c80040100001d21ef88806e088179d000034807e078790002e0801d9f00099c80a40805d4700486480180892e7500002c808e080009708001b10fb0410050080005908001fd05e7e100828bef0c004a0842407000328809c,
  0x5d5b8c0066080007f32eec0802c7dd6e8003608098f90004ac8052080003508000612c6989406c080a459000d80805a68277c00360808c6f0007e08084d241880026080af9f00677c80820803d73028638801208042230008ac814a42a1d0035c083f1d90001b880c60313b4007208021c1039bc8800c0803cd1001eb08040080227f00ac5080420359ac0008080119b18769c801608019970710d0800808027ef06a940804c080071f00acc8801e4b6fe40122085d2c5000068831801a7e8001260d69c001008019fd005f34807e0995e8003608a7d4003808000e903488c80220802b3300b5f8801208030df014664803208009f5003050805208067850008c4809e0847b870000d0801605589c00304a2a3400200421b4002e057288002008318c50000e8806c080035fce32908022044cac01460800b7b03b920838e0811b370002948032082ecbd0000a0800a01c9bc00e4080040f020694801e,
  0xa0baac023e02aca8010e02cd24003c24e9f40104453f2c013608de8a7000030800c0800b7b4fba088170080804b002fc8810c0800b939d1e80803e9f9d640016c788e800680846a45000248800408003f11fc8008012080b40b00567c802602a430006002c99000060916040022080009504a5808086082825f0000ac820a7b7d2002ce2b317c00b621fef800e40800be109193081ba2d245400120801aad001a58801ab92a5c004c07a9040068080025f7b12948028298d4c004a1ec2c8005e0bb14c001e3ddb80001404bae8001c08002570203a080de3f5004006e080010f9e5f58805808a138002c08003d7014180805e080018d08001cf00bf9500fe088268011a080078b001e5c812cbe26140132019d48017408135b30038f080d80800c89001e408118080028108006a300a351015610eb04006256d0e0000a,
  0x80654b000fc8804056449800387698c800220f24e400e4080007f54c5dc808408008e104350c811c0c97b01000004821608011831239b0812036a330001c8ddbd8020c080003d0b10a0812c0e26780034878be0006805cd10002405abd80004080007f08001f302e80100240801733000eb8806817cc4800341000017080003bcad281001e080374500c86480d4082930f00064c8010080f2bd00264c806e6eb2e0002209f597700000c804e23d0c000cc01da18004e0aa82c003e062b90004c04c6f800960ded140242c5e0580246080346900062c81da339a4800d20805419020e4c80d80806d390009ec800c080bb9d000bec8028034494000c080027707122c801201b270001e0ba6b40008b0f20c003a5ff070000c0801c1301aec8803e3baa64006a08005a7082e788014080175d00fbc080280800f3102b3b08066080011b0800251012ad50008,
  0x80079d03e1488068cb79c8004e080123105a0c4801608070c700fed080420809acf00468c80c608041bd01c08083bc1842e802b6432d5c0068af91ec00520802173025ed8800e080269b011d7c808408325990000dc803013d464006a080013d1a7b7080307f7bb0001a031ad4000c08005b300718480040814ee50022a4807408013bb00aa8c807c08006f70594cc8042080003d06a068c03c12a5c0007202c96400180800cb939f204802a08040db00877880a4080f4250001f080360812b990004ac8024375b7400064212b00046080b75500486c80c0081c05100087c814602117802322a91bc01884be5ac0240080055d98359c806075ba8c002404cc0c0016080357700bbb0802a080028792b1948054174cfc0002082cd29000050804608445e500029480540800c6d009144801e046fe000060818df700021c8012080285b00723080aa08008510039ec80520c57d80050,
  0x869551000048803212e99c000622d5e8000611b8f4001e4816600012080715f0115048060080136d0137d4801c080159b004fbc807e3d8be80054080002b080020967d761002008011fb000fe080100da70000c20800cf1513f04800a08038cf001ed881022479a4007a080021d080032b00e0510118136d40012208007550a323482521eadf800ae27e9fc004c0800871091cec800ed2bbb800fa5d773400ec0807eeb00218c80640802ce3008d6c801a08000e3450b80803a2346540050080254b00084480640c15b400d80800209117fb48006237c48002c356b100028080028308006cd00c9c1001e0801e2f0081848072152760000c08053410081a880b4542fa000240911b800143b1b90015608451e700014c81f60802c2f0015a8804a83fd9400160cc3a8001403acf0007609cfb400244f17540054080b5fd00054c806811d12400ee,
  0x8000b3080055102250d00a2080078d64992080f00802a2501590080aa2eaedc0012081ed730000f8804002b7b8016a030f640004332f04001a08021af0007e8818a3a0a7c009c08002dd005b44804408002f904678c803408c45400500c89263000004804608476d100009080180820a4f000ae085041047780038080263b01adc8801616227c005408138cd00129c80b00d98dc001e147f080028080026b056568807a0804c8d00886c80060807b35018bd8801e0800d2d063fdc800c08007c932adfc8036080377506d1d88030080058f012aa88172080130701515c81ec042b640014da9c140036421898011408001cf1aa430801c0722580012027eac0014cc1334003a09174fd000018800c08007cd1e6180807a2abb04000602c4800138080013d04ef7081860278bc000c0b4a1c00ac0800a6300d80c810a05708001300ab8a002702e0bc000b4,
  0x24e4dc054c31213c00400801a17004b9c801a0800e5d002f48803a080686900057c80120801003000e108084080099b03f6a8804408002a500f0a0800a2ff88c001e0800511516210802c02bbc800581275180008080063d226a78803c13c54000340820ed900157880121a9d0c000c10fdf400260800af31add308016080015103c42c80020d6a2000280d1e500018035a60003c0edb88005c21c230004679ee4c003c08084650024cc803c080814300102c80c00800347006534806e06d7f80124080183b239c70801a080186701785480160804ee90013508024748ba8005a0991a4000c0fbcac00547bf66c003808105a10001cc800c072f5c016813bf44013e08013270047e082bc1280b80012080019100999c80840b35ec006e080068517b42081ae08016e5003f0c80020c4e80001c036df8000e081000f002f3c8004,
  0x8000670be8f0800e41722c002808001d30089dc801e080546b015c788036080015b09837c80e605aa7003a82ec40000d203c584000c08276c000409b1fc00386b240c0046080001d086c408054192078002414a4b0000c6228a8004e0800a7f0ade448032085b46500002880c618a69c01aa066fc8004e65951c00100806ac100066c8032080d0cd000b08804808008f576ac788064080003d08001d345fba1001e088a7c0054d0a70c0042080160902e7e880aa24d6dc001e08257a700110882b00800be9026bc8838608002f90075bc8004080033b01356c803001b78c0078080106902b014800608b78ed000018813a0800b5d03386c801c080044f06219c803008007db0bb32c80240810d8100057c801207776000442eba5800120800757016dd48006080028300599880a0bc9688004408001330493a0807002a5400090080010707f320829008016db1186008036,
  0x8037a300d434804a08047710003b880ac080383304cc20806c04b5880066090219f00003c8086820a90006408802d90000a8842e081799f0013b481d20a48f8006623016c0014080016f07625c801cda2e24004e0cb9a0010808018eb001710800c08002ab0b54e88008bbe2a8000c29f3f000180990e00040094860001a02a4fc0052080011b08004fd029299000e080353b000fbc808a08003292929d880a80eaad800700262f800ec08053b9000fb0806a0802b9900ba2480e60e85b0012a08012470114e4812e08001a312fec083780803dc100161081ea080128f0233f4806608296db000630800608001f708003a1023425005c080e383001fe480303ba25400780801e4900cddc80165ac3300074080e1fd000ad8801610e3fc0002565d4800420803f65003fec806408027170e34b4803c080064700d6a480900800f6b45a8b4801a08009250b4ac0803408000b5029a1880180800407008a18803c,
  0x995700018080817d004d408050a18d600010080015d475e0083660802b6d0021fc80b608002930935c8803484e8e00068080112d007370804808001b1017c00800a16bf84000e080a94300049080120c2d2670000048016022c80001e7762ec008c0804c6702f204805808004c105466c802a096585100001880f6080007f05c97c804ab73ad800d01c573800d209f084011403ecf4000e961060001208bef39000014803c0281a4005a0801229044ed080780800509003ca080300808735001580800408001b102a01880380fe9d8006008010211c1848803a0809805000b6482d2080044338683082b001c8f00002080485b000d0480060802e97002440801c08010bb1e3018803201da94001e69cc6800240803eb9009d608012080abf500baec80100805ced00051c80204bb32400ac362394001e080548f001038807408000d30333a0801e46e8fc001608036350263b88036,
  0xbf2b800f0058e28002e08077f300447c800e08006790484d08006026ce400f617efa8007607e6fc016203787800080802a1d0397d88018080af4f00a86880640801e49002c40806808002a1163bd0800a0818c970015fc800c082e0c1000294800843003c0084d10aec001208002a5017f18800a09cb75d00000c802c080144d354aac80282278d400566a8fe00006080010d019a748006081f26d001568803c26eb700018080d5130002e0800612406c001c0804ffd0011f4808601f75000c6110fe400d040e63c00600255fc00060803df30341e88020063db800dc0269a0006206610c0142080141b0379f8802008004fd10d938806008026590078c8807808007f721d74884d8080808f0063d880443777d0000a0806c1900e7fc80020800dcd0111e8803a0800cfb0063548006080007fbadfc8802686e04c0060363b6c0070019794001e,
  0x80064d69a8bc800a080bfe1000570804824dce0006e04333c00c608010870ddfd88114080077976b4908010080065501ca708012657fb4001e080867d001410802a08057d30092f480320803d210004888180051d4803f6081e2bf000094823a0806b89000278806008056b1000f08801c080125f003cc080440800f0727f8a8802896c55800681db0a800b208001070294fc801e0800757005ef8800616e3e4003ca1a624006009be16d00000c8054080009704baec801a0853c150000e88012157a2c001c400ac4003c08016c30078b48054aedd4c006c59d5f4017001cc3c00641cfee4000e08010911997c080580240f0006c080214f0808688012bec35c00660800e75008d18801e08075d100648c81f20800a6100f1f880381cf838009602d41c009408005b300c29481b80bd241b000004824a2b46a0002408012cd080538800e0240640046087d5c70000908014,
  0x805f3300052881ca08061570099a4804801d90c008408019db0017cc8016080022d3fb670801808048190009c080380804f2d0017f0805a080078d05fcec804e0803bad021c808082082a2f3000054803e06a7000012a4d85c005808048b9033c8480aa149128027a089365b00009c804e0800095080021d063b59001e08f244001e0805cd700dd108206035b4c00940800a3902a714804808001cf03186c82a60801669007a4080c0876cc0006c0800b1500aba88014135f40004c08000e30800287042589002c08014b1003770800c08007091a1f5880307a9c18000c080025108c8c0804808014e70023b0800c08074e7003ec8808a0354ec008a2c6050003c06957801da02005c027608005cfa3a8a8800408001f3012e10803268067400e84845cc0080080298f01fd3c800a08034ff00193880540a1160002a08002ab008154803208041ef012bc880dc0802db50193b08078080007108000e9c20b8100f00802921000660800e,
  0x8020b1012d34800a1c5858009c09b7f0005c348988004023e848003017134800c6084a1850001a4826c20f06c011203a0b000060c6cb4002608037a3007348800608234d10005bc8018080397d00217c802a0b41b8008e8249640038ab22e4003439dd34013885821c00060801693075b88803e08053950086ec8012080017f043c1880340800977025e908062022f64000c0800199018c7c81a208003df074fd082b40806c2b002a08800c0803209000590808e6d89b4008c1cf15c0042068858002a0800d3f001a5c801e0809d3d00203880160801d9f007e0c803c1b65040162990f0000ec1739f802380802f6f00d33880120800fd100189c801208010b1050e50802a0800a133307d4804408e7bc001608028bd00ff78806206e6d40006678b9800460718740032080f2b300030880960802d8907c21c80be080151708c700809c,
  0x276db000380808ec70007608052080477101863c800808ee96900002c80ba05a338004e0805c0f019fc4801208000f105f3988012081807d00113c800c273f1c007233dfe800d208002339ac91c804c08002e30e9a848018080c7e10002c4815e080977f0002f0803c08003c7035f18835a1f7254003a080281f0a677080360801d1b000ccc80180800bc3003f3c801812a4c4003e082c8ed000b38813608006fb58020c802c0cd7fc1000004809a0d0e9001e6080022d1089b480ae971b680002040a44004e32a9e8002e34b564001e090fe1100003080681d73a000c6080065501d27c828208007ed12e8d080120801ba70c9f2c80be08016f727939080481328a0003e081c4a70019fc806c0c01c400b2080004720f9b88078080684500025880140800b8d1b1ed08030080259d001f70800a4db38c007808238c019a08003b3023308800a08028ed06fa14817602051800fa080224b132dbc8014,
  0x46cc54007cdbf684006e0a387cb0000088024080064107ef8081e60967b8b00001480ea0800137080085900e4a104ec771a880030080ae9d003ba880d25c66bc00100eae7c00680805d5b002b9c802a0841dad00004080d81053b000d00683700086030d34000a085569100003080300813d930004b0800c08192b5000558802a058464000e0e7f9800161454c4001818000078ca27c800608000251a0400802a08068ff00c324802a031638003208007b50039dc800a20862000120800c41069a2c803c085704001e088fbc70000d880060826b6d00008480cc0802f27000b94800c0c33cc008a08052e5004068841a1b12e40192a511a002400801ddb005be0804455190800780830d57000068803405b68000203db4c0002e2ac7140018c47c7c004e2e420800140c2a10004632cdb400081c4654001e0804ce10056988004,
  0xd6280801320d527400ac5a236400b42395ec02c0080049d09fee4804208008e10bcde0804867bd9000469b567400260800d0305cff8804003fa68007e1bfef4002a080103f1999c880061780740020520544001216455800065683cc0006081c4330000a0801e106594001c08f754000e08670d3000130804e169bbc0022080a18d007bf080080803c5b001c6080280800185080056501e8d1002a0801a110c3aec807e080c1150003c080a206c50400560802bfd002b90856808017f30af800800253c93c00283def84001a080a5a300093880c008a8353000068803c0800cb31ec380800c080087100d238802825cf68009c08012b9052da08018080371b0008108026080684d0005fc80342c44ec00c60807bb30002108042080074501077c80360823c51000180805ca25588005e08041ab003b04800226847800180809c2b004b088010080247f001518800e,
  0x80163d029c84805a0ffeb0002a08089810009a4803c0c97cc0012080031d00e60080340841b790003d880086aeb1800040800bf501e480806c08198170000a880263ef7ec00040800be102f994805008041b701c79c80101b4284004a08000710afd00801808167ef000ad0800cb0db78001ca87680007a080101f005b7c84681b1f040022085345b00031884560d182c001e0801d69004230800c082e46b0000d8802410000115343f0802a1bc7bc006e1b0200002e0801327069174808c08001cf14c32c805207bf480026090c0a500001c801e0807255000260807208000ad0abdf48006093db4b000010805e08012bf054e4c80082c2dec000a08000bf01f1d0801408001df0561588052080606b000d7480020887df9000040804603144c0026084f90d0000f8803adae38c0002130ff000a80800095080010f17bf6100780800f4f006130808208029ed0687cc80b40800265049c148120080076d00464482de,
  0x2e044004e36ce70002a080102b047a0c807208004b13266b8803809912800581b4c0800a203693c00560801d3905e1c8803616fe1c00e402b51c01b6080080f40bcf882e20800d2101624482e80934e0f00003480e408027730014148070032454001a084f47d0000f8800a080327705dc84802a08015412c5fb0806203c814008e08002e300591080183feca0001e9d7fac001205c1000008080078d03241080220802c810146dc801a01dc180186473ca4000a0802bbd00a2a88012080152b04fa1c800208042530028f0800c0a4e58002808006112913d8800cd08ff0000e08047dd035fa4800a0801cc90a5480805a0800d3d004d4c805c0800e950609dc8016020b08013e50ba7c0072b142180008080035b00dfd8808208000a306db9c883a2b9200002a080883d01208480365d3fc0005008000a33e9f20801226f2f4006005ef3c000c,
  0x6b607c00920803d910022d082d630a4e402b2c9d880009a08431ff00018c808a502398004ecc9714000e2c9180000a080015d00ba3c80540800283080049d015fb5001a1f69d0009a08003a93410dc800208000710aae88801c46716000a202b2b4000c0fc27c005c35fb3c0018073e44001e066ce0000a08002ef87c54c800c0800bcf3e6e44800e08065a1000718801e08177d30009f4808208011450025c880060800f5b0e211c8068080d85500049480b2080025126fe988006080642b000aa480500816493000284827608005095ef1c08534065518012a080118d32e40480380800469007354808a0800779825400800a02e92c002ac17148008a44b4f400480806a670002f4805408001b1080023b01b4bd0006080009d0800617036fc10026089feb900002c801e0878ee900008880608fb9580052081c0c90001a4801201dcd00018080041b00bd008026080708d0015f4801c03467400d8,
  0x87546f00006c801e0801aa70ab210808408616df0000d8802408004fd034620801e089634000c0e3f04008078e024002a0a980f300000880580801a87000e88820608df42d00004480460800581482730812c0c2928004808003ad0047b8812c04263000140885c75000028805208027af000e1c800c08016cf0082a480140801d7500559c801e3e6a38007edac104000c0c3164009c081c1d10000a480420800bfb002e4880581fab3800382219c800820801b2f012d5c80ae080207d04fbd8805c053da000f43097c8034a09a3e400360bd698003c08012d1087e80804602c63401400819ce50016b480360800eef009248807c08003cb044a90801a0801b370066ac824643b6b0000a0800101064e9c801801f6d40044080747b007da48016080e951000b58805008003550310a8802208002bd133a4c8018080217d00384c80980262340036080184900cab8800422806000f6,
  0x41d20004e09213401540801f9107785c80cc12cc3c0008080083f01967c8004081d539000c3c800e01f550000c0800a3d013c1880d00800ae7019db8820007b728001804574800cc0804511004cd08048238700002a08008e9017294801c024b1c00de08006c55ac94880320809a75000544804c3d44fc0038080be5d00775c803058420c0094080133700326481b6d471680194080a5dd0018508142080031300687c810a55854800120816c630012bc805216bcf0001444a958007c0800bb7032c108030082a3c100009080120800db70222548012b0b128000205ef4c0018080107310b79480109b3dcc02d2022a3000de96988400720800b89029290804008021e90027308008af5320003a0800dff00a05c801a2bbfc801783fdf6801b80800a75005bb8807003c918007a08001b102482c801e9c8d9800e4655a00000a,
  0x80d06f00093c802008069830181b48130080486d02fc1c800e0278780060074558001cda50e000840c9e58006eb260ac023a0af50805da284e8c00620805419013010801e59b744005803ddac000c06d77c000c3f7044005c3fe794004608522a70000308024080085f115c38800c0800a6701cb308038081399f001ca080a60297cc009260bd50005a0c8f3c001c089874002c08033ad009514805208077d50005888078080078b02f8388060264a0800680268d8012a0748bc00120801f011259d0804e20b77c002c3e144c000c4e928c004e0f93b8000a0800251007d9480484f449c00260800a850393e8804c0bac6005ac08002bd7ef97880f208019c7000c7c801c0801d710990fc8020080025f00e234801e0804997000fb080101d76f0004a0805c8900344c800a080036d099ee8800c03ad700038,
  0x323c801360e6cf4005608003c7030640801208119cb002534801c01b24c053c0800f430531ec807605688000ae0800c7301a724805074aab4010207918000403846000006080155f057e7c800ca85cac003e08003d1038a20801e0b757810000048006080d7a100039880fc5e6760013c90c4380006204c3c0006080017b08001b10da7f100fc01f7b8001e080683f00ea0c802a071268000e0ac4e400542bd2e40016041bc8001408008ad00827081c0080082902faf084680800bc316ab2080a2081a59300063c80120800985010ab88030080e07b0004c8801408003fb078b308024891f28002e08003a932e0ec804408000a74a980c8054080d1bd000274800c080429d000d64800608070ff000d4880c0080022db78db88064080580d000930806e9b9794001e08a1c77000038800c3edd400090080089b007660801808002e71a1a10801008002ab10bff08018080016700fa208006,
  0x804e1903c11480500ba36400122a8810000a915d8c00388842cc000608007b50a57a0800a138aa4000608003f51fc5c0805c080059f01d468800c0801db302e550804e08022f70aae648094082072f001374818e0481f00006100004914ca74804008109b7002694803852180c00d8080214f001a2c80d208012df04934080180c37f0002e0808f69001734803e1f0348001c080020b1bc6008018080028d12a8f080800805209031070800a126d8c009610515002180803ad50012e081ae158f1c036c08001df0389f48012084fe8b000198804e6db0b400020805261022d98800c04eef0005a080184d06611c801008001c908006a100f0b5007808007b5004344806e827ad00030086767b000110804c0800f310122e880aa24218c0004b470ec00181140fc002031505c008a0803ee1000d5881c0080052f01d53880202963a8000a0844bed0002f4801208000a70b94608044,
  0x57bee0023a0e7da4003c08ef929000024801eccd9f8000e06019c000c08039b30009a48012180000d63d9a080300800281250300803c0705f8001801ca080024d081d000540801c81000b78801223a3a400420800a675bebc0802e21984c001478f89c001008011810066e48036070b9000741134380046080c8ed000dd48188080a2bb000b3c821002077400e8080016118aadc80f2081276100026881e07ef1e803000800edb001ef8804208022e103284c801e080368f0008f8802e11c07c005a01d0b800720803b11008cac8006032658001a0800e9b0011bc800a5500500008029480001608002bd011544805a08003b9049b60804a0800dd3784534818408258070003e4815008027b300222c812e0800301c2e7c8800a080035514e68c81520cdd30000408000a308000d30239b9001e01e86400bc01d09c02920800f0d02e29081c408004fd00c3c8809a,
  0x5a72400dc1a9bd4000807d48c00b212de00005408003c70163088026054fac001e2cd77000161baee40042080051513e2a080021f7134010c08343c009008ca421000024807223e800004808016f90020d0807208188ef000c0c80566f9be0011811dff0001808008ef007380801a0e3bfc00786477ec012608013f3034e50849808501730000a08066c3f41c00340364bc004e0800e9b002b50803c08008dd003af880f808000355a903880180800101290ca8802e08129d3002274800e0800305312a0080180809ac3009070802e08044530044948072080051101a0d0801a08016b519c13c80120802ce9019238801c08001910e100080aa96060400047b9ad4000e2b1068000a2ac69c002a0801d3f02f3a080360808f990088bc80080ae96402140802a890072b4805a080132d0022f880cc1893f001380800151012fc08396084084700006c805a,
  0x801543007df4802608003a901001080160800d87001e84803c080013711f19c81d60809b930001a08030086a67f0000408238080464500d6b081f8081ba3d0013e0814608089cf00341c804e081fb9100144881380800b7b031268800408024c5000e4080180819661000bd0800c08018430d315880664d9f640062081d2fd0000c88040221b9800aa3c4f6c00a0080291106420c80a401fb640004080568f0203ac80260800883268f18807c081ccd50018c08072020d5400f008012310315b4805c080c6dd00017c8004048c84002608086090050b0803c08003374b49d880300800905008318802a0804429000554802e0814855000af884620800481003c3c8120d2d8fc003844111c0060140384001808003a90453a4800a0337b0000608036e30031ec80022ab4a000420231dc004c030fb40008091875900001c8048087869b00005c806c080170f000a24802e080215b00183080980800cbb3f8a4082aa0abdd40020,
  0x80080500380480620810d810000e88018228188004e08163f7000604800a080359904d328805408002a5080042500f541028a07fe5c014e37c6b0002a35e404002a080e453000c78808c9432b0003a0801b4f001d4c800e053cc000465e7604004e7378f8003008000fb00ead8800c0d66e0000634bc6c0006a5d51800cc080e70d000c908050085fc590000d0809608050b700902c80040806f3d00bba4804208014800e69957f40064d3e0cc00060807baf00163880440800515002ff0801c080042d0061f88078080b6e30066a8803248d3340208081075d0001a48012081cb190009f080720828f430009fc810a080d6ed00041881f008000970fa878806e080469d0015d4809480fc7c01280800d13011bf480b45d4b4c005e0800923003c60801e0f798c00600af914000c0800e5900102c803212a9a8003622b5cc000608001a50309d08058080004f047dc08042,
  0x800053080015d09cf9100080804c5501058080600304c0005408001df080024b014d690040080008b03a4e8801e080003b08000470423b5001205ee4800720800b9916b54c800608010c9128928804a08020b102099c80a0019e0c00680cd1a7b00000480040c522c008a48a2d8003e04cd6c0012b929b801bc0885bb30000b0807c2d4578009608002770c2cdc852e081ba250000908240080009508000c1120cf1004809a0e00002080f8c9000ecc803a019c3800380a9e3af000008800c080006d059ce080780bec3000460804b3b00b6948026028568002a10eeec00124d726000160878d3300012c8026081e4d9000188800a08001f72689448014259f6c007208001eb00db08804e085317300017c80280c204c001e08003550c13e0801426b498000a0828bbb0001a4803e0800e710cc2d8803c3bdbb0003c0803b5300065880060806421002e94802a0800d0103fcc8811808001750688f880f20804dc9000374801c,
  0x3bc0240138cf4c7c001c02b3bc001a0904d8001603d824001e080384700e5b0801e0b44ec002a08000e37a91c08002157654005a027d880004028b0000968fd4d4011408017330066fc82540843abf00008c822e08028ed00758880ac0800209086d3080b6080155f000ac4803c0801ebb001844801c0810259001e3c800c0801273006f2480080732bc008a2d2d58009a707b2c00320924e000289176d000c604ab8c003e08110c5000698813621be2c007e0804459000360801408002570599c8802a08013ff0200e4801e526778008208023c90052bc802a080047f0b9d3080020800f314e9d7c805840e7a4002608027170077b080400cefd0000e086789d000074800a080668b00f720802a081ab8d0000b4801e08003a1003ed080841bd96802c60800a491bd4b480e8225c0c03f2080077900af1881200800115035bb88012084d4dd00008c800a,
  0x80031d01344482d033a13c007e08189f5001dc8800604a0b4000408020b900270c8018019efc001e0800ce323e5a88066080688700132c801e0802fd104cbf0801408e3867000068801e087f0ff00002c8028080581502e6ec8012080594b000dc8801208001255d96fc806c080a9a3001e848038080113902e99c80100804273001b6c8248080068314996c80c60856eed00031081e6080037101bfec844e01ee8800900290580018080cb05001bd88042a82a0c006c0820ec003e019ee0001e080963b0029ec802238d960000602fb74000803fb8400a290cec0001808072fd005fb0800c084217500011880280424c800300805107004db88024080974300018081463a53f402340802fb3001034804c39ae54017a166e0000240bcc5800060807beb0103ec808c0804807000adc801e0801d1b03888880b8080013908032880080831499000308819879b968010c08002cf062af080fe,
  0x800199045630805c01cbb80012131e1c000c0801aab000914807e080002ba32c80813608000b558113c8090d03ca4002465ca0c00c00800059044eec80080801ead002fbc800c031d24004e0802dc703ae58806c091b51f000010803c591968002408363f50004f080400800dd5006ab080020801433039634856839ce040008080016702e54c80821cb4c8002045bf0800ba0640dc00540800593005edc8036090469300002080822b5dec0054080ef9f00075c806008243cd00057c8078071c4c003c08003d70073bc802412b9c4003c08008db02cafc80500804eb3031094801808007cd05996c80a60480f000064e0804003009b0a3700000c80323af36000040801d091997588062080027700eccc80220801d89027e10803008019c7000b70803c1c4f28002004d7580022097d6b300000c80de080011508002cf00d099014c02f02001c00800565030de0827e080092b01d6a48108,
  0x804c4b0031bc80540800ffb00186c80245b3d7c0008080021d022e2c809608148d30001c080060607e400a2d23f70000c0d47f8003a080004f0800097051505001408036cd00187480a8145e7c01da0802d1d00564881a40800de5003f5081ce3948a4040e080157f0862e8800a36a764005c0800fbb0100648012080e25b002b188006080266f0442e4803c217aa400040800049080069d04ba75002a8016d8000685ff5c000c080048b1e82ec803e02d038000a024dbc003608076db0002e8805410001af19d760805608034ff00226c802208003fb0092d0803008001010c9090807808000a308003d705ad210036080399b000d8c80681df41c0052080044f00690080960801511110274803c59a024005a0b69b80030112608002a09b1cc001e855048002c01c5a000a8253cf001ea08f3c4031408005f30e48a4800a072600000c080037711d9788012080025f0896ac802a,
  0x804fdb0021b0807e08001fd00931c801e080023b9409a880a2019cfc001008050a100788480063f5c58001e0800e57005dcc80143ad0d4001c0ab59400a8197db4012608001cd04b2708150040dd0000c080017f546cd88066080621d00059482cc08008ef002d8c826a08030fd0020c0800608673f300005c801cc6d68c0006088650000c0801a93004b78802a08000f1080013712fa8d005a01a910002a0801ea112e31c801808000c10b2bcc812216bfb800a205650400ac0beecc0002d70468002e08161a1000294809e437090000a08dcca900006c801a4866e8001e9fe66c052604878000960800abd00525c804210569001740800b3f0ea948815e080934300231480344d75940006080281f09d488805a15717c009817c1f400160352680048080015b2acf48801a0800989003fd4800a142cb0002c8d848800100800d550019c88036,
  0x87f78001e0843fdb00012c8044056744000408201bf0000cc80b49a94c400da080599f014aa080ea080094f0bd2d482b20f62c802a408002dd0196e08002aa9e6c00660dbaf00036157274001008019150401c4802408002cf074ff4803e048100000c08000df0106e8800a080016f080018d06438d001a08002950056e0801c080007103c1088014080055d7b3ac0800a0800e750162b480484209b40098080b327001c548096080049d00664080340898771000018803c274920004e090fe401d4080037107766482ca08038c90004f8849a8ca74c003a7f4d600030080feb3004c808042080470f000c9c806e07e6200022080eb810002c4806e080083302d200800c026318001e01a5cc000c080208900bd64800c080a279006a34803644e0f0004608004c11aac6c800e0820fef000f08802402416000182b97f0000a0558b4006605ad500072080076104a9c480ce,
  0x8264070006d8801a0800833037114805809084c01a0194d04002a0800f5313dc60803408001b7080038b035299008a080074b00ea24806c3e18ac000c04365c00323c70d000221710540006080ba2b004b008080080103d00740080e8080238f09aa10803043cef0009202194c049c80cacc001e0817c630001388014378a30006c0800b47001f8880fc380b40027c0805093000b1880e408043f9000b80801608054eb0012fc804e82f5a8000e0800c5f01df6c80160989700006082460500012c802a08000b30500d080060a411b700000c803c02b16400d408073c900ca94801e1595c8019208c601d00001c826a9c7430008a08016af00e1a4805a08002a50077188022080802300501c801eaf98780012a3b02400480801fe100c66c80060ad508003c090e67300003080660801d53000a14802a5d1cb000301b8910003c0264a801a608013f906789480b2,
  0x80421f01625480aa082aa3900029080040688980062091238b0000148004868d94001440bca40012024290003c080e6e90009688012db2c5c000a0800067080016f30b4c10002080a4c3000cec806c04afec001e080009d08001cd024d89008a0369bc041a081d63300016083420801f0d08afc480060905587000010809c080139d00a4488010080074f009588800e0800b51001a74809a0809127001008803c15fc30006008034ff07ddf0800e080159100cc64802a5000002b967e8c08e16be34001a8765f000280803d97036de0801a080df990069c480d008005fb00c9e480020803209000f88808208008ef011e5c80180800b47064f5c800c3d764c0014080181d005b04809a080018d0496e0803808007bb1f09f0812408012412982d880a80801345027d08823c4535e0020a0805a77008a7480f608168d10000a08040080bd9d004da080620816fa90000ec81e019c604000a0c1ab800304f5768003c0800305005eb0806c,
  0x8013070856ac80462c8b00001a4c0444001c0800923004e9c80560800fd3006778822631efe402666b1bf0016808610e7000200802808001370601b080240800fa700e98880ccb8e030000208128e30020ec8010080cb2900021c804803af2c00301c5cb400e60a77100354087c043000038800c044050002408019ab017908802801e168001e0abcfc009603f570000c082b780002080150b005dc4800429b674009808002ab01d36c8094080fc6500129c8086081c83d000278800c080c1e100013080785173a000240883fc3000028800a080076108007cf002e2d000c082d27d000054806e08276e30002f08028158a000030a09ce0004801b93003c60801543353d8484262234b8003c0800b572969408012085f2c00540811ce900069c807a0800503048b008030186ce000280800df3004950805a1e5f34000c6bd6240044080074b02d9ac804c,
  0x80017b043ee08016080e695001b9c80320948913000010804805ba80001c1cb1680020bdb4c8000608787270000648040104754006c0801ca30021cc8030080050b007bfc80087fa2cc000c4ce2bc00120800d8707fb38804802cfd800640800d1f00db6080da0804bb3000e8c8070083b8570001a48048096d14001e0800d3f0bf1c0816808006d3754f50822e2fd92401880b02c4003a02625002e808003b303e7c0800e0802717000c4c81920801c8101d3808016085a10f000084802608097d9002e18801c0800b11019a70803608001396744b4802608000c1037a7880129ab81400660f2648001608134350001bc80800804d5900c56c800c08001071b8554805201d7c0009e0809f730004b4800a080095f01677080d486bef80040080080f039048803c08b653d000030802008000df080051101bc11008a0818a870000ac82c208007cd00ba488122080061104c28c80106ddea4002c06d57c0018,
  0x58c6bc0012096fb83000018800c655b9000aa08001d31c5b84800a0801723127038802c1ca71000063e5c3c003c0d5fc4001208064c9001528807e0804a6b00847c80e8afdf3400c20806f7900173880782875e805fe08014e70c3f0c80840806caf00fc6c8212081ace10006e080120a0d6c00040800dd300162c8042052e30003e0802aeb00175c801208024170627b0802808004c101a9408014080071311808880340800ae51eb4f0806208168dd0001c4800410a15400140dc3640046080031d009f90801204c4dc001208014e302191880683d1df800242be3b0002208015f70116f480781025f400300801a7b001eb4810408288d300042480ee1625e8009008009c70117a8802008004271226088186080ca8d000764806a0804ad5041f2880120800c2f009e9483900910f1500003c8296080d4630008a8816001d988003205a00400360801ef700b6d880ba0803cf700197c8042,
  0x3235000280800eb901506080080816a0900101080a80800371024040805e08002e7191514803608001c1029898801e2260a4001aacd7280012082f831000074812a0249f002e449b99800fc08271fd000e90801c080023b00f9d8804408003fd013c7080165948040066048b88011a080044919a07c8050080d48900022c81aa08000c5020b7080c0080033b009530804c08004a310e7c880062b781400068d126000084752b0006608002a500c83c817a17ce7000361317a4012c08002e3131abc802807b7d400300c1674002a148d8800663be59c00d8080614b0079a48122033c98001c080289f00147080b67fba84029204d4c00140080236b01084080825e5f0c000e0800eb70178a081740e6588003608004bd06ff34812c08015bb005f5c8010080096b0118ec801e323d48000e080153d006c7c80400800fd90027b4803c7ad69c000c,
  0x800727074130801239f30c00420800c2f125b6880140a468001080ae4d000180800185016dc080461b90fc00142c0c2400160800c8300222082580a443003e602a52c00fc128bcc00420800527009a88803c08017b9290db0805808005a701f5c0800699a44c000608029870126d8800807d828000403cf90001e1d7f6c01f40806a2b0017bc8028d82d6c0032081d63f000148815a09730bf000024800c08049370025bc80268202a000100d1a00004e0800397267bc4802a51fb10000ebb68ac003642f9b80084497980001e19894c02084b56dc009601dec80050080060790002880ee5b068c027e080006706c6b082c80c3300001408000c1080028704d529004202068c000a08098a7001740802a08003c7032fdc8008090f1fb00003480240833ffb000824807c080082701b2ac803204169800160801b73001194800e,
  0x80011b685260803e08fd2fd000014800a08000b3023af0804aae74e40022080017508c0b880021985fc005a01f040001eb2b0c4001608005991c6698806c080000d08002e75eec01006810a8d0034c862818021c147f60024005a0600054080276b026fb88002b26a9c004608085a3000528802c0c08b0002808041b7001200804208000fb018b64801e04e840001208001df2930048014080526100352c804c07662c0014080571f0013e4805a9935800042027bb4006621cad00046080018552e3e48020022e4400580801fbb005784807408023b1001cc4803c08005290036bc804218a370016809f800024005348002f81d8350006e080271907a9a4802a08002a10e302080581f01d000626c356c00160380400224052438004c3ac020004e0e9eec00ce084876100006880820800065040c8c801e0800b03015cd8800c,
  0x2e9488000e0800c911a1e1480540801357010a848034081234d0036248030291cb4002008171950001f4805e08007730051c080e008074b700200080400800119369780806c22ae9801ac080164518f1d081da0807c690019c480c60f4ab00048080051b00ef808042201af40010083cc47000204801e084cf85000120801a0b633c000a68b48800180e500800683a6388009a052dc400d208003e530c18084d008004bd06886080b204cf44000808005ad03e0bc800452acf4001801aa6c00fc05a744003008010a30482dc80200b82a4001c01d454007a08413b90000508030ade8100040080210d00273081646d7638008e0800107b42f94800e479a7000240808ebd00773880540b4160004608250150010148054080340f003384800208737b100002880285ecf68000ca41600006e080364f0026e48088080356f0021e48006030b280054,
  0x80004f03787880b009332a7000028806605c5fc003a08028bb0019c880b6a9b824002e0801e1700d590800e080094d004b1c803408056b101aba48024080003b0fec0480140df82c0078080003d3ab844801e01c390008a5c42e40046080db8f004e3080060306e4008a0807597000bd0825e03c0fc0372a5bc7000143182d80018082e2dd00099880a001f18800080f3658008408003fd080055d003861001e43f9ac00c4080271708fdcc802608008db48e8f0804808002f5006b808004132258006c7684e0000212f70c00420509d8003a24635401d0b865ec0124273f0c00142979dc007602ec3800da01b5bc00300802831000d64809c080d92500089c8022281bc8000c08009a90a5000804406cd7802820295f4024402a3b4001e38d6f000262ad57c0004080275500315c805a080061711a1c88030,
  0xa3fd40002b8508000760800b5d05b89c80663b69e8001a436d1400220800fa30027f0807e06ab9c0068080460100057480480807e790072dc812a22d220004233422400146ff0ec004c08058a3003c84803c0834c3100024c814008014b116acb4811e79b55805ae080169f00c3d48004176e8c005409010d10000248014db890c00160800407013068800e0bad4310000048066080082704c220804627798c00140a166c001c093d3fb00000c80360800d3d410478807e085d9fb000054815e08000bf0440f080480a9c40001c0299e80002baf52c000a080004f02d870803e0585f400c0080c59b002444804208003010a37f0800408011050e74688018028248002a08002510067d48002080045d012fa0809608028d506236c85fa0ae04001fc080014b1b87a8806e08e2019000014800408918950000cc807e051f18000808000c71f2d88800a080323500861c8006,
  0x8020470164748052080060d04ffc880c6080010766c4bc802a085a0f10001f8805608093b300026c80b4050d5c000a080099b04fbf0801e068754010e515658065c581de001a8021c90008c8e4f780066080028d08003550149fd0012083b8c7000088800a0cec7c00600d2bac003c65d51c001e08000fb011e80800608005bf00c41480080846f6d00003480100a41e4001a84cc10006008e030001e069a3c004008026dd018f3c803c08007bb029064807405b70c003605c9f8000a080160702192480180801ca50010448038080076d0e666c8030080123100ae1c802413187c000408062e9000594801a15eed000240270680184080063d1d95e080500273400012024b6c059e39df20003c0800e7101a9b88038162ed80060057058002a03f0c400d20800623076e4080ee08004e123bdc480204f48ac0076080013361d4d8805a,
  0x8004bd00b8f0801608000b3080023906042d00143c785c002e214620006e080008b043bac80520805f63016b60802a08027c10022d48032313318009a048e6400a208000d308001a502ed11006230ac0400f00804739001c548004080878f002c7c80060838435000048807208000ad01a19c815698ecf8006e04e5e4006008105cd001cfc803a080b0b1001e18852e38475c007e022ec0004a0b28d4002872291c00605ced4c00840976140008023b040090080e9170002748024080150b1e45ec801e834aa0003c080774b002af88016080134f00fe348030082644d0000b4808609ffdff000010803008004ff0382f0801e080068504d384800c0819489000484802407a15c000a4f95c000781c04d0004a079cb40078074d6400360800223035960800a072714000e07c6d0004e0801d0903fd04800408001a300b2ec8096080062f08c9a0805a0800851005d248008,
  0xc3c2f0002a0804c1503c134802e3ad5e0003c081b7bd000348806209c481500001c802802d4440090080024100e34c801208037ab00825081264ffa6400140801c27000d1c80243416ec005403238c002e08006cd0b0a9080140d8dd8006c0943989000010810008ec50f00003080a46511d800b886ec6801dc107360005414e0b8032a05b09c01de0800d010c514880a40509e0000a3a235400061791c0000e080f7810021dc8006846e08001602d714006e08070870003d0804c01b0480002540a24003a08018070b538080200801e6d06af408034080a387003018805a4d04e400660800133019f98836e05603c006a5515c80018080230b005328800c080a1ed0002a0800608023b104824c80442792bc001e0824300028098ac00380080c8f9004f408180080e16d00034081aa08103e50004048040070a7c000e,
  0x80083f03ef80803a08001b1063f0c801e08029210100b08018080028d02316080b008010250271c0805408000ef07f35880161fce3c004204ef48006601f164005064324c01aa0574d8012462d72001740438480098080035904f98880400800c891391e8804879c458003c08000e308304080320800ceb5f1f7c801e08087b30073a0807808373db00023082aa13ccbc0056d7f990025c24ba1800980807f8d0035f8819001bd08001a08000b308001d301b81501200910ac004c0807a0f0002ac80380804b430093bc800a080040702c178802005b2c8004215c17c00345a2814005a07d6b8004a080327700089c80040805f5d0006848006080015d0317d0808c1ad3c80058096e2800e40800ce5002d00801408000fb045308800a0801c3d000dd480c60809f77000888806808006bb29d1e880fa0800f43339da4835008003df011d14801e117cb8007c21aaa00008,
  0xc19cc000602f648001201c59400540fc8a4002e08113810004e0803e0806a3700cb5c80220800869064c2080120801ead11a5048008080224b001acc8004080a74d005bec801e08001f305b548809208006d300274c816c057a5c004e0809e4700ecd0805c0812f31000a488012b8adc4001c08007cd00981c803008005cb005a548276b9f6d0037408004cf11ff48803a080beb70001a480482e211400440458e400043a1334005608029ab02e388809003bc0800d811edd80124020e5000e60814e2d00064c800a080008908091080320800a6100f3ec803c08041bf001e4c800c3bb7ec002408012d100b89c80a8081019f0000ec806a080249b009990804414b858000c0803e2300c410805e046614002a08054490021c0803005ef2000ae07611c0092080ce510004a081aa08178910000bc80d208007c30626a8823e052c2c001e08b066900003080861898b40012,
  0x83834500006c8024082b3570009fc801408003a9080064100824d0076080143b00c0c0805a0800c7301a4cc80d8b6c0dc06688e0a5c000c382a0c006c090a197000044803c04848400acd5942c00540800a971db13480241000047202074800c0ac068100000c805cd1cb7c007c08001af08f274800615b53800500b9bd8005401b2c00024081930f0017d880120801b4703095c80460801e1300376880020840e3b0000d4803001a99c003a080005914613080440dc5380006080875900df7c81360806bbd01d2b0809e082a197000694801c080062f004efc80b6080250707469080c41afb6804ac0832dfb0002b080a608109990001a48062082f4a70000e0803c08013af00509880c0254b580012029a4400360811a91001a38808a0a576c003a08010f12a38d0800c0801dd7004b78803c08011a5349680802a0801d6900330c800805e114001e12bf6000760931b9700000c80b003656c01e0,
  0x8001eb02e844800a080076d0023d080501c5230010c080139f053d18804e0800083080029502931d00aa08ce17900003880d60263c4007e41d1800042080810d0016a480ec2c9674001e08013ff0039f8800c45e590001c0800f4301ed98804a1ad19c00be0803d9d0599b8803008021a10014b8806e166bac007e08003cb00ca9080cab75124004e0800617003720807e4aaf84005008587402a60b6338044e08004251d20bc801208002cf0074888008904e08003a080067f0070ec800e08031ed000c988010162558007e08015b5043b24802c0c3a840028100006109ffb4810a0800043c9d300808a1f56ac00100800409712c7480720810933003888804208002d712f984802a56d8d0000c283a580024a76010002c0451b8002ea7b08c0002306e980012081c46f000bd48070080008b080042d027f250008ae802c00220801517001da080120c26640030,
  0x80083f0032a8818008013f3050468819008008ad00496880e4223f800050055be0001823a430006a0801933003cb4800c09ac44002a0801e2f00b430807408004630708c8800a29e44c005a08001f3152ac0802a08000e30b919c8042080070900ff48802c08026d5000f10800a02ed04003008086a500173480c60801139134fd08228080006d08006b9039e41003e080b6390001848064081f6270000cc8060090280500002480380809ce9000bd4801803346c001e40b5e0003608009590c65148076025a5801bc2bc2f0009c080120d4994b882660800fb50388e48072862b28000a0800095080009d06f8ad001a08b918f000020801208456490000d480a6080017b009ed0804a0800c41360cd4801008009ef543da4801808001e701cd64807a08016f71aac08818c0841e3f000500835a08029f300092c802e08004c701b1b0801208025310006e480b402bc2c0002080038b008ea0802e0813dbf00029480260ba0f8000450001000e6,
  0xba900004801d73000f8080ae71000c8082b20800b5d235064802808002e300ce04805c08009eb4d536c800c0800fb30011ec800a08005cb323f2880a4213ca0004c0803ca700334882400801d7d0007f8814008a96c9000028805e081686d0001748030080095500a134800208011d7006148801c0870dfb0001b08020020470004003111001fe0ab29400fe1affa80082080197902c76c809608e24802602e94380022080014b0924fc804e4d2968001a08183d90008148028080f79d0045e4801408050c9037a5480ae080094f004ca080480ce330001208000bf0afe7c8034080013929fd0c80b4080f7690002dc8116ca9d300048080253d000e2081c8080006d08000c10b1a310004bb8e58004202fcc4001809462a900000c80a48bc6ac0054080483101ab0c80640800a5700b81480f20989a8005a0805989015f1c801c6765b400d80582540024c740c4013a64c7e0021c,
  0x8003fd018c5480440216f4002e0800035080099b049081002c062c18015408007f716d580804209a744500000c80cc0800407070674800608005c9019368808a2740ec003016344c002043461404ce031378012c0803c430042d08048080095900256080600e0ba000a008008f9d78f2080182722b00006082616700030c8054081f2a90002ac8006081b3470017708018080d715002a00801a09af4c0054080c3a70016fc80ae0809c2f0062f8811823e668001411af1000106a5ab00030080096b0157508026080319102fbfc80820800f59094020800c0f2208001e080090507152c8096080a6930080a0808aa82ab4040e07dc1000180802a890027c082c65ce28c00161bd0f800265672e40066b579b000224f5b04003c519fe4005c0cebe40018080083304cbf4800a0ed7f8001208012af000ccc8062080025f01aef0801e040bdc000a,
  0x80018513cf4881722ba40c01700b9fb4500000480060800b1b46932880101cd8f800a40802881071ea0800a0801f751057bc8002085aa6f0002a8801c08013490143d08060080067f0039f080e6111bfc019e63ff2801420648fc008017da6c00105025fc0056102cc800040818a9100045080320801a11001084801208000b5093f68806a080116f09cf3c802a0811ff90012c0801e0842e4d0001a480120319e000543532f8001e297864000c0802287000aa480c608000b3078828802694352c0294083f07d0005b4846e029588003606bc0c000a0802bcd05dee880b00802395000718805e2639c4001a6a8838000a081447f0000cc806c49bce4004214596802122442c4003c08083350002a4802208001d364e5b8801208008a59d362c801e04de68000c1cf3b000260842a4b0002448016081695700019880620830ffb00067c80180800755005ca48010,
  0x803cf700465c80060803eb904c3988012dbfe4c000602d5e8004a08041ef002f8c804608038cf03a968805608251e700043c8034080302907740c83660edbe80018080728f006168802c080162500571080041178b800bc65da10001c92c6b800687e8258001e080080f0073ac811a080051700f598849c105de0009e58f54c001e01e928002a0807e0500a22c804008014712d98dc8014080074b03c8a480a2085cfa7000028801608055fd00035480080800d4f00193c80220802d9d012a08801a45d5bc000c080475d004cac80060851a390000b0800408005fb0050e8802001d5a800580800b9b13e2e8800c0801a872070008044035a2800460808a7700f66c803c096e0d900000c81a0080017b04aa4480542dcab400c46740c402120815043000520816c06aff80066082c22b00009c803c11e88400307cc77c003008000b3078ec480140f328c00349b17bc012e,
  0x828ccd0000fc801a0800c31005b10801c08767800061cfd64001e0f83d0001498a08800ca08005cb0440ac800e2627380042081f2f5000a6480ee084d9e30001f8814c080001d2b5f2082468e541c02045d95b400040e061c003034fc74000e73d878006408000c103bb8081280847a53000050819807ea00000a71eac4002a08047a500034880b4080000d185f10806808003c7005fe0804069af2000b6080010708004cf038dc5001608006ad2da4e88038335398000a23726400a2080004f120480801808000e93d4f108006084b82900003c800e16d73800ae02d05c00168dcde000360801d7b0392048158244ae402be108d580046080247f07b0fc813a08270430000e88022080e3290013bc802408014b7002874808c5461dc009008000b5080068301d7dd018a08000970635d0823c3f719800a8080467b001e5880240800599050f20804008001bb080055d009a210006,
  0x82fe49000078809e8b902400040df734002a0815da900048080ae02415c003802b8dc0090080028d080057700a5f5000c08000e90fc01c8052b89a280012080087102c574801e080b4e30002588008a4a7d8005480564002bc08006f1004548812c08a1a43000030801a3094e4007e080080f00f04080180d41100048080007f21c500805e0c531c003008029f3004944800c8dd554005a080a7ed001278800e40fd0c006a9798a80014142a0000040804d950010f8808608006d902b77482d6081aa5300034080a608004ff06053480ea8c3820003e035584003603f2680072811804000c0492dc0034323b2c002a046f80003008024410cd620803212ddbc002a38430800ae03e80c0016cd992000d40808eb100029880700810ec50000d882d611925c00620e6f080024b870200006080017f00bbe48058,
  0x8002ab05f448800609f71400500808a4f000b8480060800493003a10804c080085f05287880141d44d000360800d2d25363c8006086443f0000c88040080006d02350881aa0800e5902d834803c084ef37000384802c08000d308001f308153d001213bd10003c087278003ca2fe60004e090d50f00001483e803456c001e0f3f48003c080001d080001f2328010048080330700f1508398039a4000700804a570080a080180802ec10ad1f08020080003b05b31080820800d3f001a7c813e080030134c2f0802c080009d080017b01fb89001c086ad1d0001e0800e05aac4003c0815dfd0001ac80900850c5700002c8010080ecad00015c8078021c24007803e484006845e99c003601d710002a08006530304fc804c041dfc004888db74006608010c908ef388012092a3c030e077c980042091fb4012c081172f00024481560f9760023208010bb069d74801201bc78008c12e1400094,
  0xc6761c00ae0800cbb002750826808000890275a0805008006b91d198080180803e09007510801c0c0be8003008008ad7950d8801e08508330002dc810a080375d0100a8802e080042d00828c808622a200001008005270032a0803c08583e7000078806c036270037e1b450c019208005170067b08038bb4e0000220de9fc0024bf1d14002c0e64d4001e01ace000060800a39002134811a0234e000100800025080006108e68100380810525001730805a095cec005859598c002408006850033b48092080017f00b6c0806a089d30700003c80a40803551025a8c8018083d5070002d480480809161001d9c80780a7e54008408056ad0003ec81fe080b3090001d0800a08004932156dc80200badfe1000004801010101c003208001f3057d7880ca0f3d7400ba080529700d29084c4080d081001258809a01dc94001270f350003c08000610800425028a29003c080184902b5c08030080282100576080cc,
  0xf011000100800c0b355890801e080be2500729c802cb253dc002808011ab002334801e080035900a8f08042080100315174c801e08001f30d791080e00801777000e5080dc0801dc50da2f880140631d0001c08000ad10e1f8802409f270002c080008b08001670c73d9005208005c91b3ffc800608000659194e8809608d9b400260abc1000460860755000204804208aa56700006080627aeeac010018bbec003e292160030c08171430000c880ca0801d53005004803e082b5170005488004080010f372930801a130b5c004e023f20003408000530a1328807807b3480122080103d00390481020801c330c820081e064f04001a206ed84002a0801885003bb8800cb61bd00024080260f0029b88018375df8000e08005150399c4802a0805209002a0880521c919400660802e9300d068806e2c3944002808004e12293d4801e08006c5022230801208018fd016d7c8014083cce300022c809c,
  0x11dbc40042d218c0000e080015d0800469017bad001023b50c002408002594adbac80085cfd94007e0328f00054189fb800660518ec00b808004bd0229a480ba4fa3580050d45a08000c08004fd0075e0801c0325c800140802b970017c080482980300078083bf39000040801c4279f8030e080e2750003c481aa080340f000e1881006a40e800920313940082080098f01653080b69a75dc0030080033d0eb58c80580800a63002d0c8018083b5d900006c80ba0805fb3000ed0802008de500058080015d02cca080023e0ddc003c1519f4010608004630059288032080131900aed481383cb56c003a08004458468708012085631d00012c80680bcd64001c0806dcf000d2c808408023f9009ec4800804bb6c01023d3678050a1923dc007c30d1dc001801e2040036080067f1412a0806624a68c00c2080052f15ab108060,
  0x800043042a44800608000ad1a16c0801e4df724000c0801f1b009264806eb04110000c034e580010b8c6f800860807883012914800608062090157c0802830e2b000360801d69000aa4807208186830017a08068080c5a70002f0801c18c97800fc2bae20035c08000f1080035b024e3900600800329016028801e88753c00d241cac80022024c6c04ac19b2a4002488f6cc00280800949004df4804a148a000018caba300010098190002c086a3f70001288076080a3db002e2c803c12c47400360800139019f688018082ad0100046880660cdcbc004a0399c80060183058005e11112c004a9bf198004003e68800261237ac008a08024f702847880fa0201b400740800859009034815a0807a93009d0880203e27980078080138b006b68851a084409f0000848050080247f0017148034080b54b0007bc803008043a900240c80b4,
  0x8bb49800c6098f4c011058969c00be081af17001aa0801e7bc0e4027c0800751085944801233e538002c5c2c30000c3a578800180807c370018c8800c080071f00bd10803412901800260f83a4000c08039a10038fc8066b900a800ae08003050b3794842409ac1af00000c819208013d50c4b3080f8adc200005208002ef243f9c803002d02400560801ac9063df0801c6c0b28000887359800480aee08002808005a71ade8880060801a69003b1c80500855b0d00021480de080d73f000140807c0800aed19a4a8809208508ab000104808e08053db00ca388038080363701f8b8823e0800515004554800808000a312d52c802a057248001e080124709bcfc803a835f6801e808008db00ae5885461f915c002e08012df003e10802c080e5a30001488006080118d00cd0c80100800059031b3c80181a226c0062033908000c08000671fdcc0801c0805aef0005e880de,
  0xcf1bc00121b8d4800080800067080018d08d02900669612d4002808015430c52ec805a0801e0714d04880b6082961500005c806091eff4004c12947400544ec4d4002a047658001208000b508001152a32dd0066080079f00214882ee088b6c024c848a540014080f0e9000124809a080220f000cd880242fbe60002c0809725000268800a0800277009a148008080728f00bc0c802206e22000b09220c0006c614db80010080032900feb88026b42f8c001e1cd740001e82e9a40058080057724fc8481380808c1d00447c81922111400026138eec00160ebba8001e65e704001a080030101bb9880540dfd3000300a3fad900001080780ef72001f008000c506c600837e0800d790241d48030081ce9d000294801408080950012d4800402dd14009e08030c70144c8806617e4b400060802b990768e080180800e2100f01081360808717000e1c801e,
  0x80206900b22080020800125080017f0189dd0046114b1000c8036f400070046f2002c60800137057e3c80060ebe38005811abb8000e0801e2500dde4813893a4d400426c4378005e080421f005a0c80da1a90480010080236b014c888048080004f08000957b0c79004e8ffb5c003e0800925169db081440d75e801c0081ac5f000a3880060801307000d8c804808005810800641005065007a0aa32cf000008803c045040002808011a52d8c1080ba21b28c0174026e440066080018d011838801203546c0026081ae99000268801e09d9e400c00800eb9158704808a0869a150000b8811a5d5ad402dc06c3ac01c2085f6c3000218804808002513151188004183f00005a0800b3f006d5c8066080006108001fd1d7181009e394e2c002a080033d1cc730803c059128000408000f101f470801408002dd28d5188076082a63d0003248012066a08008a68f4cc01220801bbf002920809a,
  0x8003a900790c830008108730002a4816e0800469081ac083e20800af3071ff4800c1137cc000e4479e800360803e870021148016080116f0220508068080f277000160801008020ab0ff84080360800fd3528e64802408bee4004a080092f1b0ba8800c3db76000640800493021048806c2ce8c0001408082610002c88018031a0800462ca12c0048080b2ff00024c8018403c8c003c08508c002a0802ac500069080500821893000370800408001150822488042080006515336c802a0a2db00002080138b0384bc80b40a7aac009a03393000660428c401080800029080006708edc500740814bb10006a480e40bec3c01e6084ca7d000088809c0800fe903fca0803aa83294003c25725c019a21cf80003693658c00160663180060154668008c029770002808013ff003840807a19d40401f20800b5d517c7881d808c2c8005601b8540016,
  0x80033502c0f4808cbcf114002408024a10458ec8082bdd3380036080164f0502a480b439b16c00540586a4001e080006505d6f080b673dc6c001c080f01d0002f48006080033b01620080680808ed3000490803c0f1f2800160800fef0c5a9c800816aa8c0034c143ac0038082250700008c802215c8a000060be8fc00200808a35001bdc806a0805d0b0006c0800608c2621000084811631b088003408000e540f3e082fc8ba46800060800e87005a9480a843a824017a0800bcf562688816c0836d9d000480803853723002920802f11001d0480e0094873f00002c800a08d9a63000018801414f17000162a2f04000608061e10073c8800c0800199583ce080420801073053d3c80148dcf8c007e08118db0000e8804602ec2c00621dee68004858bf28001008001cf0800397022b79008a10887c0090080c635007b6c801a01ae70002a080163d009fc48090,
  0x2029800860cc79c004e0802e5b05d4d0807c7b63d8002608044a50194148030c49dfc00300828ccf00005c800c0a8124005428eb5c001e0801d1b0382d080400800161080036d0291f1003e080006108003a90fd96d004608002f979d628803e1dd704001c25d94c00cc06a254001e1966e0006c080545500097880f80800a210675e8800c03050000940816ff9000618804808b81801b80a1e8f100000880126f5414003408048e50049ec82ae0803bb70009708070080121f00a05082b2027bdc0036080ed37000540801a0801b4f001e8c803c0800d793689cc807812307c0030055a0c002e080a105000a688012081f8fd00177c8012080007f05136080440a75183000008801e08005a730b6d480366a4cb000f60817dfb000f5c802e0800d55001278801208002ab01d8d48048095aabf00000c809e032888006c1d32600384080725500020880e80802f2701144881e8082aa070001b88076,
  0x800823907f0080300823fb1000a6081ec080062318cc0883e483ef0000760f3dd4004a08010af28a080805808002e3031a108080080163300df3083060811147000344802808c9773000024802a4c0920001808003d1134310800208413dd0004c48028082bf550004ec80500813c5d00017c80184a6614005e0800611007470802408002e705b3f880241800005100000dd8c181006c03253800369d73c4002408079d9004ee48024080254f000ccc8096080031d004f8080420573b4002a03afc8006e080320900154c8070079a4c000631f1a0002c0c73280076080469d01c464817abbb22801440c3ae00008080204d00077080060800cf100bd7c8034080019103ad04808a08b2c8b0000a8855e0ac85d100000c8060080013d080020b11b705000e0825d7b000070802a073c7c0006a1e73000360801139002084804e0a03c3b000008800c0809739001250806c0800ce301d938805837d5980026080b3810009448082,
  0x80136d0b25a080580801d5d02bb9080e6bbabe4040208013670af720802e080230b058dc48090582dec00063ab018005604ccac001c083c4990002348014080ca090021ec803408003d74411148012080399b03a44080321339dc000c13072c001c0804c150061a4803230bf1800280820575000378802a0802a130006cc806608038d700b3e88044080ffef0007d0804e08015050cea9480be01e5b8012c0802f75000cc0803c0801b4f05c4d88002019744007208db0f500002083941e2e68033c6d3ec000180811f63002f708026080079d001edc80162fc3e8002a080554f01f8548044bec81c003c0800f0d0031f480a601b858004a080159b0021bc800cd68cdc00b4d2bc3c0030034b04004e055ca8003a16527c004a034a600012080060d002c248016201bd0007808012cd364e60800c02a258007208001cd02efd4803e0efa380054,
  0x8006d9006c98808401d530007040bed001280800dc905a6408052c10134003208502bd0000f88010080258d073e78801a0a327c002e08005d14ef7c88018080010708001150343f900c60800049032c4c802408399250000cc805a0834231000210801a08100ab0005fc806c0807a930002a481061a386806801f59b8002208062a501662c8020389ddc005a337a80001e08037f30397fc80300807f3300092c802a08007f7010eb0802e0802e330004ec8012080023900bd9080fe04876c00120b3ab00016080af5d00291c80560802f0b003e78801808050c902169880c66dbfdc001e08003710bd1a0805a0808c17007a6c801c1a225400067037b8001408000df089500802e080004f08253c8030078444000608013df222f4880383680a8003608007550afe44806a080062f072fd880020801aff000b74805a901a3000a20d19b4008808001b704518c806ccf4a4c00cc2785ec0296,
  0x12672c0084029a24003808016931c955c801e0acb800046080038b0800407012c9d00aa0801945001b208088089253f000030848c080d29d00643880020e3cec003c08001250409ac803a0804561000ee88018080092f0077e88066080047f05f094803201f598007202efe4003cbe4974004639a8c0002008000c7024e0080666ca5f4001c1458fc009008006d928ed14800e088947d0000408048126dd0009a080051b00309c801a0800dcd006bf880221906bc00382b210400660800e8f216728801c024810004a21068c004e0800c250026608030080062b003980801e01e76c0120080094300c5a480c00800eb128648c812a080373f025d1080060a9b6c060ecfe8a80018093e080016080006d08002cf0d866d003e0802ba30007f0802a21617c00b401f5dc001c08009f5341f94803c080085320c5d48026,
]

theorem S0 : RSFrame.seg 52065131000000 52065131997214 0x410400000110500114000114100000414410414410114504114000115105011554555155514545144114555115445554155155514554154451554515145444555155110055154150515515555554555555505515154555155511555550555505505555554115545115455154551155505515554554555515055554545555505554154515555515555154555154515555544515514514455514155554110455554115555504055554555155515445544555544515545014155555115455554551155505555544510555515155154555555115545554545514515555154555555115515545555555555555555555555555555555555555555555555555555555515554554145555555555555555555555555515555515555555555555555515555555545515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065130991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52065131000000 52065132000000 52065131997214 0x410400000110500114000114100000414410414410114504114000115105011554555155514545144114555115445554155155514554154451554515145444555155110055154150515515555554555555505515154555155511555550555505505555554115545115455154551155505515554554555515055554545555505554154515555515555154555154515555544515514514455514155554110455554115555504055554555155515445544555544515545014155555115455554551155505555544510555515155154555555115545554545514515555154555555115515545555555555555555555555555555555555555555555555555555555515554554145555555555555555555555555515555515555555555555555515555555545515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065131 * 1000000 ≤ n → n < 52065132 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065131000000 52065130991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065131 <= b) (hhi : b < 52065132) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065131 52065132 RSData.cov b hb hlo hhi
