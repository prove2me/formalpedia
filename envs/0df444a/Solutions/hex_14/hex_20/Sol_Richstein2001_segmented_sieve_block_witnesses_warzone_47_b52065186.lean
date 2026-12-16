-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065186
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:11.98767+00:00
-- url     : https://prove2.me/submissions/3df72cfd-d0d3-400f-8617-9e2f5b63454c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065186. Every even n in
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
  0x4f57800ce0a9bd4011465eebc0040080161902d90c802c29290400460800fad581fa0802a0222b4001408009230032fc80409f1f44000e0853a1300006880120803d7b002a448054019ebc000a08006fd00229880680800a1300314880460800cfb07961480142f08ac001808002d74c8f648070023274002408013eb0bd98480306a9e5400600287f4022a70368801625217bc05b008006a30031bc80023f47b0006c08015491fdd68801008004450703988078304218000e104abc00420802351000db880220800dd5005a84800c2b8414001827b9f4003208002ef3454e880060979b40004080767300795c8014077d3400400802ccf086814804a080c461000268802a4c4eb400100805d4001233db90000ec5bf1c00280801069002fac8042341ee0000613d784002408001c10b7a5c802a1ab0381620,
  0x3b84c04c607662001b6164fac000c08010c100ba848062080014b0214d88048831cc80088080198121a098806208019fd011e9c806a080210d061560802c02d908002408399bf0001c080040d31e800de0a4e5c000c081cd9900078c800c289e3c003208058f900a3a880be399a44012802329400de0483e000120800c5f004fc480701cceb403f80ec2540142080006b040b7880687e6068007c0801f0d00462081b0080016f025bc080300803a5b010aa0804a0800a7f65ef948046080a6c100774080560806a370014448004080010d598bb4801eab0ff0001e0809ce90004bc80200ccd8400cc0875793000034806a0802e0100dff880360801ec700b94c80d40818fc10007948012080821f001790802408003ad0360688010025b480014a60360001c33a1280038086da6b00006880400949efd00001880c2087e52900007c82fe07b28802ae0c3bd4012a,
  0x800067080051704f8e900060805761007c3c802867e66c011009089fb00001480d608015c500e9a0823647f914000c5ab384000a081d1fd0000a8803c63c030001a08003f50c4dcc802a080149f1e2e18801c080136900cc30801e080a2d10086f480320801e1302f1b0807e0dc3b4003a4131c000140808c3b00315880604a60680036ab98cc0088323e5c005c97354c00287fec0c0156085cb4b0000488050166be804de0800551025e248032080271901f6e88052080489b002db4803c204c84002604d680007811c23000345d1d58000e08022bd07ff24808a080152502a65880120b557c0022080a651000b10801203894c006c080101f3f654c80c0080392900180c805a08001071b34e0805a080179b001fec801408011ef00914c80060e871800b40384d0000a21e4fc00b608006070025d0808408000f1032c4880240a4a4000160800269010f2c80d4,
  0x8000e59bca6080600db5a00044082a073000238801e0801d750a167480c64f1f50006408020ed023898800c1467f0001208002f5311424802a08003b9030678808c08018850015a0800608004270b717c80280a7a18f00000c808408018670015cc80800800841493db4802276858804580555f803dcbacc90005008001fd14bc10801202849c000471ac6c005a0800d87566c7080320800cbb119474806c04a944004c0459b4005c0801f97053aac80700803127000aec8006080026b217188800c0800c41001a40809e1c26bc000a08048cd024ab0800e0808225003154801e047048003c7a05a0001608012d10cec7c8030080723b0087e4802098b85c003046f1bc0028062a9c00060801c810017b88014080006d072130807260fb5c04ea08145d900016880e60805975002d14804808002a521fa6c802e081ccdb000600802a069384003008030bf01a3f480b41a1e34000e,
  0x802cef00e7fc80260801ebb00b068801c08017770758108038082425f00040080580800061080017f05247100e4118fc800725bb4d40062063fa0000643f0640022026370002a080118d01ead480bc08b326100003480240826977000124800a0bf02800200800925086f388018080031d0f2248802262553c002406717c00a871090400e401be0401e208053f50141b0817e0297cc01b808d8773000034805a6ac790004c08029ab0ab4c8813a18fc4c005a08056ff00083080180ba0800022080b9a100027c801a019a18005e6bf0340078088d40d0000248074087cac006a081ba3d000660801808009d900ce10801401cb5800700800409ae0498808c08005cf00c350845008082cf0003d082d408005d10455b88036153654000c082044002c0d5cac003c635a340018111014002a48b450002208043e70054b48050243f7c0136,
  0x29eed400a608003d13e98988044163c10009408070ff00061880502be1e8001c0800ffd3be5f0806e040fdc0090080a057003bcc84920ddd5002c40803bf50140c881860800c11003d7c80160803d7b047c1080240823641000948802407c2c0000e08044230004cc80242b41f4005e6f38a00002080e0170002e4801601c53000120802719012624800804b694000a704e08007e08001bb00867c80ba2b90080012080286100a11c801808018fd00582c80240810189005bd4803808059ed000d6c8022080c42d00067880200800463097b08804607ea2c00a8080156b000ad4806e0801e07009d7080ca958d64006c663504003824004400280800745893e448146080028700b1f8815c400000282ec38c39a0800a8593e8ec801e080b4bf00b130802a085e969000054802a0800d5501cd58806c08131e3000d508050502010002e0808f2d0002c4803808016e503d56480420805aa90047e08016,
  0x8031670056b8802a51e91c00065f9868001e112fd4000e0341e000120891340052080033d292758801208331690007bc803c2b86e400201ab834004208004ff1ab5b8804208001fd01de248042080914f00019081060808bfd013b9c824c080003508a0fc80020847209000038803c042c1000100800b6f14f4f080860801475026c448012085611f000140802a075494000c04e1840072022cd00096080007117868480ca080052f3ee59085e801a8200006080059f2f9664800258a2f000664c44ac00463f6fa800d40a33e6900001080289e028000380802e330a48d080785473600142080156519733480c60800119038310801408000ad0800115039c8900362e0ae4001e43244000060800137019064802804cf2c004e099a417000018800208005117a6b9c8016080016f04c008805001f9a80010080020900cb58802c0801b9d079a0080640b1618001a,
  0x102684000e677c200024082ba7700054880d8080076d8f0c188060080022d11d02881bc0803d7900ba508036080909500096480220800a7500ffc080120800419004e84806e0803c11001540800a080042d0dc5b48002081da7d000e988016c9353400140805abb002d94801e080a86d000c68804e0800b8d002b548052080009d876ca881b20804c01000f048340185e5c016806bd3c001e0801aff00dbd8803e08013d9005e04805a4ed988000c0802e93000b2080b80801d210016b0806e080009701e69480180b610400060b85e8002ad5505c01a2045c00002c0821517000628801e08010c12ac374800a080321d002a1880500801085001288802e0801ce1001a3480f009114c00140865777000034801009704d100002480082cb3cc001c083f7c003e08040b1020650804e0800da302bda480901c27fc002808049e5008184806e0802e9d04092884b402cca000062e11b4001408442ab0004ac806a,
  0x7bdebc009c04b60405646f278c003641550800040e4060011a0800035080022d2327c500080800ef90020248046083a28f0000908006081841500009c801e081066d00055880a40466c000a60800fef00174c81b8081cce70001b480cc0fe93c002a080402100cc88800a080a469000d5c803c08002b30060cc80180808f3f002e74804ec4f44000089cd510001208001330b0294800408002c5080055d011a2500b61c17080024080026b036470817e08005d588a21480560801583004ce88006280f0c00040abaec002008002a1d728648004080013d0800161101dfd001e08003d70978f0801e0800a61131ea4804208165c7000c3080ea08000c74e4fd480080d41940064093e9b300000c81b6080092f231c488018086fd45000048804a080138b01838c826e07c3f8031e0294cc00068c06d0007e082a4f100012c8032080d235000190805a08019b507033c80541dcc3c005408059db0044b4801008132f1002b148108,
  0x4935000020800e71002b34803a0801fb50426d8802408002695259f08038d61d20006622f8ac001036c56400a4082678b000d9c803a08035b70009d88050021e08006408003fd044610804e0dd01c005a0216c005400806f650018c0800808032a7014e10839c03c628007801eaa800040800151080026b03cd81001808035bd00a1708030080078d0663f0803e0802345030ab480100800b9b36a4f480386779a400060800a61838448800a08000bf080028d10bd8d0032080115f0d89a0800a0804bad0003fc800811fccc002a0800b1b0418e8801e08002dd00a1cc807c092c64004208001af080038f015271004a080188f0009f4800a080006508001a3069859000808011fb0059f8800a021a7400380a847c00840ca6340004131664001208007ed446f40804208029110068f4803e0553c000482b6250005a0806ddb000224804e120520008e0801a93014b7480124a06a000800256a00006,
  0x8009438fb6e8802e35724c00b017293400cc34929400c4080076d036aa481da080052900b958818218286c00ae25d378002808e9f8005c08032e900efb080d2238cb4033608d28630000808034080268f009e888024080006b080013d0f2a3100a408266a5000148800602803c00400800115080028d060bad0008080015d022fac8028691fbc001e0802a73023ee0801204e2dc004e0806c6700dc208158080007f06da30812408000d304a77880240812d6f0001e08002d26c2c001008132a100023480d4087fdc000a158880014402d0d80254051c700090080060d1167108022080079d005874802008110410015a48192080283100587880e805f9b8000e0416d400480649c40016025c20009208087a1000764800a08b42800320c6db4f000004802a06cd9003600afa30005e01c464000c0918fc005c2a6d9c00520dfb000018,
  0x807e79002ab4802021a5c400824e5658005419cf20000c10c188006e10159400640802b99014244803002c25c000c083f04700003c807a08204bb000388800c0227200006a063c400460893abb00007880a2080850d0004d4801208002830c0c60802c0801c19001198801e0805b1f000a5480300811bc90010ac8030080069d93f5e48018080031300a64c811208060230023e880242a5d300054081f51f0001f8809008013bb0012d8806c96cf3001da08016190da2a485fa51d6f8003608012cd26346c800602c7f00092081f1450001f4801607b1e0002408003b9025098805607cc24001e08006f1032bf08006052f6c00120800c6d06f740801e0800cfb1652e48016080011b080013918f2b9007a0802fb30060c480060801f97005428802a08004191268bc803a02abd00020087d9d700005080f008000712e4b908030080022d162af08024cca5e8004608009ad0a9914800688eff000d4,
  0x80296507a8b083bc0c3f0800ee04532402723da438006608000b30adf84805e08675eb000030804a0f93140010be40dc0032122f18005e07a664000c08000fb05742c8012080092f004320802c080013d00bac880460b45ac003202bdf800660801e4901a2b480180d37140028080157f00440480020801d5d0aa488806608001b114a23c80883775a40038053cd406d6080052707929080500473500018080b3c500344080160887ac00120803b45016230806eb03fd401080442cc00b2b897a0000803bc300010081167d001ad0800608089fb0020948012513fc0000c3fb088002c080920300e870807ea93d3c001203fd10000a01e5ac006001d8d4001208301810002e8803e08005a703d8bc801208003a100558880481727d80024559c4000dc08014b7008fe8821e080035b08005770061cd060c0c376c0034,
  0x8033eb08a4b8806034860800400801aa708f7a8806e08003591411fc809c01a3a402a0cb14fc002206b880007e390d8c001208001330800329017761000208011a100123480345a21cc0030081fb010000b4817608043690006c880100800d2b0181c880362bdf64001a0c21c80016082893f000084801408038ff018e248048082ef070009bc81960803109097f68806e026f84001e08012530422c0807639285c0020080059f08006fd003aad0064080017b8dc354825a2b8d1803a2080033b9a091c808408332e700023c804001dd54000608001cf02d240800e1a4d24000408036e901bbf480b408112b700026480300864d7d00012c807a02bb20000c0e2a780004080032b010ec0801a0423bc000408016071f139480566aaa98003c08001bb07f060802e08000c74b10a4803028f074005a08009230060f08072080013d0b6de4812cba102c0050080dae70033ac80600b80b40172,
  0x80221b02fdfc80440804d6b001634800a92413800ba08006a1004734804a571d8002389d8c30000e2d3a4c002223f310000c1fa748002c083d579000440803a08d5dc0008b235f4000c08022db0151f4805a08001bb07ae1080961e424402c2080028d0060c08038082436b00049080220266ac0024083e40100018c802408004cdca5abc80625f4b38020233e4fc01fa0800a4902aec0800408fdcf7000018800c0802a970007e0803008332870000c0804e08008291ff914808a08058b5000330802c030628005a0801a1100183480120800a750073a0803a0a239c001e08000e3080061f0146d101260800a1346a934815e08143d7001a0880060804705005a4c806054a78c00608972cc00b80800f4d01b7bc8252043b18009c08005b301d4f080ba03564c02be0520e0001408a34e70000888042080732101cc4c800409b934009e0bd5b0000a01aa540002,
  0x2031500540098f2e1000010801650d2dc00080ee424000455ee4c000c01e00c0030128cc4001a08012af012a4080286c645000020800167080026900a245002208005290ab4f880120806cf5001404802037372400460822f49001218805008027730dc1a8809c080046900c7608018425fb0001caedd58004808009591daac8806003a548002c181e70002e02448c002a081fc09000c60803e605b84004e5b1798000c08005cf1539d0806c081f5af0000b8800c080118102410081660800061064614807e30a218016a080064908008e1002e0506365a377800167a08bc0014080ff8f00023c80240336ec0022080970f0065e880240bb95000183b95e0000243ce2c006a0802185026ef88020080022306089880300373480046080207702b50c800c01d42400060801a23011b08807e02f8d40006bed6100104080139d0047688022,
  0x6ac2c006808c6d4300007c80520801df50d4670803602ba94001e08028bb001368803c3be7100008664be000ac0802a01036c7881dc0daa7001840802c810289088014044ce000220fcbdc00200800ad900e26c80460e3c700018080771b0052e0805ab1524400060827bdb0008a0803c73459800e676826c00dc04edd4004e080fa070004688024080014b0a89008038095e2750000108076291da400d20800125080025105a601032c080cfd1002938804621846c004a080af09001df8804808000d3022e9880accea12002580806c83005f70803e31a6fc00180801ad501946c803c080074b2d884c8010080142f14ddd480d2080015107e85880080805c7d027a788060024bd800b408008e9934cd080341fbeb80014030d4000520800d0339099c800c600ffc0090299c4c0014080037100838480161d9d90003e08000ad120614835e080690d01fc388014,
  0x808a5f00bdbc800ad7f850000208079f300047c809001d0d4006408969400069d1988012008004c7579f7880065439e4002439008400320800edb001420800404a56800180800e7104ac58805a080317f016cd48098080092f0470e480ae080a58b00300884ba468ec400420800871051390800e268ab4001e0800fef001ca8802a080003b080006104e9450072188ea0004e03e014014a080460100e2108034080030500cac8807408003b328bc2081ae0802329063c54805a0804faf007170800808001d30a6240802e0806439000c54805031835c0028092286f00002480300abc42700000c800c080f865004104803808001a546f4ec800c080572300aabc80640800a3108a6cc801e0801d5d00bf70807808061f100048081328ba2bc02788cfa8c03d6080008903a680800208003fd1ac924804208005993d6eb8803011805800068256dc003c048e0c001c095d9c000208001070158c8800a,
  0x803a03001800809c0801e01000bb8802a08078dd0002348012080011b080083300ed31016208001a3080057700f415006c080008b080010d034f2d009e08008710f921881e4142a10028408000d3080044905a3f900360c982dd00000480fc02df5c001008009070025bc803e081ed730003f88028080035b342eb880020803b2100f0948018067814001808647bf00002c8028080c773008514809608009d9002538807a2bc894006c0805beb000e2c81b0080109d002a4c803c21f3ec0010080119b003f84803c080259d00d50c80862dd010001c4911180030021e580026080c473000b8c80464f1f400144081548d000a38814008000df08000e90146490024080103d07fa5080fc1f20980058091e4800066037ec0086080032b00cd3080102596b0002418b11801d4080763300c06084b2080050b0078dc803c22cff4009608012b508ab3880220e8074001a01aae0000c1fe0b800700800d81028308803c082650f0006308026,
  0x80071301078880380800649085d7880180eb23800463268a400de0802beb0257d080ae62bc8c007e0833ebf000138801808014330d564880aa78533c005e08286b10000a8801a2c23b400247eb7bc004e0800f470065808042080d32b0002a4804c080017f080024b02f22d0050080139d019e2c802e0800617002e688066076ac4004e08000c7013b00806c57a3980048083a87300070881b24b274401aa08636df0000a0858e08008ef0e5424802428f28c000a0802d890111d8802a090adf500003c8018083ccf700006c80740809f7d00f064803a1b160800240802c17001140803601c62c0020071c8c003c0423c4007c223d1c000e0801c8b007a78800a0803c1f03027c80020809311000af080369d8044002e08003fd39f648801e08011fb014fdc804808004270a317c8024080091d0093fc801415550c0046080009d0acce0826cd4abd80034080014b015ae0803c080017508001c106f8890054,
  0x8002f5012ccc80380f461c00362923100124031788001a08013190101e480b8080002b236d54806e47d9b80004080c28900054080063a152c0024080024b026a848186080a0b70018608104080035502d93882282c90d804920800ed1010d8480062fd45800520a035c00120801d7d069bd080020802c87021d04800a3014e80030b28828003e0812b350001048022080013903d1e8800e1e31e40088085ad1f00015c80064fc4a0001e24480c000813b8a400b4098734005a07f80800280800829009438800c0805d6d01419080360800b9b00348c801e08013271493b8805a08011a507b9b480540803eb902b68c802408002ab015f6c8030080baa10010448066080017b01d77880780802db30b7ac88038080d12d003ae88016080026b0221948078080043f04814480200800029315424800a78f4f80024080481d001a40806208107db000bec815025f9240498080425301b09480ca,
  0x27f93000aa12cf5c029a0802d3b006ad883fc08013d9035470802e0800097246864800208048a10428f0801008003a90b15708060428f7000565657fc001e08000fb287198800c08004c70800829004551004c0800d8b012678803e0801855129b5c80280802ae300120c801e0800a130044708002080134501027c8016080f773003ea08012081ae8d00113480247a391c005c080032905f4ec801e08055a9020800803c0f0398001608004a34063a4812069e394000cb1eebc001e0d5ac8002a082d96700011480bc080f31900523c80a80803b03000c4480784626ac010c0808e510006e482ea08044bf002ef0823e2bf4c4001808000b5048dd4805a523fb0012c08000df0800511015619014002b018002a0818d090000ec80181c8b0c00463ce2f8008c081a0ff000110813c3825d800140ad690002e235d34002a0817087000ea08038acf81000160802ea30070bc800808064090002ec8004,
  0x8023f900fddc805a5afc88022808000ef5384a883467f836c00209ce504005a080149f115228800a04047c0060080017f018b648018088212f000024801e0437e80056096c44001c080006d22263c802a1ed020001408684e9000028803c5a94c00012080ba79003f1c802808006b93a8e34801408000ef00f52c8132080078b0050c0804601cecc00420800419569910802a08015d700114c80560834dad00007081e008016e105aa70811a085138f00017c800a02abe8001e08009592c7e6480260835d370000e0800c080044f065158808e0fe27400b6080138b077a80806008009c703b74080b411898800f40ff8d000422b382400660800949004e60814a0808dcb000ffc80ba01ab3800d8cc7f9800080864207000038803c08011a7013c60802a027d340018080264b002e0c806408000610818ac801a280e20005a0bb36c00400803f3b0016a4800c081aa11000a148012,
  0x801b2507678080421a0464000a08008bf0baf18800e6f3ecc001c081714f000114803c06275400060800cb9400350800c0be668000c11e260000814f7d000c008009f71f9f3080060808939000aac806611e1f801420801609009444843e0811a130024788072081ffab00018c801208038e303921080800396d000360814ea30005e480120807cf700f6e080b408a8f31000028800c08013270222208066080098900d2a4802e080351d0150188078088338002c0810c4f004df0808891e7e0000e1cfce40096089906d00008880060802eb100661c80a0a947b40020080050908777c814808054370038f480da0812f9b000658802a0809fc70003d4808a0885a0004c0dcea8001e0800259057294808c08001b108004cd01d5cd007608151e500010881ac088371f0000508004019c380018d3a5980164080a91300c6d0801004551000264a6ffc0040080228500d8fc81f204e2a00002,
  0xa9d20003c039368003408006832c93408086081e71b000a348006082f4290000c8801e08003e5237b0c802a0800eb9001a788012030ebc006c08fd51900001c804202b058000a0297b400626bd940004e08005b3049a8480220801acf1d2f2080362b90d4000217e2b00058178bc0012e01a5f401741cb5d4001608028c1000b10807e08004fd0264e481221652b000ac08001eb00f64880e430000035b29308014080055d286fb880120812c1d003dac81c80800301023134800406726c00840819e910000b4804e08fd21f000018824808093730005088052083e0770002dc8008084a4af0000a480be0800cc701bd98806008010a5000e288014080046967d740833619b02c0072033f500072cc1aec001e0a026bd000010800c0534580034201c300114038988003c561e1000840800d8501114880a20899fbf000054803c0c92dc000c129fb400aa,
  0x8005c92b0dc88034080006518885080720809113009bc480360b6700000c080015d0d5228805a08000b315c174800c083fb1d0001ec800808000e3022f9c80040814129000a2c80ba0ac8f000720800b5d001d648024080015b07c95c8012080148d0e0940806008000e308000e9130681008a080a83b002a54809c0803d7305f45484ec07ad54000e025040006c1d1e38001e081b761000c9480820b0ce800140800fef11e4008054101938001e08009a900208c805ac0a408001e1fc4540078783a3c002e0ec5e0002a9be53c001416bdfc001201e140000a9270fc003252f378005202c88c001e0ef2080030081108100052880a2100016f025aac813e0ce1a801ce08000651902b4800222d9d80060b21d5800120d00940006080078d131c388078215ac800183883e8004c0800043041e8080780804bb5001e3082e80800e71001ec08050,
  0x80fe0300012480400aacf400662326980018cf36a8004208002830c6da4801e49bfd8019a0800e754ad544801e080049db9c00880a808f30801ba22464c059a0807c0700600080060801b73000bf4802a080019150436080660801e010286bc80148d3fd4004e0f1f7000820800b8d001aac803e136850001e08032c90023ec80580800c77010ca4801e026118002608007cf00fd34801e1c49e000360800dc700119c8076037818003c080008b05f850805608262c9000d1c802a0802ecd00587080160eef8c000c080683902364c80268ef780006c08008c301416880ac081e6a100015080d40a454804e001f1c800240800fd1001ee08006080125f002084806c080e8070016dc81fe047b400066080489b003a248040080006108000bf15d3ed00561091d80006080011509e7648036080035b9e3e70800a092b3bf00000c80120810b7d0004f8801e0819df3001104804808000c10372fc804a,
  0x802c8700d0bc810405edb40090080052706036480480800059080044f0d7a150094082063b000da480060de0180026099e64700001c8034ce9d5400080800b93170924800a0a4b800012080062f00aa64812c08002930e3814803c08004193c21fc805a135c180066a018bc002a02e668011408076550031b080b6080aa8d007024800a0800cb5015e10801e03ed540038129254007015ab6c00300800fa115797480f00802737003e648126080040f03ea788002035c740006080314307f738800c25ff10005a91dd8c007e080045d032da0852808017a5029a50832e0811bc002a08000b508002930d8d210012080614b02571c8020036b6c002e34c1a0002c0803c4f000808803a700aac003e1d5168000a08004b1005664802609f9b8002808001cd0201d8804405e6a00022080a2d700042c8080081e3cd00094480880a1d67300000c804a897508000a080622100060c8020,
  0x800eef002d1080b857b6a00042080014b06317480c86fe4bc00940804f670084848012080007159b8c080e0080003505908080b8039ed001580802429001760805a0226cc006001db04001008103bb0005f4802cca1c5c00400f79bc00081bea2c00400623640012080ac93001ec080060813f3f000144805c89d334000a0800257007968804a086d219000094807608026530006a8807a94331c00dc1a24ac0054948e7c020006ad9c00ac0827c050002f48170083be330000dc8148a56fb4005c0833be7000064816008001190121a4802a0801ce1046200803291bd04000a06d878004a02099c007008010910032dc814c021e240024080006b08003550a1d8d000c0805777000d0c803a0801ad707ac58801e08005c9b79d44809001c0140006080010108001b7028d4100c808001250124f0803c0eaa2801f0080157d0038e883d408006cd291f70809c080c41f004a38809a,
  0x85be0001c0800557007e1880120a551c002c081593b002d04804e025b7000401274700422080067900437c8048080e2750001e4802e02616000d2080004709e28c8008081c00100086c802a0800295104618800431a370003808005cb037d2080300ba7400046080025f080068500a47d0002080095f1ccaf080a00800d8700ad7080d40800dc752cbf880880801d1b0010088056031dfc000608a2000054083d3310000f8809a0f4fd4023a080029300975080b61e21d400220800191160200801a0800d8b01a2348046080183b052bc080800800f2500ed4080701d42a000aa080016708001eb0eff9d01540a995c007a0520f0000a0532440078080080f00258c80025a3088000a4cbf3c00ce0801583062e5880b43f2ff0001602775c004408023d5015374808a0431d8015a04019403560803c0101959880ac0801a35003b108048135cc0003808005b35a6dd08060,
  0x25e62401320804297003d50804431b32800300f9bc8000408005ad5b5d208024199308020602dc5c00f47879bc00ce439778011408001333b31e0805e080009508001cd032a6d001e08006b902dd08800e0801b730009f480120726c8001c08019c705c250802c0ded8800b208020b9017bec802c08038570157e48364178ac401e20fc4f0001c035178001408030bf092ff0803423f418003810f838001c0800853d76ee0800c08000df03838880cc080971500129080a4019a980354024680005408003b928c80880820804ed7001d9480260815c8b0001488010080035fa15908802c0801d4b0719f0800c090dbab000038801c080033b4d16c0805a1184f4001294c848001408085eb013c408052080015b012edc80920800b2d0545c8817e08002efbeb9b480020b95b803ca14dc84006c2e00a4007208009fd0de6d8803008001f70141788012080b8cd0007bc8002,
  0x805d6500a4a480640800c9501686c8258052a6400c09db0cc002c02f72c00600324940010053c64000e01d2280022080bc2300015c803e20bc2800220809b27005bec8008080011b00dacc800608001a3087d28801e080080f0124fc80666c18d0001808001150305608006021a84000c089eb5700007c803c0800a6100840480a6173e08003208002bd00b56484d808002ef004c74800628d2380024080341301f950809e038b84005a094f9e9000020802470efe8015008d4153000028800c9d14a0003a08001df42ba6c801e223ad000440d4de8000c9e5ed0003a08cf04d000084802c02f0fc003006a7fc002208003f100c5a0803008000bf11d3008014084a725000088813e77160400e808097c30002dc805a09b64af0000188164080014b0a23708006238e64002208276170000c0801e1f86fc0054080020901d5d4821e2331e000d6,
  0x830b170004a080ee0800d870037a48008080011b08001af03b4350034080469d001fbc80260803e1d009b00800a08000e908003cb0425f50032033ec80018026198001c08000c1035ee0809e080008308005d501b27500520802ed30267c0802608003d710c46c830089a39400a001f164001a08000fb3e4e80800a092e7ef0000248006080010f08003e5013ce1006c081d861000b28803c08003c716dc108042abf984005a08061ff0049c880780800a8104c698805608066cd00184c834c18cb040018088f9a700002480200800fa154fbb48040089ab4000603de78005408003a950340080060800059047a54801208049970020708002080722500da848040083880700068480c275aa48000473704000140800985002ca8808419ea7000040d8dc800509f6a580036a8886c00ac02c1cc01860ac27803120805e2d001554804802f04c00c8080a1fb0075a4800c0a349c006008011474af3448046080570700807080b6,
  0x800e350e2d248028080829300945c80c208014d500eaa080280808dad004ad0801e08001af00a8cc800808168cb0015ac801208000e5080059f0271a10004630c780044072f50000c0801c73018ec8801e02d034006a0803661000528803e0523f400f00800d2b00145481240836fe900008482882fc46c032634b6e801604f693800a208011c30098f4808c08cfcc006a226d28007a4beb64000c05a92c001c0800dfd022a4c8032080bb4f003070802a0809a75000a34800601baf00028d89360001413fce8003c080402b000740800a08003d7006684804820f1fc002c08a4fff0000ac804208002dd0b89c0809408055b1002658801e01e27c001a9c8be800f401d64001fa088aee100002c8046098040025808d510001e08008a53edabc801408010bb2a023c8010043044006e04f8d0003c08024f704f178810808198d30011688348429608003c,
  0x92f8300010082b0330002d0802061093000300363d0003c977f98001c22ffe000b0080422f000380803008006fb02fae0821a07400400020800eb1007118802a08111df00158c801808031ed0023ec80163efb980422080bef300082482e6a824d8003e02b2f4001e484c300016080276b016554802c3cc43c002802490c000608020890cc27080120e7d8c0062ce8bc8001602757c003861aa0400600803c2905d10c804e0801837099b5080a008c9d0005637018c00600800239bbad5c800a08164930026d080143607d80022083655d00006c8168032bd402f4080003b08000c5046ac501d437f5e4026a08026f5000690806608000951152e48002080026b07ef80807c080074f57409880980878abb00002880c00800f4f01ae58802a095a140022080004f03ef4080140809c010007d880ba08000b508001670c44ed000408040b701241480860800ef901d930804e,
  0xb37f4005a0801fd3006f68802a08215f500092c806608033470099c88058b4d0f800060803fbf022a1c801808022e5015d5c80240801cc9002cf480060565c8004208139db00030c80c808091f900b6bc802201f6200006040fec024e03bb280154080000d1dc13080800803b03000890851076559000062f34ec003a080762d006510801a26c65c002e08021c102f3a0800222b184000a083559f0001f8800647a7bc0014039cdc0052080015d0753f0805a04f7f4000208044fb006278801016d1d8005c08036ad00d660801c59bff800840801d2103e3a08014b55248005202b34400240a35ed100000c800c084a18500003c802001e82c004c64860c002408003e500785480740645dc01d808003b9010c7481ca894ab802c8082c5e10005e8805a0826f8700096c800c085304500008480180804efb0276fc807e0802a550007e080c60800dc700462c8002,
  0xa944400036080b15b001a448034080085f001be48020c1e7cc0016080006507fc80803c08004eb00f2b88024080006719e240800e0800a7f01e04c809009af7fd00001c80520800175089ee08014030908003630380c00184d165c001e4c06a000481b5ad0001e4e486400160927e95000018801208034810017ac804e080701900bd18801e080af7f00c5f4800208003a12974a880340801343161580802610becc0096080178d12fd18800c08129070026f080a808108af004a60808a08003b98b16e48046080021d02cd0080b61f3d44001e08111e5000e38800a01f02c002c08833c001c08099ad0005f48030b1aecc00a408001190845d480423d21d8003a3de71402ea089626b0000408402081edfd0013c4806c3128fc0010080063d0087e480062a6138001208216490000fc801a28cca0001c08b9f8003c519f90004208017c906fd2c80d20522a8003e,
  0xac0830000c0800305008688802ccd81000204080035f00de08803a080003d080004756c01d01380acecc00300866f9700009c8068100001dad99ec801c081b5c300021c80300802eb7078f8482fa12e6e8034a49081c00300941eb300001480160252a8001e1ef1bc000c08021b3010d0480320827cf7000080801e0804bdf004b5c80d0080352d067dc48044081169500044c805e0800b8941ee60804403aa68003a080047f03a7dc80180801d9519740c815c03705c015008211ed00078c80020800cbb0ab748804ea274b4007208028490863688058905ad80008063fe800180a39e9900000880120609dc000a03723000200800949002570801c06bb9800504b179800ac080139d0042c08012082bef5000834867e080263b01f92080380978c0d00001080ac080df2b000348800e0800407056f24804201f568012008a9b80018081314d0003b8800a080326f0136a4806c0800b230065f4800e,
  0x54ecc4002a08000df068bc88014080022300730080521c8dd400020823647000c988040084f1e30001c8804804792800620697c4014208000951b12008068308c5000060800b9308956c801e0800d1f010bf8837c080455500def082060806e81005a64803001d5f4004203550002161f418c004c0852f730001bc80180800d13001f8c8038080119b093ac48082062478001208bb973000024802a081039f000ba0801e0806e750004a480243f8c34003c0800de75cc22c8002080005312e0e0802808006bb0095d08014399b98005208003cb92247c8026080260f02eb8881ae043efc0012579888003c11bd40002658af2c00ae080032b0672b8810008000b5080028101a3b9002a0800a3d03b31c8284080010708005570163ad00f63407b000640800bf5049ea88026080103d24f9ec808e080010705622080140800e21001658803c082aa39000a0080dc08004cf37cd28800c080253d030e10804e104d840012,
  0x80121d01890080c6080132d001404807a046880004e01e914001e022be8007660aeb4003208b6bd30000288028080119b00697880da7945cc015621581802921bf4ec023c38264c00b808056ff0050f4804206a068003e107ddc0006080970f00683080163f645c000c083515f000774802416ee1c006e0801517012178809008007cf0461f8800608004cd00dccc80241a1e6c006008004ffb92b5c8016080163900d3c880960343ec000c2de67c001e08a82dd0000188044080b82d0001c08082280164004203e0e80048080023b00a578805c080036d067ff084e479cc38039808074ab0022b880769c816c0006080ea11001b00802008001afb98fc080180dffd0000a0801505000dbc806002cf4c0032080029309936880284c9758002a3145bc00260803edb048c38800a34d49c0020113d7c00420802d4900f970800a,
  0x84c4e9000070800a080143b0075b4800e09bbc0001c67c0c800300802a8b0019088018585fd8000c08002652fcee08054662a1800f608037a30473048060521f340230bdbe4c007c081364300063c822e080026b265b1880800806e3300a988816008024b50cc0a8833601a334001e70fe30006c080033500b628803805040800060810505002804803c080032b017b7c802208013df00c360800e34fc34001eaa3dc80010344f58000e08001c908002ef00a3c5002e1e75f000a20800b1b0049d480260800191416260805a0811bfd0002ec812423f58c042c080071f10968c80ae081f2a90006f0802008004c7011db08036c11b04005a0224b0004008031450007b080081492400036133f9c00cc1a60fc01d2d0ce7801fa080e44700530c800c08008ad3279ec80467d3580000811d190003401a0e8000c081c43300051080381029800040,
  0x56367400460801f49005b3880680801aff045748802a03532c01da08000fb025f6083dc52bfa8000607a7540498080349100093c8080041c3c004e19979000220806f85001e54808603f1c0000a28ade4000208002c577c2488004080029508005b3005d61002c08009495dc3c88010089ec5900001880c2080013d010064802201c5600014367078001208024d900f604800483784c00aa080189b1985f8805408009a96f2db0803c308728002808000b508002a102bed9001e0a49cf700000c807208000f12277a88024080041b33bca08014b0e6580042099340b00001c805e085093900004880320800f0d03b6d480409e18c4021808053630125a48516037f280046080122b000ce4802604052001c801a2d000d208049df0106cc8006080327b00212080224cc2e40008080015b0800409010215001c0ac134002a0354c0002406ecb80018080006d036e28801a7349a400d2,
  0x6ef7c000601ca7000260265f4005e5f94d800060801549001f748006503a90001808168d9001da0805a0805d6d024ffc801e08001911a97f0803608000fba0395c80800808acd00071c801e080af9f002ff8802a080a931000fd4800a0824e83000060809c0819f970000a880e665addc000a080a597004ae8800e08000d30cc60480240cda2270000048082080033d08022080c002b020004e0bf49c000e080831b00023880060b221c002e0bc580003808020e30617b080480837d0b00008080ee0800f9524fb1c83900389ac02360809215002638815a0800b5101160480080392b40010080035f015bdc807a08010c90035c0803a3e8c2c00748df68c007e029ba8006c0800a8b0172908130080037708006d30073b100a80800151275a6080320335cc000c168be40046da4b5800663f699c004e08003733af7108026bb312c002a080067f28783080100efe500056,
  0x8111710001f48094080441700401480ec1717b400400872d4b00018c8234d7bb54000232170000400800107c6ca80800e08026530024648010b504c4002a08002c5006270802c0801763000a18802e0800dbd013d1c8008082c225000c5c80180c681bb00000480a00805c0f004d4c80241c9104004208013eb005c7080322634a4004244f138000a080a6ab00030c80540244a400620800281082138804e8fc53c01620805077006cf883b40814a1700364080100d4460000208003e51b6584802208002e71db9c880241493d0000e02f98400cc080051725c10c814e338f40000608079b1001c44804808b84ad0000b480da02425000a2081f2fb0000dc805a0801369009da8801c08002510471c0802027b0000064080016702f32880180800e590a80a8801a0800d030012ac802208001cd290a30807e08004d507397480360840d80062080bb9d00090481380808491002b24860a15f7200072,
  0x7ee84006a0344400020b1d48000580801613271f50808c08079ab01173880540bd59000225343e400ba603c48016e0801f9d00632480f0080081516a364826a0800a7b0085f8808c78ef50002a22e8a4001808b5a400040454740068356824001216ba700004080011900ea188030096588000205aa3400420811c3b0006408012082260d00016c805a08005db002bd8800a0811de50006fc808c08167cb00034480b87cd58c0114080269b0f8f1c81ee01bce800840245c0006c0800ae703776880c4080085d00a4a0800e08073570017a480a814a80c011229bfb0016232457c00500801ddb011464800c19477c003608087a9000b7880180813f0d002518800c305f200028124e90005415e9580012a6b72c00320800a81004360808408001e708002c5009d1900360a1c8c026e08043a9003570814a02b3a402a8,
  0x803c4f0096d8802a07e774066e06ebb8001c6087300342080004f0800071051115007407aaec001808008ddd423348052091768500003080121bfa8c002408000b5023274801808018a700b3dc805c0804121000b44806008010f3081a24801e080001714c800800c083ba170000e8803c14957000340801c33078648801228cd7c006e0805b0f015268801c082e59b000690800e0802a250074b4803007c5f400240800827006b8480060814c2d000100802408007d3004948802a020edc00600800b5d485f9c8016080021d08ae5880120817ea900011480ae080059f412b7880322366cc00340370d400067f6b60010408000b3073f7880280800b9b026b3880020b83340142080016f0372c080441c7c1800840805a95001a50835808020c3029400803e080006111ca5c842435fc4c001e1ab5000032080009708002e70210bd001208010bb00359880520809bc500068480020813115000a10801208011e700824c800c,
  0x86605b0000c08548033290000a2cc48400381f01bc003a08015b505eed8800e025754007608026530d11f08008080d09f000520802208008e908008f90018e50042081f6570000a8802c08031ed009980801008006b9069f608024080227f01a868802c0804973009f40806038000028735fec046088134001401eb140108247864001653b65001440e0b08008a364014000276b2b000783a0a8000065ae27c009a01bfc000860480c4005208077f3000e10836044dc3002ca2ded0c0050081ddbb00007c8004c022ec001e0546480078080f377000978809c066150000208038e3012d54803c01c4e400460800d4f096258800e080101f5b411c804c080d825000a1480140800a3d0020bc80960802be701cca0803c0800cb9008e5880900801e1300146880186220a80078080de590009b8800608bee4100009480420852f31000208802a08026590c460c8046,
  0x3c06c00543e64cc003822b5bc00181386bc00241e043c000608000610556a080062b960c0028607b9c00440807f3300b3fc80245b9e5c003008318c50000bc803a0800c0b2e8060808c03bd080066041234000c088d6070000ac801c08017a50bc88c801a3a85f80052080013908006fb00c15d0054d18f5c005608002f50dcf00800c024d48000c080023907d930804c0800c25192468872004abf80006080244100326480120800cfb084678800207a2c4004e04fd78002a2408ec0030080021d02732c80b4082ea71000124802a02e6580106080075501ddfc80240800a931bb22c80362f575800061602cc00d40802c9f028dfc80121a83a00054081fc150000e880340800737552ed0800e057194000608003df05b13880546464c000c00800ceb00fdc080764fb42c00e03d441c003c0801231000ee4807e08cda8f0000208130,
  0xbead8001066af98005a14d7bc003e080c64f0010b8800401fa100032061b4c007e0522b000120f1264004201b778000667ac3c002a0807d33013fe88328074bf8053c0800e5d001540807c36cd980008081f2f500024880100800a3992e6f88050a24148001e08036ad002414804c0b6e5c00261ed0d8000c0800101030dc080245e0d080066080263500088c804608001b110c1a08008080043f007f308030705bf000161636a4001808052c30011ac8014080006d0550cc803a27b0b8001e299e14006608004eb0036f0800808041e7003560803c3d7128002808076df007e78802410b09000ea2251bc00620914d8001210c50400540806db700101c8024024a6400463d558800b008122d50049588022ad0b4400d40cf01c04c603ab00024010a280005a14d2c40168,
  0x2b590c00aa1329100018470000000c08b52b9000038806408016390145e080240f679800623554d4002e08001c90895c88026a3d92400160808e15001bc08060241f80003608007730b56ec836006252c043208053ef000450800801dce000182b6a30001e01a944003a08030a9005400800c0800ac10978a8809008000a70b4b88802c080430f00df3080c40802eb1000768801e081865300180c801a47b118000a08002650094a4806804b13c00180465bc001c020c4c004a01d6d8005a6306ec004e08002f96662488016080023309792c80560ed490004e18604c01540842157000054812208004a90227f8860a08033ad00ad4c801a035de0000c02909800160a1d8400383aca3c00040804b25031c14806c08044ad00d284803c0807d4500023480080802e970011bc801c0802507003894800637f2c000a8045b700014,
  0x8003290e8e84808a05dd68002c9e416001ae05658c0012687a20000c08009f7658ed88030040a2800d408000590800119797a81008808001a3231630819205f97c01c2bc3e68002a0803d370082ec8092178090000c567d58000603662c007008008c305c5bc80cc080b5ed00a434801457d4a40006022d800034d9db08001a5aea34008229e8600050080619101f3c0800a0800ae700618c802a0800a210063d880bc06fe20001e0800c730b57248096080ae9d0005f8807801c5f80114080146b0062e0840c08013ff0044e88054049aa0006008000350ed4e080120e6e14003221f06800480800071080008b365b79021a0693cc001e0800503bcfc88803c3b2f20004210563c005007a77c00a808045f5000a84801e53ef100024199aa800f60412fc000a0ab708003c80535000060361140030,
  0xf3bd800be08022b704c914807a080055705e138801c08000a301ffe0807a0800fef45140c82d01cc7a401e60810729000100802824a8300048083267d0005a08072080069d01fd94801257bf88002a0d388400440615f4006c0816c490006f4801e1c9aa8001c0800cb500e3108048080025fbd966081522e05340118080064d42deb4823c0830db500053c8028080006197854c806e080123101e3e8801c08c7fdf000030800c0801c2d0075a8803217c35c003408000df02b7f48110080035f4b8bdc8244067e24001e09d9f8016268eeb4000c080037739e9dc800c08002e303966c80740801ab900574c80360800bf5003fa0801e14627c002421635c0024258194004e085ddf10000388076891cb4002608476dd0001008168023cf000ae0546ec01e680e408017e080146f006cfc80140801a890081c48018081810d001abc80400a1bec001a0bcb00003a,
  0x85e717000084807e0804e9b008f8881a408015830037e080fe05b2bc0036082149700012880640809b59000930806c08062dd000258802c080015108005db00bc01007608093f70001bc80b60689d801500825cf70005c8817a07b17c003408001c93959f4803002aedc012e0806467000f5081ce074b24001008009ad06c4a4800c081082300396c801403f49400cc0e6cd400b806ee1400b006877400100800301562c8c8032080411100ae38801c44a45000240802a1300130880544d3e200002080015b06357480d0080169f00c87c810e080a3e70004208084134688003c080008308000ef028321002006e66000960803f7d000d3c801e086c08006408010510043b082f0249bb000280801dc504e9008300720f0000bc0800883029018803c055c30003008050ef00ca708016080011b14759480120c5160005008003a1006d40800c82a75800940810b5f001080803c6a98780200,
  0x69b400032489ff400280800269032dfc804e0804561004e30803215b02c009c0801c090022e480ba080b32d000320814e5986440012080023301d8e080320287d4004c12ef0400380807271002d4c80fa2247c0005a080244300075c8006080004f0800071156a81009e09cd7c019e1510d80256100001f9e898c808008018b9001514802a080035f007288801c080089f0e0bb0805408038a70009788030080315d0036d88086080143b001ce480f008ff8c00760808eaf000210813e05d78c021e0851e750000688012797ad4003401e624000c042834004e316db8009208000b5017f74801008092ad003b7c80565a89a80018080521b009cc88004082a7e10001508038a66060004c080098584d0c88036080050b023e14844621bdb000e808001917f8f00814c080032b00e488802e080bb4b0029ac80067f86000026cd62c4000c08005990068e4801e8b2b20005e,
  0x43bd8001405c9500030080d1d50024b0802e08018c700377480ea08013c30737a0810a080383500f1dc80f0080028103c4ac80240802aeb0140ec800a0802c3900837080180800059079f20801e0814aef0019ec801ea61cb8000c08004cd006f90801e08005cb003ad4801e9249d80036083996500006c8060080396b04ea5c80e00802ee7024ebc803a08000f102ce08809c026c4000180800a93001b90802a0800fd15643cc803c0800f1715b1e481a0081538b002e7c800a08027d1009c9080a40800e7103af1880f408006a100a4408128080210d0cded0804c08001a303220880200800a670bdf0881ae08013df0016748350080042d07e4b480220244f8000608009e30133bc803e31211000f008001f300725081000378f0003c080b7c10011b8800c080263f0023a0801e0800e7d07254c802632be58002a08b4a0700001480340802e39001e24807408a7840070082593900029480200800e750276c48042081295b0012b080d21000035ba01cc8016,
  0x45144000808035a10145fc801226a34000d00a146000b40801fd30014e880d404dcb0008e20c814003c08472c00440800aa900303481bc029d44003c08002410241fc811e08010a50b1a088032080067f00f62c80220875d93000060803c26c868001a02b624003a08002ef1a4a80801a507be400a008d24c00cc0220d40032401ad0041e083c30b0001bc8278083137f0008e48010593db400120801139299220801e0803dc10009cc80a20800d0132b4a08050080df99001b8080481f86b0004c08062e90137e8801e080007f38760c812608003fd03b070802608002571c3964801208000e308001510132a1005420e0480012047d4c0072cf9010009a0801cf300dbfc80020eaad8001e080366100710c800a12d608000e081517500020c806a05c23803500801d990056d8802a0804ed70003d481302561f401b20806305001280814401f9580070,
  0x80016106b1408042080030100c83c805e08000710a380080a48a1ac80036080317f031ec4805a0801bf70e9d38802a039d9c00040800ed5020754807827527400420801d1b080bf880443ff7c000280af11000f60801a4d11a78c81aa08015b5001c5082480b966000341d4b8802dc08000593117008110197d2000122c870c003c3678a4015a080146b04023080982d4e20001e081610b000514800c08002b3011a4c803c3cb854003a0807a1100186080080800b2d114f70801008009e3001a708036020cac000608e527900001880860802a5f00febc80105a79bc0060078e4c01f408002510800355011595017413d17c0246080132d0043f0829e080138101419c80a81b9564000608005e7005838801808006b9024558801a08014e30a02d480100804681000864803608a5ac1000018805c080247f0809308172082988b000bf4805408002c513a9048026080aea7000868801c027f600036,
  0x275c4000c71ca54000c68501400600d3f2c00a802a78c0038091b7f300001c809c03262c04e00801dd700129480341ee22c0072080f409000138801e081d3ab0000848006098d000018080094d033150800e087343f00002c8004080069d0e80ec8026081b0e5000aa08022080b0510002648006080018d3f75f0802a02eb3c00422cf5f80018984f480002046954014e08132d9000d68801801d77800420815c8b000174800c13527c006e0800469003ac08036080e09f001fdc8010083df690000b48080080063d002354800a080043f0067e0800608000971eee2c80c6af666800141a0920003c6ecf4800340807e6b016680801e08135fd0009fc82d826b874001625033801202dd128053c0859659000110801c060e28002610c9fc000405d1a4005c02962c000adbcf78002c086e00003c080a3f10004488024,
  0x3e89100028080079d1a63a0808008000bf08003ad024b6100d608031d50306fc8066432ca800b476a7c0018e08028bb01165480420a3ea0000c26dc98011a02f28400fa085df53000060816e436cbc000e18d9a8001c0b71b0000e03a63400180844dc009c146f5c00c608005510040a08262080e4170002f4819802277c000811d7c40010081d64d00014480140802ed3003974805a080010711d260825e0807c190002bc8022358620000608003c72299448072d3ad30001a081e691000244809a049e4800740815c730003208034080008b080038f021889007e043fd4007e08009ef00cc0080060800e2f001464800808b25cd000034800c01fe64001e080552b000cd081ce0801ddb125cfc826816ba8c0002080070901c2a0803408047fb003618802a08003fd01503c802c01c2940006467200001c02e45800260800119080052f013a75001c0351840084,
  0x1af78007608000a7c64b84802a2dbf28001e021ef400081d194c001c080074f00a9bc803208001194c15f080700800359080044f00d891002a080010702dabc80020800463004e088012080013903b2c4802a080183b1a8c0080360801433004d74803608039bb016ad88066031b040036080358d00065080400801b4700105080c60809faf0004ec80480800dfd0011dc802a05f700003608560cb00005480908bc254005c02de14007827023c01d208001070147a8812208008f50332d481d8080922100150c82ee1e69d8018204369c0016080118d088158800808988a30000b8807801af98000c0800557009a10808425bf38001008029c303e538807e1943f400140800f4f047cbc800421a40400240800d0f426414801e08011830162788038075788000c0357b0003408003f17ea848801a080153d023474821a082107300072081ec080dbcb0001688002034154000c07a3d4007e,
  0x17f46c001208004c7392130801ad2bcbc0028d0728c00961fd820004e080017500acec800608018c1069978805a08241630003cc8086171818000c75962000242f9f1800766aba14001405992c0022080033d004d40801e080044f02e05c8092080f11b001ca08078080615b001750802408017950224c880c60802ce10418cc800a0718f8003c0800fb500333080d204020c03de08001c969b85081a6080269f001304800643dac8000c07024000780a4b14f000010801c0800cc705020880780c0be8005a0803fe9000d5c807207557000b035b79000d60800e8f003edc804a237a100028080025f061b6080540631f80020296908001e542fd4006a084d9a100007880aa0800971047f2c803c08040f700c5e482020802867007578801208116c30006848014a25a4c013e47b490002a06c2ec00c008bebc020803291c03aa,
  0x80ad65007a98804220595400180618ec00120801183014510806011eed0000c2c3a0800a8cf5488018c08047ed0011f080460803e65047b74801e082b90f0001988008080010700e6d880460813fc0048038ab400ec4645c4000a0b7cf0005c080149f0191d8846c80b9e000f0080a5a3000540801e6197f40026150278004e0800d7908465c800a082bbc700007880a202343c00bc08253670004c4803404f02c00020800449018020801c08000ef05f868805a0801ea1000a74801a159ac000105fd1e000604c7ca0001e03c9240050027254000c0817e3300086c800608006bb0122e08036233ccc002a072320013e0800af3047e84826e12d008004a0804c2d001574803406b634001447cee4005244bc80023008009773a40e082ee2a666400a60801a7b05ea5880780acfc80018078cd80012,
  0x2d7b3c004203db00003e021b9c00040809037000414800e094f6000040283c800660a45bc00300800d1313479c803e08012b90014b081ae080179f0a685484500977f6700002480787f29cc000608004bd39b6588024080198106ab30805c085abb700005880240800c771d7b90800c080161b01ecf88078216bc8004e08064ab00038c801808000a708003df01e5d50010080d48900018c803e0800025186a00801e0a6a54002a389e300010066c90001a080036d08003c700464d00060801cf901ad1080be0803dcf001eb48014080433902b3f4808a082588b0002988088080173305131884643c3080002a080179b014ce4801608010874c8000808008001a51a59008022040fa4004e06816000d20800b030094ec821c08000ad02082c820435e08c001418081400047ceb640014080b7d3003e5480240be634002829dc240024080022301457480180800f5b01ac64805408015b510716c8002,
  0x8030fb004e2c80d8087ccf70001848034080127d009024804e058530000e0805bf10002ec80160800281005dd88006080069d0022ec812208001b7011378803408022850014708044100001f33911882aa08002d7022c8c800608012c13d1298800c0809ebf0026708020082a5ab000070801c09b3e800bc08002776843808124080047f758e38822408010af00d87081d2080eec90039fc81280800a7b006ff4801c0800b510084cc80481aadec004808046450029dc800208003cb007d608094029fe800e608037f1005c5480425af3f800042b2ba000263db13400b408002cf007774815c2133ac00345317a4004e0801bd90da1f080367cd9c4001407998400dc626fac00c8080dd230005d4816e08001fd08004d5012f290174080aa5700023080480801b73135b8080be01a0dc00500804735001c24804c080026901c104800ea1dbb00238080031308004a9005641005a04effc00660803139001d408008080321d0019f08016,
  0x805cf900540c80a20807d09000960815c56095800180800a570023b8803c080015d22d640806c33655800c60800e2f0bbfec80200802615003b24808402494c001e022348000c080d3930019c0803008002d7034660800a41fdb40012173b08000c4b867000560b452400ac081dda70007bc80e61ef140039a080033d08004fd006ef500b60e3a2000580ea09000b40802135060858800c08c9bdd0000308032020924002801bbdc009e080d3eb003680800603a6dc009008016970011ec802408001a30181248024080c905001954810226f2c00076080016f00bf0481ee080098f5b6a78806a080125300189c805408001c902aec4807e079680004a08001f7c63574803a8ed86800ec080078d0d7020806a080025f01e08481200d8f0c03d408283e700029c80240b2d5c009a152808000c0209d0003c227ef80032087b5e700002c805a659ec0004e,
  0x9f26f4000c0800199029964801401dd1c0022080d5c70011a080240800089045498802a0802a89000f848026080de19001298801e09a18c00480803c97011bf48088080015b377f7c802a0813fb7002aa881b60806d4f00216c803e08002bd034120803a0a0253500000c803208010c9000e18803405bc20008c08020c5001888800408042dd00c840801216e294006c08004d55f4f24832a080007f0800599051bd1038c0801387000f38804203bb0c002e25de38004a028e4400300800c77005cb4802e08008e9015ac88056080276b000844801c0802405048054800c08158e1000bac80180805dd300243c802c080258d00c95c807e08038c503d358807e080a5d3001084803046c91c00de01d170014e0802e07005c04805402031c009e0f2cb0000a080652100909c804e09f3600018080a2d70001b0805c1016d8010208020fb002aac810608006cd14af18822a0801d21009dc48072080c4730004908024080dae7005d588082,
  0x10594800aa080015b01ef2c8072686650003c080253d093a78800602d91c005e0cf570000808003350137e0809a0800a21002754800e0871e330001d0800c04b848001608221ef000084806e2eb9d0001208016f900a3848036080708d000b2080300800241359d80802808a030016a08826e100001c808a8608180772080322902d96c800c0ab75c003c0802e7f00a80c803c146acc001208012b30086e8802008001af58419880483f30980010080006d02e098804871de28000c080006b08000bf040aa10006080011512e51480060801cb702a13880c80812f05000698800a105f9c00360464280002080034702f83c8078451c1c00460e09e80084262a100020080032b02b15080420987903000014801608168d100060080140ad498004e08007093fef44803c08023c5074504800c30fb44038208001eb02f5f88224080300d045da081620800a970048048132080139f05a7d8800a,
  0x359710001208d23eb00001c81087558cc006408089cf0012b48012080065502bc5080140804429000ed88064080002b0dce60813493b998027a08013af017d848368369c5c001808982c300004c801808001af08002dd04373d0010080004708004070637bd0092362510007e0801a0304009c80700fcedc002a080728f01c4a08006114b9400080800e75026eb48028080d71100573c801e0800ddb0d2af88036080177b0669248030081d63f0000b4801806350400269d0b10003a080319100738c810405f294009a080040f021a8080a80857d0000208b6c5d00001c80e4080d5f5003b5c800c0801cb500bee4804640e6c000cc0c5e38003808102790027e8803a08000c1080028d0255cd00b00cb212b000004805e089a6210000d8805c0827aa9000b308006a13164008208018df0014a080cc0800233b6a7c884980de82800aa08052430008d48064080138b003b4c80360800b152074508032082715d000094801c3fc9540006,
  0x80080f0e8a10800608053ef0016bc812c080033ba3f23c808608003fd008cc080900aa3e0009a03ae0c00de08021d7000d5080daac065400dc2fa72c001e080095902413881880801ec1046d0880ea0801b910c3c64802e9e3148006c246ab000d82568c0005a13022400320852e800060800a930155ec801e080006702fa20801237a9cc001c0800d8d01728c800822fb7401240a92cc017014b54c0010080166f0065ac81dc081921100053c81da08001a50bce4080d0080189b028ce0827e100001f6521748030da7b1400220800b993bef80804808005b39aa0708060779f70007a080aaef000364813e08017b90053c080040800c89447e588050080038b3aa978800405a510000608004bd00309c8018020304007a080036d0402e080220801931001b0c80181a631c00140817383001d2c801617b99800361e9e4c00360800eb702c9408066080006508000c108253d0122,
  0x3c45c002c46324c003c01eca4000c6bb37c004608002a1ae0510806808044510041608058080089f00ce10800c4eeef800800231f80066031654004e305990004602ccc40044617bb4000442653400360329b800020801e0700aa1480480800515217fe48012080015d10b0d0803c08000e50800119183b49001822ebc80028714fd8002c080017b080019900d1e100ba08227a700020c80120809881001618805a0800517111cec80de1ee04801c80800c5b001478846e5044e4012608068ed003a608082283704008c08013bb02e39480360803b9f0006c8803a60a20c000c08029bf002ba48006020e80000c27ffd8000c080024ba7d8108024c9c918007e25a04c0146080010f07dc80808408002a502331880160b9fc40054080b52d00039c80146de734000a081154f000138801e080b7d1000b6480069c50a0004a27a61c002e,
  0x801e890238bc8026b377c0008201aacc00080802f5102e12c80820eec08006e06efd40028ab0774000208006bb010b088078a2cad8003c081296100113080340be098006e07abcc001008059f5000774802401cbb4000608018fd015978805c08014e3004de0820a01bff403ac08004a901dfdc80ea0801edd000ba081680800653b44e9081a408009e3003018802008e0159000028800a4dbfd4004808089b9007674806c080b25b00030c809e17ee500006082dff10001c48036032be800420812e41000a9c8004b4ba3c0002080008b037528801208002bd156244801e0804b5902cc3880700800b93001c98803cdbfc900020080082700577080ba080a98b0003dc80160803b7101ae5080aa080355100292c80300876e8900007480403dca64001a080cc2b00078881240801ead00078080f8040c300190695790064e08303830004a4801e0800f2901f03880e40800a490215708036,
  0x3b4b4c0018084b81d00006c801e080236b0b17e0805408038d7016548805406bd30000808007c3100cc0804e98c92c00a25f2c60007c03e92800800808e150057b88006c31a740054080934300df94805808018b3001d4c801e080611300250880083bdfe8000ad7c5d400cedaa6b8013c0800133031dd08078080004711fee080fe0e9344015a04fdd000325bf52c00123263c80138084843900011881181ef4380096087ddeb00012c80ea08001751d4d0880ea086d4270001bc8054033e1c0026098f8000481bee100046080061156dc0c8092080f9cd003dc080060803c1700bb64802808006bb02cae4805406e2ec00240d5bf400e003e8cc00460801f4901d11880680aab28005a080668b00133c84920800a9312c70083720814f4001c33a0ec0006080013d1e0048800c0800cf7004ec0808a10da54000c08055c90002948084,
  0x84ab5b0000e080064f18cc007c045fb4009c5c886c00140804bd901da64808209be9801f40803a4b001070801008009ad75e4f0803e0800fd30032e480460c826800240800e3b09c5a080389902b0000a080048b03ff54820615733001ba0a722c03de0800a85002ca0800608004551e245480180886671000144804a9a5890000604b21400300d387c002a083e6ab0001f0804e08004c708007f70032850016451e4800064b783c00440842ca1000044803c080023b028c348006080229f003a908006080b27b001fcc801c080043f0b4fcc806608004ff0169e0805c08002e3005ff880423fa84c00e8020ea400c01099a4000808006b9cf6c8c85802661fc02a808033470092d48018080b83900455c804e0966da1000028800a08004a33b20a48026080151f00189880420b344c0012a32da000120fd87c0054089db7d0000ac805a080142f00aea0801c14d108004e,
  0x20ae54041801f5840032273070001e80016400520805551007ad0823c0805d67010778800c08086a70010a080180801885001510802a42ff7c004e08010390052c08046081178b001a1c804208002778997908038080095f017840800a08025190076d4806c080622701b5c4800613f1e800bc2272d0001e021b14007e0801c0900a74880287cd688001e0c8004010459b59400100950ac0008588484000a089bc5f0000c0806019a58000145b8f58001032797800240804fa50008708068080018501bbe080120f346400100802c41000bc48110c2dbd400dc5db7540066080046948367880741100b0053e092d9c00e602e7980028080040f00e088c00208013eb00275c80840807f430002ec817a060488003a55c92c002c0800d8700354480722a3d58000a0aa988900000c80360806d990018a8805a76eb04001a,
  0xcb894000a008000b31c3500801208003b301cc5c801a0a3d1df00000880486182a80096080b50d00015480a008000a308fe4480020806b270032a8804610f9d40024080a63d002f7c800c0818c010000b4809608016a9016170801274624400060ed4200086045c44003408633830000b4803208002ab0646b880ca0811cf9002d2481f41cea7c001008013371d3d6c8086080062302f7a0808a01eb540012081a42b000ea88004cdc1a0001a0800d01008edc806a2ea418005a05958c00f008001e7029154842e79d33800c40803e8703e3a0800e0806f3d0014d48012045d600046a0dc040186081a357001398804404c540003c0803979005ac8803a08016330ce67c802c55ad6401065452b0000e081fbaf00086c805208000b506081080f076755000e63394240034c1dfc4000808005770406b480b20703f800060807b8b00027c806812b3b40174,
  0x81fcd5000c6480104ea464001e08100970001f8812c0805f3b0075c0802404ef480012080247f033bf4803608005950028988012080067f916734801808001fd0187148012080017f080033d04c2f100a206a5fc00d805e2cc00c20800f0b002fc8810c080f6890008a0832c080044311d3088166080c2d5006e94824e0814ce7003460806ac315e400241490f4003808024410ca5948022080269f000c90802c09d088007208146400820800c0716ef308156080068304037480320800049080064d065081000aaf63a4000e0800c9d00e4d0800c032c080004201810003ccc0438000608001e700ba5480bc4ef9d4001e05279800a6084e3c10002c480082d934c003a0800097105798809608000fb08001df08271d004e08000f10800167046fe1003608264401341dfa74000c080dcc7004a4481b008004630f2e64861e0884780030062c180010080473900094880240802ba9000e1080300722100038,
  0x35b50001eacf77c009e06dd9800100802a6d052488800e0800a630192ec802e080671300ebe08006080232f003b04802408005ab01584c803c080042d0f5c94800c064674005a1000683002e3880b00f4558008206989401fa028e5003bab7146c00160aff500054080007104f098822404af2000240801529102e6880240800923019bd0800a028df40006080038f05fcd080180804ffd00504080b0084439b00032080ca081e1af00008480601f5c3c000e0800d0f4f6330800a0800df3005124801e0836b99000660801a0fe99c0042090401d00005880300816103000128801c08000fb080023303b971006e0f283c02a008812403c00fe17c004208021af015a108136a5cd5c00aa198af000160800b65029ff4806ed729b80090080730d0196a880180800ab5008ab8800408001256a4430806608008f92cf19c80084eb4dc00120808c8100041080040bf088004a,
  0x804f090011ac802608003dfcbce1080660801bd102655480703bd7a400380225c400400800b89011acc802c080088301181c80600808bbb0027dc804608001eb15f3908008080568d02e00080524713cc000826257c001c04ec3c025a080187f0071e080a202767400040803a2700183c80060801d710431b88050dacdf8014e08e464000e153eb003720c3d940234080062b032714800408003e500570c8038084f5770000ec801008008dd00474c80065f6040003008000e30169208006871e0c003c08060d9003abc800e081309f00134080420801acf008d748046081640f0005108012080023b041a5480486304ec00180802a2f000a74802c1e9b84001214c35002ee0804bbb027ed4807c05a27c005608d8b00022a98b7c009c6e2a94002a080010107c50080d8273ff000240805e2b000798804208a08fd00003c801e297c780080a6b4e8004c,
  0x9700400190080363705e5608288080017f3daaf080de08001cf0796bc80f072eebc00260818cfb001bc88018161378004e50d23c0036089cf0001c087d08001e02322c0078bf5ecc000208001330372388042029b94006608001b108002b302d44903841f841000880800209023ee080140801ae300102880241218b0000a080b54b0085a4800e0803ae101210080660812ccb00094c8066080fe1d0005d8808a0801f3918aa9c8018b540240058362ba4001e08067370004f8804202b7f400920816505002b10802208060e900663c80745564fc00420800e1d621920802808000613619b0809e020f1403f406d86c000c0801bd7003c9c8044032e4c004805cbc40052081a5df0000a8803601f9ec003e080565f027d3081480801741006f6081b802b4500040080019108003a101deb100d21770cc001418cdcc00101dbe840050080122b0042648004,
  0x8988a90000a880d2080017509122481dc0801c8b00f24480b8080af7500027c801a0800257030548800a08001e702bb24802a080024b01d520800604376401c20800e2114e7d08048080001f242e8083380865b4300025080549b0048000601bb54017a080050301802880060810b5b00029c800429372400061a74c800d8149898001e27eff4006ccb5e3c000232c180009c080024b080033d00a079002a225d4c00460eacd800420812701000bdc804201986000623d3a5400fa40ffc801d6080107905cbb482aa0645d8035c2b9d300018080058f9217c08034081be9900025880e60805fc5009d1c8046080003508001511c200100020802dd3007b1c802452f2d4003417dd74003e04c2d0000a08007e1088614802066a60400a6159c30001408086d7001478809408006f100ba60801401e428005a2eced4002e01eeb8006c4ebaf00008,
  0x80955d0057c080440681e800101f77a800e008038ff0029788076092deb300003c801208013d912e44880d408079910042e0833408003710e2d888012080e18900393c801a0800e8700c86080720813481000c74805e0801f7b0072c08278083fe7d00007081aa0800f4f423ca481b0080155f00881c8070d72c5c001a069758004808388bb000088804c0800d0f00af2080680feb900028080bbc90024c0801208006df0033cc804e0801fbb003a808024080048102c74880080800355522ba88034551340008c031228003a0800095080013d01b48d00ba0f78c0014002b6c000227fcdc4021e081a3d100094083ba17641c004208020270008f8801008003ad009c1880720813dbf00267c8030080001f08000836ce5150050019c7c0088080411500222c80c8b63c5400f6082d3d7000ab880120805dd30057ec802808026b302882480200851ded0000d4800a224fd0001ada41ac004608000677ba2f0805008ad0210000508004,
  0x8d7e9300001c801e080075500da9080160800ac107c70482280880b3700006c8594080071302d8348186080001d0fff0080140299c80004210e7000120ef97c001a0f1d980036020cfc00a24de40800060800f7f1a7d0480824f60c8000e08008330065d4801e0800c6d0027e0800a081345d0000cc8072cbc358000e080ca0100052480100806e3b00152480aab0714800dc08065ff01e060805a01e594000e0a363000300806faf0106d0801c033b280074080044901ef1080367389140366080181d006508809c1ed0a0027c9b3318003a08301d50005c48006081f3810008588054056340000208002e300b39c801c0801a8708d42c8084080006b080016f13d815002a080fad9000be880020804f8500890c800a08008f500ecd08018039a200024083125b0000a8806008510a70000788012234f0c001e08025bd00feb8801e04f014000c18699c006e080beb10002f88004,
  0x8705c700002c806a7183f803ce0856a170001b480600499ac00823c1e18013a080c5fb0003748124080526102b0ec8288080039715d05c800607e06000360805ca7003054803204ea100058027ba00026080213506803c801e0863a490000388054389ed000340808735000588800608009070812048044080095908cb0c804208000e308003fb054591002416037800b408000830a21c0805e02def400240829a07000b04808601b430007208000bf4e1594809a13b1c8009e080040904ee44828e01bd4003a83a8a900138cb950000160cf0cc001a3ab6a000220ddbec00781e90540006063060001e0800071080026905c79d002a01b390005008000df01ac50800608013272c693c80160800c950451c8802615ef5400420801aad035218801273f90c003a08001f3080033700ba9100a8080031d027840805a080c80300687c800c0800b5700198c802a2525a0001a,
  0x80062300ce70801a0760b400d60f441003da080045505c2e4808e08011d700c4e0848802e090001c08018c71671a880020801bbf000a6480180bcf8c0096090598002e08cdfc00080800bcf004954802a08644d10001b88048080138700ce08800c0803ffd0006b0801c1141c80098b1bd28000408004256bb6e080386c22f0007c21367800360803c8500114c806e268150008e080222b049bb4804208017cb002c10800c5b813801aa08000590513cc823c3858ec018a08001f7620028804a0800d690013b4804037b3540006080bd0d007518806e0800d8d002dbc8144080340f002b6481ea14880000ec0805cdd021328802208155b90014f4801208000d3222540804406320800220801727024aec800201c6f00028080280300bbe0810abe1a04000a0801cc90016f8802a0856da900005480b419a9ac0012080150500c738800808abe6f00006880480800ef92a6ef88066,
  0x80033d0381c080ec16ad28011a0805b67007e8c822e0807051000b1880160dd04c00d80963583000024801e08001370b0dc08018080059f094f50807a08066f50013f4814e08040df007200801a0807bef014be480402ef26c00145fe6c4007c4b0f54006608000fb03fea0808608353710000a4800c08963af00006480a00800a310a00148002080059500c77880240733d0004c4e0dc801d076ed1803ca080415903aca480241489d40134080bfb90002ec8010186c9c0038256864002e0803d910018d8802c080163900abd08006a6516c00220232e0001217967c00200802b55008d64806004a254001202c5a8004208021f102d484802847619c008c3c598c004608017e10056a08074a85cc8005453fdb0001c02a5280008024b08001608022b700942c804e080149f001a40804a0800329245cbc801c08004b104ed5c805c21185c0076,
  0x8204070001c48016080019177aee880200395d8003a080160914b734801808cef6f000054804a08042190007c0812430a9f8001e08002dd224cdc80320800a93013ad88022080430f018ec480140800a8100f23c80060805fe30217a0801e0800ddb4b6d2480228a5d60009ec20e040042080050b00742080420804d8301038481080236fc01720806bbf01a5c8803c08001f332b5f08354019de8012614de0401b808257b1000224801c0801ec10015b48008080bd8f000d3480120800a7b4e58608028083616d000150801e1f5a740020292dcc001c12743400ba0800dbd00379880ba17be84009808005cb0411bc801008001a508f9dc801a080120d000df080280800b3f002be080240806d730020588014082e5250000508066096061900001c80482d9a6402c40bb5127000004836401d5740014168014004608003fb08003fd005eb100260801597035aa4802408036af0005a480247b77bc001c08001b100d59c807e,
  0x5cd9fc000e0815799000178804008014e30756a8805c08025bd000ee0801e108f5c0024272cd4004e080bb9d0002c0802408008bf030248802e080005908000f1037f15001808006df01cb54801a0852efb0001b88034439fb001ca085914f000064800a37b2e80012080f7d30023f4800c080715900120c8026194620001e08057a1000d248082080438b004e6081d669c35c02ca02f3e003180816813000130801808046b10016c0801008008f985c5608008084b8770000b0801c08000a708001a530649900a408008ad05b1b08022486e4c00a208010910e0448800c08010f3066570805a080028702d534800217390800f485a1f0001e4b51b400182f85cc00c6028938002694c6e4000c08308b10008fc8078042f2c007008014b1002a3c807e080103900c228843e08ef66b000054803006b8a4033e08064ab000d30803a040ca4000208990ad000038801201b13400960318f80012,
  0x802353001da48006459c3800120287540066080004903c32880b808bf0800380809c4d00baf8801c0947185000030801208003136ab6fc808a04ebe800060800bdd89eefc8050080759d002794802885bffc00b4083d3d900036c80900801ff30081fc82901cfe5c004e088587f0000588226164c7c02722f7a28000c080061f0c3b90801601a1240044080116928ba7c80b408003d17baa0c80182735ec0076080025114daf8808a080004704b924802a08027e3006a50801208009c753730c8048081389500393c805c4cb124000602d5c80004044c70001e01baec001a080055d1f8ec08012083f385000134802811601c007402ce04006a0800377430350803c272838001e46edbc002c0205dc00280803a03000c3c80600800a970e1e4c80506bd88402dc0933d4001cd7d00c01ce98e75802420824a5100049c82b00804df90009fc80d8,
  0x84d9e3000100802e0927b4000c080012503465c800208020770043d88012b847dc00f4080032909d35c803c0820ec00240873da500003c80260800185080039700e63100ca01b3b4040a083b4af0000588054213e200040058da0004e055cbc000e02dfb8009c080004f0800089061c114012080094d00f92c802a080079f00f2a880a008073c9000528808668aa7c00306b0a140070084098100015c8006104820005408005290077e880f6080d34b00012c80c0080332507bef481860801499001c80806c080279d002418806203290c000a08174a900219080ae16e4bc000202c1700042080059502e2d4802a080224f00b558801c08006df00276080021bd91c004808012c134fa548046c69b4003de57542400ec080161b04aac481a4081489f00076c801208005e77c8c408070050fa0004e6513fc005c080107300206c80a018c4140062084a05300008881a8021978010a,
  0x80024100cbac81160801e4d005fa8834c26ae1000120822d0900012c804a08003cb12f338802e0423240030080276b00c084800e24fec000dc02e3f8004e08004ffb1248480de080526d000db0806208001df00ab7c80781811cc001c080016f01187480b4454b84003e04826000840234f8001207590400360ed44800060802e0d014ec48016083a3000140a27339000008801208982d900008c80820800fad338c40801e08cf80300003c805448bf04005a0812bed00019880da529dfc014a08001d3433de082e201bc7402d4718764004a60c9e0004008002870098a08014104138001008ab961000018803c080238f0b47e08066080020915be2c80e4188574002a08000e906f4c88062b8d5c4002408004b10056b480d20ea148003008064f1002a28805808fc28000c080007f08000b309cde1000808003f10131f08018080012503c620803a20883c01d6,
  0x15c27c002a038d1800380808f15000cf8801608000fb01f164800c9764c400060852bdd00016880180803cdd01e8288030438678001e0809f61000324804e080003d0bb080800c080490302cf58800c0c84300086089ff3500002c8042082033b001340805a0805d7900079c80220950529000018805c08013f302b07080ea080098907da04803a0800d8d5ae598804808000a32c3bc8802401f950003c0c9e280008081794d0002c8800418afe0011a21bf7c03de0801a21008730838c1782c80070080020b0aa628800e01a02400ca204018002a0802dc700413480021eb2100024080080f038888802208006d900248480080801d3f019edc8076080018d008ef880206800c80048080058109e6188004081da950005d0800c080002909f5888050414178008408128cb000df080e40800295037ca880180800a31008a68803a0f66b40014080aa1700022c804e0807bb3001d60802a08106450003c4801c,
  0x3b94c00180800b29010b24800c08024f50013d4805608004ff0036888028080023308004b100d459001408091bb002260809a12bbd4007e1bcab000200820363000070801021783000ba07a39400240aed4400500801ab1004894801e080100f005b18802a42103400de080317f02d86883ba2adc0400a00802597004d048006421158003c64da3001680801223000c6080120b472c003008044bf001c5c8032080032b0167d880b805fa18017c08001a5095ff0801c059d1800303b98680002153f5c0028080021d008c0481020800151080017f03c961001e0822a75000f3c80260808a790006c881620a9a54003008336370003ac807008622ab0000248048080037300d5e4801a0800761183350808281629401c41eccac030056584c00409bd06c00920803b03000820800a08044c900198c80e608023dd000c80801c0804e7902173880507565d800c008008f5004ee88016,
  0x1b56400180e66340024080223100701480187155240002080b2d30002b0800a0825eeb000b648014d99594007808034450195ec809c080160725745c81981bc63403de065de000460800fbb030c54800cb3739c001e067d40002c1fd908003c0a2d10010c080095f206ad8802a0800971081da48012080098f90e8208006080083f0021b480180802c0f002ed4803e7b2c4800282b69c80170080e1830001a881fc0815335001e00807a80561c00421a2448005208001610160bc811c082171f00023c807e1b28d000be733df40044080a5c50032cc801017d00c001403b4c400060acaa800400800053080009538ac7900a423bbb0000403a39800c69ec604004e2ed9a0000608037d502a0cc80780800305453f9c806c5d131404163acde000b408393801aa08019ab0ec5ac81020718a000340fe4d80036,
  0x2208c000e081a82b000128817e034d34001801eef4000c08001f70800407027e3500129b7480000218cbbc003008113e300023c802a080025f0329d88094a3446000c8ca8e90004c080006d24cd0880909fd3f8000ed5d04c007e080049d002fc080cc080120d21df7882100277b8038e0804e19001b6c803208017c91301c88018089f5f300003880280801d89001cc880540802cb30071a0805a080028700b2bc805403342c001e080011b010908800608006d92763b48060087635500002480b0080009701fbbc806408001f3080080f007ced00e0080774b01370c81c80803b71068d448018080095f004a5480100806bdb00c24c802a2ea8e000b07cfa00004c08481f9000138801e0802dd3036c6c80180c522c000215dd080030080230901de28823e0817a350003b48236d2887002647b8ba8000a080944b000474803c080025f5e3b0c804e0800133116940803e08008db045cf480820800e2102ea408012,
  0xbd1d800700806efb001428803608007270064bc801e08016150036c0801208033f10128c482900803ed70079948028028c14002a080060d0061f8803c0aa4600036027774005a0446400062080148d000bfc8396080031d5d20f08048080046300df40800a08012bf2271248096080014b012900805c0817585001198805402dce0006a08031090038c480060800ac1514140809602eeb400320807885000410803c1819d8010c0801db7001aa080384818100012166114015c022754002208049e5000ed0805a0802d8900255c808a2e7e68003cc5979000020800d55005aec8078ade81c007613935000068e1574000c2bebac00180803fcd0006fc80249d6df40018080bef300015c804e08000fb086c5882940dcf20030074aae0016a08053230060ac800c080065500a57c801808038d7000a248054d74cd4000a0278e8003003fa980012,
  0x800b51010b58800c080065301d1808046080122907509c85240801f0100bf14803c3ff67c00340801a69029f04803c080006b089c4c812c89e6bc014a03202800300801085002748800e17ae5c001c08333fd0000b4802608efd80024080002f58432080223fb73c00b002959c0010080016129ef14800c0d71b4006208016bd02f080800c189338001e0803cdd00a34c80b466f25c000c824bf4001e47e01000100800b0302067080480ca2c000fc0801f7b0103f88012654bc400202bd61400b2080bea9001200810a0c575c05d6085959f00004080b402eda8004c0411c0007407a7e8001c11ece000660800b516f3a5c80b414037c001a0ceb58001208070870006748004080226700a434803e08023630864b081fc08280e70005e8800c2aba00001408045af006a48801c01a0a0002406b2080086025a3c0042,
  0x1ee028000c241710002009b9fb500001080160801ab9007efc803c28f584005632a280000a083749f000564806640f0e0000cc155880036483114000c0bcc64001207d52000720880ae9000024833e08003d70ad180801205210c001c06ce0400020801885014e60801832f45000461839b400301dad5c000808020a105bacc803a06d98001da0bca9c03d4300dc400d229f080008202acb4001a0510f8004608001df00a1c4800e087ed7f0000e080060805e2700764c8006080e8eb0003f880280800da30016c8806c080008308001670743a1007e08005fb01e1ec8024cf83c400ae081e691000cc0803c1622e80072080775f00d7ac8104163c24002e08004490045008014080ba650007b8804808005990187b8801608356f900087c80d45dde0400040800397848ebc810405ba44003682feb8002408105bb000670800c,
  0xb42a48002008007c900504880900669580018a22f68003a080011501aa5480480b568c00020800f5302b670804e3d535c003a50a00000201630c000125d4954002a08029ed01796881007152d8005643bea400100d0d7c007a482e78002a099546700001c80e20800bb70780f0831a058bac0216080044f00a790808408023ef0051b8800a0800acf01b86480620804c01036410802e2c9eec008a080119b0015c08042a4e2fc002c0808261004b04800a5cb8f0000c0809d5b0003788030031638009e08015c12d47cc804e080025f09bf8082d6080112d076d1480720214700034080d31500016880324e6e5c003604e568004235e95400040822f370000cc8018080064100e0048006ad43900068080288100b3e082d008004d50aa380800a0801d8712e25c800c0b499c004e30c1c8012808008270031e881f81ca3080028,
  0x2c7e8002804897800200800b9900962880dc73785001f808497a7000060801a08004fd00350c803a080116f4e0e88801a17b2ec003605f288006a51d9ec000e061fb8002e080136d00789c80421d2ba8003601989c00ec08001a50b471c830a080018503747081645d8d58002804f8780044d5b1b00058080157d0023a0804e0549b4008c80c4f4000acb15580050082a7f3000088810804d498005807ed3800864dfa8c019e0800b1b001510803c0800565089c1880640470700002326cfc006404bce4003c28d91c00120805e2d017a18802a0802b4b01a87481621e33f00044080166f0050d8840c024e70002a0801855041c948012083419f00082880560b2eec009a080283d04e2e8823a080142107a3f4816a08036af004e7080360800e8700263c802ea4bde800540801915000a80803c0803c850044888030,
  0x8032f90144d8802c39c37000040800239651d08800c080273504bff0800808011f5010a20802a06575c00720801c4502a188816e02fef40028080518f01a25c80440809b8d00037480240e0c3c000a0800aed235008807208001d307a6dc800226edf0009aca787400140852e5300002c8006080059f007e68802808077e10190c881a49d80f001a6080413f0017a4801008053b9001e0c80389e04a4001c081aeb500036c832c3a8b8400900806fbb0067e480be08001f30dfb7880cc062cd000d408001190768c880041cdca0003208038e3000f5c803c0808c1700034c80a6154e1800680b04e8005405d080001208679790000dc800aba7bd80054081be2d000ae080960b35d40060080095f0afa648192080b0b10089108024101fb80158080b82b0026d8812c634b40012008019b502710080c60801f9d14908c802e080138b25b918808605b09c000408005d105640c8056,
  0x800e0900d0f0802884bdc0003208022bd018d64801608002b308b650805a08006470123cc803c08003370a91648002080285b001d00800a05d39c00607c172400cc08005ab44d714805608018d111d9b8802a01aaf4004ec6af88001e080085902c7bc800a0921c3f000018803e0b890c000c03b92400580800869002cc4806e08001d303a5e880a208d73c00482b40cc01cc080040f19f1dc809c3a3fa4016a02bb700174d750e8011208021b314b974821e0800a850de4b88018080204d0af4a8802422d210000408100b70027788006086f8ad00003c80505f1874001c0d12ec012c098a9c01280831f8700032c801c080092b0221ac80aa5f6830006002de90007204b4e40042133b58001e443024001e2493500036249dc4001c08000f103fad48048114dd4003811ff840010cd506c06ae08095170032108024,
  0x8021b507cd7c80aa0ea2c0002a1fc30c00061481600034030a68002455c290002001c0700048080080f00ce608088080013901911080920ea3a400423d641800360f4dd400944af58c000608007d300442880060802a13007ee480864a50f000be0800d2d05f2148006147408001aa9964c000aafe420002001b0e0001e0361e40052080003b08000a71e60010024092b0800bc1568c00106020094035416ed1405ba0800905006a88803c08e660005e6631140026804b98004808098f50001d8801e082a8f900032c803a0802947083b0880020800b2305182c800618c98800542c52a0002a02db8c000608001cd4d60c08004080307d0528d88036082a3c10000cc801a17b8e80024024590004808186590019c08024082dbf30005d8805408004938ae57080160842e3b0000548042042ae00008,
  0x8142810002e4808a05bd800072083044f0001b480ac079e6c00aa02911005b807b380012c23d2f800100803e2900fa08804a08179bf00268c80c00801025078d34807c1e98c40006080e9a1000870801e337854000e114128009a08002e7bf6ed4801801f32c00240202a400060800a210107a080320803b5f000a6c801008195ef00030c8002086cfef00003880100802ff901a7a8801808194e9001de8812e1c923401e6080120d00c26080040a639800c808035bd00207880460d9b54001808000c108002a504910500060800dfd002280805408006a30172f880240c08d0003008064c700039080ba0800bcf024bf480741dc72c0162a0d1d000e2080803f0007ec81022b90680024080103f030f0080142c723800360809a4b003284801008dfadd000024801a7b8ed800402895a8003e7eb0e4007c08023d5002514842803d3040214684d2c000c,
  0x8041f901359080300800773229170802a08611b70000cc80ba0815fd7000168806c04863000560801615003adc8148082a26300018c80f80b615c000a080ec0b0000f080b6482aac0016080fbe9003ee880060bc214003c08004c1027ccc80680b83f400401615bc001a08002f93b7910802201e39c00420803b89003af880180800a49073548801e9940a4001a10bc2800580b3a1800083615c800180801741013c788006300d7c00040810769005574803c08000df10a5d4806808001750e768c80be080001f080010d52f38104080826b570000f0824608006f700584480144754d400b40801b0500403c80160803491011c58800e08053f302d9ac801e0800511d32e5080346fc8b8007208002ef25e68480360800b5d009528807a0805383005bf48052082861500048081400fb600002e0aaed400200808b910010cc809008a83b900001c8022067800004a081b9dd00025c803c0819be90022e48030,
  0x801d1b000f6c806e1e1d08004e026534001605fd0000420800905824dcc8066080410b046f508012739a34000628458000560638e4003a025e6001104fb64000160800167089f4c806601a7d801160258c40012296918000a080c41f00443480fc0801273013cd4808c0831e5900005c81c06982140086066e98001c08004430167d0800809a100003649173400d232ddd0001c0805ea5005838805c0806803003400803a080083f089694808008569a700008c8004040464004e0802d4301fd28808a08037c9000d5c801e06f6a800e00875080144080052916205081a408021c109962880ac0800c0b0dc9b0801470bae8002210f2b4006c971c1c001e1986f000840a5498001a080346300251c81d416377400ae35bd900184080416500f52880f20903db900003480f608a088004c0800971012d808078,
  0x2a6d8001a0801871001894800a0800d870b7db0803c08002e3233e388042080188f00f84c8038451fdc004e080307900c338809a0388440104048eec06e208000fb080039701d0e90012360fe40278080916700914c809408012af3d083c80120825b9b000078802a031404001a7c136000a0160c20000e0801c2b0505e4803c08211d5000c3480060803445033280800c0683f800281bb598003008055d9004f0880d806cd38000eb2a83c00460feee0002a080050b42aaf4800e0825d930000b080a008003a10046b080080815e21000260803080b4c000660800281010e1c80063138680024549d6000401e76e0002c10ca68003a70cf74013a08015f7008fe081020804f2d000fc4809627ac1002040803c5b0019888340080063d01c098806e08001f700d28c803408008e15b75ec802608004e1018c6880120c5c65f000004808408004a90878d480166db9c0010e,
  0x800b15373d1880120802f2900a48480420800b29005080808a0804cf300153480be0d4bb0013408007db019118817e0801693000edc811053089c01ccbddf74001e3ab798004408009fd02b49080ac0800335080046900457900080804807000608802e09c3e400a21c0db8008052d558015003fc68000418000136506a0803c09cea1500001880384f66d80006097234005209add9d0000188062080015d080030103eb0d00223c5940002412b2680014b47670000c0b44a8005808001cf0129a8828a0801aab00413c82320923959000030800608005156a77cc808408002410edd14800e22d06000ea46519c00dc06aaac0290080154910f64c8072059f50001602691c002a0b36d0001408ea1d50000688012089720b0000dc8052080763f00bb20809210ef5c004c08032c9000aa4800807973c002e53ab58001a01d044002864632c004e,
  0x8005f30152ac8080080b6ef0025cc80360457c0001c0800061080008b091579002c23fa7001080801537002aa0813899a39000ea08199f3000cdc8064080094900296480f0080064d04586480bc0803835000db48006028b5000160822d1b000e4c80120240600002022894003008016452361dc80420802501002a9880b407b5f001a2080156507845c811a087e58009c081e97f0001e0800c08072fd003198800608002ef00b364801e0805d050013808032425b0c0004080143b002e14801455db54003a28bc48000e13e80c00300cc98c025008025cd00656483061b0cf00048192e4000500800e8f0047e0800cb8e328001c080004370deb08050081ce7300131080300810189003df08060082c83d0005b080040819cb10004f88078025bd800200815d8002a1a668c00100c9f6c00020801f4b0021208028081fb310000f0801e08000f1080036d0308f500960806b750002588140,
  0xb062c00012ae6aac0094080032908003fb0051550014318a6c002208008ef0034c8803816d708011232ba4c000e08004d501df988090080a039001618802812a3f8001e080152b0324e4801a081d3950004b880100800cc7003d08801e2ca51c00542cf5d400420f5a3000060802aeb000744801808002ab038de480120800a4904ca1080620817aef001c0c80340f4104001208041cb006540809608125db0001a4800e0800665021a58801c34a4c0000c2a35b8003c0732f00108080095984b760805408014e719180880d4081ad77000130820408001eb01b8c883be080327b005784801808001eb100944800c08002e70a4e74806801f7bc001608012bf020328806808111710022288046080017f080028100d5b500060800abd019e6080027c463c001c08061c9000834800e0800175080031d01557900421bd06400962e8128000c830d8000ca183534009091e2340162253a88022e,
  0x5ce91000060805b0f00241c801208000610800407032c01002a080abd700847480460801e170031e0801208007cf7430648038215d14000cb3b3fc000c1383ec002a0800eed0202b8801031e7c8004a084651700043480041862ac00068d4ec00038080762d012890800c0800a31c88798831219afcc022032d90c006008119050004d483e002263c0070405d2c004e0eb2a8000c08003130192c0802008005290cd40080060293ec00280800d877ab67480501ea76c000a0812a630000f0801e0412bc0014080ab710001cc8012080020b02ce28800c18443000368c69ec000a080a6ff000330802404e8b80002290ac40028080047f00453c804401a8c40016081164100018080b40828c370009a88078081a98009c080002512c7b081b20800ad905f7dc80600801b55003c5c865a098588009a0800aab098b8c80181d1864006c08008f501dcf4800e,
  0x803e1d00054080200800059037a00800c76d048000c084ff370000708022080dbcb006fb48006080009d08001990c0d81003208010a30082fc80c4a8b1b40044d7e2740016d7046000a80ca950001408015970047c8800606577c00ccc85abc0016214d28003c080001d0956a080aa022f2400a00f26ac03920810f57001148833c4b107000e44befd80012d5d63c001e0826d67000c88800408051f5025a4080080383b000822c08bc0018b54214007808002ef62dc548078096c2400440379940042080357d00115080280804a810048c080c2080358103f8fc807047edf400420809a25006018808408052970073b0800c4a1f48007409ff10000c08011c302fdb880d2b5c22c018414768400481aa4ec012208017cb002ac8812402865001440d5f1802d619461c001401aac4003c25ede40036,
  0x58b9dc009408008ad7d445c80f2080394102da9080120802a97001144802208116770004c8801e080025908004eb00c09d001803d71c00320800907038c688024080f359000c5080d21520cc00580930a8900000c801272c2e8003e0801e4d00304c8010080033704cc2c8156cd54b0009e073afc0180080010d01ff9c82f4d28dc4000a0895207000018801408001b70193f0800a122d24005a0b977800a4080049d01e2008154084af87000048803c080130d1243e080d401bde800540800841001e10806a2a3b4c002453064c00c807a56c01480227ac0020080251300071c80220805117001230800e0801a17031a8c8040414da400960800d8b6076688138057d0800440801231000e30801e081da0500151c802e1b04f8000c93bca0000e08023b10017e4803a0f5c10023629fccc05c208061870002a0810e080991f0006fc80020816a890007c0803008093f7009be08010,
  0x80637d0017b8809c080ab8900069081ec08087c5003348803c0801d6900f9c0851c0800c2f5d0318803208005f3209324804608000b501bcd8801808009230c7c38800e08001e7019ffc811a25a3c80018670a68001008001d30bd76880360801cb5004c748026371e3000100801e4f0b12d080980823c570001408018d2e5f00076080cd5100011480381e0694007c222aec004e07e3600156080025100f2dc80320925221000010800c08017d50014a8803608043930111c480de08109db004ab08028898c80000208003c700551c800c0804c67002344801e889ef8001c1d2e90001e0803ff1007c5c801a08002bd009f80802e08023590bddd480380800e7101e10480e80801145009b7c8462081eedb000360805a1733dc007e080002908001751b30f10014080068501d218803c08000b50800649032b9100180802b27001c60803cb23808001e08012b3009d848054080090508c1748054251954008a091438003c08007e100e6f0802a,
  0x821149000138803c48c9f0007e0cd44c001808169a500147c80721156e0013808008cb005730800815472000403fcde000500800dab06790080fa08029210848ac80980805f3b000c8c80060806475000410803a082f2730000cc801aa269b80024080041bd0e6208040080ed6b000ba080060804d29018e3480024881d000100800de702faf0803602c46c01f4080079d2a988484e008030d10212b4801e080092517dfe0805208001e704b98480240f4a04006e08037f300090880540ba53000960800067206ec4800608861800289556f8000cbb7f1000127f29540036080009d07164080620801fbb019334809408019ed0dfc74800608df7b3000018801e46371c0024080d8cd0004ec811009ef74012c532d5400100800acf00993c80140801a7b0a6d0c80281dd264004208000df0a0dd0801a08108b30000dc805a0800bf500c698800c23c810002e84ea240006,
  0x8002570a609c802a0b9aa000460813c9100120c80b40880a1700003c80fc0441e4030808006f10043fc800a3a1fd0007401c088005a0d814c000a08013490020a080ea0802afb00818480241b8ebc0062080028d0994008006035ddc002401fbdc0024024914001e0801633047ab880f4080029508003c7009b41001408094670027e880880800097631de8818608010730c34ec8258080a2c5000294819208037010037688050057338004805e8c80018080015109d838804208021350219a48004080006d038214800e08008530079a0801c0800b5102e248801235363400145b7abc00480d521400540274b400300800b47002a2c804851527c00584379940006829938007a0260840270080080500ac24809a02b83004520808a3500c934801208198710000e8804208065a1001a9c80a0081f3c00200800359012764804608024d908e00880020802f810066c48016,
  0xe7fb000d0080007108db10817408007519f11e88068112078008e0800133013f748014368ddc0030080015d00e7dc802e080230900c6d880300800347005478801a0cdc34001e1724a80004080c317000c6080060e195400860b1962d0000088166080059f6d347c805c0800aab00fc6480e83a4f4c01dc4741f4013e13bf4000f0087a867000020800c0802173001ce88034081f47100162080ec080006b024c288054031220000a20346c004e0802eb1000690813401e41800c4080064d00e1c080380352f0005208002570593c4c00608001d30084608002080059501aeb4805e0801ab10244e080360800137259b84805a08001670216c082dc01b91802ca03cfcc008c02c1c40022085a53b00019880023f2a6400185906cc00189baa0c0096023f980004080015b00e580801e08007d3062a6c808c2ef564001e08000b308000c55994710030080689f000910804e,
  0x805399033fb0805805fdc0006c080018508001cf11f7a9006e17362400460800829008a008174080015b080041b00d18901ee080052f155ddc804208032cf040498832428aab001da02b3c400669533f000520801ecb0015e4805c080201b0101548028080309101745480180801b2f0014ac800c080012508001fd01827d0066080b1bf00bc108008080051705e06080161e0ffc001a08023f902c2c08018072b90001608001eb6d2ccc80961721e8001e06ed6c019e0800f5904c5c080de0d5e940096869b3804e20b58c4004608002090e7108801808009850050e8803c92f160000e08018fd01c1fc800408587b300005480380f68d401e0960de4002a0803b5900af288030149108002208060cd0039fc802006ef9c008a164140000c20d5f80060071228001203b89c00a0080055157b814803c195dec000c08004a33468cc804a485aa0010808002410125908060,
  0x802af104cc84802822707c002c08b4e210000bc804e063f0801f24ed3240030080380b00b24c80220801229001a7080780818fb90026a0807a267a0c04380800e8f00a90c81320800481004df8800a040fec002c2c3054005408c1d4b00001c800408032d100240c800c02715c00180812275000cfc807802d3cc00660841bc9000528803008003a10058688036080594d00e01c8066084054f00036080d20800f0b1823648006a9b4b0000ec7515400220801949010830801e080029300cb04808c08b96a100002c81bc01d5fc008a0b6710021c0fc1e80040082ef3d0005e8813a080077900898480400800047175044806e0805fcf007ca88226080b8cd0005f481380800607006ef48024080189d00f12c80200856dc100019c8006088198009608023c5001aec80b4080021d3bf3a4800c082ce6d0001cc801608002a197bd808024080096b187368802408005a7020eb0804e08005650800943002de5000606a0c8002c,
  0x80038f0bbff48016d540f801c408043e10129e080760802089000a1480f0080a24700d5fc800e032288008a2b8b3c000c71353400f00800f31030b4480dc08023f301afc481ee02a68800de0ebab40180080f5cf001d44809a0801bf70c88c8802408016f70056a0800608005db92d4d480260800833075f88801608038dd001c5c805a02c71800020979c40046270bb800420805fbd00044480600eb2cc00baad41200032080028100a474810e8936e000221863cc0018091ea9b000024807e08038d500e610800eda275c00722178b000ee2709fc024805976400280800a6fa8603c837422a12c00c008003b3005dac80400851ac001e080009702f370800e2f4aac000cad69840094056dfc0054080015d00b3f4807e0800fa305d5d08048080023b18d080813e01eaa4007a0ca2b0001c080c07f001968803c0802b3d004e608002,
  0x34cd58015e080302300f15480cc08027ef002674827461ed2c0060080010d01e6e480380803623030de481320800d0f6a0568800a24903c007232679000b45e3938001e06108c007e08016d90cacb0802c07b08800ae081e1670002a4804c280be400c808001d309013480e208154ab0000f0803e08b70c100004c800a08001eb019380808c122b78002e0819e2f0001ec80200c379400f408850d300002480444437f40034080085f2db3f48162d1c3d0002a3d5a2c0026080021d025ed08460024ab000b4080008b032778805402c340005a080037308004cd008c050006080bdd1001200807a080943f0004248004080bd59000a4480743b72fc00301ad73c000c080052f0705448070080146b003c5480620e560000348ec87800440800287014f50811a080565d007a9c802a08002810ff6e8803c826f10014a02f0b400220bf778001a085b96d0001648018,
  0x92d2e9000010800a0ce84403ae38d8a0002408959b70000788084080877100033080420802303001c2c80240800d0f00b67c80c208000b56616008042080116901c05480068a6d3000cc4f0c58002212cb94000c8757e4003e47a70000160a6141500000c801a08003cbc356e08078026390006c08006650162f8800a4c4ff4003c081466b00036c80140801127014c0c825e01eda801b608060bb008d8c80fc1630f4008a08024fb0d909083c06fe6b00070080015d08005d500cf9100e60c4c05700000480420800da3003d40800417e758000602b32c001801dd0c0006080002f08000472a189100660802acd00b994803c02b3d4003c080089b03468c80240800eb7030b348060080040f080046300a5250018252cfc00060800ce3002250801a048b840070080455500f26480260870500072132ca4004c304ecc002a08000fb028bc080420834f1b00008481040800829025cfc808e,
  0x10d648052857ae88002a168b8c000408016e10015fc8018033a7400260d0430003c0801ddb004588800408001a31f5f30801a0b8ed400520a26a8002a298f8c004a080002f05a890800a08009ef004b6c803e0cb200001e04c5a4001e080163d025eb8803c0635b0003c9878a800220804e5f001104801808180410001ec802c183254000608003352f7a408010248ee000120800a6100327c806e3d26a00052083be1500017480123aaf28003808030c7002578800a0802e930041348084080118d1b4a0480720d6428001804c488003c25fd4000320804f6d0005cc80220893e8000808003e583178880b499296000482296900052080123102481c807208002570127f880180800653008ce8802a11e23c0054c1ba140024104b14015201b610012008010a514e0108052082426f0002dc82dc0800269006f848062,
  0x80279b00fa14802c080004305ba9c804c338a24006208042c502e0d08156085f03500010480460840a8002c08000df012d008028080041b0cced08012080f2bf00053480120843d890001688050129148001603c414002022195400120e0a980034080010d1a5e308056080284900beb480ea082d4c30001308004112ab8000e19b62c021c0242bc0456080121d016f488034088789f00006080540802c870016688110839de800400808c0b01030880ae0801675000edc805416ded400120803d7b004a1080c00d78b000d40dbfc8006cac7110001c080d48d004b7880260204d40024034c64001c080074b4d2dac801a0800f7f01b638807c025140003c080052f03d578804253319c00480aeb6400860269c8001c080b587000b7080420447e400320803277000ab880824eda4c001a2ad49000880800a210021c08020035f000384,
  0x8044c9002a2480ce031e28025e05dd34019009bcc4007e14a2d000020847425000274804617f2e00008549430001c080059502b008803c0800025080002f09efa10038088848f000070801201b5a40006141640002259f874006608042e300f6f0800e4286240024081c1cf000214801c08003e5216c84810a0e3f000036019da400a80f970401864fcdd801ba44aeac00482c4f24000842767c005a053f30000a6d287c004e08029e30021c0802c084bfa30000e88030027f98001008001bb01468880a2080013702f10c8170080013d080075700b9ed0028505824007e08043f9007b18803c080006708003cb100801028e02da7400fe2e644800060801619005a34808808003a901305c81b2080076124c48880221abfd4004e0a4358005c19693002800a101000200800f6b00b83080420da2640054112d2c0010,
  0x57aa6000363371a4002a08010030362e08040081156300012080f608013273b3bd4806e32fac8000a7fdc1c000c07521c00021c1848000408131990008a0801a7ec81400107ed0ec000e08006ad137150806408029ed0012d8809e080ea7d00072486000c95193000004802e1ab0500014080563f003c388004080036d0058e0801a17e18c004c08001330337d480da9eb8a000105e1580006e0803611000e5c8102070a20003008099cb000640802808004c700b130800c082f4cd0001088048177fd8001231dc040026080201b001928800a080050908008cb003ad5004a8bcf7000d64fd4840018468bac00068fddf8002a08016f7004c2c8018081a16d00017480602c0c040002361400002e7c3ee4002a08008e1005730803c08005ab0bc68880e03262d8022603acbc005a0803ec904fab880620d22b4000a0801e4d001bc0810e,
  0x801655006e188046098721f00002480561fe9b0003a117bf4002a08340ed000348806e02119c001e08027b305b310801c3030d800185dc978003e083aabf0000a4807842202c006a18b3e800484ca5f8010408097150007708046080136700135c802608058030003e884064293fc012608000f105eda0802c08096350027f8800a08050ed00084c808c080058f06dcdc80280800097080014b02283d00500947ec000434e174001a2a3c500016080181d24912c803208001a37e1b2080d008001b7082200804a080bdef00098c80f0ba84c4001019050c02a00ca13400f202f67800ac33d6b0001a082bb070005b480120800b1b001f88800c1263800058080044f110d30801a082d419000904808a080010708001cf00e739001e0e2cdc0046080012501c44080ba080540d012204819408010b10195a4810208004d50091a082f801b7b0000204e07c000c7e262c005a,
  0x88ff0f0000d480a6102498006e02968c0072082161d000158800c10000e50a34808018537970007208000e902ed54801008045c7000dec807408ef5eb000014803090fa7c00160d4b98002a0823d770001ec815e064dc8002e0808e91000eac8024080048b02cd3c8518b6e6fc002e109248002c080102b00d5408006086794004208005d1a2d73082f818c540007a0800a6301eafc801002e38c004203c0a8000803354800060358940060080049300649c801c0800419005f4c803c08093c700024c80ce080268f0f70008018020d100012097a4db000014802a0c59c800b20805ddd009aec804a8dcc20001208066d1005a04800608002a101fb7080040801073003948801e22f2b400d2081abc300019881ec0800aed010fb082ba05845400247818d400f408029110026dc81e2d305580072088304000434e6cc02100800da30034bc804a,
  0xc8c6ac00da0a1938011a131ce4005808004090074dc80027cabf0019e031b44005e080043f00bfe8800e0800b23038a44803452b9240024081e7150004ec8156037c2000080818581000230805e0801931002d84800817c96c000c055d74007209f41470000088028080bfdd001398816e08094e10003548272021b3803600512c800101f2d6800c644e3bc00060832071000600800608003f54ae14c8080085326700032c808eb95de80036591aec0044b48ecc00840f25fc001e08024a100a42080040800b8d002208805a08001b7022f8c800c08000c534dd84801801fe0c002c0801091001204801e0802abb001378800408001df080078b009c01007808000611494f0801a020e0c00700e2644013406565400a2080004f79829080d00801a0300297083188a8b8002ee021f84000c02d8f400501d9c840016080015d00d440800e,
  0x624600042058e2400fc140514012c08042d3027ccc833c0800c910c03248048d034dc004e08002d7006858800e08a588700001c80120800dc90030e8801c021330005664ec64000408004451c7a54804aaf85a8009c080079f006a30802a08001cf0303f4809a080077302ac48805008adc4d00009880e408005bf02e9c081e608074150005748052080023b370f508170080092302b2d0805408000b5026f3880284ba218005a09c03c003208065c50024a0813608008ad00303c8038080092500476c80dc135e1c010e8741100002dadf7c00e80ff89401220803c1f000ae88076080b0e9000d5c8030080009508001eb09a5fd002a02cbc8001417ed5000dc4ce258003e0813b0b000184803a01f608009e162604000a08002a1013278800208106550006a480520800283025290807a0b6aac00c40809e2700614481ca2592a00066080048b02989c830408071db0030b48030,
  0x80007f0372fc807a3c59c000120800e59003b2c803007493c005e080f7bd00030081ac037dc8011e0a839f700000c8078065a9c002081496c002208146e90009a8801408040b10053508006088ba890000dc8028080739300030c808601d738010c047df0000c02b3c8067a0800709a74fc4801c241d640002080c18b00a37880061f6e4c005e0f4bc0001404584800280800a9301abc8801e080121d021dec8056080015b0b1920804808006f17785d080162f5d940012080052f2d1e00803008013c30190e0805a081b77b00132c801408006070142b480ca08641e70000f080780bacc0006214b55c001e09212ad00004080546ce6d800345a27f0001a080042598f3b4803c046d0c002a7ddd3000de08000c7080018501abdd006c0822a402461fb0b000820b1054002c03a78400662a23f8007808002a506e0c880a808010a5004a488004,
  0x2f0e40052403b180038080395b001a98829a080cc8900415484f28269f0011a083c4f70002548006080907300ee3080101470f0001808013f90013808018023130003808016e1015fa080040808963000948801e0acca400060800f47006b708006080017b080045d01350d003c0801b4703132c802608009250d2f4080120803e650099ac80041f7604006e0c3f68003a02517c007e08221590013c880ec5ab3f000e408011592f21d8801c08002ef0158108008080060d3090e0803408047290012488030669af8003608306c100005480060821f1900012080d222dc1c00240801ce10036cc801201fcb0004208003a12228dc802a2621b8003c0802acd04434082282f6d3001a0080eac700263083400800115186c30801208003b9c6caa480561a22200078ac1bf00006081032100026c800a0800d030cf21080c20fe29c00d80800047061904800a0805cc300034880180748f80012,
  0x19d80001c08028ed022038805a01f28400020667f00094080129719c698802009fbae50000088042027bcc0048080191502e78480342f73cc00201824f400d63d35c0001a08242ab00101c80722f897800160801c81018b64804a01d31800300897ea1000068804e0800067152444809a143628005408068090003908006c838d400320800a8b001d2082b63bdbf404561d6cb8021608001e703dd7c803e87f9e0000a56828400920802c390093f8800c0815511002770806c0801597008cc8800a08003cb0e1d5c80fe0802ccf0179788006984e1400040dc464008c16c36400360801307006af080060273f4000a4404f000140800e21046088802e24327c004877421c001e1f3e60003e22279400065edf08001201c43c00720801e890d75d0802a6e7dfc00ae3555e001600829b310001e08032,
  0x8d31b400460804c0f007cb08018265b000012200000b6b21ac801a070a68001602054400120800425009bb880542df33000020823e670002748046080019100ebe08038040b50007805dd4000460fca4400149e72e4002808005950340bc804808013d900588c805a0801b2300265880f020d67800661b20ac00da082c239000098843e9ac6cc023e3aa22000660475440036023b98001408000970700c0802a02b354000a06f798002624dd14001e08001190129108042b8fc84005a0800557429ce880460805a2f01035c803c6ea48c00420458d000e4073c68006e0cd3f8f000004800c080337f033554800c08005ad021454804208021e5033788809a105d140030080056500c3b48174080335b00a0ec82b208020ab036eb8822e0800af3001c5c83b6082950300041080182c59a000180812d87000ef0801008517bd0000908008,
  0x804e9500ab80807e9993640036043ee8001e08000a7080031d0244e5003a9cf3a800480800d4f004c38805608035170150048040bacaa4006c1ad6fc007801afdc00241f84a4003c6814440090b7efac005c0800377106b2c801e2c1dd00010080107300de30800c0880f8007e6f52bc000c0810a2d0001a481ee080e9030001a883580800abd0029b881f20807ba10016a480e00802027022e9480520804f87001830800e827ac40072080028701b5f0801e04358c012a0813ecb0001e0803c08008f9077ad88030080877f0003d880020804601020594800c02b894000a0822a5d000918802a0804f190198cc8044d01f54005aab79e800240858ad10000808024080150b01697880220801613004404809003aeb40080080468b014c6c803a08009350326a0803290b914007208001af00fae8813e080823f000f6482c46de31c01e6031c7802d008083cb00d80880f6,
  0x22ebb4004c0fb64c001a7a1b60001202e9fc000cc897a40036114058000a0820c95000114800604882800780800617125c2880142532800036081edf900040c801e08007c9001ee881bc0800133080014b021c2102b208028d500b1ac82b2033cf8012409597000481f1f4000780816849001110801408098dd005a68808a20bd5400161778b8005a0ad1fc0056089adff0000f88040080cca3000dc8802004ae280030081951300014880480533480010c43f38001e6a4e7400721e49080008125518001008003b9003fa8802c01acf0003a0820dbb00030c80ea4937280072080157d0d6f5c82fc0800b890071ec807e0814a97000650848c985028000c3757400024051dd8001cc236400072088ba230000e4802a0d8bb800740801163004060803a08007f7003b1c802a22f8a8000e0801dc50dc33c801e,
  0x79dcac014008005d12f57148006080f02f000518800c0800e873f016080340276a8016e08098a700347481a60802ed30055f080840853c9f000058803ad08054000eb5a4f8004c0f01e00048086f700096080069d09b84481208e899c005c0800d3d199e4c8006125ea000060f8aa4025605ab2800fc0803631046290816e8fe4f400720803e6501d910800e1747fc000ca736a4001e02bfc00016080395b071064800802123c00cc1997bc0030620dbc0034043a7c00c20800955008f60819008b08001a4080179f1e4f6880ba4822ec003808000bf080044301b2750030080279b0018dc80601642c400ae0cdb58000c08044ab000640809403bb68003801ce6800100800c7703937880fc08009d9227fd0811a2ecb54003c9bd9fc00260add6bb0000088012b0cfd4006c077e24005208399730003488026,
  0x66ee280070055278001408001f399634080dcb343a8003208046b100a2f4806c08007cf0783d4801808167810004cc80c6081a3530005b080ba84c044026e0811ca7002940819e080060d02d6fc80080804751033aac801208000df01eb90801e08002e701bb5c804832789c004e28ddb801382eeb7802c22b80b40006020928003208024c000a07515000ba165bac008001f64c0006080043f08004550084b10054019fe8003408004eb2fa12080120801087001b548014080a12f000ebc80703d5c84002c0801675000b8481c208014b700a3d880d608008ef8625fc814006e45c002e0804c5500981080ba42903c0018046434003c033ce4009e6ee1a8005a0788cc0066087f7350000588012080496d023594803a087960006e080257300ebb480ee02f4a8000ca434900002d6552c001e08566fb000130800a23b7f4003c,
  0x59c284000408020770009fc804e0800397009cc0812e6a732400d01b9e0403ea0800a1f00219081760801a6b00481480700800b1518e91c802c11161400041562640180058314001492b84c003ac2ca180044d885a000464de7640084100002b72beec804a1c63180036080050902336c802e16cc5000269a32f4000c086897100004c80420826b930000c880ea04133c0012b1fb90004c7946e80066080058f01854c802004f814000c080319900bffc806a7c68c0004443446802da082d7c70000e4858e0802875097068800e25d36c0078080010d15ddec800a080f7cf001b188018080686b0067f8800c1a7c00002c0ff8f8008208011d10069e480ba083385f000690804408004a9141688802808000c7024138802408002b3099e708008080030500f800807809327130000108012080c665002abc8066046ee0002a080042d0b7b3c8042,
  0x80010f099198824c308b50014c080970d007e58803603c3440052080139d0155b880bc07ed30013282bd6c012a447f18014008002d7006e1880f60800a932378ec802403f8740036086e2570000988118080007108001c109d849003e2d6e14006435ae940002081db6f000b6080703d5c0000180804a03003270802a08044fb0007bc804806cc840012365da8003c15ff90002006df70003a079464016a06f088039608002f9019c1c81261bd39000280805da3000900804a08083a7004bc480040800d0100243c809e081b295000c088046080025f009894801208000df0800107037e1900141bb5d0008e08c7e400360800f590361f8801e08060df00810c808a6871c8003003b268004a08019b120636c80280803f9101878c8006719058000e0ea284000a080007f028d5880241000007923d3080900255f000060800623003534804a0823d3d0004d08006,
  0x23668004008041cb0065e88024020d00003c0800503011418800c40ee10005c092b88022608000ad065544809e5ec0f000d2080086900bbfc8228627fbc0006080016f1ba5d0801c0800b9902ecf880660805bb1000474800c080023308002ef0106ed00f0093c95100000c804202bad0000e01b82c006c391a0c0022035ce800300aaec8006608000fb078bac802646d00000120bb79c00300e398402fe080007f06f780822a01bca4002e080160f001b90801203bea4002a0831b79000918802475c6f0000c059868005c0803cdd0037c0804c08d0253000078801208008a50054fc80980800089080042501c28d000c0830e8300043480460808867003c90803012e2b0001e08027c102a4a48032080250702bed080120825aa50001b4800c03370c00b21d7330001458f5b8003c0802d65001d90805e4c68e400260858ced0001b8801205cd94002e,
  0x80463901736c84320800133080013700d331000a080064d005dcc80020815e030002f88028086b7ef00007880360811555000c24805445477c003601c12800081ea438001212887c00a2247390000a08033fd0004ec801404ea0c00220427b0005608000a7080060d01aa0501620a10600006b212cc0004083aeef0000fc80120802947006cd880b0219c98000c06cbb0005e08014d500b7e480120800eed0b0430802a0830deb00069c803c080052720193c80067cb4380054080247d00273080620c616400fa080fa97000228815c080532303192081920804417011cdc8044080006508000b31d30450076090943b00001880c20a8bb4027c0822ccf00018480a6080004f080033b0f5d0100060800ae52204ac802c0eb6240036929a70009c080018d01e60880b464a390001c0b1a98002008014e30f4b68802e0ddbbc00680fc7dc009a08003fb00763880a43fd4b0008a0805fcf00e45c814a,
  0x82195f000114800c019dac00265d9ca00004111288001e42a7640006080392502b4108018080008bcac26080d2557f6400500649f4008208024af0168a88008226c5800040844ff9000240802408009ad004218808a01eb1c00b6080221b021c288004042b10000e08000b308001195a836d006406af5c003646d2e0002008008dbc4456080222cf5bc0020158f9c000a08047a5036858813e17976c02f00372940478080017b0791348006080006d08000b5126ab1005a08007db32ff64800e02bbe0001808018b9000e50803408092b9010e7880a402c0c000060803071005c44803a08002331860c08014081cfdb000358802404db30000a080134300c984801a0800de51682f880340442e00006956c04002c0800e5702c954803408005d5049c44802c08003c700a52c806a0806c73014bc88030cbc3b8014c2eefd000fa0803379000954809eaa99000336,
  0x1d6580024c0804df90150188018020b08000e08006fd017c84800604937000540ab2a8005a080718301748c80ae0800d2b01dcc8808408009c7001d90801e080df3d003cbc808a080052f01d7808084038d2802f8c550c8002608010a31d58748070986dfc006ed60180003a0800c7300d194802404d1cc000e9ecd8800100800d8d2e77a8817c285e3000a609fd2c0146082c94700093880361aebd4000a08178c3000df8804e01dafc000602f91000500800355032830802e08009d900347480260807bd3004e28808408002c508002e300ac41004e11a3ac0046023f58006e1a1c94000c080080f00d1fc81320800293593e40800c08001cf0094a88028080010f080016f18ec5900122f2fec002a08004270d0860800605de04000e082924b000368807808b388076c1b59700050080102b000f70800c0807d7700e558802402cbf000640978d80012,
  0x805701000d1482485b97cc00ba088d2f900006883e40901d000a88a178000060808ff90082348016023f280086ada754004c080078d049764804e10eb88000c080055700a23080142836d800160ebb6c006208019a307a64880645f8110003c0814c5900160880120800e5705e14c807e85b378003c33fc00000e08005a701c5bc803408016e100425480300470ac001e047b2000380800cfb002ed0807608007ebce1e6482eaa088b00226080c30100039c839c0e32a40006084edd3000120804a02956c00060800e95002980800c1032680030080509f012dd8802e0801247157af48042080020b0206e8802608017e1004ffc80349903cc002008068570003dc808808016970032f480540801d890009fc80660483300044080179f1bbcd8803a10e03c002c70ce4c0030081ec0b00019c801e606dc0003c0246e8000c4393300058,
  0x836f580054090c247000030801808011a72293808096080008909ba8480920800d4f3547d080a80b08a00052080366d025eb480060802c17003ed0803c08373b700070880200800d0301ad68804c0877e0000c080085376252880a2080107942b91c800808013371ba24c800a02ac60000c7b61f800060806ef3000a5c8024275c64007e0801eef1501f880141c025000180801b2f08702080121a7e2c00a2042598001c08006471abe0080304367a001bc076ab8049808002cf00ecb883200800aa91253688022080052900f4bc80500802e6f0005bc800612f3680052d2513c00e40815ae10001a4801826a9540014087525f000094804e0801aff000f68802e08000bf50e05c80660c3b40003234e8ec000c08013bb0d4a5c803c0801a0500d75c802808001cd025aac801e08059f300594080420fe1e4000e0801c3d00d060809c0804847009ec8804c61767000560382340184,
  0x805f1102560c8040070af4006c01d10c0008080887b00094c800408020c30006fc80780803c4f002d848092b67ec000c008001e705534080280802fd101b0f0807408086a5003f6880160295a400260800abd0533f080280880c330000c08018080cf7d00015080120852b3b00003c8036d1d780007e5870640072080006108000bf6a0261077c080026501ae7880b473d5c00012100002939131c801637c8f00098097c400010080472300c96080600800f47003ea0801208cbec001e080024b05ad80802608002939f4354807201b89000a802fb00003a01b1d401220803263000a288004083653f0000c0801837d550007808026650092a0802acc21e40062337658002408000b5020ec0c02829ddb00032185d64004608058d500048080360802e2d00084c80322ddf90020408008bd002518800408002833029a085960807255000c34803694a7b800340e95e00024,
  0x9aa2b4000c04eb9c0028246ef4008a080089b004818807402dec000240800d87002a58800a081a7f10005dc804a080044f0b75f080120800e5d046c24801e0800f67044b30805808074dd0003c080b608243af0004dc80d00800d8b17a264818865765c00340858009000054813408004d508ce1c80100803a51013c1480184fd76c023c08017ff000cec805a0802a1d000928821c080026501c060803a47ae0401340804e5f002bac810208003470845c0808808016bd1145d08018356d00000208dc661000014807c429954006c08010a537275c800608001fd0800337049621001e7abd940018023f7c00080804357002e0480400800551220dac8044a8a84c006a080016f015948812808004070c557880a80800dab122f68808a01ee9c05ca0800fef354b80806a091592b0000248068086305f0000a4803a080f7d300016880d208000c7080013907038d000e257b1800420800259008a5c803408006d9002bbc804808199d50003cc8074,
  0x35dbbc008e2d98280008c39a880058080c2cf002538809c08008291848c0802cb0a808001608011ab051b94800258cfd8001608e6503000024804206385800440801e070cdd008246080017f231b6c8732d49ad00012080343702a18480120800679034ec8808e08000ad080b7480360800035075240804408011a71b3868800c048320000475a1580006089ff7d00006c8042080175d0056b880781ebb08000208000a708002950bddcd002a08a7401000040802e080f2b90023648012275340000c0cd938004e0800a7f001794800208000b50161488022190c74001a0800b8d002cb080840800ae7b2a16880580801327418f98804808712ab00004880ce01a0fc02e02f89a401f202119800c0065fe800720802a4f0802bc809c06a74c0306080a6030016208002083486500044c8036080f78100025080ae103a84004808006d900319c80160caea8000808000bf24b4688012,
  0x8000ef63c1e4800a1548c000360219b400540a44b40264c235440054276c0c00183d7ed4010a0801c27009208810c080375d00a6208494080003509579880c62c46d4001e063050000a0802345024da4801208007790503e8800208004eb0089748016287c2800309356280014080052900f680807e459a6c002a0874cb70000508048080142f166960802a68b46c00040802d1f000a44800208009051bb0c080040803bb900e058803c54ec400050080028d3f7ba0817215f36c008c09317c00280c524400368378880020080109d016558800c0801b590012d083b40801e950a0e3880a808000350602f8848008000713d3858801203f22c000a08002f9007b6080066a5b64001a084b04d0000a08016192dbc002a08002091538a08012080206501a214806c0801afb00cc9c803c0800c2502e20c800e330550004e0801ee3010394800a080266f002be08026,
  0x80305906da88800c5bb900004208021b513d70c809867a9bc0082080f7b1000258802a08007ed274c5c81c201bc9000bc0fffc8055c080002b052a4080260808c8f00024480460822b710007f88044080008308000a322c161001602178c00980806f610008ec801008000df1276bc814a100016f00a710800e0e5c2400780800fe9003f1c80d20834df90000e0800c0b48ad3000008801c01de50000c398328002650c3cc0024080003d1ed4d4802e080014b080022d020839008c080329f00611080b2080004719ad54806e0698b0002808fb89300006081f408001af054d488024080075702ef308010177d500054481248012eda14ac0378036b4400045d25bc008a082140002c4e3ed8004e40c24c0006080023b00e440807e083558d000874811e0800dfd02e518801408008bd4aae20805204395c00020d9808004c08a2a000aa080247900dd54803a08000f1052f988002,
  0x800a2101ac10805010000c11c0210807c08005d50069a8807e02316c002608f436f000010802e08351550000fc80420801ae300b0d080620800481009004804e0809d55009650801608001c1018e4c8002106b80005408027c5003d78804801ad88000a0c47ac0014080008b080023b05e755002a08001cf08003130208e9001e0800acf0029fc80b40825def00050c804e0800a85001a18807208667ed000134816e0249c8014a0806221003a0c84e03d399401861445a800400774d8004208000c501b4bc800603940800360801387031d7c80481407e40044080089b003014805e080152929eba880660806b93001524800608007d37104308020043c90003408017d509f258805a05862c0018470c04003608668bd000048804816bb58000808001bb011fd880123801bc00223e99700060080a729000690800c09b11ad0000188030080040f200d7880440a3a359000010807002c790002002e190001c,
  0x3e958002540b6de8002a08004bd37a5dc8018080044f00c07480e2306ab00032093e283000014800c03754c00820800b510218d080303b8710013e089420d00002480480806ae10007bc810408002a100c47c819e34dde0008801b3f0000823c3c00010105420008008055070072a0802e08019310017c4800c080bce100111c81ec08008713e1aec807a1f9420001008111710029408032071e1c00d6080452b021630804208002837e60e4805c4bb6fc012007fe7c026a080c181001420805a080f7e70001b48052080042d00df98803210eb54000c08005d51fc9c480160be020006c0800c890096488038091588004c08001af00e580800666dc44003cb61bc400120ee9980018080008308002b303d039000812edc80252154afc00ee080cc410036a884c20800a8b00c8dc80d408003010507dc802808035170096fc8042be5408000608013ed0011f4801e,
  0x8dbd3900001480040802b5502a0548044080015b01135480ba4e0410007e08032cf02839c822e07bc58001e081548d00073c800a972be8001e080006102d96c80d808000c7020c648060072c0c00d8080040900eb1480800c15ec00cc0803e41003164802816764c000602905800a44a9b30004201f2c40036050c60006601ba0c009a08002510428a0800c0806b23001518803c2618d002000802ccf03cbb08124a50fd8026a062364001e3a89d800982f41880030d361680034073bc0002402fe6800e402013002940268f8001e03324c000217abd8001808327eb0008d8804208000610652fc8022c3657000680800dcd235a8080040800151409b78803c08008bf00300080328f905c000c080881f004b4480183cc68c0084080049d0097cc807612f1e0014c746ff80106080144504f9a4801e,
  0x9adc88003008010210177d8805a035934000c08038b705cf1c807a0800329008008808e08023c9057234803002724c002608005d106a7208004060be800740e669000960800b1b25aef4817e40b018003c69093000aab8c78c026a080688700d6d8812c1dc4500064080007f08000c5022b79000c08020ff000b708024080006b080028d0258d9001808004095fc4d8824ecb41cc017808005772c9f04806805ed2c001c385b6c002a0462f0001268723400140803e0f0540ec804037b654006808051a100bfb4800a29dd20001e1540a4000e080013d03f268803a49cdac003208000c7273fd0819208162c500292482c40800e87614c848172367860003004ae800036161b5c00020b8a30006a5dafd4000e0800d87008c6080dc080b86700037880426060e4017c08001852448ac802a02f2e800a60825ef50005c480360801ecb12c4e08206,
  0x8507bc035a0800d8101386883d2080238f01f07c801618a788000601ebac00182e281c000624b25000060800bfb09a9ec800808028d5005f84801c02547c0008095c75100001c8046080005308001a33226e100062929740090080044308008bf0033e5002025734400820801ab900195080480808663006d20805008000e9080069d01028100460868ca100009c8024800db400140c0d243000004804808006f701f504801c7834d400d20800abd002658800608001b7060b04803c9b49540006,
]

theorem S0 : RSFrame.seg 52065186000000 52065186997490 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414010510100104414414514004504010410510410510504104114410004414100504114500014104104100114410414014110404400504100500514414014114100404004400514504514500114010504114004414400110504114004000410110114114514110404404510500514004014100514504500514000410414501455554545555550555551555555515555555555555555551555455555555555555515555455555555551555555551555555555555555555555555555555555555555555555555555551555555555555555555455554551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065185991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52065186000000 52065187000000 52065186997490 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414010510100104414414514004504010410510410510504104114410004414100504114500014104104100114410414014110404400504100500514414014114100404004400514504514500114010504114004414400110504114004000410110114114514110404404510500514004014100514504500514000410414501455554545555550555551555555515555555555555555551555455555555555555515555455555555551555555551555555555555555555555555555555555555555555555555555551555555555555555555455554551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065186 * 1000000 ≤ n → n < 52065187 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065186000000 52065185991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065186 <= b) (hhi : b < 52065187) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065186 52065187 RSData.cov b hb hlo hhi
