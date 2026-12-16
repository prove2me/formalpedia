-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065216
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:50.914125+00:00
-- url     : https://prove2.me/submissions/1e21f6b8-6940-4281-bbee-87166014714b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065216. Every even n in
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
  0x80aa71000348807a0818f9d0003bc8024082cc0500007481f00832ad100006c804208006534230d881022eb7bc013a02b720001c08002e3013998800c08b0a670000308002086bf400420800d4f002f08800c28d690006ab7bf7c00327215f8000a08219970000cc80b608039af000848804e57a21c00f6cbaf500060080188500131081c21c0c640004081c40f00069c808a0805beb00c630801208009c735e47c803653acc00128080a80b00019082580821c0b00064082dc1394480006aefcec002e2ca9600036d58754001e080877f0053b8800c60f360000c030a380038081189d000458800408575b9000030804408002a500e498801203593c0022022620002a0814be10004d48012080038f03085880840c456000323bbf1c00641ce504006e08004bd04872880180e78980040036af80006083af150003b480aa0803901005f6895e8,
  0x80878f004e10801cc559c8004e08002d7080034700693d0014734f2400347d5df40008081d219000d84802808001fd581fc480620801b05000928805e019fbc01ca01be1801560800a9f0ae584803a0801517003a988036509c64001e080029502fc70804e0801105087a74805c74c47c008808057c5000d5c809e0801d35147370804601ac64003e08010b1006298803008005090b71a8809a0802e330afcd481f208002b30a2f30824e02f8b400180ceb0c000408004d57123ec80061007d0001408000ad449108802208001b708002bd00b4e500020bb58000703bac60004e1458fc010e08017b304a53880de09a55403b6a47ac0005a01c454002813f17c00023e20e800420803b23000ba4805237c95000604581f0001408339850003888006080082101294c8004c235d400380800503cbb8f480b408039ef0199ac803c165cbc004e08006df0291288058,
  0x84aff500005480147811ec00226519a800aa02eab400d6080135d0dcf98815e0803139000c3480160803c0d01587080e406fca800c060b2c801940800bcf02bfa080ae085628d00016480be08018a7000d688012080cc0d00396c801e085c219000078804e080025f00f11481560ec220006c01999800fc0a49700030025650009238a97c005e08002410490b0808c0806241017df880820808a7900669c80320806f11004bd0801ec8af1c00420801a1709e8d0803c5872e80006121c040004080094d0044f4806ed130d8002e5ded3c0054080322900435c80cc0802e37075eac8048083c3401341d100402f4135c8c010e080416b001bb082ee039c2c001007fa9400660800d550018a8806204cc84001c0826cdd0007ec801e0896cd1000030806610001cf04c11c804808000c506968480740808e5100184480160800851ae40208066084c8fd0000548002,
  0x800647538ecc809208008db0730108004081e9c70006d8802073a258005808c45170000188014110330001e093adc000cbaad7400820800bc314cd7880b44593900140c04e5002a6043d2c0066080010f01ec088084080016f013990808402b828001c08008f5d9d610805a2cdec400d2100458002a0805623010944801e06f918008a080202d0ba744807a0800c07002a20802e080da51001e3c8002080028304e8c0800605a7c400960800f47044c18805408172490010a080d80800d211c9e50802208025ab00090c808008021dd04694c8118023fdc008a0802e9d0010f880240801b8300f2a080427bf17403e604c21000280802911004140801808009a9160d1081e2080184d03619480f6080681100046080343c58080032896eac000c0801475007b6480546345bc002808000170dcee4800208005e7055f00807001b2a0004883bd70004eb15d540048,
  0x2301b8002208007c90893f4801a08028d90db290800c40124800300808405001018805a08cf3c001c08029d7017a3c80929e9d68014e066f8402340dea8c00f0080138b02249480060803ea1025278800c08083d7000b40800216864c0016080597b0005d0801a08c76f7000014812008001b10163f480be08003c708003fd0179a10032405d0400423f9208002e4f96ec02ba038bb80090402e6800c408561b300024080c25b820c0028080038f01547480620359080022080222100321c801e29248800da08000c7080010f14b46d0058025bfc001404013c01200b7bf07000004836c0c59e40060756d54003a080e1fd000450802a080010779881c8032080be790059d88040080028100ee388030080c103000588805c0800dbd38d20080220801d7b005fac80fc08c6f40086041878001c04a28000209c4540005a08214a900018481f008008e900378c815c,
  0x29d13c000a0801b0501347080a80d0da0009808000ef080017b014691005a38898400460804e5f0002d080681774a000180801639291d7080221f75bc024e08064f101b890825e0f110c004c2a4cbc00060803259002a30803c04a268005c0800377a6f600803abff7fc00c608001c901380081280e4eb0000a08012730018848074c381c40046080003b2fc3588138085bd530001c881c4039e300028b13660001a08021af05d19c80a8059aa4007208013d500aee8804808c1f8004c080952d004bf0804a160a2c00ee03bbe00048080080504c4d0809c02e2480090084bb47000318822e0800551a341e480a2080550d0212b88024d200f0001e03cec40008080810d00040c801822efc4007e0800727200f78802a10e6a4001e08036af0005c8802a9c878c003a52bfc0006eb868ac0108087ee59000034813608199610000d88290,
  0x801981112448831e084cbd900005c80160f9d800062082857f00057480700804bf70008ac8036080068300b61080060800dff012084802c1a5f840004480eac004aa16050001c63094800500435f8003419b990001e0d6e6c0042080059f09f2d0801807c2c0007ebc166c001870a70c0042080123701e330802a08108cd00371482ba1ad428003408000fb9007e080780802777000690807a0801445001064808408004a955564c801eab9db8001c08001612a66008002083b70d0001e480285d345c001e081e92f000750808a0f006c01ce0216c003420800481016c448002080766f01493880303c3ff800964859ec00420dfbb80082083db9d0000cc8062080025101456080340802717049fc880120808351003f6c8024080204d0622a4803808137cf00014c812c11e0c40040080122315339c80500500d4007c0f97740132080006b0825488002,
  0x9e464800e4084807f00018080d4080109d51e93883223a197c00420b98b000140809373006028804608009f5006c3c801a0802975000568805ea2d07400020807e7100057880482a21580052081b817001c8c801a080157f018b00804e0642a400040ad3dc00140801f390033d4803c072ee4004631a55000320800fe900dbf48006080016f73db408024080121f010cd88058054d3800620800bfb10034c81b008185d1000c64820e08080db0024d8821868402800362eb674009c9f71fc0028080bf4d00062480bc083735500073c8010337a64003608015c10eb0e08006083686b0000cc80c873bd9400dc89becc007401b67c0180ac6eec002a084a33b00005080160800c5f004fbc80300800371080038b00792d000e08020c300d8f8802e0800295017dcc801e0805461000ff0808ad68b6400240800f9501a544801e12d848011408100c10004b0806c08095390016688188,
  0x8000a708001df03a531000e0800bb9019b94802e0800b1b0676c8808a0c606c02041c008c00500bc53c009608009ef0017b0803408033fd06ca98809e08016af0b56848006062320001c08011a7098088801a0802b6f069c4c8042080122b224150801c04f188003e080728f00038c801008008e169120c807a0811407000128811e58755c03a40801a17001f0480760801faf0975d881080819db30000a88012175d040026080064928fda8803c080c23f00040080ea0674fc00a601cce000560800e6b20d6ac81c008084470043ec800c0dd91c003220e9a800540a1330000c0800347012bd880a003aea80012085a617000054803608000e3031a28802a08005d103815480360bdca8004a080037104f514803001a824001208000f1080026906d1b10016269ea40008085a73d00002c804c0804a6b01545c8038081808b000b2c800a082139d00034880c60808e690007ec801a23de7802f81b82c80240,
  0x80090554226880900805b97010db8818c08398e7000360801a080079d0036ec80361ed9c00028080ecc30003308032080aa5d002cfc8006083111b000a00814213f4dc000208bcc770000388022241ca4001a810500006a020634000808006cd0fb2048060081f1dd0000a4801814ad6c00960800061061000806408093a7004ba8806e0801ec10bfda4807e08000c5171c20804e03854c000c08083650003f4800a080a1050002e88056089bbbb00008c81620800623013b0881c8080022d7967388174095b3000240800295996e188034080011501c200801e0801e71005154803e5beb08004275c19c004608047cb0026b880060203f4004205c6e800180b6c280006080002f09458480020dbc98006a2c5044001e48d728003c1643a0004a06ccc4006c42629c010808004eb0050fc81c608006d3063d68807201efe4009e08004bd004bc8838e08006495190b48036,
  0x34540002408007b500ab08801c08000ad08001cd0f3e410048080106936d29080e402d5e8036602960401fe0801d35000ba0805612fd64002265b29000421a2c5c000e1581d00066080012503ccdc8022059d00001a0807b5f0106ac804e08018350127d080340311880050080224b0031588006080475d040c04805202cbf80020080a649001b888042082ff1b000a64808208002a583fa908008080501b002ce0802a206e6c008201d71806680803e0f0022d88186082f2210009ec800c89dbb40010c6399c00320800a8b3937708034080125f001ab880cc08006f100d35080a408002a5115d9880186ab0c800161ace14007e0800107080016701ec31001e0340bc003608001cd00cd688030083da21000198801a30c7cc00460802029002c58802a0800fe950166c806e08c010f00002880ac080096b05832082760800ffb02d9e480d2086bb00014086900d0000b8804c046a70027c,
  0x8046c7000bfc818a08004690042f08020080089f8edf90824a088f4a900003c8066080052906d17080660800d850076148008080b27b0099a4801c047874001e08017b900672080320800eb912675480d0080017b0242dc805c080115f01304c804003c45c00060805989001608805a491a2400120800133425ac0804a08340d900016480a2080f60d0016188114144ec0037c08022f700259880300803cb5000528802001f4a800780c7b9800120804a8f00238c802a0a1fc0005a88c1b4000601a2000046080065503756c8014086f23b0000d4802208000c108000c72581c9004243f4940038080619d007cdc805e0807091004d8881040b07b001fea3a9fc00660801867039aa88016d73e5c009203d868004c8ffb20002427f588000e11f1ec000a080052755bb88801a080059900fc1c807204dbf0002e080094d003a5c804a0804b490005608208053c7000540800e590041b88014,
  0x8007eb2da954804e080ee190000f8813608001f709bf0480500803e81000904802e080f9a90035a0802408011d7015738800604a0c400120802573081258801e0826a8500015c802a084738000e0807d0300f41c8022023f5800d4085a5ab000190802808004bd00744081b0080ac1b00072080020800b470019ac804e09248d100004081ea6b49fc01b0cc55bc00c8080009dc833b480060bec3000a8021d6000780800859008ff081d80800059080008b641b81003c08001f7025f08803e0804c7f03e07480b24ced98006e0e6e2400a00801505001824804a08008cb014c68800a0b111401160802803000808801c025800002a01ee6400140bbc84002e080008302f74880500766a800042de58000c6080553d004f7480260805fc500105880660801a89008ffc81de2a7860006808001f7c25af0810e0800b23009afc815c0800aed464c2c81b00800c07023a94802e080007f080038f06d441002a08089950008348044,
  0xbb2a1c016e762968033a02edc4009008004630fc81c806c1c2b3400608b6a04000242dc180004041ac000240800b470b1fa880300800b65082368808613e7fc00060804adb00298080400801e0b029a0080a8082aaed000a50802008051f5001b5080281a08e0004208062d501e6fc80aa0805071037d68800407b6c0001a080134f0f421c805a0332380054092f7f9000010802e080252700c2ac80021f27f0003a08040b100900c80740800f5904a7c4802208002cf3975f080680800be93c6f208060080050900436080f03634c0028e100004fab361c80d208c737500008082d6020284014a3d8a400018080010f12d5b0800ad8ecf4001e08001e700c9c080bc085138f0000c880640807e43002580800c0800f4700253880240803d4300a3e0801e13b2f4002a080040f0206708030080031d1b9ab08006bc94e4003c0801f0100143480120474d800420802a5f00066c80b0,
  0x8026050100dc802e033438085808003290333d8805a080004908001250662c5002a080146b0a9e60806609102c00180803e570019a4801e08010c1007668804a45e4a4001c3d40dc0018080071f0158ac8044080873500172c802a080176300c790800a019ecc004e0da0a000140801a2d004148804208455f9000034803c08028d9009c8c8036058e1000601be210002a3565c4012468dce4006208000b308003370631f1002808012b500942080360802eeb004f5c81c80809d9f000384804e04a1a803da03b93c015c0801ef70015ac81863372100006cadbfc0016080114501b468801208014d50cb34c8006830bc8002608011690016fc8034080645d004d7c800e998a3800601714a8009622e59c0022080164f04d5688140080d5350003b880c40800083032b20817001ccc00016080247f006474800604a448000808003fb0813b88046082312500009c803c01f41c0050,
  0x800647024ccc800808008e109f75480360846eb9000098801e02d3440028080480b002964803209b678004e35e57400ba08005ab00a7788024080019101ded08126080021d05fccc80ba0923500064080017b042a38830608069470014f481f888d9c4001a08032cf028a088018979138006408008bd36cf608096029dfc0014022d8c001e08007270028308024020cc8001e080028d015ca4802a08006230dc9d880280806917004b78803c032cd0000e23d35c001e1868780024a29e50000c0a7948005206a2cc004a080079f058d00800c02d02800660806f9b0031dc803c0488740094080052f07a88c805a08000f108002ab014989006e08000a7015f2c800a0803215009a38804408001bb059cf0800605bba400400804f25007eb4803e16e248000a0827c490004ec805056f2fc0012080013d03ce50805a080045d5a14d4804208001d3081bd8801e46c4740144,
  0x8025930052ec803802de0c00180c90d4d00000480700803e6500ef04804e5c4390000c0801d630a1538800e080640100396480be0800529002fa080a2080320901845c806e08020b1097f40861208020fb0006ec80c60801c9901fc308058080108509dda080140354f80028080006b08001b7092a1900180f69d8003c0803b2d000fc080060800df3001284808a01dbe0002408120b3000318811c080110b00f1a08010080197900768080260a4ee400280800cb338d6548012080035b18a74080325222a4003002d184004003f774000619a5b00002be777400223634c800aa309c4402ca0817d2b00044081901d90a00020db51a0005a0801e0b014f1480400800a49167fdc80d80801723000a8c80a2282fd801f233a02c0018080032b1401b4804a08029c3000b308006080271900128c80240ace04000c029ef4002808002ef0087848092080187d015dd0800a04baa40144,
  0x6efac0060093889f00000c80c81af6b4005208008710a4cb8818e05ec640004185d5400121537e0006c0875c6d0000a8800ea966dc000a54b2c800bc0800283107a20823e080236b001dac8488080040710344480220800755003630805a080083f00213c801a0823f1d000238805874d5e8007a0ba9c4001208006c500f7a0800c0595b800280cd9f800b008f33c5000028808405129000120a783c0012081b0a1000178805a5ef3ac00100290ac0072c2343000540645d800f208037a900b3cc806a0800be9006bd0802a033b4c000208007ed177ef8806408000ef48207080ec08031c7027b7882f20800cf708265c807e080098940d6e88032057e2c01061cdc2800ec485fb0000c32edf80078080038b08005e7004d0900941b63600050080758b001780808808d86dd0000308162403e6c011c96cab40060080298300280c8004,
  0x87ed090000b4805008006490134fc8018a1c86c0054086e47d00013c82160801f0f01950880a2083270500022482f808010c100ba6c80081118b4008a0808f830093d080340393a8001425298000520815b4100141c801a0804a5d000e38800430cba0006c663be8000c08003370095d080600830c3d0000f0805406352800240800301011d00815208011c53658c480040800083128a248024269b2c003e10003fd0234b080ea8ca5540024073d5c00180802429000f4c801e0400e800240e72c00070080005903eca08174082c9f5000738806c22842001380800de71049d081e80802eeb0012e0810208000efa1fedc829208000df1215a8815e652ea40022080328d0047588020ad57d8006c081170d0007a0801c4007b80068080f859001738802e03c3fc000825f144000c080147109950c80cc070acc00060800b110018b080220808771001e2480800803d43012c5c8028,
  0x81a797001860804e220e5400668187d800480815e47000f48801e15bacc000c081003f000fe4801a080003d224a2080dc084ee33000078817008002bd08004eb00afd900cc1419b001a4517d98006a08bd96d00009c80360801c4b0ce1d880504365580010080044f18fc78807a0e482c00a208a96750000b082aa080035500858c823a080161515a638804e09deec700000c800843420c007c1ed71c00060806fcd001f68804a0800f250d99c4808808005e74c980c80800f5d4c00f08800e400180800fd3003424804e10021c1000ed88016080017f00f0fc80b4958e3c001e12e5c8010a050d1c00340802e850029048026036ad00016085e6570000b48008787144002ad8928000120a6774000c1c9904002840d724031406f974001808344350004f4802a08002f9051508801008001eb4c53d8804424b42000a201b9f4000c080103d22a99c801c,
  0x80854b001188848e01e16c00822847a8006e0822c1500019480309f3a4c00480801dc509c4fc8024080059f023b7c801e01a018006408060bf006090802c08006df02f7c880062d4cf4001608005f3443ca0803064a280003608006d3008d9c80ba0802405000d20803c08001cd0250f88062080007f08004d502dcdd00100805e9f00057c8012080012500d260800804df300078019d200160080035f01faa08020081e1ed0002e080ea0943c5100001c802812b0f4006604227000180806109000600801e0804465004b2481a0080586d002c9c80ca08006413e781080f2080013d79a7bc806c0840c3700020c8016086f32f0001388024080010105334080300517e00038091716700001083ca0801ca301ae2c805a111918001808009d94caf28800e0821e2d000164801c0801d9f0393b4804e822f48002cbb2070001c08006cd007d28800c037da000b008009eb00a180800c07253800162e1754004e,
  0x801085002510800c080004f036e48801c0800071717060800c975978001e45144c000e49e0b00006080066500c27480e403e95c00101c011c008008000e90ce8fc803a2615880020022be8003073ad9800520306fc00126e96a0001408024170f6ce8807c0cde00005a023574033e01b6d003ac810fa800180800359011da8803222682c00281bce7c0098053bc400120803e29009d408040080025f080032b00a2c10014176d9800420856981000194801e0800565010bc8800a0803c89019b24800e080023901a4388070053b680026024ae4005852416c00680819bbf0000ec80d8080332f00274c80940801bd90040148066023a7801380bdf18001ea57c1400aa32970800242698700022afffec0014087f62700007c8006158318009008025cf001868802a28b17c00462298a801f8,
  0xa5e0c4000c08086c50018b4801402d1e402b00b258401f808117a90001bc8012080438d015ed0802072caf000067415440084096664000603e3b00022080080579d2bc8032080a0610065388030080c56b0002088046c3783c001e04bd20048c0801efd159378812632004c000e08192b50020e0800608008e9001b14807c08004ff28e8dc8026080013d015e50805a77bba40016089f89500003080740800b29181d3880180e8a48000a07e7bc00120800b93001c2080da051e6c001e097a281000010802a08006ad00222480166d7eb00008080037103d7208030080254b011600809608000d3db1da48040080060d01debc81f408068ef00704c8076080009508005ab019c81001e0800b57010f2c84f40800e71002b7c806a0ea97800620b0774000a3aae50006608006470030b4800e0816589000aa880041be64000200806997000380809652c214001c0803dc100069c8236,
  0x75dc100078024b60000a080006b14d15c800816fcb4002a0381880030080230b0087988042042064006a080144d0fc45080920823d37000064834608024f7015fc0802c100003b745a38801608007c9068bd480308c529c00120800c255905388008080166904dea880a61dd00c00c261404800660849dfb0003d48274bc53ec01b0085511500012c806202cc8000066f2824001014b3ec001e110058004413c5100024035978003008cc980046112b24000608d100900003081820801c73009ea4801c0800b5d4e7d1c807a0ea3a0001e3a1a2c00360800b1b0013e8803407daf0004a31d8e401840816343001524816405361400240806673013fcc802e080064d6f51a8804408007bb03e380801608000495e79648104080058f8d528480ea213c3800ae1084cc000a53dd080084080090504650080182c42d00006,
  0x80157f04cba880e40803983000c90800e0841c95000374804e0846ad100020880228aa92c00143f9154004208000d3080016703702900520803401029754800208000ef015340808a055bbc0076374c400044938df80180080074b00443880ac0800469091c20806c03ccd802b8062058000275812c003601fbc8036605c614011408031db002b348004088cfbf00009c800608009a306f7208020080040708faa0803008022e1001b8080305ab1e0000c080539f004448801c08021af0688b08042080297506c92480420800665b6d348803601bb4c03602b880400a20ef088002608f03c000a085390b000228803c73f38000200800cbb001cc0804e08040a90011b480100859a17000054801e0819063000df880440823e990001c08088142dd0053c2f75c800527cc46400360803481001cc8801e0802135000d2c801408005292cb57c80180810340022032a300020,
  0x47670002a04ff2c003608025930109b0802008017950043d0807208001c1012a6c8088083e4e900021c83d2080069d255c18800e080019903b9448034d64fdc01620815e0b0004508014814e3800c4080085317c040800e08005d5005e84802eceb8d80006080025908004a301190500480800067080015d04f1950012083938f000078802c0807b17000ad0800408067bd000a68806808179290014f880780800b230014d880160981de900000c801a08003a901bc8880120dbc4401c65e90c8004408005db0540b0804e080f9e900467c80485acb84000421b67c002608041bf0085f0801c0424c8017001ee48006a030f5400083629840120a1813c03640a2edc003c080194510de44810a05e0c001720826b5700006c800e0800e7d012f40808e08002cf4c287c800e814f78006c0852ccf000070815c080f38f001568806408000e5080017b03d1d100022ef45c000a0800eb100469880a8080143308a2288078,
  0x8032750004ac80160801609027df882522720340018080b7f5000da4801408ca1c0010b6016c005602c7e0002a089f2c300004c8024303e0c008e290ce8000c08004e103c57080da0800f250297d4800c47ff9c008a3bfa10003a08138010003b4807251a45802820807f630002c4829a080006708000bf02e4a100260c7244000602310800a61130dc0002572f0800100801e010977888006080124100d5cc800840de4c0030080050b7c7b6c806608024410021d08010080004708001670c4111001e0880eab000054804201a19001020990b2500000c80c80800e21034e4481d255aa4800c0080074f0bd588802a0880681000084802408007cf008394802008004bd00404c802a0833c9b00005880420800fd138e16c8004054e7c0002c5f318004e47baa4002a0800fbb004d3880720a9e940088080d01500090c80e010a38401cecdb8d801fc0952800018,
  0x5ff7c00a40b38c4002a79a58800dc3dbc30002406e028000c0800737369f90874c02474800120800577967d4480040205d4000201f9480028038088008008013bb11fa88801c0b2b600012080021d61149c8006088a5ef000030801202ee2400d8080158305900480320801da7000c6880ca5858f400020801b230f6260806006fda000e20800c0701a304801a0808d01004498805408010510098008012080233500088c801208007cd00e0d88022214d940030606d5c004e1a3e9801a425ef9000de041d5400480f5acc0072100030502a000800e086d00d0000c480840a41d4005a080058103557880640800ae500222082ca08041350055a4800e1448b0001c08038ff0351d8803e04d5b4015c0620d401f85427c400060800c2f487ee8803c04b9b0004608000c70742d4802608031c30502e8802208088fd00032480b0,
  0x7c6c401bc080ecc30001ac806a0802c81010a5880200800a6f1d3eb880340800a8102b80080565b33fc0022069750004e080b053001af4801408011d7006284807c83c31c0042038e50001217f07c0038080fd0f000cac805e080cff1006480805a0802bfd00372c801e08000bf03acb080660800b290ab9b48018160014000e080429100df288016ae009c0030080023b148a1c8018043a4c002a09dc0800365484e40002080101f0033b8801c0802e5b03dd40800e081d6b7000c04822608003df1fb79880ec080021d00bc80806a08001b702c154807804d07c000ed991200054081ddfb00059880581f1f5801f8bb15f802f6082df8b00019c80280802d49057e1c802008003df00672480120a053bb000008804c0358200032096d4c0028080061704d04c802a24448800aa0edea4001c76debc000c080e95f000bf480c20800af30a52f0814401cdd80082,
  0xaafb38007a082cd19000094803a5595f0004401a1f8009005982800280800709037518801e06b85c00602a5544002c09221c0010092f7c003608272c500088880600802be7002f588048733f08009608c427900002481b6038310000e0803001014e9480a00449dc00745d6a9c02320800337009018812e2a802c025202547801b408000bf08000c5080221001808002ef06e250802a069384004a08075890003b8804c08020ff0eea70800808004550563e0803638a7b40006042b38001603249c008c08093b500c88c800c08031c706e0ec804608004091434c080aa23cd5c003a0800aa9862f68806c62aae0004a212aac003a082f9930001688018b8c6c800320800c5b07ea0c801c04c34400420802f1102557880ec084891f000070800409879f1000018802c04cc30004e08002ef00cf44830c0806f1100670c8174080c6b9000a348240,
  0x800137024d148054080a3730003e4813a08007c300ab88821a080064119959c822e08000df18e8c8811078a028000c0800ae5129230805207494c00800de154006a04f24801743929700012024384002c08cce5d000044801c080050301c14c80a235dbb8000838aec8008a7b753400540519ac001e0b4ef0003a03bb140032083eeb10000c8804e08002ef0071e4800608000b5dac4708046080eb6100060c803c080069d01472480c208007c9001fa8805208000d339a40480260800d030025188118080300d03e9288212088b6bd00002c867c087ccc000e0803daf000dd0801c0800265080033b00d909008c04c360000c984238000aa610ac003ca3b234001208017330a5e88803608001f708006c5009a5d0014ba4694005ad094300006051e8c0004080046901e6e480ba080a213001ba8804e0801df90154bc801401ab4c0066081799500011880042c7990006c,
  0x1a9c4001e08001cd0c0c00802609740c001c0a260c009608082610017708012080031d1c371c80020800bb701c31880a808035b700fec8808e068d6c002007f85c003a08000b513b7f880140808bff006860805e0800025074184800608013370018d8800808063430002d88064728dc0003c080258d006948821c08050b7009c3087dcb86348001608201970000e4800c080045d005ebc8086082405b000148801802bf78002a7a48e4002e08023f3020c88802cc7931000220800a812cf1e480380800a6f2b732c801808001a50201bc80340a46dc0002049d0000243779380022a74804005a20b140004808007d304f0508032080031310d03c801209f928004e02678c01606e796c0012080065300985880365436e4006e08005db008ea0801208012b50dc5a4802a080033bc345c8807c08028d900ef70801a03bc44003034fd0c00a8080095934a47c807c,
  0x42e4f800100220f8003608005bf0121a4801e080178d022500801a080163907bae480a025e18c003c0807c37000204805439aa340024141804003609902eb000018801a08fe240034080016f05a5dc802a8f1eb8000c080132d151d70806e1643b4007e0821fb30012e8801c069ba00072080065b003c6c806e0489a0000a02df8400140800e5712046480e206c12000240be998005a080030100b85c80124053c0001e0827e09000ef480320a3420008808001b142ca50807a0809631000b2c80540604cc002e080010101123885e40a42d000040800fa115e1a8801e080010102262c802a023fb8001e080f0f1005bec807e7a2380002016bbc0001608032f300c4d4807e08012fd001f68801403269001d40802f6f048868808202276400200801b2f0f9b8c804808003a102abe48076084dc6900007880a4036940001808118cf001d30806a,
  0x4ce970005a5c1344003a08180530012a8807441d380000448388800de0800a3d0a1514816409e50c007808000b5b000a481fc08004eb982e5482ae07b370004209b5ccb0000148016100800006636048c0012d1a2d0009e0802dd3003d04807608a90390000488032a283a4004202840000542100c800100800fd92b4f28804e08015c100f96c804e08000d3517200813403f2180072080834d008dc481020a217001de0806f9b0006e4807e334998009e0804f6300074c8028080170f020994801a31b0f80088043188003c034bf001b803c5c0010208003710114dc800602c57000100801db302bdd0802608070cf01681c8058080017508bd1c800c0952431000024801478c8ec00060825a75000248809a0807d03008c7c8038083fafd0001ac879e0fe9a8002408004a3006820800a0800ad901439480120a3c6800200801af30d85788030,
  0x9dda4007c983dcc006c06b5bc014408098150046bc811405f2bc00320347380030080b2f9008dc880ae0d6d84006c4f7b94003a0319e00020080013702d820835a03bf2c014a0ac1f8000a1861ec005407644c007e2afea000543e69b800120aee34000e0800ffb540c888022aa684400680801bf7003ecc803a080016108d270808c0a1518006c080007f08001850d8201001834f4b0000a044e8c0030080163d004074801208006550085c880240800a13002430801208008cb02c9048056080010708001c9122f21016c1d47f800661031c400426a26d800fe21bf5c026a08004070698d88058080048b1de908806c2294a0005a0800557c8b68c800e0e59f0012a080bc5d00047480b608023ad00139080160abb3400120818d73000540800c028368000608001f301df4c806c01d8d4000208016451a23408018,
  0x4000bc0066080041903a5c08012080650b00057c802a4cfba8000824f668000a080428500357c80600802507001ca4809e0800943570ae880100800971002ad8801ecb26ec003e3fe21000a2080267b005ac483006d59ac01440800683002714817a0803b2d02177083f01ce670000408005cf08007eb002b690024080069d01716080140802033016be8801e032a6400286c168c005a0831b79000078801e785e740008080015b08003a9018095002e9152100060022dd00050080215901b8508016132264009802c08c00285d6ffc000604f8a80066080078d07a19c806c0800151680394800c080048b8ddb0c806e0ea760000c0859f81000038819808014cb0032d8806a0809af7003a74802449383c00ce08000e5011c6080f408ca86100001880540800869045e1080540c45d8003008004d5019de8801208010c11dd83480ec0363ac003a395988006c08005db0b07c080da,
  0x72e1000366c65340042081180d000240805a081fc33000264800c01e0b4002608057070068f8841a225964058c08034c9003aa48036080172702e83080125f1144003008007b501041c80380800f4703556c800a31cae800240804801000d20802c10f4180046019f2c00600800059032c1c803008003c7ae8f3480143148fc00283bc19c002c080468d01275480121951b80036501d3c0030080055d01496c802e0807c67016e00804269c2dc0036080adff007bf08056081b4b7000cac806c0818e45000bd4801c0800b9300792c81d04772ec042401dcc4035a084e2ef00004880b093e228003613c9fc000a86c2c8001408016db0155f080120803cb50120d4801808021dd02dafc80786f404c004e08002772a8110801008013811d8470801a1000043bc932c80220800e75001008800e08125cb000c04802e020ac00020080580d001180801c080008b080015b0198d9001e,
  0x8001b1017a9c801808001f35c60c4805a0800bc3002448800c080ebfd003390800e082a7550005ec803c0b399c003681829000f40802a2f000a3880800801bc50040d881840801609001200801808538c300033080b60fe864001e01b628002202199c001a0803b1b054cd08018c44980008e0b12c40080084f1e9000034800c080059303b2f4800a08003d125a7d8804408032d1000a70802e026c7c00120666f0003008000d3013290800202e24c033a03c858007e08029a7056ab481520800371080064d005129002a080022d00fb7484aa08000c5040090800c0fca58004608177c70007bc802c0800a612d78ec808808004490084e4801808042190044dc80127ba83000440ec5b8005209e2c1100000c8014999cac00240801c7309e2f480343792cc005c0807e47007bec8010080090700402c8002b21c90000a080003b04af4c8014080e5a3000104800a0804465001680803c191298006c,
  0x8001bb08b8ac802e01ae38007e0a9fd4300000c80b0080480b002bfc82440800f470ae18c805466c6e4001808013d900935480b60802ce900299083ac080045d02a19881c40803a870103d08024080088307a7588018bc92a8001c1bb520006822e3d0003a01dbbc001e22b4e0008408016cf052998804a08010870958dc804608001a5180978803c098ac000600800fad03f600801a080d73f00503c80a8080139300131c8070cf4eb4004a0708b800a608000fb03521481340539840172084750019a0800ffb001c1c807e0803139000c40803c08035410088e880640800607100b008134080028d0e47b881d4082d96d00005080460801d63002e2c8048083f6d900024c803c48f654001a01a9380016080f859001c5c801e08004ff7074c080320800773002e04803681eab000be04703400ba080327b075300806c0804c8d0004f8802c08d36d90000708028080024b00a980800877321005c2,
  0x8141290000c08074106e5800de0813b8f0004c480046d54a400182a4224002a08016d902373080aa0d5b9c00048e0aac001a08002ef2e0b80800408037a903af68803c0800b5185ce0080240801549005b68801e0800ab50030fc8044032c0c001031206c004e08011fb3ca24880142618b001180c43200060080032b08004eb0055e1001e08003130179648024080092f4e28bc804a0239f806c40800059080021d0796810110080325d0015a0801608196750000fc805443bb1c0048085131700003c800c08013c305853c8006af42c800062f519400560819e2f000460800c72dfd8007e22492c009cd3b28c00221701f0005a080205101848c801a0c57b8009408152bf001980800c081396f001818801878a42800560801c33001864800604cb80004e080026507ef34804c080610f00027c80cc02a984004a0802417083aa0804e01cd54003a080e29d000930800e,
  0x875cb300005c802a145238005e08ebe4003608000610fc00080200804b77000340801e080e791005c548036029ae8007c2ba0a000609f5b2000060d713c00080822b710007c480061a2108000447025000068b3494004a16c610004c2bd4d8008c08038dd02f6e087126250ec003c8c928c002408073810023c4801e0800fa315ffc0800808007f70a0930810cb256d8002a080401b004d4c8032385b200042080432500118480160800047b87a9080500ccbf00118319020004e14208c00560339f8006a0834b97000294802c068eb40006165da0003614458c00b801bce400141bd5c4000647cf90006c2fca2800240836f006e4082527d000aa8802e01edec00240800c7300bcf48050080029500923c8022080079f0089a0805c082ceeb000118801e0802543023294800402bc5c0012,
  0x8019b10a5318802408002090080a0805408006a3003528803808019ed01b38880ae4bc514024608007eb0d89e080360800ddb023dec80b8080204700804c8030081c77100119480123db78000240801025048048801a0226dc00040803a150007a480ae080a6250006608092064a6c03e804a07c003c02375400185dcb1c0002080c2b3004100802a08002570cbca480a84df24c00227c3cf80006081b60100074480aa080ca55000a7880280dcc08019a41a08c000c080ae4900020c801c0800025080038b1132bd000808058df0006c480160800ec326cc5880480804dd70004c8801a0801cf9002fcc80040819f1500051c80081a935c001608b3200020090311d000020804001ff200200051fe001603207600006c1c23c04766191f800644fbd20002c08023c50033888022080427d0089dc804806b79c00080c2596500000480180f6aac002a8477200012,
  0x8003f500c80c8054080033d0087f480b40d08bc00ac37f6a401bc08001370800287059ab50036379878006601dd6c006801f97c00360806c290037c0805208032a7057e7c8368080024b18337c8016080109d06ace0801208075d100350481ec080c17b0009cc807e080040f00c738802002de18004e189bec002a080016700f1d8804e0803127000f648036767450001e3725fc02c2080013d0748b08026026704002a08000c708000e3015311001c0800013138a988002083f44f00053c8018080268300130c800401d87400ec0802d430023548054c2de0c001e08009e36b70e0801008022a30018c0800e077a44001602eab8008408a80cd00003082ae0c076c0108064f9c01ec080181d116a94807c16959c006602ed88003208105cd002d64808e8cac78000c0b4b7000fe0805d17000964800c08018ad0254a4802246687800920806341000b2c8004082aba50001748012,
  0x5ad41800120801d7d000a94800c08d7f4000408002cf0926ac800ed10ea80024216e50008407d528004608002873eb50c83ea032c28006206924401180801d75001c5c809808045a30252f482e205b22001660d1fac001a08391310005608022080e6750001bc8014080925700181c801004f35c004a081e9bb000080803408006d90029b8800208bbd1100001c8010080118d0e0cac800c080a7d700675c805a3f469800080443c8008e0359940086a29f70015008003590534d0801208032c90370cc80c01a2e4403ba083078004c038220005c08cd675000058804c01a190007e44ebb40036081ffa50003d8800c08001cf1e1ef080aaa416f4000c080732b0092e4805216ee4002404bfb40003e081c42700009480be080735b0005e8805009d1dbd000008801c0802da9007e9080cc0a6ff800a408001c993245080364166b40048,
  0x1b164001608321fb000990800e1232a40028080d15d0055ec8050395a04002408034810045dc8082080037323923880080800685d3e328830c798710015c08099310079b88064080044503aa708020407f50006c08000d308001df0f6d8900704ea128000c080005908006b9053881003c060e58004ed8ef04002a03940800783f490800ec080049d023b90801e0800f43002cec8052080014b09bfd08038080006503f40080424ba4fc00060801a3f004d30804608000ef080011505319d003650c65800540845a75000270808608012b92594d480301f33e4001c2c5c5c001a08d3e800420801c4f168f1482140928daf00002480d8082758f00060c80fe3a6660031c0835b310002b882903565e8000408035c3036b40802c08006cd038a98801c08000610537f0809001b75000a808015f70480c0801208030d7004344808a058ed8000208004190078dc801808037ab03c194800a08005ab0072c08014,
  0x224c40002080a79500b4988028080007f282d08801204d484002608003ad08004070043a9007c0be7a000601246200002b3e7bc00120801619002918802208004b10104f4805aab3540018c0bddf800500800d2b075d78805e080bfe3000144800e0802d3b001750802808013f30061e0809c08000bf0800139014599002c08015c501a470802a0895c5f00008c8066081357d00371080060800101080059301966d001e0661280006080036d0090d4801e077aa00030080006d06fec080240500080006d5772c0006080078d0127a080480800d8500373080120802e0d0011bc80b27046880020080e97b00048881c60bee6c008c03ea5c02f2583980001a08009ad237c2c80a80919c0300004480be0807af50013808014263c38004e08000c1080010d0191a500764c7eb00078080d9d3000120806001a8e0000606ce94020a224a00008008015410a730080700800a210019e0801208947d50000b48020,
  0x80952700042c80143cc26c00065d9d7800660801369000c34801217de78003008000f11b243880280800b5700f4c880420801afb108354802c35f06c006008801310000a481ea0800cbb0685c880e6081254b000494803637cf70009008009350503b08006080328d003824810602f7d8005a282fe40090080032b14691c80c808020a100102482f20802c23007ef0808c05388800420800373175c4c801008003fb076854805414574c000e08c650001804dea00030080bea90010408018083e3d10004d08004080008b105708806e01e3140028080003b08005fb047f6500060a52700060d2339000023ce314003c08108d900253c803401d004012608005db00b6a080c006dce001680800dcd00375082a881d6c00040777fc000c808019b1026f3080ee0815ad50004a4837203153000149aa978001e1133240006820780000c0805245001c788046,
  0x25698002026bb6800de0819cd3000a24807c698694010a080064910e6d0806008003299d4950865835d0000072117d1400540a3696500000c801e08010fd52a3b88026080f5c003a2a04380042301ddc007e5c35c8002a080e7550045cc800809b533300001480160d9188003008b7b800a40800a7b26f6c080580824d75000090805c02985800120801327023f748034080217d080c4c8038080005305a104800ccbf3b4001e08004d5080052f003ec900288fd648002a388d7c000e0e52f800b403c7a002da080112d058e0c81624f7a780122102ba40010080097104107c8002080048101ae0080180800b2d2462f0801e08002693db674801802ec9c0040080244d061e6c800c0c825c009608001252a25e0801a0807f63003e6c801c0817d490003cc81c20801c130b745080207133b000e86f8460035a080298701881c80660aaa60002a,
  0x80e2ab000274824608002bd09680885ee04fdb4002e39e760000c080046300e358804808004c1004f68803e3e0f5c0006080448f0153b0802212261c004408005577bc544801021a53c00500308740004758b7400086e09ec009a04b10800240830cfd0000f080e608004d508006f7002f6d00160800823016ab8804e0810bb30001a480840815a5500060c805c185c74010e08028490007a0804e080658f000a1c805208000f101986080a80801d3f002bb0807e078c3c000602647800180806d7b005f5882460f40ec02ee9cf6300198080cabb000300805434936800c808036e9003928804e08003e55f1824800408025cd0009b480080837c9f0005d4802e2ca2e800361c10f4000608010af050c40803208bebbb00001c80280beee4010808002652f5cd48026066df000120b185400220f5568001a0806c55010c4c80420800827332410803001c2d0001c,
  0xe3d540080d3c3640034087ff5b00011480260800a85010918807e1b13640016080006d08000a3c9dfb1002608030290072dc802a5b17b0000a080003d146784808a081da9d000228819408000c503f800807808024fb06ac308136167724001e0cfe8800300800883003b88800813e8a8001008001750148f8802c080d28b000580800607d164001202705000580e4660036e0800f0722983483ae08004cd0bcd68803408016190054008038080028d00d5108042080134900d58c800408046e5030dec80c008000050800013614f4d001e08034c900769880c2080118d0f1d0c806c080cd31004e44800a1b93180024082f87b0001b0801e030a2c0024c90a740030080099b16fcd4801e080031d977490802a08016b502841c802c08002230257fc80540bb4c71000004801c080032900d23c8066081583500010880ce080c9cb001304802e3f0f60000e0806ae1012934802e080002506985880240800a812a35a080360aa37c0008,
  0x2d84ac003a26c478006002b7b8003c080813b00231080600801d7500c0f08012098fddb00002480b60802033000b80800608008590046b480180815913000afc800a2468d000f62756dc0050080a6490055b480fa08011ef081510806c02a888004a9f2ccc004611a85801f408374e300031082800895e6900003080060810cff00018c806e0800c2f023f1880840800bcb19a5a081bc507128004e042c64001eb3e310005808001c913236080b40800083031d58803009df23d000018807a0ddc5c000a0a9a10000c46738800020842fad00028c810c3c01d4001e08004070082e0802405d16800140847a610000d0807802ec40004208073ab000724817802ac9c00aa0801f91001388813008007d30aafb8810a08036f7003764800a080059f01077080900bb3b000240801af30d83d8801808077d50007c8837e0802185001b9c81a030278c000602a4900022,
  0x1974c001408024bb0507f480ba08000251d1f808048080501d0054b0801e080276b03ffd480120800d2b5f9690806a0801f9700b7e4804e08320710008a0804406d498005a080011b02d71c84500827f4d0001348376184098005c08004cd0039a080060800dc948a7a4801008032c900075c8006080078d064848800c2015d000500855e4300025080760339b4004a0800e4b003df080a60818397001be4802c29e904003a05abe8004208083690002f48020080dcc700017c805208002a5017130804202cc34001e080099b69b3d0803c08130e10000d881223d02dc01800809bcb0003dc810218fdd0004e08006ad016bdc8004211af4005c0805189037544800a08001010a65c08030020be0002689455400e40800b03036bbc80ac2e8d44009e080305501b93880ae080018d1dfdd482aa091db800440801bc51ba18081a446d008006406b9d000420810ec5004c4480242c1bdc0014,
  0x798a80038086413500014880cc3051e000363ff80c02ee080006707779881aa08284d70002d4820a0800503327170822e3b602c007c080027725baec8006080010d73fe3080ce03f71c001c080188f0027b4801e0bbd40002407bd0800180563280006080189b025104803e080556700f640808e10000ad0b8c748006d281a8003e08001af029c8480521eefe8003c0dd100001203d644000e080004304f6c0803a0807ebb0024fc8014080dded0010dc8006084a6a70001588054080227301a170803a3f2d84003c081389500030c822a097a4f1000010812a080050b00c7d4862a0801e2f005a78806c0800943989df080200800161788c50803c052198007c080066500ed00800ed06454001643c8a8000e08f845f00004c80180bae440016080a459000b40805a08000a3080033702f2750002042b18002a03e3bc00180805beb002584803c08f30c009608bd600022,
  0x800f4f01d538802ab0af0c008a080002b055aa0805c08005f323f24880281f60c801160ff4c401bc080006704003481d20fbe5000aa080069d0051f480520800a7f005ec8814a033a4401500804193027a5c80740804e0b014c9c8028080cd3d0006b480320800bcf015778809008105a10006288090021f2801000811e3d000b5880a408001bb3c734080060802719007f9c802e2d2898000608063b301944c804a0802a8301f55880120803d330208048034307e3c000608007090f6ae08054048ee8001a33d9ac03043df944017c49124c003c02354c012008e01c007c01aa24027608004c1026f588024080006108000971559a1000e080392f00f3f480300801d7500088c80660804b6d0091e8801063c978003c5011800012024024009235762800be080049d01fadc807208060cd0042a8800e080032b00b4f4802e3fc660000c18e0e8002c4b05b00004,
  0x803e330030b0801001aa90001e04b7440026083097f0004588016080e71f00387c800c0819b97000c8480b00805bf100030480220800029080007130990100300828e110001e080264183dc001608168430003488054080017b01848080180801159001c50803e44aa0c0058080038b00737480380bd3cf10000048042080003508000950531b1008a0368ec00b8046d1c036c208a040006083738d0007c8801e0801e950faecc801e081008d0001b0803608004a3331fd480860848191000328801c2000003ae11e08158730ed001d2080015d0142bc80142e520c003615f458001e080321d01993c8024105c5c00543a4fa4001e0800ad9075cd0807208024b5000fa4814430289400f60347a800c4080683b000510803008f370002a080060d1224fc804e08032b300072081500c7680010a43bddc00180800aed36fcc4800c080add5000e24809409934d1000024806e08031670005e0802208f2a7f000024808a,
  0x65deac002008605fb00022c803008016a9001b1c8034080c457002cac8092080e9830004a0802a080003508000a37e0f7d015c2610dc0114080125f059b7c80a60d1e20003c01dbc8023408004d5080055700324101b808067cd0175d080040800abd0300788014080149900e32080ac080266f0c6318801e080003b08000ef03d825001e0800d3d2e6cb0800e08135c5000e548018088aeab00004480c008006fd019f64826ea59af8001a9ce82400a03da124004208065a50006f0809e0802dc500050c800c0801223001a5c80427931c800460802ddf0062ac807208024fb0059b8800617ef4400d2019ed8000239913c00160208680054080015d08003b30407a100201f4d20001808003cb0132b080100800089921b708036982aac020644cb58019cd1d96001700c7ac00082080004f08002b3144fcd00060802e7f01a850803e080e81900026c803a080187d05ae4081a00800f7f1684008120a9edc002be1a950c005a,
  0x55adbc00220801c2d0a8780800e12b2dc00a60804ad5000a688006080089f00912c804208016c3003f4880320eebec0004080058f1016c4801a0e25b8004e08008cb002ce4800408007cd00a854805a04d610002a08605cb0000cc80ec06b9cc031e0887a45000068800633d3640006080478901d5108004080181321bfe8801a156314003608013c3007048800406dda00038080067f2c4c108046040c140006083931f000078801e3907ec00840801c81030c2484ca4acc8000e20e95a401c24a88a8004e0805ebb0013148002bcedd800820803eef0004a480080501dc000c080ddcf000a6c806a080f7510001688014032050003008000a708001851c8a31002a1934e40046030b1000480800515005b2080560806c5f0002d480d260b0b00024105f08001008001cf08002e3062ef9004808004eb0602588002038a34004c09987c00360802ec105fb508042,
  0x9fcfaf00000c803c0a5e3eb00000c80600807669006444803e08001151994c080e40800d8b001df8805e2df54c0030058d04004a043118006c67d4b0003408005f3447cd8809008002f5092448803c0e1b7000140803edb001408802a1575ac006408095090001a4801202dc78005402da20006e0c68140132080002b08002930c9be100480c13900040080cdc100033080180800ab501fda08036080151100165c801e08004a90b35f8814601d3b4001608000470a488086383700100028090e40001e082206100024c805a01bff0006e0805507005d448042080006d08001fd0305f1004608003fd3334ec802063e854006415e7e400120901edf000018802424c8100068a70d20014a0467b4007008001b100fce4800c08204fb0000e480260806221004448801c08002bd0174f080742e6ca8007c1ce930001e10d7fc000e0802fed00d1f880be0800a212a4044850c,
  0x80011b08003a9015ad100960c46b400580805a1300c84c805c19efd400060800b470040108030d04a5000e2090e815000054805002827c005809c4a4000202b178002e01dde401b2021848004095b5a8032c080016108001a30a56e10028080033d01a4f0806601e504002008024d900ddbc802e08000350e5c688012907d340002080013900cf80800a080079d27f9fc80780800a6102c934810e02ce2000020a456c004e080031300884080348d2ce80060156d98000c106f8000c6081834100207c819a0800d850038c0809a6deabc006e4843d000480bf8a0007208001330113448108088214000c085fd5f0001ac85fa08015f711a8e0800408010bb015a088020110d2800580809cd900dd588048080002908af48800c441780002608000fb4c9b7c801e08016d900c7d8801c080031d177e40803608000830c60b48066080346d00eef8802408001bb0201c08066,
  0x806f9b001f08806c08aa20006e10f9b4002a0804a7d042530804e5a286400d608000ef080026502a6a9036e080ca93000644804c080520900230480e03d6c9400281bcda400143ecf840012ae120800360613e4005e0802ab900e8508002080031d043d1480dc069924001e080004308002b303586900180801a4d002598848617ad8c00781704cc00ba080068500d2d8800c080653900744080181bccf00014080b61b000178800680ea6c00181388440018080d01500656c8060080857b000bec800408052eb002c34803208c1b0008403d4c800360802a1d0011ec802e7f2d800192d59b64008a08125cb0044e881403716f8003c586510028095ec500188080007f07fc4081ea8daf14003208204bf001678804cb6c490000c4bdea8002601b5a4000608017e103770080240800acf02a328802a7caf6c0016080052901a9e88014,
  0xa8c8400240809ef90055bc800c08000a308004c102916d00180803b1b00147c8006070440000c155b68003e0800e2700140c80f609a4c0043c083bfcf0002b880180576a8005c467260000c08061c9015c388006048fac000a64d6b8005c0a019000340ce14800d20520a40012080279d008340805a08008210952a4823c07f23401ae0803a630005e8806c08000b51ea6e0800e07c00c001e08007eb08664880d808091670065688046405a7400a4247e7c001c08b1ac006e1d5ff00058080017b10914080080801d230007f08042084210100004480040aec6c02a20bdda001720817789000114801a113f6801000806d930003a8802604255c0058080005308000df15d95d004a25b338021a11e884019a03439000600801445060eb08042080202d00f6dc80120a9c2800be1e93840006080767300042080420516fc0012,
  0x801025021b18802a3ade64001208016eb02ef0080ae0800b93459d94800a08c7acf00009081740800fa1002b38828414876000240883daf000038800623021c001c08024cb003924816808374cf0006b4801e08118c700388880aa080d825000314815a04e000010a08007270ad50c801208010213805a8803408006493dd2e08048081bdf10012f080260800115073a14800c0b7d473000004801208032d1036c68804e5c5cac001608001b709fd8080b4c0190800c8080069d05c78880520808b910047ac81020804adb001fe0842808410ed000170819e55b1540060080149f0014d480c4080005904f524806c0801ca30009fc807201e99000620800bf5669af4801e080f4630001908018080658d0006a0805808003d708009eb003ab100500826ebd000110803a080048b006aa4811008001df01352c804e08000171b99a0802208003ad01f53c80ec560eb4003408008050d4ba4807e458820004859259000a207e15c002608009e351d1008052,
  0x80128f013a4880180800161017f08806408022e50009c0803c308bc800e6080d7b300203c8078080005908000fb04907d00840f1e14003a07d6d000f20800283005dac8126080cfef000ce081f208002a501b93482144cedec00360811f8005409ef4000300410a000120804ce700b73c802a0800f53007f088066080353301277480e408015d70ded14806808003fb0dd9cc803c05b024001e0806f650137b081b4080e31100241881222402fc00160800a8ba5f8b880246afb90002016c8d0001e56d8bc00220802ccb000d50809c08012df0039a8800c03d2600020080116f1ed3a0805a01d69c00a60800dfd00ee20815e08001510208dc80ee1385e8041c8ee4f00012138f7c001608000bf3807c08026081a945001bac801008c31c001a080e0270038e0800a08446050000b480080821f470001fc80400800ae7002a9c8062080aaab0004d880540808ce30049d0809a082d2a50001148032,
  0xc8848000408004a905214080720819c5b0011048014080025900f28c81a40806209000c34800a18000079296e8800e080be1500182c805a90b408004e6ede4400640863ecb00003c8266151fb8015c08016cf000f20834008019a30016208014080f58d00438880580801d1b020478801a0811c3b00155c80040811933002784801a2eae88002a46e0c4002a0b81b0001c0801381090fd8804a09c15400e2081675d0014a080300a02c0007e0800e956caa04801e08009c72619d88018080027708002d7017929001e0803ec900108c80020574b8013808999910000588214082e6e5000600808a08a45c032a1b5448000c080214f06b28080728740bc00ec080511700ab34805808106c7000714802a080019108006ad00cfc10060080000b080000d562201006845a9900018073d00008203df5c007427f41c00d80a218400120800e090236c080c008012af0959c080ac1eefb80062306e840036,
  0x33e94800182c6cd800340801c090073b0806c0ef3b8007e0804e3d00534c801e08005cb0473a080240974b8005a1beeec001e080263b002da88012413d24003008001c9075abc804a08244930002b0804e80a75400461d88a8014001ca6800240808e6900c0e086cc02115800100a09c8006ec8e334001e0800ddb0d53b08040080edfb00513080140e6c78000408261cd000060806e100ab4007608649cd0000788030037878000668e38c0006552120002c07e998001e0801e4f001da4807e14d2f0005e054b34004e1e961800500aa108004c08057c501ecc080a2080031d080034700bff503d208007f70046688072080b57300b76c824c2971ec00c6020430005033967000527be7240020080028100691c805a0800a6101e92880120832cf90001cc803a0800a2102da8080060802e6f0887948032081598f0000b08024,
  0x800c31001388803608007090396f4808808069a300954c8014bd43040036080415900080880c4083839f0000f080440801ef704ef0883a80803a5b026918804c080023301eb40801408001911e8138808408043a500dff0803a4129a4002a0247f800740826c39000ce0801008046e5002c40805a038514004e0801ad50253b080128efd6400360828f790007e08176a6e764006a03e460002603d10c007008003cb0ac3448170080052f01391c812c080050304d26c801008005991e8784801a080022d4f2868807601c38c000c080008b08000b504035d003c02b0a400080605e40030081104d0030d480460800d03631b90802a080060d2b3f14812008026ef05d87c80cc0f600c037a1ced90014e1b143400141aab3c00a60f0e4000320818e9b0014cc8018046814000cbb5a1c00341529ac00a8058494001e08000df06d920804408000b520d818816c029ac001dc,
  0x802e0d0008ec8052068f400248080363b014ed085640864f61000038822805e498001608000a724aca480020803533009b68802808000e908001bb00fa09003008069c50002b880140374f0004c0800347058d28806042d1b800080804729000cb8802a08524b90000d4804c0aff8c0018083f66b00048c806809907c000a021978000cc032d0004849de80001e083240d0001bc80321934200012ad26f4004698cf10000e0803a790012ec805a071f60001c08114610002e8802408103210002a08042084a21b00006c80781a5344004e0801ab1000cf080480800013080001f678b4103d822bb100024029bc800740803bf50062208058080002f08003971f6a1101bc0a9e180330082a24b0000d8806e03cfec001608003a10863d08008080017502324080180a41b59000010801c0705a800080808d0b002578804608000d30117b480200870c2500008c801e080006103d040802a08034010532ac8012,
  0x8023ef000e388012b1965c00482aebe4004006f8040026080099b040958801009e35800240805e2d00def080240800cb300c8288084094c80003c080224f003f188080051ce800b80998580132088638700012c801406322c001802a1dc00100805aa90012fc802a08025bd008b0880500801da50dbff8803a2bdacc0014a4851c00760aa1c0002c109858002a080146f000c5c80185f86b402b80800b2929eb5c852c03bdcc00020cd7080028042a68004408546010000408040cfdbc00066083d7e700009c807e0801945000ac8803cd2000000124d3ebc0014080235102cb9480640962f400540b129400241ddc3c007a08238210000c88012080067917b7448022071e2000200800293013660807804c750001c080003d0800239051eb90026080008b5d49f48036080245f094a80801c0e7c1800306fde480002,
  0x80008b022efc80620682480024020840001208002a14919bc80960bd73000300811227001a908004080010d01bf1880380212c800120275fc000a1796a00024080041988f6c880c210087c013c080065b02958c80321395f8000a0804db100c624801e0978643000018801e08d50ad0000548060080004f080065304bf3d00d4b75a640240080030120ee5c82e00801ef700581480bc08027530044a48064022a940014209ccc0006080291100107080600803bff017d10801808004cf20a8e080040800133013668801a5897cc002238796000840800f4f001548804213f59c00cc08001a305424c800e0800c7300b1a0802e0801db3089e74800608000970390a8801208001f72b317c81ee081563d00027881ce080467b00c5ec853210c0c80026080079d6a3f7c803a086199100007880440800d1f00b2f08022278154000608047e1030360802008004a300ad20800a176d6c006e08000bf27aab0803c,
  0x8001255d8aa0806a08c85d3000054802608011c3032080802e080109d0023c4804808024d9001374804a0802cb301150080a6080074500326480b408009a900279c801e04821000f80825ea70000e080040800b2d0063a880500ac2b800460800829071acc81f403a7d4001608ce9800680800d55003ce8813c3eff7000aa080025f01342c800a08005ad0d64b8803202da94001c080416b001b5480d808256ff000354825e38ad20000810d95000c63b441c00fc081079900433c80d20800241032cd880a2080076d04065480c408002ab1ee844805aa2ca3800440af2a0005a0803c890165f4804cdbb16c0024080a4c3000bf4813e0802395009f90801e1b6c5400020800c6107db90801808059ff01fbe080be643f2c00c60800853991278806e335da400820803be300439884f2065b74003c052d7c01040804d29028354808e0381a80026802d9c001808078dd004d3c8058,
  0x804d6b04011c80fe083fbe10001e88042080391d0005248090080063d00829c8018081db3d000134801208125e7002e9080ca080afb700393c815e08009f7982d00834809e1ff7000010817a0901a1d000014820a08030fd0010d8813e08000c702563480220800061080026908cb390060080006dbc7438800c032430000c01ffc800320e1094000a1803c000625e61ec003a10000291730b8c06208172a90002a4800c0800d0303e1ac80342367e4002409afb2500000c800252dbb8002891ae380018080975d00fdf880560800b230053fc818a0804801000e288114080006703ec10803c08001010db858814a08009c70016bc81f801b114016e08002a115088880c09cc4c8013408bf38f000050800408006c5002568804a3e08f4002208000d30444f080200816fa50007708096932dec007208004bd03cce080245ab1b80042061bd40018080149905b484802e08008210299288026080099b164fb482dc08010e7002d8c8012,
  0x2f570000c659d98008408016a9020f908042080055d002b548036080085d022c008048081cc030013d0803c1bede800183b51080042080b2c70001ac806a66ae90002c2c6f08001c0832353000060800208092870001dc806c0877ed30000bc80122715a000480ad95000fc0dda58008802eba80002260bf40064089e38f000024802608048470054b0808208005c9002cc4884008000ef080033d0885b5008402bc2c00627d96600016080249b0017f48042a2b9d000260cd48c000c0b4bcc0018080071f02ba24803c02878c000a01fe90001a080155f1053748066050d500016096c92d00000c8026080109d0070d88028202908002650542400ae080194500182080120734a40046118c50006c033d38000e08019c70022cc8024080183702a47c80223f3c90001a7180cc004626859000320857c370001048004,
  0x800e09001744809a18dd10004a437f14000c09983c00181fb9ac018a080153d13d6a0800c08039cd0010988008082551900006880a8334b68011a022c4c01d2211cb0021e080037700611c81ba0800d8b0017a0811608009e320204c802208026050010b0800e08174a100059c801e0c0ed80042174d040010944ae4008002a07c004c03b214003c085b54001e6f517800140801c330f69808010d421a00008080254f000650800a08095ad000684801a04722800040800d2b05b8008024040698007804cf08003c080684b01503080505f29f0002e04c4dc00da08058550267e0822009d3200048077a90050408007d300979881aa60cc9c00081f0e9400ba357130001808005150683c0804c080062300dc38802408013c3081720801e09f896d00000c80080a8874001008003f10233c4801e08640850000a88014,
  0x80986b00ab90800e08000d307f5ec8010080206307245c802609c06bd00000880240802239043fc080a0160e0000380801051002d508090270af0012a0800cc700b60480f20803c43004a98803a1310ac0078080074b08df6c803c52fbcc00020801d75028b588004080017f0800337018cf1006608007db6adf4c801e81db4802d802b89802bc605760016e080075118840c8054080010d02b404800608012bf001350806e08039a70012f4800608004c700e128802a0248a4001e0dc468003a0800599008ebc8036080fbc30013f8804a08330250006d4801e25c9d8002a080023b0800305007ae50072a7be50009407c908008c566090000c4dba78002805851800c604c14c014a0803e2f000588833e34720c001008019491fcefc80721b9dc800920898abf0000d4806a0ddbb0022e08003e5004aac80b6024188007c08003a100fdb0803c12dc080002080010f0800125055a150018,
  0x80011b059b3882f601a26c03ac49bcfc00fc09d374005008004095030ec8058080154901fdf4802601c2a0000a0818985001eb480120804dc900073880142621000054080383500059880420801fe104cc54803c15a6dc007e08647f90001a08030080003d061600800c0f9e78001c08018ad00d1d080da099994003a082149f000138811462fd6000f64e53f404aa080033b0421e0801408007d3b10728800608000e90a0c94801e0492500036047174004e2956180034080083f0e0040805408004eb010968802c08013bb0011c0801c08e2d80036025a7c0032080045d1b2848807e08001fd00b9148070027144004eae54c00080080762d000440813c082b1ad000738803c279f9000080801d5d064c40805808026d5002c1080cc06700801ac080275504936080300800a57576340809619e8e4004e0225b80018033358021c0806ae1001c3081c0,
  0x80130d006bf082a408008f50de19880b408005ab0c486080e008025b10435a0809c063bc800ac0800f2900969080260e8ef4003408008cb0be52480c80978bc003a0802d4d0039a880083d58c800160801145002d3c800213bfe8002e0805117001044803e08005ad0a2800804008b080007e080041b080062b004a4d00ea0802ee70029d080b408006fd0129788032086d8dd0001ac8036080215f145b088082087a6a100005480e04770ec00ee080003d0800191077f8900e6cae2d402440800251035ebc81b2053ce000582d171000ba080152b0013bc806e0802e01003320801e08482930000948006080026b1e4e28801c0322200006080163300e4e4802a08e44000500271a000460800071080047f02f10d006e1b7fd80066080185500221c80a20803c970178a8809008013eb001df880100894169000018815cae9e70003ca856e8000208fc5dd0000348004080017b381ce480540801f0d0013a4803003348c0036,
  0x800b5701fc30805e081b4f700023480200805c470002e480220818df70012308044081eb2f0002d880300d9cd8000a1fcd04007220d270000808024cd0071008058080166d00681080a80801591102f00811a08002a55ed4cc846e0800265028650807e01c41c000e0dbf2800420805dd300701c808202157000500800d2b0145f080de0baf30f0000048064189324005a08004190800449007c99002ad3866c0008080132d0153d4804801cf94004208008bd042e0080280c52b0001e30fffc00323bf510006c08000e9023af8802e08008e100299480140800295054d4c80280a94dc00420699600044087df59000088800c24a7c000540800751049268802e04a6dc00201062bc00ac13eeac001e08050fb006a38800e41c25400420801aa7001808805402f920002a029be4001e6a301000300800287050c50802a0255940012080b4b5003c8882f4,
  0x800bb70014a0800e08015c102811480580804d33029eec80489e511c00c2047e40016e12e174008a083f41b00013080b2cbcfdc002a0800de7006b2880300800805001c9880800802ecd004c2880700514c8016808000bf04ed68806c08064c9023f7080aa0800fa15f131c83a80816fd90003ec803a1309f800ba0800fef01b2f480420848eb90002a0803616c14c0014080108700302c804c080031d08007370089f500260acee8000617fcfc011e086160900006081dc056ba800180805e21001618804c080080f02fee08078d919d0010e080002534220480a2081222f00051080120e408400200855f510000f4803c080028d5353c4804202b8b00034081cd99001608800c08042d302cdf084ee0805d5b000e0c8072560330002206d71c0032188228001e0800c7300a1e4805208001010800757013cc9002c0802c4100115082640c6c280016025b5400200802b6900262c8058080ae9b00b73c803e,
  0x80fe0900013480427d33f0004008026290007b0802c09d46410000088030080696b00f668801e04eb74001204b2d8002a0807cd5018c04805408033fd006014807e0802875005e6080fa88bbac004801d73c0546190770003808082b1000760801e3c6b9c000601c2580010080abb9007a5880f2036f8c002408012df0ceaac800c20f77400180829dcd0005a480364a1b4800100801183003618802cd383a0000608002c5133f348094235ca4004408f81c7000014816008f3515000054800220a2e0003c45542800b4080c7cf000400804208006d901d7f4801c080203308a684807e0801afb002bf8803608012411108bc801e080077922da6080ec0800d3d0703a8807c02ce5001a41da25802840800577004a808006086a00300002c801e321cf8004c08aca27000060805a081a1650000cc80da08203b300009880a27696dc004e089cb83000068800c0842df90000408010,
  0x80106913d2648022037c20006e46dabc0096080163900ea6882d608004a30dd56c81922ddb38051608004cd00794c804c2b65e4000c100644001e08084a9002490801408000d302f46880400802ab9002ec88006080001f1f845c800c198d440062080008907b16080ac22cde8002683f05400720800b030b8d9880040804bdd000c9080240802507000eb880864e169c003408075970128f48002121630003a1d004c00180802c0f000a2c803c038c1c001808022b7004bcc81460801c3d000b38800a0da43c00180800a9301ffbc800e525038001c5515e0001808030a9017a30800e080050900325c800ad5fcc000360800d21871bfc80c0041a8400429451b002b2219b3402ca28e40800f623c4cc00300a1891500000c809608699f70001208150080332b0171c08026080093553db3c801c385be40008019dbc001e0800c2f0c84d0801e,
  0x8022030006a880320811677000cf48066080b8800c00800f67000f0881ce0b86ac03160800fd31f09b0817c217328008808000a7080040f037fc9001233e9340036021c48001e09a7a7b00000c8056080138b000c50807e1319b4000a080052f005c40807408004eb0f0c08800c08181670009408006080107b590dac8040080519701805480320631300064080821f0022c880140800b659a59e080520801fd304baec803801ef8c000a024b58003c7b87c000a80865cdd00003080320f2d94011e1e7a70036c5e4688021608176f3000e1c82b84f167c002c0804945000584801c08002830171b4802008009d90108ac8036120ce0001808003d101033080100695d0000208000470ab694806c0b96ff5000004800a3d46a0003601f8e40026080143b11bc28800a02450400120803f8b02b3b0806805f560000c0800727199328801802a8f80018b389780042,
  0x87c2cd000030803808024a10006a080280800a49262fb0802c0b88c80078080a6910023f8849e11779c03b4080064900adcc806008077b3001954800408008270e5314802a0801b55002fb880243ff84000500f29e0000a0800d2b47d18c801208004a3021d3880060805c4b000d4480360213f0000609ab240036080074f004cc880204049f800ea06e0d400c404743c000c08003d10e8cd48044080045d033f048004080205f00e2148014080018d1b62ec80425570f80012154bac01301e741c01500802c81005d5480c0080642701cc1484ec2947bc013808009590bab7c8020105d34000a080080f003258803c08007c30075f080082d2a40004c03b898005c080093502b5708022088a48d00002480ae0803f0d0122708014080694f01ccb8808e08c75cd00003c804a0801b47000ec88006089bac001808009710174ec802e63e8e0007a3367f400c6080139d003020810c,
  0x8003550d5d8c80960bee300018080235901de80805c023168000a218964001e080004708001b103ed79001208016070098dc8038080116f030e84803c0c4c4f50000048018655b4c004c08001070800137011065000602c538006c179ac0004208000ef0126e48018080d44b00093c80f6080004305a12080c65e97c404a4020ea4002621a100000403eb68006c084c7a10001e0804a0800a9f79b7f4800a08168c100187880146f7e700042130bdc00b80b8c1402d80857f2500016c80300836b990000648058080019905991c8068081dd8b000554801e0adc90000c0509a800641fa550001e0800e5708e704800e080025108004fd00b909000601a08400400801db30030cc803c022af4000ec1db8800be080b9890002c48060024a4400020802c590ad0988072cbf36c004215a9f000be0811fdd001374801208001c901611080486424e0002608023e3013c4c8022,
  0x2f3b00048080052707576080480801069048610802e08013ed029a0c81320703b0052e08043cf002814808408021d7013cbc81144a448c00180800dbd03111c802611da28001c080387d00bdf0806e0642d4000c0204a4000a08002ef11ec98800202b66c00600854a4b0000bc801e1b4648009c080b21f0013d080280800115015a80801e0800515002d84803806becc00340800883004cbc8056080061702fcc080c008382330001408018088ee350000b080060801fe70020bc801208009c70016a080fa0801aad000f6c801a6ae458009a064b0c002408028210080dc80da08010c90e7508800c099bf0001e080c6cd0002848028080281b006d2c801a08020ed002710801ebe5424004e082d20b000688804c04d7c0009e0819777001a1484d429ab8c0162080c937003d2880464d454c005a0800ec301c3f88002c7da7c006a08005bf10428081c40fed98008a04c8740004,
  0x800aed00259c800402db3400020800377008480811811f0d0002606a27c004208015d705c68080040800e710015a8806e08007cd5ff11c804008058d50004d481aa08029d500f5b8802c08008bd07ab10801008002dd117db0802a0801c55007ddc800202265800c6080a59d0010548028080fa970012848048264aa4001a0800a990056a8805436d2d000dc0800b99003fa88116080b1dd00051480460800bf5023dc0808608d01cb00002c84ea2d7560003801b41000603d0fd00028080a1b70007e080060812c49000dd48050461eb40160054c6c01040818d450025248028080001d0adc948006366330005c5332e8006408062d5025170801408009e3002468805401a840002267f8fc0068080445300b77c808e6d9cb0001a08086d700a85c8048083ce4d0000f480107d1ef40086080065395c3e0808e08664c014a080a4d1000c90809001f1700002080b01500017c804e,
  0x2fde4000e091d1e700002080700801ff3004680805a3902dc0080745a8400b4512a44004604b3d8002ad3436400184f3bb4001408001c100c6dc803408017b301584c80cc01ed8c0006080122932dde0803c047bf8005a0800083080059305b55500fe0800af1001d188118548298010a08021af03163c85b20803dc100059080a208065530069648058083022900024c800c08122f9000564801e08000b50ce1a880122170d400240800f7f03228c8008082897300005c808a0801951073ac8800a08005c91713e4806c1df67c003c136044003e3455f8000a04ee1c0002512180001602f82c009008145d900123c800c08001c112a14c807a08002cf015848801c08040870039308012080008b753dec81d0080b45b00275c8078081dee50000ec81d208006f7036eb8803e08009a916f2ec80ac1f1ab4003c08024f7090264808413bc9c006e08005570116c880dc8db9700212,
  0xc247c0000a05d6e4004411bf34002a080121d001f70806a14118c0036054e10006615858c0102080060d00aec08140080635f0002c0847a3c41a4005e0800409060ed0800209295400100800fad022d9480c808030370406b4812c027c2c001608001b700eb68801403d4900064080637100f0d88014337c40001689d6e400c8124cac011e0336a8001e080153700288c804e46bff0000e080fb1b000274800a1761c000983e4b500130080670300a8f08038084bf710000408004080007f08000fb26230900ae08abdc007808083b100414c806e08028490043908016136a7c00c20801b650017608478080c9b5002b50822409039b7000028801c452550000241fce400640a3aac003e01e278001c0808fad003ed08072080dcc70002f4800608033ad00bb8080142e86c8003c0800d0300596080360806c6500055c803008010e700fa54804c,
  0x43ea4003008b24c006602fe18003a04fdac000e0aed1e9000008801013f0f80020080068500b2e880545b6130005a0863d5100002c803008faecb000034801c08226c017a085437f00003081880d7140037cc8efc80012080161b01ba4480082ee47c002e08046f90187c88036022014005a080006b0539e88272200c54004c054dbc00180588b4001201a8080024080042701e300802c047048001603405c00080d7a4c007e0805ddd00b870802401bbc800060805bd502321c80300696ec0004080040f0038c4810e0c7cc800020800a670a2ab481d208001df02cf1080623fa39400d20804dcf002a98836608ad41f00007480ca0808bd50045d880e092d7280046080766301a5d480181673c4004a0802e2d0014388034083101b0003f08054ba2838007a0800f4740408480160800a49001d588008080008b04a128800c,
  0x800f1730941482880809b1d0006cc801808016f70813fc802404afc4003203e558001c080305501b000801a25a89400b861f71c005002b12c00a001fca4008c08006a100b1d4808441f53c005a08014330ac41880b40800049080007f0e3bc1013ebd23a400f01235740082080275f0b65e0802a98727c002c08071870002a4844a0802b3f00496080de08048ef0005bc80043259bc000614b3500018080022d08005f300a261002a081651f00236480120800101032b0880542c6580001a080aed100043c8088c1f77c00060800107451b908012026c34009008050470015fc81ec0f04d4011401ef3c007208bce910000a8801408000611b56e0804e080040909cac480120824acd000320801c08009f7004d88807a081a9ed0002bc803c08034bb0009ec80220894e5500001880f80805213011a388316058794015050394c00060952c3b0000308030080010106159080323ec1d4006c,
  0x8045ad025d94801a0802db5013d308028080008b02e0e080a80a51b0000208005290e135c801208025ab047938800606a454002e0800175080024b055501008402a678034e04e77400060940b0004e081be5d001b0c800611cd48001417c080001813a210002a0805f650004cc80be08000290ab48084200806c7d003fc08174713c88003c0801bf7009960808c08007c9017678800c03bbd00018080032b00b78080700803dab053ca08008083f4930001308016080058129d45c800291aae0000c65bad8001208011a10064ac8006080042d0eebe880421b7cfc00b4080366b02e59480180800ae713ef1c804c08004a30374dc809604b498046878d7b8008408788ef000120802c0805381000388800c080277f0028f08012080a939000374805208006bb059448800e021724000601a900003008052e5000560800c08002b30d11c880300acd5e700000880ca431a0c00620800ce54a27b080d6,
  0x80023b0a06a4813808003fd0059dc803e08002390174c880540805527004550803685db9c008e08003df0cbf58800608000a308f55c800e01ca0000ae086a12f00013c801e0840319000058807c08000b301c470802008000b508001a308c15100420802fed00114480400b4c24001ece41500086033cbc001e0805cbf0027f880400808d8500a5d880500811dad00152881020244dc0012080060d002ce0828e8a572c02380824a51000a14805c080016f0139cc80a0052be402ee15a8000030080011b1564e0802a03ab84003e0dc1f0002e080064d00459c804a2994e0002408040a3003c28803a0481ec000c0800a7520e554801408d60f300001480220365a0002c0a2308003478c4e000f208156010014748042d7aab800a04f96c800500802417071858839008008c3687748805408001c903d010809601eed4000a08132cd00099080600e5a1000149cd1c80022,
  0x86e21f000028800a08001672657dc803e209f98000601bdac00720800115010f788030598dc8002a0816a5f00077c81fc08016b501cc8c80080803b03001a44801008067c1001aac804e13e870002a0800ddb00cbc4805618ae70001c08fc88004808004bd01f9c880780800d8b41c7d881380288a803b60770fc0186bdff7000f6080b76d0007cc807006eeec00180810337000774800e080059f068cf8802a08009f500c814807209cec0005e2db49c00380801dc50b985480121d98d00210080d8bf000af080040e8098001408050830003e0800a084608b0003cc803c033ce400540800167080045d00bc4d0020080121d0010f4801808263cb000fac801008002c5446e5c801e080015d0800655017ca1003c080ca73000168805a080ae61001cd4805408008211e276c80061000017080002524c84100a8c2f0d000360801a2f000c24802a08002a508008ad0067b1011408025f900f8e882be08016e127c294804e4062300096,
  0x80041b08007d3005661002803eeb000440802717033ff88030080049351e708801808030a303c63880280807d9f000228805470e78001401c1800049843975000e2311d84003c04d634012e01b1d8004601c9a400321bf658001c102390006c086a56b0001f880e0213628000c078d60002e21b7cc000208030850016008010080006b03c7e08024856d2801a00802065006248804e042e8400642f838c003208021fb000a1080040231d800060803c1f002d6c803819501c004c08018d9002b5c820608017090229d88786081f6b500097c8022080058f00a7e8801e22c6a400240809f0500333c805a0808b090136e08030080025700b580800802233000165b71fc000c08002770800683008ea5001409cbcc000408000e3080011515ea85002a08001eb00ac08802a080468d0019d4802002822c00100800c8301046480ae2cf2c800180800a93048a388020,
  0x7aeec0006ca01e80044080614b00040080780801a3f003370802203afec00200800e170312c48046080010f29760081262238e4010401b254003608004b1032bc081de02ccf4009e0802e3700072880640800af30622808096080830b0050ac802a0800443785a0081ec0801dc5000948822e0b3c7c000e08011a102dd90802408d2977000028803c271c30002824afe00002064cf4000c2515b4001e08477800060ba70c0022080026503403880362e36ec031874a93c01d608041210589d080040cf9a800801ed0d8000a0804e790012b4823002c58400666e83d8008a0802e6f0b3224800c080034700ae048022080855d00df088086426374002e1d997000480ca80001b208031990971fc803c0801a510133fc800602f918001c0803c8900b460806608042d3003e9480860843267000428807608631cf000024821c0822e190000fc8002,
  0x80170f034ed4804c19692c0012080016110eaf8806ccd6ef000122e8b94004801aacc000c045d740042080429d023e80800212a37c0052080444b016e788048080238312b5f88152081cf85000124800a0800d2114d150800601bcfc003e9e3888007204389401320800c31002e4080120b652403580f37bc00369d608000687acff000a00805bd500fbd080c63c2f1c006808016e101cfc481840802fe7003aec8188370e5c000a08bd75d0000188014994540005e080074b2c133c802c15bfec001c0802bbd00a1f4800208009a302e2b0801618bf9400620a478000b413aeb8000a08000e911309480bc0800d7900436c82c8118f5c028abf5868008a97b56c00641416e4008a6de768003c084b59f000180800e080788b000aac802a09deb6d000010806c06f548001c0803577062700802c0800685004a08800a,
  0x80158f0023d8803c626e900018073300000c08005270121d8800a080037307d7e48066033258008c0858c0d000070806076f550004611616c002408007d34fe09c8068080565f00942480c4080edd900014481e8080029503cfd481842c90ac00440d2d640018573434007e081087d001a0880181422c80010346a280006080501d00090c81760790d00034029658037810000fb037ae881d008003475348d8802a444d6c000a080012501fbf080181292a00032bfecc40046080006704e6f0800622311c0006080074f1a6b988026b810fc001e0602b000280801bbf0009c0803e08107f90010048022126300000e03bfe400960800871008f688006a445cc0058cf2d8400a883cd54022a073228008208001a3014a6c80bc3ffefc02fa0800e8f001138822e56182c00be058fb00008080005308000f1108101004e,
  0x8040610035d0800e08000b3114704800c0800233008834802e1c78200002082ae110002ec800608016450aacf08040059490006c08002e704e8b881382b08a800501c94f80106080c07f001e9c80bc19b014000a0800d5533a71080627f5db4003a252d98001e04953c00aa38e7c8000a01c1dc00f20821c31000b90818a084549f00015c8014039e740396059d38007e080079d44ee3480160800025080002b06aa41002a08079ab001a9480200801d890010c48010080189d056d248104080008b1fc6c4800a930990001e0801c451301dc8020c8d31c00160809cbb000378809023dd98006e080146f01099482bc0865add0000e480d808008bd2f412c804208002573d0fe0801e0800af3005ba4806e02b8b800220800133168a5c8032080017500b8a08028037bf0001e08019b109176481500801fff17037c83d21a47b0001a0622cc000608010f30aebf0803c08004b108005d5003ae90018,
  0x956d402e20553b80064080041b01152080980801a230415d08010080156502e3b0805c3ac22800160801615016c8c8068a6a77c00a2066328003048c3b80004080050907af1080967c559400c00b955c00aa09614ef00001080d008383590001b0817c08006c5102e48810c080069d0021c0813402ff3801240821db70000f0801408011270941d88022190b0c0026243ea8005808006a1031128800c19455000488d2b800036100004917c66480480803f7d013bb4800c0266940026080059907cba080460800397011db480120801319012210806e08047fb0003bc8004080015b0898ec804416f774000c4d7224001e1926b000600b0e9000d20800a810a4dc481380a099c00900800c2502bb6487a8081d5ff00087c801a5515b8005e02244c000e0806e95000620800a0efe4400a23f0408002a08058df004eb4801e176aa80024,
  0x80d4dd0012b48108092c95f00000c8012080021d027f608080242320000c080024112b0d8805433dca0001008003470800425006541014a08003ad0ad7b48036080142f1ebac0809609b31c003c082d5c500006c80ba0ae858002c249dd0001cda1d98003202b0cc0012080075746b590805a609a64002a0c0e38006052d3d8000c7ab1b00016080293f01383c801e0b4a9800022196140072041ba0002ecc1b3c055a0ab0d001f05fcfd000204045100210061df0003a08021410fe4e4802c0809dc300370480300ea13c0094080321500098480ae08011634768e08074329e7800180800905041068800a083e6ab00051c80260824985000398800408002e700f8a08054081774f001698805c0804799011080800408004e1403518805a10dcc4013208058a9003de08026080fd510006ac811e37e7f8005a07116c002c0800d2b4e69ec8150,
  0x39b218019002074800622868c400d00641ac02a208001256970a0801c0800c11001428804a080315d00ba14804202d23000123a2a7c001e08005b30034708006080207703abbc80100800c7700585c805a0822d1b0000f0801423723800640800053080025102f761028808000b308000c50da0110156025bfc00aa080103d0014f0809a03f06c0008080013325fd5480465d3d8000020805455002d2c8036080af5700b7b0804cabb898046e0df6bc0002080183718300880300801613001ad880541251d000120800827016c24806c08024f5075c44807c0811a4002408107cb00273c801808588d3000054802008001d30113d4807c063414001ab3c3f801720802c7700293481b212faf0006a08000c5014fac808c0800de5010b34803c15b704001008001e708005d100c6fd000e080038b07c4b0805410cfd800041247a0009e0800e090a5ab480c00815ba500316c811a080059f0182b0832e,
  0x805fa10003e080a80800283080061f005b9103b808039af029be0800808062650131f080b2080232f07728c802a08000496060a8802008235b10011788046080cc590002348048080006b02520c805a0802803001ff880087eab88002a0801d4b003374800408a6ff100009c80360800445005d308014019dc8001654858c006e0abe800004080f99d000108803208000e3080012506148d000a0800b990e49008006080056500d3ec8072da0370005a01a6ac00140800a1f00a664823259cc70079e23bc5c000808009050021bc805a542f300028080038b00a380800204fed4003008002f501f604803408016e51aa8c48012047bb0001e0966f73000024800c98196c003208020c3002738806c0807091000e008018083057d0006b08010b94750001408004c70148d88006080035b09820c803a081635b00193880b0080013d5170588006080b9cb000494807c0801a6b07a37c80320802e3f003f4080480803aa900221080180800ed1015080806c,
  0x24524002208002c5026238803008003b323971880c80800cf70840088264080690100106082d0080311901f280822605bfbc00a8aff44c008c0800463010bbc80042aed6c003035a18c00422e3aa000060804bcb000c0c805008028bb001a5c801c080007f08001fd0561cd00665aae900054080cd3d001c68809c0800409248070801811e3e000020c38d4002a40bb38001608000d3013674800e095c800022080026b07caf4807808005cb00af5c805608001c91422a08010031f80004a08097c300216480c00800c8347d22c82b002a69c000c080065b6fc69c806e080013d080033d05f7f9008a078db4006001e0d400f4d0ccd4005c03fb240072080327b07c7c0825e041f3c020a09f53000341da1080032080092b537754802e66ae18002a069ccc00120826fdb0004b08018080004f08000650acc21001416d33800400462d8000c0818af70001e08020,
  0x800f4f001ad480580900a0300003c80780802f4100486c82880801387018cb4804808032ad04428c800e136e58000458e000000e1564dc0006073dc80006080dac90001e4805e080019901c770800e06bf24002802f214009e0801d9500098880a2080062b01d0cc8012143c000066080006b06490c808a0800ef91c1060801c08019490097c88018806fb8003e057d1c0148080ac930050348056080d3fd00160080d808003adbd3bb08198080036d0063a083c608012af01bc0480de693ea8001867b7a80076080109300c6cc8024080060d191f9480600801675009804800827aec400580929dc0048020ed4004e08080e100052880840c474000062df33c002a0afe60003608016b500f72c802cc35dc40046082bf0007a08001e70355ac80820800053098d78805ac7322400260807fc90028d881300888b23000048801a0804d3300055c801e08016e50045b88096,
  0x811fd10001d4809c07494c00cc0800a5700359480ce08076690002508024997798000608cab1d000014805e137b200012068afc00f608001250800277018e11002a0800bdd002814803c01af7c009e0800dab0d2c688016080074f36ed54803002b9a4001a1f1458006c0801e2f0012b08058147300002c3de868005e08022e5049464823c080027703b36c8318a948fc00be5512f801e233c9c400d6078be8004a3bbf54003002330c001c081cde700009c80a208000b30151f880c6159f9c001e233fa0001a026194002e101df000a20800371032634801e08034570006f0801a1574ec003408000530338c4802c08004072106dc802e08002e304704080500ce8600022080003b08000df07913500921fc7c8061c08047fb00d080805a083edd10002dc806008003b900731480020c2d28000c0800c950d8a3080180800e5d0a53408054426398005a,
  0x8010bb005d7880300536880008bdba38001e0800277017204801808021f103259c804608000c5080013304dbe100380800095093410802e4188b40092352af0001c471ca800180903c19000048801e0c855c002a08013071c819883380e45f8001e59756c008409b80c00300821fc100014c800c03d25c000a08001c912e058801208037f70019ec800256491000ac080962f009d68808a460e9c0044087a8400480801cc90022c48136943fe0006e080055db5c1ec8198081bae70014bc804c019ddc001a0838b430001b8805e080036d01ffec804205bc98001201d7b4003c080211303c0fc8048080094915e0dc801e0800fe9005be0800c13f9f8003c08ca8c7000030805c08a1f7100009880180889e8002e08059ff001ee4804a0800593009fe8803c345dc0000a08050e30040a4801a0801ec103219880f6039a1c0516080b1d30001a0805a01d5e40028,
  0x8005d138eed880c8080035f371e78801c080229d0007e080ea05b92c0102080469d005c588392ce0e6c00cc080f01f003e74802804944c0086141650005a083ae650000bc80066a675000400801693001830801205c2740008749c9c002a08122d5000b18802a09d51400340801855000da4806e209c90008808188a5001a4080fe0800fe91f2e5c806401b93c00140e4d4c02ee023698001808004458d49a8800a080016107fadc8066267078002a08001399b268c8030084da2300029480302401740086608b18007608004c1113dfc8062024778001e081d9ab000524801e08003fd07e3a0800a0ce6640072080004707e9d880260803ab700042480820799c800b60800cbb0b479c81de0548d0016202b8e400da08020e3007498801c080032b103380806c29d28800ce900dc40118080a2310018cc834408030c7014b7c803a0801f7513de2080cc,
  0x675f4023e08018371346b884e80f923801e408006a1005f708098082ecc9000140801808031db00a090803a06ba9c0008081a6930008fc8016080020b17526080142bda3800302010e8005208149170027b4803c1aa90c001e17a180006025f8c000481329f00032080007111edec80520805c8900028880300443b800180806539019b78801a080067f859c248048d3402400300804a5d03436480e408001f70a60ac80180817d49001c94805a0801b47000ae8802a08057050014ec82ac0806ebf00374c846e057340000a0800d2b32ced4808a084b913000078801e08002650823d48044b313f4005a0800c41045020802a0307b40058080085101a4fc8014911584002e080011b208ff8803c080074bc893a0800e0800d3d046984800a0836d0100039080420800b51028254800808917ed00001c80281849740242028258008e0811b0d000c848002082e3df00009880420cc84400be,
  0x80094f01fb0080480d8570019e1c6cd4032408000ad04740c8008080089f0936ac800a26806800080c287800840800a6300e6f0802a34f5d4001c08055e700d494804810e1ec0002cea5300036055ea40048080103f0b6f6c808a08007f7013b8080722163c4013e08013df0795e0828c53bea8001e0807271000f24804408003f1004e5c805408003b3044564800a9d28b8006808020770018588052080028d00dd04813408038dd005a4480640f4284006808029d50011ec806a01b240027c7028b8001404a9e00006994c9c0034087084003008019cf00a71c803208003e502a698800c080018d02f1b080ca02cf04000808028970010fc8076080028101a040802c06d0b8003a080083f003b64801a08010c10554c08064080040f007ab8806808240d9000278800a080132704ddcc806e027e18005808002a157b2c8804808000df6db94880140839ba10000d08066,
  0x813d8d002e3c800a08025f9011520805c08000e57000a8803466d5c000060802e25000aec805c1e1aa4008227a4e80054a6c8f0000e08055b100ee548360c824fc00e40801087050a14803c57a3dc003a2436c000982785d001d442b94801fe088fb8b00004480642f93640002080043f00c9e0804e089f8fb00001c8022081d953001740800c08210c700028880062562b40008b5388c00162743e0003cb8c6f800180b07a8008a080006d071c34803c08008695a3b04809e116e30005e5e4b2c0006113b68003208cfe3300008c80461aac48001e08001e748a314800c058a7c003052506c002a0800347186450800c08030d101fe18801808001a5a622e8804808006850a174880c00620b8006008549850000488048080120d0a3bd880020802eb10067cc800a0803871002bb0800808388ed0000a0803408001990820f8800c3bc4600030,
  0x4bead400d209f6fd300000885a00814b7b0001d8802a63724c006a051450002a13940400441b7d4400400ac41d500000c800660f108002c22b1d000280a90e0000e193004000a08008a574ba10803c0803f3d02b93880425c9ba40032cdb91000fa3c38c400240802e030923c4802a0801e4f105e4081d61a4e6c015a0800bcb0020a080200825507000fa080402251e000420800cbb3658bc808408007733944ac809607858800060800cfb00c0cc80a20325c8004a0808df5011884801808029650018a48066080006d0f101880341b7f2004ce08220250000cc8002bb4980007c069f48001401f460000c028f2800ac08026270cf8d08024337158000e0837e250000ac82a43f20c4008c01a3a400b408006d32c2a6c80060ac108002e08037490340bc80ae0e4300001e0808bff000264802608019790c87888042,
  0x7458400de080010d1299b88016082554300090c80bc56a70c0034080184d0024e480420801105539598803c08008f9016ef0802406a8480090080b27b007cf8800e0ea044001c0802bcd0a90ec805a1782c0001e080420500047480080800ae52d067480040fbb2c004e084d3350000f080020802f410026cc80340800053033aec801a0800071073870802a103d74002a080325d091048800a0fcdbc0054092ab67000024801e08061c7000270800c0800463010068801e0800977882264802c02638400b20804417007c80829608137e700047c808808008ef020cc480aa63fd30002204a73c00240ec61c003608002dd021e8880320b8a6d1000004802408020510ba7fc804830cf1c002878c9e4000c08007bb00a16480060800b3f038298801208011d7271f2c805008016331ff12c8010641394007208004d504db8080060323f4009c080052772fa74803c085df790000b4817608039af004ef8822e,
  0x82cc5700039080080803bb703a660802a16ed54002a080047f00468880a0100004308000610b82d9009608018c71d2344803808006b900a6cc80ae07124000127c708400460802383063b1080140801d9900636880c6084864700049c80ee0819000264abf88801b0080bd6b001a5880e402e1d002760b7f8400660944e800080808d9b006e78800c080085d009af080300802ccf002b70801c089a5a700001880c2080dd6f005ee4801208008f5064550802a1d19d4003c06b9d40042080524b0147208060375ee0001cac79880014082d25100098080a80804903006770801608503210002ac802a08b3627000030802408002f900895880664776e40032080157d02990880108e0ae8003e0803bd700114480540803983000cac801c02fe5c007e080a379000cc08018080881b0018f08002080b915000b24801c07d3f4003206b23001021bd3ac011aacbf0800de042a240504,
  0x83c2c50001088080080079d021ce8847e080850d0054fc8042080017f0b20388048080064d408a08837e08723a7000084801e0801b2506a020802c08001eb00fd18802e08075b5015f0c804e0808ba900021080300806109000ff08014028ca80016081fae30000e48006080042d08004690106b1007a08351e5000154802208023a700a4288006c348e400260da6c0000cbd67a8005a08089090002e48018077594008a1e97100048080091d13d5a0801839cad00114080377500e4f880220802b3f014de48002080002909c680801e1241fc00488e369c003a0bd9c000500800b2924bda0801eb7019c005a3dda10005a222734000c22cabc000605bbc8005a08019a9001354853e0241f8013408284b9000440800608010790386a4809a08006831a3a008054034ba8000808002c50106a880540800185144be080f4aa19d8001e191c1c007e826080005401e9780054,
  0x8005b36239f880b408510b50001708054084d90f000178804808008bd00aad8803a081b6710008f48024080089f16497c803e0e114000340800557002dd8800c08004ff047ac080500800a9300c1a080220814c2d00057c8006087d76b000030804e0d257c00c60800e8f1bc678804ad9345400285358e4001a08001b1036470801208003d10279c4802450d0dc011e131028004ebf7a2c000c08002ab00bf04811a08031c3003600849e08002410370d480060801aff01b288804e03987c0128080064d044e4c800403420c0126035e6800fc082e943000180800808160090001108030631a50006608935d700001c80520800a99001da08044080d98b000148800612e98c001808234f5000aac801e08108c1000b60806602d0d400ae0800a1f0d3af8803408068e100087080140ed788009a0800c0702b02c801a059380000417af18004a080a427000f4c801808001fd01b05c803a55794000cc,
  0x335e440014080e81b000cd480160d9f5000180891219000060806604464c002a0821e93000540802a0803e2901c1dc80260800df3020020803a0805f9900369c801e08001eb04d85080800803d1b0003b0804008050fb00b190826c100002f2f919882f8080364f028e18800c0e4d50000801ac0000420800d1f06bffc802eb428e00054080cb1700013881a0080089f01bda881502d11a8008a156e3c0048080017f011d6480a808001e705e0b4802a080006508000b32b92b100040800581067a2880060d3dc4003c06822c004e08009f50159d880360804c2d00de84800c1a08d4003208071830002c0807c58a65800720aa4e3100000c801409098f1000044803001d024003406558c002453ae6400f2acbea8025c1b723000ae08030a9006534801408011ab006eec80d2855ed8002e6c2b74029c07389401c80c7abab000004800a1706700042237dbc004a,
  0x32db4000208000c1080013d0512c90274042ff0007a080020b4d4d6480c4085f5b500021c835c04621c000437f314006234b190002e08088a500aecc805a0800623004b60801408021c1005f3880100800061193c98801a0801613004a24801664acb80078028f38003e0fc434000408014cb0f132c808c0719a4000a05c478005408013d510a730806006b250002c0835f77000098802a1000097475384809408009351887cc806e08001fd080044300bb0100160800305052eb4801a03502000ac04b58800b6080039707e3d480dc08072d900e9dc82fc088334030c080102b0070fc80540801693005bc480280802fc308493c802a0815b800f0080269f005b3880360357e40002080115f00471880220802c090028bc8012084f3eb00027080480637800032080c491000304805a08003d7006328825e080005908000c73dffcd005208001df05f088801e0801ce101422c803801ee1400600800fd9009d9c801c,
  0x130a8802940800d4f063c9083060857b9f000324808004e13c000c099cc400129f7988001c0801ad501419080ae081193f0001748014081be15000d6c803c0802519003dac8036024bc80084038fe000ca08003970049ec80446b3bcc00040803c6b01be9480900803c71001e9c8006080317f07be7080380805e0700032080400801de102cfa0806e527eb4000408008f5026cc480c8a49b7c027c080098500436481840af29c00140800a93002d4c805208001f700ebe0801e25d97c00d2049380004208029a70132cc8026080093507d2f0809c0804db3001bb88120080490d02444881b601ae3c00780800aed069334808e07be4000141a7fc8003a051b940090080555100051c801413e70c001e08002932dc7a08010444a80001208015c106414c80180a12bc00060644a0005c080052f012638809a2bbc9c002608003a928be08800a02f34c003c,
  0x72e04000c189bc40002080116902a8a8803c242bf0001e9eebf40010958f14036cc78e1c001a08967db0000c8804645cedc00080de8a400340803e2f03366c8050081c07900114480a06046a4005a646d100020c18610008831a5e0018808007b5c84790804608076f1005c1c80620335c0005a0b856310000048018080141b0119bc806609a03b7000010804e0b92c400246fba1400167cfb00044a1a94b40042067518005609cd407000014800c379594002a080037100bad080901cd470000c080a72d002e18800c080028702db8080422749f4000a24ed1800320800a6700537480467524a8004a0802395011084804e15f338000458e9c0006c7ea2a80060048588001411150000360800cb300927480b208003555032508002a0cd540006374f20001018ed000204,
  0x849e830001cc800c019e44006c301b14002208003df089f4080380803805026a70800c0a50e47000008803401ca100018038e2000140803ee7000448804608010910225fc80a40a46fc028898edec0342080074bd8f01081e608000fb080010f013d6d000a08005db00c2108054080149f00247880960e51f4001a080094d349748800a0803541031f7480204b58cc0016080103d007db8800654feac000834b71c00160800029080003d0d4b2100d43b37980010084a5750004088002085a84001c08147650007d4803608005a700423080f885de000004081f26700013880120802cff0442ec8050080b75500097c804608009a9965ce8802a080232f02793c803c2cc6040006020fd000126bbd4c00360803ebf00a2c0809612f36c00140804a230002fc80520803bcb040458801e11c88c01320e29c80020082adf10000f8811e12791401feb960d00048080001f08003a11a1c61004e,
  0x8d294021c06d2b4000e08091d900f3d0800c0a7d38004208013f32a155c8012080023b080025704e7d100700800c7312f570819202f69400080657d40096080015d0ac2b0807008001df197cd0800208000c720cb0c80960842b750000e0814e02939401040c421c0202902e3800120800989ae171c80080800e5900326c805e06d4b80038080004f0ae6f8801e0804c5700685480040800b5713ae8c813e080002509a3f88032080091d001a2c80180807a2300065c806a080183704c1d0800235801c001e080ce51004910803c08152c90006888028080010100eb3880c8080035b004e58800c0800e4b303e8080300800f17001520818408016db02ec98832c080049d09d240827425663800180acf68001838ef38004804d14800020801cc9019264819c08000b305ce8c80260800aa9918560802e14e8840020054a4c001e0801ead02dcf88028080014b08008f500bce90012051f84010a08000df0103008006,
  0x877c800302770f80078081ee890000d8811008009550026a8839408005d104f1a080301b3d80001e08003a1008ed4800609d3c59000018800e01d8fc000c023a8c00340425dc002408004a3003aec802021cc94018a0800821610e00826a080280d0090b481b613704000300800233063c608002c2bdfc0066080431f03d730804808003d100b0008024080b70d009f38801c0532800006063e04007e0800329006018803e2b974400108886cc003e0800fb317eb20800c296a88004e0bb7ec004e080bbdb002770800a08116a100024c809602fbb0033035439000bc0b093e5000008804e0240f400184c4a04003008b34c00b20807d6300025880300800a97001f98801e0800bfb008f4c800e0804bbf00c230801208006cd1fef14805a086dc490000c880900736a8001c080004f07de80801a08981c002a06d678001c072fc001fe,
  0x8057b50259ec81ac0801867006ecc803a0388b000800800c910220d0808808003010174c0806ca75ae8000608021dd01a51480380800e9b010dfc8054080429d000d548042080195103bcc080466b31240284dbfd64021c0800f0b1fbb14802208005bf0181b08024067b7800060801f490398f4803608003f5204b1080860800b653e792c800a080040f2de19080fc45211800d2028a04001a0825ef1000c80807c08030fb00970880502547b80108675328012c080009d08000c704bf8100be1c0adc0048265ee4005c13d77c000c10a7a40058033ef4003c080b9f90005f480120cd848004801d508004e349eb4005a08004ff0ca878805c0800cbb00a4c0803008174ef0000a083240805fcf00047880880801c990016f8815e08013ff0affdc80224a1c48002408005cfa7094082782bc6f000120816c8700042480280803fbf00047480260801ddb00085080420453c4000a,
  0xce7bc00dc08005570320348090080041b04677c85f609e7ce100000881da0a951c002e0805323002cb8810483ffc000040820e610002e8803c080010f68b44080120fdf5c0032080163900a5c8801e74444c007802b19c0046080043f1cea8080128441040002080062b1bfd78803462493000206619700006026174001c080188f08e53c8060045fcc003c08001399e583c806001d5ec0048084ef73000054811608003f1014438800c0800125020ae0804208018430020fc8016080017f0ba9f0801e08021fb05229c800c04575c000608369b30004508168080178d0f11408036318e4c010a0800607175f4081a808003050051f0805c088c95d0000b8807c084f9d30000c0821c0826783000108802c0616900102056234002a28bf28000c0aaa400042080017501c7b4814208091c10020e8801ac7b0440016080ef930019c8810408005a7003d90802807c3800072,
  0x8032c900a1348098d8ebf40016080185506e9a0808408001510a9518800e09d94c00161d4b10003011415000e008a0d770000b0801208174eb00053c802a0cde68001611af24000628ed80000808cb08f000070802a0800b2300db4c80f07f696c01f208002dd01067880540800fbb0094f0800a0253bc006e08010c9005740803a0ef40c00908afeac00fe080049d00437083e4233fa800e4080011909e06080889e26b0003608020b1051b348080085da9100008c800a080afbb0002d0800808001a501e100805208023f90061bc8026081157f001af0802808003d70183c08048080116f3660f08002080009d08000c102f5dd00521e0b58009007795800780800761004488809c080033d104f4080b4080017f04f008802610c2a4001c08001c1038d248032204a9000482777e0000c0800a1f050c9880360e62dc00d604ff5000660800e6b018324800e726e980096,
  0x25c4400a20800043080042d0389a100504800002d57a5ac00a0800c2500af14806c080044517ab64806e08285e50002d880040806e0300021080140804e7900072880940866e210001e081205b0da00036080085955a63480d405347c00400f024c005c07fef4005a081dc890006e0808225bbc40620051b14011e0293a00026080008b0493b48052080137b026eb08012080cf79000ccc802a05227800420812b3b000384800804d6240024080013301f5bc8006582d70003602545c00122f2840004208cc45b00004c804207f028005815d9c8005c0802ce90247d080d80800b6500352080400cc5a00012080493700525c800208001cf048ef8801008000bf018c188072047e2c00360809aff00112882481b9a4802a00800aa9014a8881ea08001f300b034808c2ab1f4001e09310c5000010804005c7f0000605ad2c001850106c0060b4b27400cc,
  0x90124f000020802408008ad38eaf8801c40f9e0004e261f9c001e082869700052880300814707000558803e081cc790000dc80520800ae503ae78804403dcc0000ab598fc0090143e14001e081b9d7000090801a080fc4f001cfc803c08015f71606ac805208371d7000600813e68cbbc004e09a668010a021dc40484080007f080024101f4650014098f6c0028082d24500030c804e10273800661d3db4003280c3980030aa2fb80042080019920944c803a0800af304a910803e0816c03000494812a154ce000800802831005aa080300802fed01840080060800c61230e0c80580800053080070902bddd001a0bc090019e08002a178667482aa08184a900018080800801bd9000e8083184a6d10001e0889d1100001c800a080011508001df019b01002c13d368002a0be0b4011206d1d00024080d03d002aa8800c4ad570004e14292c002a04a760004e080038f0050648030,
  0x8052c3037e548042081523b0000f080784f9b6000de0a57b2100000c80440803c8903d93c803c04d33c00120800a7b608fc0807808093a70002b080ae0800c6d017164807618562800a40800d552100408010221820024c023508011401e8a004a008010733ec5a0804c080150b0207a8803c08003ad0057f080aa50251400044974e4004a14c0e00006080021d149884806408000c73455dc801a0814cf5000458800a0b90c4003624c7080002080d3430001cc80400c3cfc0032080045d0058d0811408024f503c578801808001df1666e88012c0f07c0082080275f0dee10806e080010707c51c804c052fa4027603a4100236080205106354481fe08003f100aef880280daa78002c0800c5f049540804819b3100016080904f0001ec8012080103d00c120809e1a625400460411a8007e15bd24000608027ef007710812e080038f04bd9c81a4081b5bd00013c81e6,
  0x8ae68008208021a100351c8104081afe70014d4801c080298f01f734802a08006471bc57080140bd02800de08028df01afec805a036508024a6806dc001808023e301b0cc809e0ed098003a0add54008a2c8a700072080377f007dc4807a538c28000a08000a308004e102fdcd42e4088ffe100007480be03c4e0002c0800359023d6880060803e2f0065e4804c244f14000e0a41f39000008804208491d100008c801c1000083025ac4807208001b71790b8802408035bf03f42080065ef5b400fe080269f002c788054082a9e9000290812402bc08001a0bacac00040a89cc00380a91b4001810899400a60800d030012c080aa08000ad06be7c80a0d05cb40386257260030008002590154a080120800557042b2c80881485e4001202caa8001202f6ac002a0ec3d0000cb88e58004e01b30c002a317cb80014080011b54d2a08046,
  0x885da700003080380bcec0002401d4e800221765d4009208001df0e4070800a0800071048774800c02e0ec0024acfb54000e0a340000480800107a77a9080a0856d70007e0800d8d231dec80cc3b9784039808002f9080044f0110b500d208010b10acce883e408006df050500800c080775d0032a88024080134f0717e080160800985473394801e08009c70c9978802008007b57ea4a880480a8c85b000008804c08118c9000c3080021a876c006c08005a71d75cc8016080015b016368804408003df13024080d0080010f080028701d0a100362ef1640030080153d0bb47c804e1b7788002408001bb5c1030801a080fe9300010480d0a9ae14014a080071f08007cf0025390042080950900c1a4818c080156b00210c81220dc6b800700800ddb005838800c0819eeb000510800e04a464010608000250cd488808408001c988d58082ba12ebfc004608000fb080011901ba8100080816e730002f0800c0819345000d48802a080004f1baf3c801e,
  0x434180034281ee0001215b274002a0639d800262add8400040756cc00780800059080015d12f3fd001802e3bc002060c82c000a08684050001e0804a080071323cfec8004080d5970008948212024be0011a51ae8c0346057a2001fa080028300859c80100831679000294805a8fd1f8000c08002d729988080060937a4003803a84c0012080013d08001850225210070080035f0b0100806e2676ac001008012df0a32b4808a08001eb07d2508068080c4d3000fe080a204b944001008616f900012c80300801c4f000c8480480800185015d7480180800dbd06dbe480180810a7b00015c80140800ab50d912c805a0800c0727251081e605fc7403a0d77e6400260801849017db88058080022308003b900b779006e05158400de0803b59000af0826a0801327057f7c805208000432621b8802ac87474000c1944cc0038082cd9100058c801c1803cc003c0456fc001e,
  0x80007f0800101035281001e01af1c005008f65f300004c802e75ca9801be7712ec04020818e450002a881604bec58003c0802add0189f0803c03a9c800200800823049a7880060810c5b0006a4802208022db07bd08801e0ae99c004425652c0064080275308373c802a080025f08002950156d90030549a08003e0a4f0c014e080038f02e2f080720871d5b00006c80380800a61af85e480a208000e52b3298804046cc68009c080034702c6a0802a38037c0014080fae7002b7c80280199a40056200b78004623d7bc007208063eb02197880063dbf24003e0800373004ab08028080015120a120838608385070002ec80c40800397007f8c80028bbfc800f40823f5d000660800e080684b009ab48018083e8850000a48078458cd401a408002930ae6ec807e08000e50221208124080003d05881880209a8c0800960826aeb0001ac81b453787c000c080007f24e3ac800866101c002a,
  0x80065b0ef13c806208211570014808006080015d1a7224838215f03000260800d8502d44c80400224dc005a08004c173c110803c5c653801343a3af000fa08002b3006864826a0800463065ec8807a2d1574001e08040a9017828800c0800097020f0080a008007db00bc40802645b75c008e08014e3024f48809008003ad028db880ae056cc40008080721100107c8036080009d08000ad5a6aa1003a380fc40006daac60001e0b0fc4003e08140750000c883f0d962b8001e8c90d402b8080235302522c8010058d7c0018080122b0012b480380887d1900008c8022080116f007938803008004d5896478807408512810001d08010080af4f0007508080034ab000ba31bc8c02460801357001bd0805408002a500bee8802208007734b26948006080281b07e468801a080206500ff64805e0807b37001b78803003e1a8002ad1280c0042080001f2f4090801e0800013351204800c02571c001e,
  0x98a07b00000c801a0800ceb38707080280800301185880805c10f55800a04e8148000c08d7411000030809c08024df045c1880121c9554001808002d708003130086ad001a09cdd00004315eb800440807e3500032080460809ce900bbbc81da09b3a000f00800061080006703900102cc080001fbf628880d00198180038144a580012083c74008e082a5a100055883380809ce3008ab8801e1513ac00063bbb2000400848e6f00006080145de06800060807ebb0132ac805e08013071105b080061bc8340026080587b013978801c0800b89016260801e08037a301a9dc80aa338c9000b20800a979859ec809202711801e408006fd264480819a05ad3c000c8d2c14000a1f5ae0000840b5b000225147f4000c26dda40038080341b04aac4805e3f5f880018b0ea58007e080074f10cdac801e08002570dc7a0806c08000fb0d6e18804409ed4000be,
  0xbc3b4000a08b735300003080060803a0300267c801e08002b3011808809008005cb25840880840803eb905b860800208017cb06ddb480160802d1d000990806008098b90004b08048388e60004808001df080026900bbb100120a9ddc300000c8008080006504130c803c38296c010613357800620803eff00a0dc803a08008151223a0800601b54c00301410fc000c08008f500965480060806e77010ef0805c0801951000bd88012080045da56c5c80640800a490068c480320307280046085aac004e15bd60000c0802b31076ae88078080015d1961588180139848002c08004c10590008028080010f08003d1011a91000e07912c00526412b000380800397007a80801c080006b03d908803808008a5518648824c080052f013cc082b20804d8d00135480f68ec85002ca0d3034002808cec4500002480121000035c1ea0880027a860c0010080080fad3184800c4db5fc001e0804bb503d770801408001bb03d6a88022,
  0x803437000ad080c44a6b680008090b9800100826c1b0000a880a80802b97002178801a0afaec001e0807c670002d8803c08032a7004820809608009fd2850f4800a0c306000240800dab01138880140a15d00006167aec001e039008006497fc20006808008bd286690812a1a289c02181316ec01863a2f800070080044305bc20801408005ab0084088034080085903e9d080080800eb969af00800a0801349009ccc8014080121d006a0480700a1f9b500000c802a08017f5002790804408004693454e8807e08018d700605c81fe0a677eb00001080e80802fb30882c0800e1bff04004c32d444008a0801bc50014e8809c08035a1062dc0804208007f70052bc8018080023909f7ec80362adc20001801989000204487f0005808000b307a1008074085ff75000218800c08190bb0014008040060a800038143ed000d20810817001a5485340814cc90002cc82fa081189d0002908036,
  0x271de0000608020c5000794801cc1cbe40054080bcb90001ec8044080be2700328c80e4080258d00064c80040800223080040f00933d001e080091d4328a0804e080db9100021c80660800833003cd88048750fd8002c08005f320bb708010080690100441080261c696c00c6022ee800e40804a2301c13081f0080102100ff308026083bc7b0000a48102019960046208025070024dc8070019b24000e0800175080018500f7a1002808000e3030e108048080110b03cb40801808013eb38a570807208001c9012414800c080026501dc7c803c6339cc0048262374009c080553902846480180db354001e08e638000808002f50800773005ca9003a3a8d8c002007ebbc003408014450014f480080d7c440012027d78009605ecdc00a208005a70070a88202080b8a500081c80f0acc4dc0144208044001447f21c001809c2ec001c9d0cec012e08030950007c0808202316c0296,
  0x82c76b0009d0803a080264b04ac04802a932958001212c834004428170400100800cf1013734800808001fd08007cd0077b50028083648b00008480240820467000114800201d470009008100b7001150805808000d3334a40803826f770002808002e3080034700558101082c19300020080467f0012d080e403497802221827440052080008b04d58080020801a03001ab48028080026b080037100dfed02f60f67c0001808000e3096250824a08021130083f480cc38435400260a6312900000880100801f67000d0880060809ef90045548038099c8f7000014805ebe524000600800223080051701608100540803ff1000978802608152330012ec806408017d502df0c80080800d552e0b1c80460802eb70886f880aa0802fdd002fbc8004025a04003205fdc800125a7844008a081a0ff00019084e608008ad001984808a6745100114080005906b3a880c405526000300801ca30075c080424c1fdc0066080910300bc708068,
  0x800b8900655880e00617f800285351b800f2131ce4012a080028d0738f0801a0854d40054a69cc400a60804be3018a688036080376100093c809c0800049080008b04a42500f8084a94b00007480640a089c010ab4e338016e080a83700124481326311180226080043f009b64800c030564004808032cb05d18c803208001252b63c08006080035b00427c800c35a9640006082513f0002908004b520d8006608dcb9d000054803002bd6400120824827000078803c080001f08000670ea9c1004a026d34006c080ebb10009f4821008019451ca674819008000e306bea480780802cb300821480480801d7d0112a4804408000c702b8048012080051504c49880280802c8700685882ea080f69b000c04821c745dfc007c19f1c4001e0801ac901ef488002265d54000a0802b7b0b0f40803c2ea478000e0801181010eec80464b4b60000e081cba700036480280b6d5401860a21c8002c,
  0x8002691f8e00804835141000180801855018440800408015bb01a5c880740802359004610804279ac5400360e15e001a808004270d1fd080982cbee0000402257800380341f8002408001c1009920825202008c018c480224006cb8c6ac015409fc46900000c8042270360009208048070006a480720801f9d004b0880040f44d000c00800e0942eeb0801e1b70740066080017f00b0e8803208013f31aa28c80760801f010208c881bcd7c100019eb9543400020802a890067c0801e080010f080025f01ce1d00120803e57023ce080220803e3300168c80200801139003c7c807c04be7c00840800665006d74802c082155d00010c80228df3c000600fbe80029c0c8f08002e08041ef031b848068080055d03980c813626c9d0014a288aa4005608065b90004d080360a4b1c00600821a7900074c804208000ad02794080d0080058101a52080600813fff0019e08114,
  0x802e0d0354cc80c003066c0054081e887000114802c081762f00014c807e080f80b0001588090026438017e0802875017d24800801bd0c00060c5d4000060800c2f2091ec807c08009e3027e7c802a0bf7480020080470f000ab8802805d078045e54ea5c01fc080017f092db480aa08008830216d080100812a990005d080620802717006d1c801c080032b00693c801408008a502fe54804e2c831000d2170c2c000a019f6800420800f25002c1c8054b44e6c0006080050b3ffa80800808018a714da90801e0806a8d0015348052080229d0294908030081c7ef000090804208001f300ec4c802a81535800300800c3100427881a003165800fa04b2ac03e608001fd325d38813c08063f5001380805408000e3028308801e086ad0f00006c80200806dc30003bc8028331b5400801808a4000a361a88003c08002a5076f80806e1af45c0058478e8400620850100018,
  0x8092bf0003fc802a080079fa44b40800808002dd0073f080700800167071c7080560367e4002e08167390003a880180803ec300c34880c01a3da80108aa5f98039c08004191156b082e8080008b067500800602c2d4000c0821211000744803cd28dcc0014050ec4003c01abe4001e0e42c80034080c4b7009ae080140800a9f003f08800610369c008e0ad7f000140791f800160d28dc006c10003fb006234800e097598002e3ab90c005a0827883000078805002bfe800a8722398009608003a1024b2480fc09bcbc00dea9ea8801dedbd47c011c0805d0b002edc80ee01aa48005608002e70785e4800608018d7006e60803c4bd8e803760800a75005fdc801808005e701a4fc80922cb7a800040877e0001808013f300b970c0140344c8002a049a5c009422a36400141f1fb4007c080010708001d300fe1d003c,
  0x761ec00220800277011bb0815c05a6d801c8027eb80002080c6130034e48022081e3ad00024080800803191030f4080520304d400b0100d9c00229038e800144ae6300022084f241000114802a0940980002080401b016b64805a080085317810080100bfee000d40801543003368803a08212db0008c4801808000b301b45c809878ad540030080005908000a74270dd058215aa00028233364c0022080febd000948800208237f700015480307e87d40018460fc400d008001b107bd2c802a058b3000a25619b40044080277702072c80580803635021534801408005ab00355c8016807de0007e081aeab0002f48054082ae6f00024c802608001f332f5f080165e91dc00080948a40016081260d000978804404c180001c0800a6f47fe08800c02dff0001e0ea204004808003a103828c80620803e090028a0801602148c001e08001510800161011bf90012,
  0x8002c5009a8c8002080642b000be0800a080013301055480327cdb48003403a8c000080c08f00004d795f800420ecd9c0078080f40300012c80de18f558009c9d2b40008c1a56d80018cc76b8001c071340008c0a90d8001808006f7002c4880060804de10009ec806c0801a6b003dc480106cca44003002e38c0020209714005e080042d2dd06880b0080601100375880060805e0d005ce480780804045002b3480e402c7dc02ac1f9574037208012470050a880be0800af100749480065e96b0005c0a69d8003a108bdc002a162c30001208003b33b2e3c800c0f165c00260427e80004080023900666080a85082300020baa57000b88cdae00018a4955000240230e800320800655007a14800a080002508000c70ee77100188ed88002960991ac00360802eb103fcf8800c08002650e1190801e,
  0x80303b00fe248004088fed9000054800e08037d5006a88809c64aa40000a080169300441c80d807bf0c006e3c19a0003608017e105c2b480d0203724002479a12400381131ec006a08003a118b2f8817608251210005fc81de05fca0015e0ac2ac0066083e2c300015880d2080195b00223481540800a211f5ad4802608811df000040804e08006653dad74802213bba000380ba8b00046828714001e08035d5002238801e14580c0030b1fda4000c28aab4024c0307d4002a0800ceb00f52880020223fc009c08e664d00001c806007b9f40024100003b080004f1e4025001803f8ec001808090070002cc800408018c104929c802408030a30116c4810a08003df023080800a084892900009c804e080006b029970801203e01c007a3ba1e801380804d1b001328815c0390b00214080f8ab004458807e0743c400122ad908046a0809d150016fc8028,
  0x5ea2740132080074b005028802c51bf60003a0800755006354801a0802ba5004168807208009a9004c0c8046026f2800f80e9c78004608004a900e8bc8068080185501670c801c680874011408000c108003ad032ebd0132623b3804c407b130002e0817ba30000b4805c15c3ec00060805d3d001c90801e0804603023e6c80ea08cb0d100004080a208cbb87000044801e080dc310005c0801e083d3f7000524804602827800060d767c000e68a670004e08012cd0011d4803a08040b7042cc0801e1e00b4000c080085901d6c4807e08023bf0059d081d009ee900006080067f02483c8082080007f2a2f408066c5c5740054080031d1896cc806008073df004c2c82241794ec02c2080094f019bc0812846fa50014e080260b004e5480120801f39000bd0805a08002f58459c4802408000e90a728c800616a028008c03cf10001c0800b650601c88020080224f118aa8805408de943000010802a,
  0x8058f900f114801834f6ec007a080a8d700130083a8078cd000460800287210ad48020080286700349c80301e0c94024c05446c010802b1a4005a9e28b8003a080049352173c80720c717000600800d870022b0800208005f300f3948064671bbc000208003a95fe840806a08010a3002544800c080032b3d77fc80480800aed00183c8054080d235000114800c080aefd0003848018094c4e300000c807808207e90000fc806e08051df0006988012080159b004454808e084e3af00004880fe0e118400a6080ec6f00018080bc029168033a031c44001e080016f01bd0880383000c8009a06bacc00fc01eb7c0066936ff00026080156b000ab4802a40ef10005a0801a1700b1c4806a08000b31ce6d880680a3fb8015001a34800cc10fe400052c95994001808b415d0000848006023a60001a08005c9023dd480045989d400e673b41800be,
  0x800185078a0880180571c8001e08019db002a84825812003c00740800b470174dc84ea0cb9700134a540d800520809b17004f5c800639238800603908e8001e08003cb0079ec80260811bf10008b080240800fa3038d28803408000c108004810259e10044295d78002a08051cb000a64805a32aaf0000a0800f07002724800c0800139067d4c80567af7f80090080045500ab988058080025708002bd020419000e080011b08001af00f28500d6080e6f30002a0810e8c019c01b821275c00a008c591b0000248138080176300111c820c080985100167c801e100005921ddf0804c32b068005c08010e7049b8080f0080102501c960802a678d0c003c080365900064c809a084f903000360800c080095f0bd588801408000430477208094083a187000318820c080110b001ee08046bcaa1400088e9694003408001af465dbc8056080286100e1d08196080029500cda480127d0b20004e08000ad02dd5c802608018370011c8800a,
  0x818a490000ec826208002bdd9416080e0111d60009420f05800120fb75400ba080032b377be08132084f78d00003c803e0829719000080806415fbe8001a59661400a00802a2f00153c807e01bc18008c1bf9b00004080004908005a7044c89000c081ba7f0000f080660806ff100144c806008009ad01de14801a070db0008a52b884000602cb900010080f1fd00117080e6081057f001754803c0918ed100001c81680544cc038a04b758002a08311cf000074806a08044510078c0800608009fd0017c480740800ce30096dc8016188820008a083c8b700003c8078080048b27c054806c0800dc702b0a4809208006a102c96080120e7c2c001207b4a8000c0ac9c00078082fdf10002b080164a5a1c0044080062b08a98c805a08ecb800be0803e2f00e094805a0801843006618801e0800eb100156c80660c2c70001e0800581005904803608000e902fef880483a03680018,
  0x8115d900083c80f6080030504475080a287506c001003908400061605c00006080cfc50022ec803c0807e29006cfc801205d5b80014080834100e870802a0805539012c148076080065b017850803e080563902b994800401bd4400300bf9f40012291fa80156080de7d007824818c0800a851bc4ec827008002a501929c812802d29c03e41bf7f40010092b4400ae0a02f0002408005b3a2154880081584580004d2a7700002080006708001f716351d0006080017f020f80805a08011a10d681c800c9748e4006a08001010b3820802426e63800323c7cf4003c1e396400420804b77004a3880480807a23008378803a4468bc002c082313d00014c80400340ec001a08007e1003938800a6a8aa4000644b218001208568870001ec80560802fab00194880180802d71000d58809a08000f118ddf4805a080003d08001af170ee10044080e375000a78805a080314500080c8120,
  0x33fcdc00d80800cb5184acc804c080101f2ed7cc80d20b3cb8000c083b7530000c08096080114526261481220327b001f208001a3080023900ce55001c080291100057c8014080a3e700e65c8004bbce3c003008695510000b4801e0316c80048080268100c3a88042041f34000c080073702ff1c80480b0afc001a07937801260800c83023cec83ea080be7f00488880a0452ad800900800455003bb880ea07baa400260803d73001bf8807c08023b1000de08030166e0000141ae268001006e298001a08098f500749c800408002c5067ddc800608012fd0326108030066ed0004e08001b1018a74803208000df08002830109f100960800f29007d8c8018080b8b700046c803008005fb032fbc804284f190022008282f700009083200512f0003a1f07ac000214537800520802dc700267c80aa082bd6b0003e080cc08011470025e8805a07bf44004221415001b64596f40084,
  0x8f92400ba0fd0900018080181d082900802e080d6ed007a04803c08011a503a974800e0818b1d000770801e089d4a500005c803a0800dc9042ae0804408053f3007108804008078bf0004f8802a0800e57003864800e5600a800720ccf34004c8a0144000e0a0b1d50000108046d4b53c001a0904a2f000010800c08001850718b880720f775c00460801dc50034c8829a13329c0032168050005a0e1a3c001208072cb00c748802e983ed4001e08000b508000fb0f630100367e11f4039c07106402b80c71c4000e05e2500030543850001808008230b7f40801808f7d0000612c6ac000608009430f4df8802aa846dc002403fdc400105950d4007456fb6c00160800071080018503d039009608257b30009848050080fc73003c7480a21344880018558608002a0802033083a0480220800cfb00b430801a0803a7900157c805a0217780012,
  0x80085305894c801616d1a8000808003b9005878807808003711054888046146ea4002a0805c7d007ab8809c080230b0249f080720a7034021c080049d03a254821c0801f39007104800e0806053003440805a07798c002408014210015bc8082080047fd56540803c08019490334f8806c27261000300fa050008c1b6ae800480800cbb028b58801e089e60500005c80240800593062054805e085ba8010a08023c5001b14806601c3b8001c080349d07fe30800e08027b901849c802ad1c560001203425c0076131af0001402b4a80034107400009c13f638009612f3b400860f6a30003a0800017317a54844008010a3070dfc82f2081235b00199880b401b2d000141ad7a8003a087450300003c80260eeb08000c289d30001e649934003c0802f57000c1c801c0800d2b291714808c5f237c000a13f188000217c3840048,
  0x1aced000d6081069f0001d48038080dda100260c80dc080e32700047480b60310d0000a15cd4400440800b2912dcfc80480860ceb00007c8030081432100193c801e03d1f8002a0800c890d1b04816814ffa4012a0800095080016110e2d1001208007db07299c808606cbe0060c2d2648002808001f30102488002080354106e23c8010bc2fa4003c0800bcb003fb480a208210710004388048080137b01351880600b14c8006608002cf45ee44800c080027700a1c480020c1d60005e0800e8f003c548014084004000c084b3f50002e4800a01e870006208198d300131c80100805cf90004448012080074b0041b8805a08024fb00c8948056028cb8002e0821ab500018c818c0b16840066108a6800f6692b2c0024020e8c00620812cdf0000d08006080320900497c80a603193800440800b3f78d81080121381ac0036080002537f6008064080bb09000228805a0c5a9c0008,
  0x6b37800162f5e3c003008008a5002cc4809808049970016cc8078080429d000f04804e0226a0009420d678007a08033fd086f74801e0548a8001c0913a3b000030800230e29c001217c1380004080ab0d0002a08002c399440082080b3ed000e58800e080c119000b8480365a0d100048118d00000a0801a4d0d5d14801208114d30001088032080521b001ebc8082080b7d300282080ec0800ef9007c4882f4593fe0006c0800b03006cc881180801f7b0016c8844c08005f3377c00817e975f84003c08009072271b48006080006d06f1808008083fb77000070802e0d7cc4000e08039ef054388800a0802bcd00078c800608000e308003ad01bb2900141ca2d000460a8fe4002c04846c002a02fa58003a080186702ab648072080010f1589a080080800083024ef0803c3d5158001e02c81c00286ab9cc006c07d1fc00480e1b0400180885ed700006c8092,
  0x355c5c000818cff4001208004b1bd3db8805a0801af300446c80106d2d14001401c1e400d20801069001e5881da01b1c40064085bb7300009c802c0805bfd000d1c80d86a38f400480800623cc48048544082027500053480480802ee700459c800e0800397004460800a0824f400cc1928040020080006108000bf05e4d500661638f8003408007270285c080740800b15001c4880400800071197cb8801e080036d00e604803608016ed024ed0802408d328f000018803c08018eb09dd10809c0875ccb0000788156450bac002a080010d08005b300fcd90042a1430c0014411af400041aea7c00303b78dc000223d9a000604c23e00066080a5dd00037c803c080258d0052b4804208145c90021888004100008b0f027080140ae7ab3000008800a08060bb00048c81823c3b300178044d6003120818a430007448192073d280008a83298005470b9a0009018000251c9840800c,
  0x116df000420805c0501947c806054e4b4000e050170005208200b10000b480320227180054d92da0004208013c30e5f9c803c01db64000a0855f6d0002d08008081345d000340800625a114001808005db0987a480ae0d05580028080782b0002888008080013d05fb1880120819585000134804c0827b330003e480504a375c04de377c10035ad26b64005c08007d3003a84803c0804cf1003d54800c080aceb000874802e248b68007a08009eb921cc480120800943005740802408002390800265009bf9005a196cb400360802485063d48807c70ffe000260c277c00582aa1f4000c0821f4002c8f7df400400589ec00241c0c74001e08dfa0500003080a408010e70012688040042d68002a08000bf080055d022195006c,
]

theorem S0 : RSFrame.seg 52065216000000 52065216997372 0x410400000110500114410114104414414510014514514114514415515505154515555014514554514544515555541554515555554515155155555545545554555555514555555555555155545555555555555555555555155555555555555555555555555555515555555555555555555555555555555545155555555555555555555555555555555555555555555555545555555555155555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555545555555555555555555555545555555555555555554555555155555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065215991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52065216000000 52065217000000 52065216997372 0x410400000110500114410114104414414510014514514114514415515505154515555014514554514544515555541554515555554515155155555545545554555555514555555555555155545555555555555555555555155555555555555555555555555555515555555555555555555555555555555545155555555555555555555555555555555555555555555555545555555555155555555555555555555555545555555555555555555555555555545555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555545555555555555555555555545555555555555555554555555155555555555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065216 * 1000000 ≤ n → n < 52065217 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065216000000 52065215991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065216 <= b) (hhi : b < 52065217) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065216 52065217 RSData.cov b hb hlo hhi
