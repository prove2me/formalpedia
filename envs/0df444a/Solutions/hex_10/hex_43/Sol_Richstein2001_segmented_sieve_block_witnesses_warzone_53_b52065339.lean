-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065339
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:26.210522+00:00
-- url     : https://prove2.me/submissions/f38a4b04-a01d-4c6a-84c0-968ce4450693

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065339. Every even n in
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
  0x80370306a1e881d610aaec01660802f09052b9081100a395eb00001081985d8b6001f6034974015008095b1000e4c80261479e8000a081bdf100096c801808343f3000084806208003a93cbe00802208004a31cedec8054086ace10000e4802408031d505808c803611cbe0003e08127f700017c8018080aac500038c807c0800565155f94801401d8b4002402b1bc00882aa314015e0800a6710798081a20801f8504128c828447332404c009a433d00000c803c7def44002a02c8080018342f7800140d56700004033618000e0800a9700bd64800c3fed44001808000df0869b4805a168df00006080259f0fb15c8022080629b00c7208032420494000408038ff051b64806e08001c901dc38802a08006fb00254c8006149858002222863c0006081abe5000168804806a938003c080118300a620803c0800fb300e3b88030071c28003c06e190162c,
  0x805d8800240800aab0245a08060080095906582080321234f4007608011a50016b080060811f63000264806637ffc80030303e58007a08020ab007634830625728800180802e07000638809c996ef0007c20bab8000c0802351000d208026395174002a0800f4f033040801e080263500ec2c80640263f4003008090b9001fec8018080223109d5cc803239d828000a0800251049644803c0801517006b048048080876b00026480b4080134f378204809631c3f803960467c4017a080026b00c19880c00800529ae24a880140828f630004308016080ebb10019d4815e32117800646bf2e000240801edd195e88807a08000f10119bc806a035550000e3605fc00060800e9543cf28804809f5d80054093c5250000108006080075502eacc805e136ff80024080051556b2608018070470001e0a03c3b00000c800e080259d00dd088024040f90008a040edc00ca,
  0x8255050002dc802408003e5470acc80205b71a4001cd09224000208388ed0000808058080163d1e357080120803cc700456c801808003a9013f5c802601de7000340805c290199c880020880ac0006080033d13cec8804e0801e2500b53c80220800bfb002fb8803008003470c5f588072080253d000f6c80262768c8044a0a26e59000014800c0988ea500001c80280801b25005544802a099558001205013c00240801b91172a94802c0852f250000ec8016024d980054080081500bca080420266f40044080010121fc74803a080023b3f15608018056550001e080009d08000c50827dd407e08011d100bb088186082a74300012c8126080045d004020818208b5c4000c080049308caa4806c080d01f00701c8012082040d000ae8800c0e6410002808004a904c4a0808ac0675c0002080122300b8d8803610108400b405dd4c016e0804601009cb8806608003f503f3c4824c08047870106e48036c04fa800d0,
  0x555ac00100800bb71234bc801a01c520007c09acabf0000188036a5ffcc016a08f7d830000288252358604000a0800a750091b080506d5610005a08034e100188c801808008ad061b8c805208037a9050d4880180800a9f00694880320819b9d0000c48028080076d0046d484ce02f71800c8080003b05ea68802e5bf4dc0014080067f0444bc801808011451b16fc80360802c69000598802408028db000ad0801008010870089d0802a08726bb00005480420816f510003a880ae080045d1c23b4804e026520001214da44002c01e484001036e6ac001406fba400240801e070e9d74804005e6bc002c02f5dc00700811eab00063c803002829c00602f052c002432f034002c08018430040348444081959d00008c859a08003fb28b6a08046159774008a090000001e01d7fc00140800a9f393acc802e0f84c000020287bc003a08017b901c0f88042,
  0x80037117d2e0800a0800e8f0ee074804e021390001e08001d3132a2c802601c53801b0080100f0052a883a20de38c031e0ab1280040083134b00037880020214f401f808002cf0219ec80160816ed90002588030263778001e080029300bc048006383340004224219c00200d0dfc00940800427008ebc801208065e300a830800208568430001f4802208cd6af0000488036275d9c00420800aeda4b518803c1b630000240255a8004408001a3008b30807208091ed0009dc80e208172810001988180a47138022408038e1006040801c08001854afd488056120ba4000437794c000646d5c8001e1ccdf4002c0801f0d18706c80180801357037634803a0804c4b00fff080721ffd7c003608000892a78c08054222b2800aa9e9ccc03fa080001f26a930805c3bae780052081421f0002dc8042080c3bf0020d080840800293018e28800808041ab040df88012,
  0x9002240028d3dc1c042e0c4340022c080013d1a1978821208062ad00af54800cc9b0bc00367011400010080d7570001e0807242393c0030081db6f0005f48030080bed9003bc4800c0801f9900b9f4805608c8a800481d454800b20c8a6c002003b70400760800305022188801a0ee844005422978400240800af31d2d0c802e080010f01b0a8800201b23c000a26a300002adaeeb4000e080f599001ab080360896e8700004c80460880eff0000d880a208053e900a19487bc080642b01427480ae0800335602580800608001a5008694800801e134000c0662bc00640807eb901596c800e0d1ff80054080045d0aed40807808010fd103550801c490ea8000e0ecd8c004008024cb000b348020081c763000104801e0803e0f03f98080480802dc50272f080301ccaf0005208008ef0019a4803e0800cbb00b4d0803c8e07f8002e080092fcfe34c803e,
  0x80002b1eb4f0842c613188001808708710001388074081c7350002e08060203360000602275400160f0cd8007a6ebf3c01509808dc000a080014b0b34c0801830cf9000b4080059f0222a8803c90f7b000a40801eef002728803c080013d00ba10802a1238ec005208029ed0565c880a2084f9630001d4800808000ef06496c80ca08039230224d085ee04f44c003208005d50b10b0800a06945c00080800b9900ff6480305bbed4001608231b5000d2080d2080002506813c803e080ed790005808046088cbc005a0800cc762c04080080c8f50002808005bf006ea0823056888000b20801bf70173c4800eb026000060024440000653150c006a964920004e080100f010f44805091208c00161d60280068080008308002f9047b1900ba0801a230009c4801608019790068588060080c1cd000768800608054fd0098f480860301f000167332b4014c,
  0x8074e1004378803a080156700cabc821208002ab3929c082820a40e400460800511007f50808404d59800320bcf3c0006080217d000a78802808174c50001688044080030501ab608174081542b000398833cad38000090251fe0000c080037703620880541c6660002e08016bd0064a480180e1c54001e3c2b08000c0800b2d184d40804842ff3000a8080206901176082e209fd36b00000c815608032b70042908030080292109987080683e53c0002405333800060804ded000454804229088800125a67f40046282b88025808089510001f881ce1ffc5c002601a2a000420807ca300025c80880392c4004a3a56c80012090e6a300002c80700803cd1010614801e0800c110151c8800e0c885f7000004801e02426000220800239080035901b6cd009841e3cc002808e7f4003808006fd057f948012034b080018d7d058002408016550059508160,
  0x800175012a70800c218938003a349374000808288d300047c80700802d9d08495480186c851400420804d6b020b2080680808c890003d086b4080142f03b3a8801c1c23300020080014ba85b10802a08006bb2ec5448058080015d1713e480367e744000240854c19000078800e074404003c01c7d400580800d2b01e894808a362d60001e080041931158c8050b51bfc000a02e95000120822325000144802a082c22b00007880029f346c00a008000f108002f905cd8500a8080007f6d4afc800e1d03c800940804553002d60806e06e554004c080006508001190710050528020f04036c0801ab10008dc8056b51dc8003608033f101619c800a9016f8008608491170003ec800c1d3b0c0018052694004e080014b014f08800a28f9bc001a080011505e720802a169edc0004080092533783c800e08009d9003c388022026ea4001e08bf9800bc080275f02fd50800c,
  0x800a2101fa2481aa081e9df000878800408e54ef000030803808008cb0025c080820e0ae400320801e01019cd880f41f82d000b0c18970028c0441d8004e08015c500117c81800841a290001bc80324e2ab8002408204850008508054080e71f007268803008051f7000848801c0833367000330835601b50c0088032bbc005c080114700116c8072084c59700035880040801837060150801a080553d00047c8042080035b035f48800a03aa34000c3f26dc00020800dc7007fb8800a2a92dc01160800397cebd08805808221bd00025880da080d67b0019fc80040804c7f0248f4804808018d700a67480da082678300023882d00688e801f203b63c00041b5de400360803b39000540801ad16c84002e8bcef00054c475c80054080b215000c6080cc08006a1003b28814c080045d0048508036b852140084082983f000064803a0b28d80024100500000608008ddab16d48032,
  0x7075c019628b7b00320080017b06131080789300e0002804a4f000aa08004ff00caac80180229640004019b24000608023f9001b1880180cbb68000c19527000e01f8070027a23507400da041528007208008150085c48018578cb4008e08003970063d88012047a84001e05ba88001401d4500018081620002832cf10007808001370800727017d61008c01f1d800164fcb9c004e0a6080001e041934000c080023301c71c801a69804802bc0800b11017e8081e2080602f00029c80841b09d400c4080177b005c1c80e008140fb00088c803c02554c007e08010910b9de8808e0804115015b4c801a080074b0278d880fc0801615008110803a080404500f45c800c080008b01f11c808a059910003c01ad78000208024fb00751c801608573e5000138804e080f8c90039e4800c080005315e73c8006081e88000e,
  0x80170f000a50801e08003e501377c800e05406800060c24d4000c0801c4f072aac800c08025cf00667c801e0800c9d0074c080180800a1f4a983080400819ab7000090816a0813aad00368c8030082fba50001648094160224001817f06400560800fb51f5068c0120800d7911235480a2799a5001480801b830a3620833808015c5086710824a1ff80c002008173ed0014b4800c080017f0d669c8016080013970fde880620261ac001e04b3c800c40800377325cb0804208001af080035b02e1dd00a41a0794004002c46c002a0c22b0000e094e14000a048600003cd50d980014080015b18b660802808024df058fb08006a5e85c006c08004eb37cf74801a0550a8007e02bea4008a04a8280064c953a000240800f07000ee8804802e24800e6a84c9c015c093ed400340a21d4001808003c704ae1480800801855002324802a53648800ae,
  0x35b30007205b49c00de09c1bb100001080100298b0005001b710000a09f45c0012080012504dcb8801808019491185a8804e08036050043bc80200800989027154803408005a703660c82a80810be5000e8c823404ddec000a0945a8003c08001c1117a2080060591fc005047cc840024099a3400b408002e70058fc80040800d21016ee480120802cad001cf88030080040f042f188008080bac10004e880d63c708c002a08276df0005888038614428001e0801cf306dd6c803c08013670a501480700803b5f000e048078322a34005c411934009a082850d0000d8802c0802ce1006290800607fad40010081ca5100024c803c146f1c00427b5778003c08119050002d080f008033f1000c3082d808257f5000340813c080017b01d928807e16e93c003608310df00072080e40800737025128801e087600900009c826a0e84b80020080029301b728801608001510622a48006,
  0x8008db14b38c807a03ae5003c0263c5000060801ad501b8b4802215ab0000b4080028307129880060800035080038b042aa5006608023950432c08008131a5003d2599954011208000ef080047f013e7900742cbc00002e08013ed06003c8056080c635006428801208000c50b1164802e08001f38b4bf880561f32a40012025048001608000f1017afc8012080020903bf588060019ab80018080c1190005b8800208005171a85748022080018500a3e0803c2962f8009e0579dc022604752002a80812deb000dd0809c08001df08004bd01ebf90070080317307e1f8802c025e20006a080032b0196a4806608002f52264408038080025f02a2308052b0877c0296bacb8000580801e8f001d10803093b4f0001e081801100251480925226100004080b7f5000288803c2978d0006e081e70100056c800c08036af0008fc8012035398003c06620001d83e2a10013a05e5640036,
  0x2489c40012024e28005c08019db0a868080700800259008d6080140800ec3067808803a21f864000608114f50017b880c00be1b801f808003e537afb880682d5218002e080052f1125cc80f8080c5c30001c4801c0808f2d004074831e0803c35005da8807a7f2f7400161df298001408fcb0b0000108058216600007a0800f6b05c3d480a2082b87d000088803a0feff4008c26386c00780733dc001608005f3013860801a082f593000064803a05f718004a080038b0ac3f4800c3ef1140040080057767bb04803208059b30052d8800a08058ab0006e4802c194ecc0024080669b001cf4843c080b8930003548096a27b30003cd89df800022a881c00720807edf005c9080cc08003d1018d78801c0802b99000d20800e0800b150074ec8058226374000608a6ed9000018801e08002b30358748002763928001e080c8530004c4801c0818fdf001794807e14c898008a,
  0x8129310004d0802855cc200002080800f0023fc82880800a31026134815a08039af000f18801a080503f02269480120809af30018408052080149902bb3c806e08500ed0003408004055a8800ba0196ec001a05acd00018c66aa000460843f510000fc8012080002b08002e32194b1000208037f300cba480225090e8000cca37d0002a1468a400785ef0bc00b0083c5bd0000a4809a188928003c0801a7d00210080fc080020903aed88306080055d0034ec8006080691701a19080080800a9f0100a0802a08000e51fbde48042080033751ba0880184d3b5804c816dbe800c0080063d05d098801828388800100800511008ef8801e81243c002c146d940040080b8c10088448002080042d01d9208004080026b055c98801808093b30038e8800c3b10f000549c5f280056623e64012c08003d164164481c20918200082045894004a0f3358000a080099b003924806c,
  0x61e78008008015f70395f8847e080043f0094d48018080002b0800101131cad0030080ee21000234800603c6c0003608385a30006fc80f2080011b021550806008001e7556a9080b408033cb0011f881dea0e84c01407a575c004c019ac4000e0801093003d88803408145070000f081026c153c003260e96800ae080041b004b2c800c0813481000614802e174198008c08004cf0164e0825207b454007c01f7f400540808e630003cc809cc48384002a057b70003608001252bc29c80aa0801e3d002d70814808028db027480813208003050162e48050080151f00a82c806a2f845800320826c1b0003648042080139f0224c0801edc0b04005812969c007a8b74a00258080013300ff50800a08013430012848008087b5710000c4800c080085d07bcdc801608002ab022ff880300443b8005a0697bc006c080259d001164802a9862c8008c670250024c08021c10908d88054,
  0x800c0b0089f4802008002e300b6fc808210000359eef50819e55c0d402000804067000f6480dc080006d08000890726b501e808077ef011464802e302790005622791400de158338000607aedc000a033288005001b038001e0574dc0006080433904d6e080400801aa70019208018080228501a2b0802a0826f210000fc8294180e04006008005ab0f7a1c800c02f694003265da28000c0f5c60005a0261d4001e08039e5000b308090080245f001430808803168005f611bb74004e08150b50008d8800a088648b0000248018147204001e03c6a80050053a58003c0801aff041920801e0b431c01b6080074b03590881200837ea30001888090082eebf0005a880480807cdb0026088004080062b0114c080240800185011358801a0e7cd40094092cf4f00000c802a080175d021a9880324e4e2c007008006a1050964806e0800e210011988016081ac1d00054c8012,
  0x43770000803cfa000343c25c80062310ed4009a59d00000180800a490c1cb0802405df780018080005304cd58802c01d300003c172ce8000a0306cc000613c938001808032a7000dc8802a09050400620802c41000b60811a080fe1d0022cc806a0807087000d98803e40628c000a08005fb003738801a0dca6c030c032d44042077224400365abe100034086e093000078810e04ac7c0020376ce400e2164da8000204d954014a304030000cd2b828003a081f5c1000fb4800e05a6e8001c70893000083d5b80001c080157f001ff880140800a7f06cee08022301e6c00f008009d900a6ec802402693400481bcdbc004e080aeb9001b78804208003cb043ca4801235e3e0004e090a65700003c805a0f2a30001e036b6400c2114c1000ba5297d40034,
  0x802b31004284800e03c77000100801319010dd080d80800d3f4ee580806e08000e3048f448054085c92900002c8018080035b0542ec802a08082cf0001b8800408a74d7000030803621336c004ad55bd0017208009050121d48594349b6c01c2080028715e0a0802a2cdccc00740bec04000c08af93f00008c803c27419c001e234128000430f3f0001408003ad00e0088004085f09500006080ea09ef6400389951dc0010080187f003b1c801415911c00300806c9101b16c8028aeef7c00740804f6300704c807e0805ea501eb8080fa02f3340038080635f002d8c804003fcfc0006080100303c69080200829a3d0002f0801228e164003ab2d4d8003e3a01ec0040282bdc03080849f7b0001f48348080144d000d0c8070080b21300b24480420805d410220088038021dd800d608000fb161904814cd0a3a4002a0803ff1000770805a0800dcd00110c8046,
  0x8009c7044328803e08001a534a134800a081b34700034880bc051d900042080a7b9000d64812a0803a5100379881b80803e77000448803c080013d17ecf08016085104001208028bb00afe080b428c5480048191e98001441cb40001222481c001e0800a93448be080fc269ac8001c080006d1c1a3080300804de101671080140800493030f98801c0803413026130800608000c50668c480b408cbec0006030930000e07f61c00be08273430001f8803c045ea0000e08023ef00877c800a0801885005fd0801a0925ac00120807c69017c1880a6080097100897c8092221788018401a82003e008018a7000ee0837620f01c005c076934005808007cf180114804408014752e86d48010080093500479480120818757000480807a080015b185fd480608997ac00300807b1d0005bc803608008c3005300801c080062b1e859880440fd3c00004080769f005c2880380226a8002e,
  0x27e12800f0033d48004c0800a9900306080120800dff01a88c802a080004f1bdf38805a08553cd000234804a0d5ee0016808010af0f27d0802e03866400060f9ee80054080208900318080300803c4f0008a080f80801127002990802879d2e000360ffbac007e04d8c8004a0802ba907efdc81b4080007f060b9481a608018b3000dd08198080002584d000806c3363880040b397480012080026b080031300ea9d0002020d80004808a1f0000a08007db32961c80141e692c002e01c638000e087374d00005c80768863b000788a0ba0003c07cf98001e12165c001e41bdd0008a080a4ed00db2480f008029470005648014125f0c0016080061f0294a88024082d4ff00012080380800bcf0915d080b40800101050a38810e080098530733c8150080004704789c82da0ae948004808075250003788042024f9c0096256f68007808040db0024d88078,
  0x800ffd00ef50816c080076d006af880c8616a0803725e126c019c09c95400300802eb100648c803c1f8c54002a225cc0002010c280003c0800ad9001bc880420879ea3000104800419a5740006080046906c750807a08001f3080096b007e4d002a080c2bd0058b8800a080337f001d94800e01cd9801ce08082250015048120084f8890000d4800410b6b4003c0801e2f003abc801215cc7800441674b000660df96c001c30306c00601e4a7c006c05afe402c6177418000a0804dcf0014f4837808001a500b70c80200d5bfc000c08001b1080062f010515002e08154510017708026adaadc001e0808803000548806a034e240078080401b05e44c803818b0b400160a04b800da03703c0058b6c694000608eff9b000018804408011d100b830807e0802c57079bdc81500caaa400d81f89ac012608002ab01608880d208002a12019dc80ae,
  0x807fb5005640804e100001f5d57e480480801c130185c4805c0bdd93f000004800a04e258001e03471c00c05e3ac4032409985d700000c801808004cf0424a480260802fed00c788800c19afb0005a084abd500007c800c09bbd3500001c8010080011b01e30c801e13cc98008c0800829001bd0800ac1c79400901000013b6a75c807e0800851009240801e0800f530066e4802003e78c004e027e48000a0363e4003c080103d2dc24c800e1d9d8000a8085ed27000290814a08009712222548094042cfc01e8493c1c0006063388003a01cd64006602cb98008624be3c007834bc2c01300806a9300078c807a0800a7f0016d8816e0800b510065a480c608044170255a0802a28bc5c0058080075500bc948032100b680298045798005a0802dc5003b04802408000c10fcc0c801a08002d700f188800a2f31b4005accff300006080017b049f5c804a,
  0x72c8a000300800119014640809008033cb032d6080620887ed10000348052080259d0013f8800e040c34001e0802f41052820800408001611832e8803c0fe760001e08004bd0807e4807a886e5000060cca4c00de0801f7b069688807008efc803b4080760300036080060836b710003b4800e0a18d3b000008800c0800dc90012e08042080017561d474802208003c708004c100da5901f80804325000e2882d20800e7d001c8480580800fa3110eec80184376f40020080064d0057c4800a0c26100036bf8f2c0074080014b08004cd023e5500060802c690a6bd080040800757013bd880260800b2d001ad480a2080d393000428801006e4d8005c080026501058080fc08086a50005f8835a08008bd04a5ac802a08079ab0003808076081dab3001044801a1646e0007e08011050118ac807e048008021c08061f100203081740816589001438800c8ada30002208001850b89a4803c0808e510068ac80182e0efc00e40800c2f01953c801e,
  0x800eb70084808090080055708005b300356100880800ef9031290806c08004a3149e6880140800a810055d080101234b000567e1f1c004008008270114fc803c0877c3f0000fc801a0521480058c5e5a80140081833b00042881780936d8018e66007c04362033700050080015b058bb08046089b5c006e1bc998001608009fd0139448012080010f08003b3030049008408036e902d3f08002baca94007620c160007866beb00044080015d080028105ceb9000a08012bf0014dc800e3ba428001e1b47ec0046639f30001e080016700aaac800e033988000408018c1000db0807404bf58001601b42c01083b8be400121908d8000808007272280088244226410000c073f98000c84f18000260800ad90a17ec80600807f87000b248042ab3eb001f2080007f02abec804608093d7000a80808a08076f1008304817c0804ec100931c825c0853299000144804e,
  0x800305425b208014166dd80036b3e3dc000a08bfe01000018802a080052750799c80f008003730280d480188ad59c0006028788005009e77d7000008807e08018f500193c828260192802680800935003498804a08a25c000a7119f0005c8fbf780010080024108002bd0567490030023cb8002008003731aa2988082084968b00003c803009285c004a298700003408103cd0012d8804e080090703a134801a070ec8013c0815043000db080720802011000a2c814408089b301308c8002080316d0750a0806a0927e1300003c800e082db0002204023c007a1aaa18017e656a2402e4080984100d4748012080158302c15080120801ea1014c8481720802e9d0116b880b408001cd08003a9021f6100960808bc000e080162505b9e8808207e83400120a32f0002c441e78000605a5b400300800c89001a1480061e81e00078b54090001e2bdb8400ba,
  0x8848bc00f808002a5292ffc805a0801df5000a00803a080430702559c802431be34002cad813c00180698cc000c083700700010c81c00809c4d0001d48008051284000a2b1100006c0874ce1000048809008088190001f8809c080065b003ff0809608022e102c964804808003590053ac80020801183004370844201a6f4011021a3fc003c0805e4004c080e9a1000a148002036ff8005a87f1940016081bb3b00013880600804c73000438801e080045500369c80fe08015f703ba80807c049f08000e0806857004b1c81020800dd50030e8803c095fb0017a1798ac00dc71166c003c080038b2ad98c8060094a93b0000248102080406d02b4e88134080014b01996083820801ec7002fc4800cc17a3c00500800c95034e04803052843c00060801c27000f58802205da44001a0807af5000200801c0357a800c008002ef005d18801e0ad064002c0de9c4000a,
  0x1c5ac00121441600004080217d00fdc8800845f538005e08762710000fc806e238630002e0808f230003fc8036022fc80050080637700024881180800cfb0a1b68817008135a90003b880a8b69798012a0800191009da480aa22b1c0038815be50005007b1900012109f3c0052084633d0001c8801e04f62c001e081d33b000090802071a350002e0907de300003c8050080ae6b00015480ae1d4d5800400800067080033703319900e602c4940060cdfda400100800017cad7e48002301a18001008190610003188048080009708000c701aa1900b408000470d42b0803208029e9030f5c80820823cf50009d8805a0805cc900210c833e083f18012635974401b6080110500c6a080fa0804067001efc803c3e721c006e1201b80012043634000a080004fb884e08084054be8000633555c002424090c003008012cd002b2c804452ff1c019c,
  0x8021f10b61448066080524302171880820800581650e5c801e0bd5b80074080a907004f60801c0806d270004f88426080630d007d64804e4458000024084cdbd00004880240b26b000b40800151080015d02a46900360805f7b001bb4804208002ef672bb8805008002e7077588803a080718300075c800608006114a6748803c080025735c580803c092c5fb000018802604b02c003008001df020c9c8036080019110b6d08040095102d00003080e6087589900004c801817d1c4001008002a521405c801a080017f087ca0807c08057d3021bb880680800ae51e6548810608008410be20c820c1c2d940114080ce9900236c801007a01c000e21e5700040130590002a1e6cfc008c0196f400ee080228701a17884e62a936c00b67dcbd0003688db4c0034027aec002654625000100394500006080169304b99c803e034ce8003003e4b80028229ea80090111a08001a,
  0x52224c000e01a5100052078474001e08025ab0011d0801e08012b300198c8278080048b9d0de481922a7b2000106c87c00008080cde5000250809c08049e1004478801c08039bb0005408042080927d002dfc80180803c5303536480b6163b20000608136fd000ba480283e0274002a117db000c6080290500bc3480140801763005a14844e0800bc394c620801a08113db004c6480220801ef7001f388032042e44001008005db10a214800c180c54002a08009051b62e8805a190e3c005081c92c01e653f918024602031400dc513e3400300a1f1c005c029414001c0816b1f0000fc8006632e08004a080881f00b21c809003f7fc003a080d9330031b080201a42f0004c0ab58800361a9bd4002a16d0b80026263bac0094049b9c00f808014b7000fec80220800cb500aa70806208000d308001c918202d00900800d1f0387ec824c,
  0x82c97d0005e88344080184301b95080826361d400484a289c009e640cc0027c0aad147000008804e1b4a0c015a091b78003c0c3a80005a08462400026c21b8007c052e30000e08106af005234801602f9b800a40801c8d05524080b2034bcc004e0810c1f000b4080320806673000604807008003130a9014822e080199704326080c20808e1f000c14803008009eb03368c800c0804eaf03cd548028068694007816b15c005006f994006a045330002c1c4798009c080028100cda0818a0801b8302fe1480a42d0d64016e08002a1012398806428c56000b0050500001e08f14c00460834939000078804e080018508002bd00c6b5005437ef3c009e0803d790051b8803008038e100126880040800b9b005d908014080041b352508801c0801f0d001ef08012080194500fabc80200808f59005f8c803c08006bb09a4fc80700fbc1c004e8f2cf80036,
  0x2e5f90000e056b340054080025f2eabcc802a08036cd00a2f8802a04f9e4001001b264004a148210002a6b253400120815d2b0000b880fc6a44e0001211f8340148080016f04716c8186080316100b5e0802a46272c069208047c3012268800408c5e000480800295008bb0806203ec6c00104d78dc002c080590300029c801e2f94080018080329f0737c8805a08017c90012f4802a170fe000820263c400060e9f70002a058c5c00442103f4000a05c3a00020080004384cfe08034080050b237b58804a08002c576748c801e0802507041138806001fe58000a390c540014080582d0002fc807c08001e701bdec80e63583580016080164f0c97d4802a0a95a8013e080058f00729c802008027370c6824803408cc33d000084802c080144501cabc800444cf0400aa09952dd000010800a0804613047d6c80ba309f780018,
  0x14f2700028049e00002c0800aab019948802818fb8801404b37d8008e0800df30139bc82360d2910002a0346c400f609087f10000108022082f48f00020480022248d80028135828003205e1cc006a05b2c0007a0801c27005b4c830c100027700c34c80b40233ec001686a8a0009c080094329bc38802a030e340062080044f010c70805408195bb000fe8800a080030104736480180800841018a5c8014081f09300068c800a08000b5063378807408003350800565009941007cc70ab800541164600012034d6400180d746c006c0802ba3005acc8024a83d2c00b00a04bc027408001c9598f7480f208005f300e300806a68dd14002c08010fd001bec8010200000d3b1ec4801208013c30027f0806003681002d6223a9401980802c9306a4c4810408122d100023c804613d82000d4082c2250002a8800c0942f7900002080100800b990109808048,
  0x800d2b03d5808012a0684c000a08001fd040b78801e4ba08c004e0801c2b002730804a0272fc00d20800137080052700bd59002e7c1d54000608004070d8990804ecf639c002a08000430800425092821008a1021a40006161dc0000208224ef0002e480165cdab0007a020194004608016bd005c108014116cd80018080026500af58802a08016a9035df48004080013705271c80428a8bf8000c0806c7d0045c0809e4ef50c008208020e700708080540288180236080103f019514817208006a10138a884f808005f3121338801e08c09cd000024802089f7bc00241f15940012bc5c7000a2080396b0035d480160801e0705124080062109fc002c0801e0b00c9948052080201100613880324d4a940018991fb4001608003a1030a9880260235e400820800ab5037d88803201c0b4017808016ed00183c804206ced0003649f0bc004208ade00008,
  0xa3964d00000c80240800b514b4ecc80302d6bdc008a08364e50004b0800808031c303a36080180800265ab93d0804c474498000c0800c070e7180800e2901dc00220816a5f00012080360809b770010bc800239d430004608000c708000e3016af5001235af00005c08001c908001f70460a9002e0293c40026383c600004080207d06b118807e08004250113c4817605557001480a2c6003a4d15d78011e0865a8f0000e481da08011ab0020e8808a081a47f00012c80261ebb78000413d880000208090df0005e4801089b05c01080a6b9c00261e6800001c034b48002a080320900231c80140824f07000344804208008bf00f51880240d718000060802629002fe4801e0800509018808800c08014710020e080580820ac70002d080985c704000100800b8da1b3e08032080011503775c802a08014b7001b58800a0cdf8c003002f9ac01460808d2900053887442f7c200030,
  0x3c68c004c08176cb001dc4803c0b78f4000208335e7000098803c2d94d000a883f860000c083a5800342035e0000608062ad0008ac800c58020c003008000c702727c80080800de72c308c81320800a8b97b038819808123e9000ea882c80800d010278e880240809575002ee0803203370c004666df50001e0800c31001fa48036080032b015c78805a040bfc01ac0c56a401c008002bd020b5c815e080f0bb003d408058047d30005c0800d550039088052098afc006208092cb002210800408036370022c8802605570c00062de9b0000401fcc800b63ae99400060801357004510803613b644003a25f83000120802ba5004c2c803204e2c8001c080185501af708024972078000e067ba40054174dc400a05454b4013461ecd4026a410e28043e08003fb00f32c81f80d9234002208000ef08001df1bd0690006,
  0x8000c102f01080ae0ff414001a08035d500782080d2394a5c038e0802485022fe0800e0320d4000a08005d102abd08072080285b0021e48042bf4108003619197c006c4b2274006239830000240800c07001ca8800406c810001808000492f8980806e0801c81008dc4801608006d31199e880b00805747000e38800c60000028e256ec0f09bd5e001fc08004093b4c78806e89ab8400460801723233340800c0888d9f0000a880380800611596108803c08022b70872c0802437f148002223802c000c080195b03ca8c8012282618000c2ea22000b4080015b6cdd8880800545a800a6080698900314480b025051c038809896fd00000c815e082a3df000800809c08001250867b8800a082a7fd00030c80d20800647004650807208000bf9fc444807208134b70014e880060d671c001eb5890000f8317ff0001e0814b850003148172080015d080026b037bf10056086b5e500013c8024,
  0x8dc48004a080068301dfd4805804014c00321abea0001c0804e91001c98804e082a07d00020480c00800821004e84801e02b6b0006c080150b0050b88156080cbd500102c800803dae40046985e30008408069c50007f88044080edd9001ba080702131800044080a2830002188282081ad1300008c801e0802b1300291880cca1986001443fc36800040f1830005014e870001618e4fc001a6c27d000220f327c003c08002c56786fc808066b7040058080793900a1f480660804c6700394880620802ab9006d9c81ea080018d04f74082961d093c000a080038b006a80800604f1f4000c0801e6d00a8fc8020080061f8688a4804eae3580000c01b7a8008e080133700258c80ae6fde30012e08007f704bc1c8012080040900373082020802e37061fd48002080049300a288808208013ff0a428c8096069888012c08014750026a0804401f2280034,
  0x8021c1015cd4800c2055d400120801de100d840800a08003c71c37ac80d202a0a800c0080b3e300067881340800125262be0800a082315300047486a8372fb400600805e75019bcc8048315f540002080081501ec98801808003d70d1698800408001370152d08044453238005408003475bc000801c2a385800320806e1500c4e480240ae494000a08000c50c03d880de0bfbbc00080802d4d003b3c80220800e2105dee880080806bbf004e9880040800d3d0c1fe0801405aab8004e0800095081814806c03e6fc020a0800eb9076bd0806420000038a05b88008080b9e70003e8801c6332a0000634448400b40cd5e4009608666590001808018083b9f9000630800242a96400340339e4004208000e52dc420800e08013d500f13480c4080146b00572480205810ec01560860ab10000b081900804339006cf080e60211ac029a464d70000a078abc0014332b940016,
  0x8983e000660807c7300069c803808ecaf5000064800a046f500014080b22d0012e880cc08002ab089d7083c6080025f9322048298bc73b4008c08d1b4007805689400f008004491e7eac8040080947b00018c802c08a30b500002c801c0800287008214802a0804919000fd8801408006ad12d0608016080c22100123c801a0728800058735f30004a0800233010064800a068a18001408000d3011e008030025b2000400802905054720810208004690078fc801a08016390012388172080c9cb001cec802a0800071065e50802008006d9004b7081180423c000c03180c004a6080667d0018a48024080b0b100026c802a063e080240517aa8002a100015b05560480703877a40008080015d10b8b48022508050004e08025ab01215c803c08006df00af74806608007c90028b0800e040acc000a080144d007140803808016a9001850806a08016d900e13c801405792c00480800a3108705c80e4,
  0x800ffd006904806a0802ce300700880b60856b4007008005090576b4826a27c468001a0818dcf000cd48028080d18100291c800e080594b000c3880820746c4006cc22914002c08783c0078264d6c03d20800053040de0804c07c5a80002099668b000014804032361c0008080098f004ff4800603f058004c01fe30004e1ec4740032080036d00ff10802a607774000a267c78000608550c000c04146c000c0259d4000e08071e10014308066080004708003fb0323850130196974008a080007f09f2d0803e0804679003e848484080218506785481b60800f0d00d9e081da74cb44003207a5880042041cd40028080011508001cd01ca6500180885775000024807e0804df903a6088032083b98d00014c802408058ff00037c804e0804c07000a40803404a68800420808911006504802c0800139080013d0489ad005408001c104897480481603b40048080686301c5ec800a,
  0x943fec000c021ccc00066a2570002608cd8c100001c819c0800fb507022482c40db744003c0abe1c00ae080030100f6f0809e31ff9c000a08016eb2407208014088a355000028804e0e9a6400180d981c000c3d1d44005e08024af05d258805a08083e90124a4801809efb3900000c800c026934001a080f3050015b88064029d60004808ded000020800407039304807e046c3000300800f5b0530f080aece0ce400ba8f8060024608004c74f0f4c814203ad100050080458f000a3080640802c230006788062080738501205c8174585c4c00be0f66c0013407ece801d80802231004068805608003e508006ad0085e5001608000bf05ae10803608003b9dc0b248008080103f005a34806a08009fd5c4a808024078df8002c08028db013ee0806008000df08001cd14ea21002e07bad4001e080055d0958f8803c085890001e080221b01c1c4803608001750451f881d6,
  0xd2d21c045c085c56f00011c81e60802ecd000898800408000a7912c0080120800137080024b00d4f500140802b9700a264800c080041b00efcc800a0804a89001ed8800604c554005a01e7f80030098958009208009850a23c480067b1fd8002818000055b360880144f7cc0002a0896f0d00002c802a08002a10800529010bb9001c080264b00732080240801ba7001308802008005177c8b9881420f969c00b4080187100780c81320802b3f00dfc881e60ef60403981faa14004c080207d00288c8066080008b025938802660c304001e4d3aa0004608005150800853003ffd0026085661500005880702b19e8001e080032b18e46c806208069f70056c88052c90d74002008000bf01333c801c0805eaf000834802a0800595009e288026080015b080015d0880cd00460800355010fe0802006ea20004203edc40084022de4001c030f6c00b034926400f0082874d000afc8400080006d24261c80360a60b0001e,
  0x8013ed1129b4804208048cd020cb08078082d7c7000140800c55085800ba6f344c00540914d40012679a0801a808001cf23788880d2043a7c018e2ed55801fc3ec2e0000e0800c0b007f3c8010525fe400080800d4f0600ec800a08006ad0a428080200803bd1069dc0805e106884013e0712680182100006d5881fc800c080c5a700148c806410aff4002a08db7000200418900018031ea0006a08005d51f4dcc803808002690ad0d481ea080018508006a300ade90278d5c748006408005bf005bb0806c0800061b8c33880e408003770084f0812e080267b0e09fc80220801a03011f108030080002b0c7b908008080e0d50013608030080260f04508080060801979019754804e2182d8002a9466ac0040082f0b900042c807e702708001801af2800600800ab50060a880080a7343f000008801c04eb10005a0800bcb0052bc802c082310d00047c802e02c448036e,
  0x78b30001613250400180340a40006080151100b1a880200cdee8003a0802c81000b04800c08003f5431d2480785ad2fc001464048c00663971f80096080398b002a1480ba1076d8004e0800101080017b010f95002a030bd80022484d1c012c057024004e0802f750029d08014028dc8004c08176a70001b08042080327b000c248042d6909801e20800dc720dc8c808e08033070027a881f208000c5042e34809c0806b11000d7480026eda480058507b580036080994100042c82cc0d3cdc002a080026b006680803698efe4000601f01800221e711c0012080fcfb000420800608004a90187ec80240ee74c001a01d128000c19ca000046082624500033c813208000b5678750807203eeec0114080a5110008f4801a08003df012190803a0802ab900321c8014080c56f00019c807008099e500036c801406c13400040818a750002f48038,
  0x81ea6f000078800e0b9dec01f0080332f004efc8026092a5000520800e5751b634801467c4ec000a08003132b9ad0806e080061f00952481c6cf049805f0037598000408026270019e0801e16f9bc001808637d50000fc8006039bb800a40801b83000ce0802a045fd40072036658000a01bf3c000e04f418008e027714002606f83000160805461006f6c8024080013d16559480e056ad3c006008005d509c0f4801e08000491e55a0804608009c70335f4802677fba8003c0803bb9004130806608010f103616480280800e1d10e74480200801e2f000b2480fa0801aab001b00802651f19401da2f51000010080033b43512080c609dd3fb00000c8140080063d01b67c800c088778b00006485fa313cd8000c0800923090e50808e385ddc000808005f3002dc4803a0e565000844754e80030081173b000168807208011630087e4803008c06dd000024801a,
  0x800373005da080d841f51000e808002a50eb6e081940fe198002408016cf001630802a0c974110000048016053c1000180800347033a80803c0801367002958802002efb8001c0801d89000ed080140843cf70000688016080bfcf0014dc80021fb538000a332424002a0815bef0008d08018080d8f500012080782c4e7000a41f7618016e08443870004cc80fa21a0c8002c08002e302f14082080806887000810874a083b3c50001448020946d6c0004080478700084c802408019c719c56c800e5f525000060dcb7c00461a731800020df9f40006034568001008020c511b75880560370640040593fdc009c03e3640044081f69d000254800614c45000720346e400180897a400520832fcb0004f880060804577007ddc80020a443a30000088058229cc8005c08000dfd94000801c0803d9700499880140456a0000a0800a978f31e4805a,
  0x808189005370808617932c006c080a55b006fbc819c081e9df0014f4818008000d30d84d4800c08000fb02be6c8096525990002c080215b0664e880900800623002b5880068422c4001008000433f29c480f203d228001e8b70ec00fc01ef1c016c0e3c6401880807fcf00e8e481d8021924002a080080f14c2f8806e02a78400120806d310076d8802e5a3b1c00240855d9b000054800602d258003c02f760003e092295d000034802423d17c003ca5575c00340221dc000e0802dc500056082520c15bd7000004800403bd0c0014231eec012408001f3084f84801208084f10007e080200801b6b001ca0807808001190800257023d110054080049d00d20883f4046e60003c512d18000e01b2cc00540800269025cb4800410e00c001e0800223031fe0804e08006076780cc805a08007cd0e8170808008029a7001d5081601a991000360806bbf0002f48062,
  0x81b38900037080400801c4f00a290801e08005510959c4803601a148005ab916b4001821396c000608009f701e9488230080316d002428811e0804b77002c7c81640b971c01a80800b570761ac80140734bc005a06bd98002e080004f15c4bc8012080b6b3003ee8812e01c214005a048b4800f40800eed0012308242311f74000c35e66c000608016e50189988052083c805000234806e039e7800162fdeac002c08013eb00a45480482ab264000a08e9e001f21272cc0086db6fd00094080018d6c0e5880e0c1d288005e0803dbb00360c821e080156508269080a2080521b0007dc80521a5c68002682870c006608007cf00bd50801e0800ffb00915480040804b40014080854b00c3bc80880806727003a7480e408010f10020ac810e6fdcb0001a5251cc00344c06bc001403ce2400122d7a780034080742d0023a08168,
  0x5940c001e0800e4b019f508062076c4c00660808d8500208080402dcc00000e0802359037d24801808044530138ec801c0800949043fbc800c0b235c005609213ff0000388022495f3c00300810d2300308480b4100000bad44a480ea2aee68010a08089b900125c8226daf2c80020448408007008037f1000c78803063a63800ec080476f016ae0807010f2c00026082c3c00fc08005270099ac803408045110019a480ce08009859e98e8801617172c00483b957403024b4108000c08004c70358a080fa3be92c0008aaf1bc001c1c733400300800fb52c907c800208003c77d70808066629174004e19b7e80234035b9000c40804e67000528806e080001d080014b0dfb4d006c169bd4009008011c51a3e9480fa40a520004e08297670006cc800e0800355010bc8802e01b33c003c08006538c61e480ae08011f53ec388800e080201d00cfdc8066,
  0x3750002fa080db670003b483c6a5b8800002081afed00139c801c2074440032087604f000020800a0815e470000e4809808038350758b4801e0804c7f01f5e080340801c8b02ab588002b1d5440012bada500060168830000a0427ec003e0816a59000c808030418e2000400800fef017fa081882bed9002564ecccc001a0996c67000010803c05487800340800151947eb08080080e903000770815038acd002ca12bb1c006642b990000a080002b05c2ec80900802ce1001434803808019ab0acc9c8028198da4001e0800bb900ea608036080cc4d003dd4806208002c509ecb080460801021005d2480385bd5cc001e2c1538000a08008a50047dc8074068a2c004c0bdaec001e080027708003a1009769000c1e3b7000f00803ae5002cd080c80429e003720800d4f03b44c82ee08cd24d0000208004842e38002c080c88f0005c080280800443071f108012,
  0x800e95001184805a3395680018035d88003008000e9063e4880541545400022080079f00669c8036085bca30000308098ab3760000a080281f0177fc809e02f390013e0802fb3003a34802aa554400066a4258c001008014a113b7bc801e080017b05926880680800277011e7880220800da302a0b4800e0474380034ca4e80004eb2a84400e40800017080005327ebed00300808f6500ea5480d2121f9805848cd89000d0020010001a126dc4000a5dfe8800382607c8005429fcb0007c079cc8001435b9d0008204521c007a132338000a0c18cc006e02a8c80034047b20003c03064800b403aa400056082de530000bc8028498abc00500ba64d1000004805208000e90800679023281001470f8c8000c080d591000c4081325ba5e4014ea4f7c000c61de6740032086c1c70000508028,
  0x8001514c5a50803208153b9000f3480305b68ec000c0803541012e54803a0800ce3010b60800c08000ad0800209049519006e083942b000044807c0801183001c8c800c0801a3514a744800e0af7c00006b5b9f4007610855801a602c114007208008695c5498800451baf0002a0802a5f0158c4801e08008f572ab00822e07674c016412f5ec00b2ae9648000608007d332375480140bd50c005408001fd08002cf028ef500e29fc73800ea0abdd4029c0801ab90063ec80d20801e2f001ec8802808004630291a8803c08003e56e96a080200811e57002560800c05e328005812c4f800780813c39003918806208044830157fc802807a81400020829591000070801e877dd40010080028d08007cf005665003e0865a89000208802adbb33c010e080e1ad0002d880583d768800780b8b780012080015d080016701ffd500ea08037070019b0808023e5b001ea080025100e7548486ac14f00032,
  0x79860009004bd8000568d2f0c001e0800b8d0d7ac880a0080006102d168802a0e0a0c0024080469d01a3ac801a080164f07d0d8803c080065500f010807eaea114008a08085e100380083d80800c7300151083d00800d2d0139b0802c428098002839acf80074137a20005a08047fb0007ac80c4080122b2f19fc804e120a6800080800f6b007e688028ac5198002a3ee8840066d92cd80060080008ba5ddb8803202b55c002a08106c90001d0802e08001bb0b4ef480961077a80024201d80003606ec4c00060826b670002e8802408000fb08001eb05ba41001e0a4934000e08000e505eec880725bd3ec00a27c6640016c4a794805421262a402260734880012b49504001408007270a096480725214e8007001fb48001808f67a5000018802008007cd06b1e8801c04566000aa02d25c001e081e87d0018708010,
  0x8025bd000e30805e0811f33000ad4800208038650065b0803a080099b0018fc8006080bb09007dd08014080159b060c38802e080010f10ebc4800608010bb013ce0801e080013931d3dc80020800727176ae0800c080136d001228803c08011d10b46d080400550b0001a05a304002e08023dd0a75808014085f91d000208801c33a7a000200800a8100bfe0801e08023530a9b1480665aa9b800160801f9106a4948042081422700115880660889440074080276b0762c4803608009ad023eb8806404c7400132080276d00225c806808153e5002dec800c0803b530004f480420513100040bcac300008242c20003008003fb00a780803c033388005e1f78140074097cb99000014813808065f3012dc4829411417c03820822b8900043880540802e2d0004e0801409daa4f0000088022080157d0454a4802a080743f0005a08018080059308005bf002af1004a03a60400dea6d92000220804223011c0480140803e6303d4bc806a,
  0x3624c000829d764003c18eb04001008013ff00690c80141df0d400ae059b30000a58af0400060f1290001408006f10196d880cc0ac4f000101fab50000c0d0458001408006470257b08048131ea0002403ce18006408baacf000030800c31f3080012092b7400020800fef008930804e38155401f80bad1c069a08000a308000c12358310008080033b0e95c0801c082be730005b8800ec45d94007861c454001606a6b00038080033d016120802a0237340016080d17700612080140363b80004084150009202e31c00a6080017b06aa40803e17782c002a0801df50cbc908036262bc400220fcb40000247b8ec002443498c00220802d1f02cf70803001a5b0001e08000a708002b303d85500064385b8002a03ad7c00860813df9000d8880782e458801ae080e1e50005c48716,
  0x80030500e6a88082080bb5b0001ec8020082351b000244801c0800755640c8c80060dca40001a080031d00c224802808006a10024cc800c61d5a400240800ef90a3e24801401fc3c00400801efd05d8ac80c017fc3401fa02e540005225ea4400125d89280036080018d08001a305be6d0038c2513c003606c4f0010808022db004660801003330000ce20941400820801a230041a08332d70bb4007c08038710091448050187db40052080107314e44080082552f0006a08121eb001944800657969000142db0380028080052708005ad005fe900e4081d9b3000930807a19e464001c126cb4002401e27c00060801387006330802608531b90002fc80241a3954003408096fd000a14800875f73c007c080220f00090c808c08038410128fc82104d1b24057c095c74015a1cca28000c12483000780800301019260806c080006108001cf03b4490036,
  0x21a67000a203f55c001e04d8f0004608003f5004614802a0aed50005608045d9001dbc80c0318cc4016c130ee40068080085f00da748034080025900657c8026080a80b0004a88064080103f0046e08038080201b0011f0800403c13800421dcde400c8030b440006080022d0bfb5881662ac444004808017c901352480c208027b306135881aa08004932fdd0c815608096a10022b880ba080d88f000dcc8060080e4d300187c8036a684a8002e08000a703d9ec8006086aca50001e08002080d1950037048046022890008c080005926ab1881ce0806c29000364802245cdf8000e0818f0500013c801c08009050d0b24803602161800ae08058b5015804805a08029ab002a1880185f2ab8005a0801ca300165c80440803eb9002a44801c0804a39025be481380804e0502f09480a42b403c055e08129830044f0805a08023a701f594803408052bb000bf4800802f41c000c09e0d40012,
  0x6534a00022081599700123c80429659b800062b8fcc0008028e64004823d9bc006608002f50057a080240812ab7003448804c0817a35000d80814a62a77400541477d403920800cb90018a0805a5b1a0400c40413f4014a4fb39000b60dca3c001e0964d80054080048100bc0080e408e37c500005880420812079000344802e080b051000be880da08142db0002ec800a0800029080023b0b36710030080267b0379b0803c08002f543d898802a02da7400020800b110414e0809c08001a30e62a8809604324c003486a69c00d8080219500149481320816cf3000180806c080d711000fd880380801e3d004438859808009a9014a78801808002a5056f2880424a88b4000e0806a750007d8807e080017f08002cf00a2450012416168005408002419156d0802a080112d00622c803c0cd953d0000048030082a4a300049480420385c0000401e7c8001a842d74004c18b55c000e,
  0xb7184c0052053dd8003c123c90005a08401a70000e48012d444f800244f2ab0001e491334003c08041ab00b7b4802a15a15800da9c904c02c85ae2a40206080032917159880242dc1d0001c79f008008419197000380802f750132e0811a08009a316c5ac800c0802f2901cdd48012083c62f000610800a032874003c080030500c26480960465a800ce08002a101e3dc81cca8e0640042080690d0195c0800e092da4001808013d9088fac800a08002dd115f208024080b98300148880e60800a9701b0dc80480818e5900215c80040800dcd00258c804e09d8b5b00001884f4080d77b00037080281d286000180805e27029c10801e138d4400860803f79005fa8801010000b303ead8804a080429104532c80a208001670800185037ff1009608008e117005c8054034bec008a06d23800460863e8100006c802a0803191004d88801a0812c130024f480dea83448000c,
  0x80015d19491c807214f928003208003f100705480100800b2913f044804a0803a3101d320804208008f5232d24801c09bbfd100000c806e080b82b003ad8801e0c08ea1000004805808041bf02d0b48014080279d00097480360b6438002297af3400241000119077bbc802608005d501acb08006b27dc4005206810000500802d3b07ec2080181336f0001847b6000066080316d03b344801602d4c8001e6a026c001a0808e750004a88054080c8530005308046082cf5900009c8092080a2470002c0820408000350cff68c21008011f50081f8822298bf940240083ec5300005c808a08001510800427015341004e100001d4ce44c800a08028c1011a3080360803cf10042b480a8bd1b6c00080809de70001f480223e7a80003c0802203001218800e0800167013bd480280800e4b0269dc80d2080194500fb588050080033b04a6d8801611af6c000c0804be300042c808a08003df00690080480345f0002008000ad080036d023fb10102,
  0x8005e7320b18801c0809413009ed0800e2a143c00a60aa8c8000208004810054c4801e601aa8003a20223c005c31fde4002a982618000c11ed500058378ba0002a080074b00fa5c80ba0806b5f002328805a08136250023dc80c0080035902274c81c450671c0004080041b00381c803e0824589000a2880040800449bc6c7080300801d7d01fd708050d1447002dc0a1714700000883a00800d0f1197a880840817d290002708012080a0f100b67c8038062a94000a3f1758004808020a1007ff8801404b7d0006608008a5004e94805a0a0aae7000010801c1ad498003208001fd04225c8070251cac0006081ecf7000f48801a0ce6cc000608002ef00624880460800823005d0c800808000650a1f6c80b8019efc001e6e4960000c08014e3000b58806e082ab5f00086c807e080028d1aecd08036080075704ccdc80120800083061e20800a080026906f1ec804801eb340870,
  0xc366d900000481140b10440066082de050000b8808499506000c401a56801443fa350018e08797c300002c802a01cea0000a01f3bc00067bda4000664ab74c000204067001da0bdfd8f000004828e2a9ee00028af455000bc080cabb001658805e20253c0008080421f00040c801c023fdc002a080457700150081680800119080039701b4b100da080413304309480be0800011080007176a701005c0800bdd2f0d9880a6080015b01437c8032077eb8014a0800a932d7654810647a888009ec9cde4001808000b51b9454800a08001b10346c880480815e39001ae88006080c3e9001464804e0807d750063c0800e0817a3b000bec801008001a31ab434804a06803002ec08001370222188012081576d002acc8060080001f0a5edc80aa0477e000540800709012878801808003f57ca75880463c5ebc003c08008290edb1c80ec080594b00a3f4809c0805f570035e480e208002f901167081f4,
  0x800481006cf48022039ee8001e0806b59000cb48036ccd23000320800137409004801c08016af007b8480140c097c005e0800acf019fb0804e08884a1000084805a0bd1800014365528001e23cdc4000c88c07c0010080a2130022ec800c63116401a00805623000efc823402873c003a0801e4900de3080ae080b08d0002c480780802bbd000b94800608272c5000528803642090c00c60807d770049e080b626470c014408b7aa300001c82081e0c84011cd7672c00120801a35014500800a1f5cfc006e08000df080017505b6d100221235940018035d6c00360810061003e108032943e7c004801fe0401f00802065143f3480ea16f84802c40800833493b0080120801cf900fb04805018a4840094b3d57c007a0814435003020801c1c95d8001e08000c7080011b553cd500322c5688000622e904003c0251ec004008035bf04ad548074,
  0x102ff40006080007f0549288078080016f021a18800c08151e5001cc080700801d870040e08114228b58005c06d600001c0800cfb08614881aa08b38c012c0a0b0c025e0803d6f002b20800e080155f003dac802e080007f080016742e3e9001401c340007048d0e0003008005b314a780802c0800be902f6788054080cb03007e8080cc0804fcf000b9880ee080259f00f7bc80260801b6500164080188e87900030a7fad0000c1be5e80058029a180002094154003a38b170003e080025f05d04c8030080014b1cf28c806614f01800460809f53000aec8074080dcd3000f0480340800c310017ac80de040cb0003228fa5c004e098350004608001fd2f99dc8086082b31f000268803a02498400620800259014e60840806fd90026a08055a90155cc81da460d78002807f428001e023d54002c9ba994002e75e538006c01f410007a,
  0x8005030106e0800c080006d7756c8806c28b3300074080043f065a88804e0804d5900a8ec8006080d069000160801e02f4d400060831f39000068801e142b4c00a810dc3c004e080ea5f000230806c056c1800540929b002d0080055d03fd70815403b898008c04f570000c08f743500005880b208005810985a4806c128004002626995000240803e1d000658805a0801a2103b8cc805475828401e608444d1000100815a0800481009dbc804a08005cb006e1880640800a3d01b75080180800e0906bf40800c0800257087ca8803e085e3550000d4802808003ad07bc54802608000d302a530808208003d101296c80860803d37040480804008001f301170080060806065000e94803c05cebc002c0801ab9004234808e0800b6f0160f880320801aa700ed448090080062f0101ec810e0800fd300594881f208013f9003464810c080039700846c801e8a921000a27ed0440060c5319c001e082327f0001b0800e,
  0x800745071bf48010080101f103674805a0803ba7004170800c08f688001e0d1ed401040a832c011a0bdaa0001c0800d811bf828806e080eac500094c80043482c4005608006d300cd78800a056bbc002a1e081000a80807e2b0010e080c80803121000550807c08001df010668811408000431db5f080aa080d4f5000c44805260e598028ac9808402227647a00042be5bfc0012080250700d558803c33e540001602850c0018904f4400180800fd300552c809c019cd4009c1d92d40042082b26b0003c080146a880800700837867000048800c892fe000c26e7bb4000408046c901ef0c80ba0801ff30257a080606e6fa0006808044fb0004f082e631527c044a08c916f000030800c080011b83ede8800c08016f7001980800603defc003605a1f800560fa0f4000c6c857c002a04fcd0004e0fe68c003a,
  0x9c89c0002814dcf0017c27305801c613a10c0042383358023469d80000561d095c00ac08001a300c894801a08016b5008618802812e598001a1740a40018048d6c002adb13c0000a0800083080055703e9f501260800ef907f1a08008082475d000710801e517c34000c080051b00fa4c80941bf03c009c08038d500caec81083d9ddc007a067ac8004c080016f03fc00800e08535c300005c80401e6b64003e86990801bc01a17003525b92fc00f608012cd05f46080660c46a40008081b81100125c800a0803e41005550802a080e4710000fc8030687c0c00080800fef00108480ac28f3d400020a7410022e060a54010208075e5000b30801808001a30198408016087bdeb00005480600801d3f00378c801202a810003808432d7000040805e9d7634000c069dd400a20801091321b888024074ca0000e,
  0x80009d0374d0802608008410f1a8c80640801da5005c3480a808008330b7a5c808c04381404500800509014af480900800de703d174807c0800445019a7c80060803307079d70802a090bab500003c842e0804f750013608028080023305a0f08062083f07d00040480160805297001c20804e295bb40002080b62f0008c0800cb8e2a8006a080081501407c80240809f43001a94802c080634100074c801005619c005a05b6e000ea4b795c000605aa80011c08004450800469004bf90066d47164004e080016f080017f0423a100040801741000a08801e06bb2c005c08000534c09ccc1fc10001b100edb4808a080033b00976880a4080cd090011b0814e0802f1106ca44804a0800397073c608088913e90004a03f91401ae080148d0742e081140800da36b44f8803603c5f40014080916700025c801e0805cdd001c5880760803d430466a48002080040f0e07f88030063b7800460800cfb2e2ad48078081ec73000a148068087462f0001648006,
  0x801aad000a7481ec280f1400140800f25003c14804e230330001008001eb301cb080680c298000ac0803a310033188002469b9400103a0374002408357fd00024c8126080001709cc308180029370044a8256540072080008b024f48801808073bd00109880025d889c002a080a805000dd080603d4b10002a03ec240016080f21b004e908038042140000c0801d530022d88036080018534bd94807c021c24003e6e1fb800540800347080049300472100068a4b3400cc08005ab0fd604801c15225c002a0526b00050080087100e770854c3c9bc800b401f8b001920edd8400fc0ef2640112cf02d00038080006b08004eb040b21001c6074b8003002e068006664b02400061a54d000180b1f00004e07641c003c08000291a6364805a05110800020800dd53431d4801005190c000e636cc80034,
  0x566e20011c074d58008409b6e000960ca79c00300826861000464800c080a9a300763480b83232d4001208d9a8001204cb6c002002756c006608003ad4ca848803c0860ab700004081c2086661700007480f60800f5b0217f0807008211af00015080840800e2701e0d880240800d21292b6080125eac1c002c08073c900466c802e466668007e1d1dec009608000c708000ef05e4a100cc08220f70000a8800e56585c005a080132d1155e88034082874700009082d808ca147000020807028404000120803e1d006534806061cfd40132080041b0c6dc880120dd364002608e6fd5000028801808161e7002a98829a08004eb010b44819e084388001852ea780004081b9fd000bd0800608040a300087c8050082d44001e3c83d800a20800c830017d4802208008050036c0800e080017f08001b105c2e50022080006d025320804eb035740068084f40900004c806406d98c0090,
  0x563c001360891a6b00008480a40800f590425b4805e0802a25031890815e3c33c4009408004fd0091148018080021d04889480a4086336d00005c80069e00a800100801645030e58815608015970069cc813e01de20010208034c9000714800e1e9d00002a0d076c002408009f700620c80121187c000f4080120d002b08838c08000296be7c082aa02118c003e7c6390000a08064f900081c805408000fb01cadc8024080077905e35c8008080065b007214801208129dd0005c8808a181b4c002e080e375004ab880084cac3800660843ef50000bc801061b264000e09af4b500001080a008018eb02faf080080803ec3007ea0804608390d900009c80123a6dd0005c02c91800840801697002c5080581fee4000843cc61804680802047009b8880b6080139d0492a4801c08001a512db0c805a09bc100006d4b224000c0801f7b06d3bc80140803fdd023a8c804e080a53b009ea882a4,
  0x8005d50890bc801608b637b0000608002080033b47a244800a23e0c800b41efa20001208089db002b748084311d3c0024213324005a0800503042108805c5afd00002a0800c2f01002481140819f5100166c8028080161b001d4c803c08002811f61ac804e08b26000cc080001f4deb78807808010870231a88140083beab000058804c08017f500288084080826c470000f082a60819cc002c0800f47025244800608095f900cc40802a0bc2b4002a0e00c8003a08020e70032dc80840b009400140806917013fac80c60ab1a8000c023f9000060850e69000394800c0801e8f001694800a0800151c2ff88800c01fc800012a45344008c0800ce301ba6c800c3b452c00300813b8b00026c8198083b5370002b4800408114b9002a0c802439cabc00720800905003348803801cd3800c008068b100ae8880e40801517001370819004e0300042080092501571480cec169700018,
  0x80aa710001548022271590007208028d90028748018080002f080003d0a728d0006080566b002790808c0a4656f000008806a0801a031091ac803c0800593020b74801a031a38009608001c163fc2c810c21faec01f8081485b0002f481aa7a9070000e081173700011c80120801cb50126b0803a07629c0326582670015a080004903681c800212e70800240444b0000408005292ccc888062087c069000104801258862000a603728400180800761020cac809808009253bc8c4804e51c0680024abfd90001e044e4c006a08051f70003c08020081b6eb00070080526862a4000e0807183002ec0802408013d9065378801841c8b804d40234a0004603b76c002408000df0191f4802a1b7ba8000c0ab2a000240806947018498803605fe2c004404e3d402d608244930008f8811a040e3401981406b4001608001cf080026900cbe9000808005570246c88066,
  0x1bf5ac001e08004251c321880140801499003b5080600c8e30000a03759c000e08000e95a0860800a081888d00107480a2080024b7fc248804e0e2ca400480836b1b000444800602b4d00026028b64002a26f6b00070080010d08003370154b1001e1825bc00068830c8003e062c3c0054080230900fc6480720800a81023240804c081758d0029e880680802c1700348880163027e401580801369005e0c800608122750025d080344b1098003208001eb057854801c08003b94d522480e40818589000b948054bbe534004806b0f400260803497024ee08274040998032a08003592f27f480b4080279b001cd4805c01bfec00060b3bb73000008807e0fb80c00120468f8000c02b30000308842a000160808ab500957c800e08004c700380880ca3fa584000e087d50300006880cc023830002e02013c004407ef34002a0802573000b988042,
  0x5602800020826cc000a183a80004408070a5003d28806a260f1c00ce11a1e800040800e17012d80801408001d30c96b88018080021d08004b1012bf90082080ba61004d4c8038137474004659b638006202b184004c01fe84000208122ab0003e88036138a24004008084410005348632025e28005408007c3bcff90803c0800251bc04888036b763c4000a6b6718000c29a3c000780817279001cb080080c3940000c0848a8001e0805551007b2c80600800db70dcf3c80460a7b20002608097d3008594802808014e700743480360807d390039d880c0069858004e753ccc0008080009d169964837208e22bf00003880d80f52e803e8094ead1000018802008013f3003778802a080a4d10001e4802408082b500058480be08000fb0d7e50801eb66a24000e0800511059e78806a0800f470014048038088154001c0807133002a54805ad1a978005a,
  0x80038f138a2c803803097c0016080151f01e8e8803e119224004c09f8c4001e08002412dd128801451907000363b3f0c0096082477b0002688066be59dc00b80803bd100c78c80920801f51007838838e265f2c01580f5584019e3bcad0001c0803f91055ed881560800e71005b148050080410b00bf0c80dc09abfc0006030a68003808017f30034188018084e0800600431a8002808002b30b54e88080065d28008e078ef4004408003a1004924803a080136d0090608002a3549c001c0802755000a8c800e08039b3004e08801c0823869000390800c08008bd00352880180800e35075a38801e080056500374480d40845fa900008c802a08006a1080071f00413101780800061a0cf20801408156d70015c880161ed9bc000e037390029808099cd0006c082f031eb6000a008002f9020ee081560800fbb028d64801e022bd8003c080091d0cb940808c25c1f80088,
  0x8051a30310248018062504001008007eb009204800c022ddc01ce40f15800f01237f80042080029317898c84680800c25039b1c8042080009d01e060801808005cf01755080140811d31000158800408002b3128c408014081f867000688809c8de920015a3aab8c009c9fe64c000208000a308000b3099b3100840805c6f0003c8801202674c00dc080dcf90019bc8032080050b05ec2880420803631008adc80900803c53000c5c8006269f180006080398300196c80c4080095f1cb024800c0802cb30005f480380e60d400100803199007adc807208000590800151044c8900720a2aebd00000c85300800a4901f00480040800fef1d0bbc8054080008b16599c805a08003a9017a90802c08017a5051ae880700861513000198801e080006b3e1d44801a080594500ab68800c0812dbb000110803c1e82e8001003a8a80024080026b00a2f0800608012b5003a5c807206156001fe3278ac019a06d13000180800aa9020840805e,
  0x808e73001cd4800e02d680004001d7000014080a6c1001a98800a080f6eb00192c804a9f2990000c05178800300800f290046e880300800407007328802a2e8e7400846b4d0c004c0880c2f0000b4803e08104bd0006288094122dc000140803577020af880461d7a2c00c285344802d608006174d4f7c80b84a024400ea211d280024d14630000608f099500003c80320ba0e0001e0801d99194aec8012044380001803811004840800f0b0026b88006423654000e262e200040080085f02dc60801e03597c002a1ad81000900695d000241ea188004a080035522913c808487440c00226cfa68005608043c7000c44808e080145900120081166edcdc028e9b1f38006408001cd51b31080080856da90002e0800a080922f0001bc803008038d700092480020800df3001d1880644be220001ea274f40044,
  0x18198c00060fb658001402c0b000300a4c3000820806efb00231c801a050e180010080017b080017f02f5f9002c0815dff002c0080360802dc509a6ac8022b743b0001a0802f41008c9c803608f35000340829981000108807e0815ba1000a14805c081cfd3000a3480b267a610052808000d37c79a0810e08546d90000b4827608002d70190c880260230cc000c080058f003a3480160445c8007e080564b00045c801a044fa800100819fd300223880148ccf30005a08a611100006480220800191009a0880860762ac005e0802e1f09e970800808002e32fb70080120800e59035144800acc9e880074803320001e0800c0700336480040826ecd0000e4803203ac8800840271f0003c08023f30007a8807c0802f11001ec080e608025f90151fc81ae0800427005748805a163f5c013208002cf4c24808432080001d25106481700804bbf00058480160804b650024f0807e081cd1100030c803c,
  0x1dac800460839ffb00006c80060800eef0f41d0809808218b700028080ae080464500e7dc802426771c000a0800b7b0241f88336080fd0f00066c82e458605400280805afb0227ac805a0806d27006930806210f0cc000a080023b02bae88014080004304123080125a428c007e80ea50001e0d76ec002408041ab0137a4800c051d6c001e08090b900177880460e9e2c0066080025934bcc0817001a3200184080327b00061880ae081248b00156c80b0080024b08002770420f50022259308002608002f900d7e48010082c8450000fc800c0803a67000474802c080268100182c8018081459d000a24813802b82c03e2081d1e30001f8802c72ea40002808001333bbe9080b6085523b00008c800a15ab30003c08000710423d8c14c0820c090008e080a008005a7214e6080b40800a67016848818c08144910020a0803801b6100030080109100c5b08084080e4af004658801e089284003a030d08002a,
  0x959ba8008a01a7d4002a427900001008285bf000060800e13b8b4001c08364ab00012c802608a3f2d00004080243cd6480024080157f060ef080280801b650724208072089e83d00005480c821365c00720d49a8027c01b9b0063a080015d063e1c801408000f1027c64802a13eca0001c4f31280056080009504be14800a08012231e667880360800af1007b54802008875c003a2763a8003625365c003c2e5d5c000c504c6c000e98195000281217a000424981ec00547257e4005c081430b000d84801c69522c0036080405d054eb880aaafb4f4004eb57048001e0819f3f001144801c2646e400660242e80026086644019603753001da0801b370320f480360801b2f17f370800808009850402408004080e0950011e8805609d8140040471cfc004208012b90035e880121e36b4000e,
  0x80396b000c9080203133d0006a08641570000b4802a0818b8003008000c1059e9880ea094549b0000248120080100300b22c849e080d577004908803202a754012c06a034001208003df00503880304f0ee8002808001df8a14e8801801a4d800bc0800281009b80800a1ea83c006e080b4e300403080f62b8c74001e4c61f8001608000d3232a1c806e58912000480803cdf020050801008008bf0025b0802a08000b3142314803c43236c00bc087119d00002c8060080333500203c80581e291c0050080008b080012502e865018446f794008a020c4005400811461000840829a01f9bc000208001c9386008800a04a5ec000801de2400067abcb8004e09365a100002c803a0e2ba8017a06c30c001a0801ec7110ae08018ccefb00042052354001c06383400020829fe90001108004080045d0046988048080a2f700016880020802f4d0141ec8096,
  0x80c1c30002f88052694fbc007ea6a778000e08089cf007f34808e080051100ea90801e08016f900b40c807208004ff0438908114080f8dd000858801201e684001a665e10000a08005030079bc802c0e845c001e5a3e38004e01a98c0036080075100a2a0800a08b734005a08007eb008b08806809cc23b000008804c13ef3000140805b250015e8811408134c300032080ac0800199080024b0471d90026082b7dd00067c807608006530198f080920859e670000ec8288080006d08000b303b03d0546b0fed000164b206400420718e0003c0801307002aa88012082d4d5000114807a02b570003a08005990088748074088b6bd000044801810cdfc00660804bb30259b88004026eb0008c0a20380004080881f0003f0802c0801247003ed8800a081136b00045c800608011f52942b880600802a5f06c7388012a44dd4005c153f8c00040800239172fec801a042380000409ea59d0000188054,
  0x2b3b9c001a1b5e88004208003d70076348046124968003609854bf00002480ce080021d856ba0810c081c11d000a98800c080008908000ad083a91001204da240050095451100001c804608000ef074fa080d2081bf130000fc806608007450c495080020f84a4002a0800b1101421880360fc8240010050184004e02ddb0003809b6c0000c5ca9680016080c5510003b480a8aca09400f208108cd000e68829465caa001f603e94c0068080b7910001e48082456f60036208d54a900005c8040080013700de84803c04755c00960806217000e58800c06a4a0001211220c006808042050071cc8016080014b054fc0800e0808ce90001dc801008001f3012aa4800e020488001e0800bcb010a84800c08009d9082064804608013870107e880f818b9a80052cae6e40020080064100755c803c6f8ffc01a2080016108001cd0dc57905360be2d4003608bb991000020800c,
  0x172344000e088e9a3000088800c08004c1077e708084a98c58001c08007510b3f1080500808f83003c5080a8c8318000700805071000960802c0800cf134a6a880280819787000a6880380818c0100020882aa025c8c00d2617af004340805bc900182880241728a000b201d8d400200a306400467b44d0000e08000c51c48fc8046081189d0014e8814001d4880060350618001c05fe5000200808d230103d080228db1cc003c0802b99069d7480564e44980024080254f018ce080960801b37000b5480180800c25002bb4802808062dd006d448012239490000c080147502950880180495a80006456a7400da0800ac10097d880ac7b1c50004ea92bf40026b32888000c94c0d001980803775001f40805e08004c703606c80860800de702994880820800925002124804a089f21100002086b4082ae8f0009e880100d2498003008044db03ad888006,
  0x7a1cc0008bcd59c004c0810661000534800e4e31b80030097979d000028800c08003050057e0801cd1afd800200800a97003568802810f0c80002028a2c01020800a7f037bb080b408008ad2b0c18806a08000b5080044503198d42ae08000c50f2048806a100004303a7dc80cc0c0b4c018208031ff006e7883e808061c7005a78802a080109100696c801a0816a810000d080181c83400006081013b00052c80ae080130d0030388058080029500fd9880666142ec00380808ab3005b94801802a6dc000c0802eeb000754801e87cf280004100000b08001397250a140141737680006c748ac001c08002e308002ef00eafd007a0801ad71c4600800a0800745108804802c080265300244c80641cead402b80836c2300006c80420273a8010e080016708001a3018c5501d04911ac00f40802a1300ab6c8014238cf4001608006fd027f6080360800871005de48116023038021408097f700126080180800d810048f08006,
  0x123d10006c085e27f0000588040a69a5800c608006470103ec80f201a85801ea0807e6b000b4c853a02d1e0004a2cb3b4002217eae8001e0ab564007e08016090315f08044495bc8003c080010748871080060801afb00405480240809bc5009e44804208000bf0800115091a7900700fa18800f036de78002408000670c0e7080a21479cc0044080d94300230c801e080089b01d4c8802e2153dc004e080038b4c6dd080320804e0b000f048006080100f00ad00800601af8c001c022fa400325700280006ad78cc000c080013d08001a3011225002a0800251017c60804e38188c004e08054550096e880480627c8009029c0080072085ad0300002c864037953c029608038530089a880340800c9120a0008012081cb250017348012081b5150006788020080006b02636880fa041604000808000a75d823c80041eb64c00120416b80030080023b0df3988006,
  0x80ed5b00019c817407180c000a080189b000ab0807813a5800018067f50001e36ccb4005c30d0f4003c020d64001e080378d065ba8801c0356d0001a11264c00245ed6fc004e08006f10800755003419002e0ef85c004e08008bd05e260804e0801bc50102fc800c08015250086048024081ff190004a4802a9b90100026c34e740022080305b007c808066080011b00e79c801810617c00380830eb30002d4804c08011a50058d484dc080463d001214807c0d3c8c001e0c99900066080019900d7dc808c6562c400300800a570045dc806408011c5004fbc803e0800b0304c298809a3483e4003603901802d008071ef0003a88020a07198007c080a8c100027080080800923003f80800c49dc3800241473a000545cb568003604c534002a080c4d30001b88046099624000e082482f000170805808001330214e0809601ec240062,
  0x1029980076080064d22b38480120584e800180800a61001e18800202e3840076080364d000e2881b89939b802500801a890867d8802c0801ec100b1108018083ae8b000040802808001d35f98b0805a080028d049a9480aa0826c8f000088804808000c10aae7880240800305005e10800a038bbc0032031948009a046f2c006c0809da900039c80aa061f1800de0817d2f0025f480040800095080009d0c983500182b2a440030083c2fb00003c800e113858015c7de67002c8080003b0ac200806c08014211d6718810e0806f83010e6c81e011beb4015c083504b0003848032505a5000120805c090005548004080014b080017b06666d005c2717ec006c08ebc4003a080009502b20080081b1b70002a089ecc000a021b88004457250000461808ac011a0802e6f000b40800e5c851c00781a09ec010c0800a21689f1c81ce080077302208082300800bc3001460835a,
  0x8011c50029ec801c080384700191480180802a65003e04801208028df023ca0801a080103904129c802a080160901cc28813608010e70015cc84080800089234654810e0800eb1005d00800608061130003b4808606d8c8001e25a87c002408001c900a73c80846fb3b40066080098968081080c60803551020c9c81127d36a001d4082bf6d0007988066080249b0025a4802c61d1ac0006080ca09002678801208000b507675c8034055a7c009e0800de5035ec0802e0802b27000954801a369790004e0811e990019e4801013490400aa047ce000369f26d4001208004090163f0823a089f9fb00006481f87f08a4003008004ff03185c80280818103000bdc801e019740002a15711c004408008f5031d2c83d2080144d059240801e08004b10decc4803a0802fcf0032d080140800f5907f70880220816df300023480420866545000120801e0876f5d0000548006080085f004ba8800606f48c003c080219500c8dc81a6,
  0x255bc4004402772400240803e870012648070080086935f37c81b04cfb9c004208008e112fa80801a0aab4c00d2370dc80004168c60007e13f3ec002c080c839002ec4804808f7b9500001480540807a2700e4a4808a0800119014300801618105c0086080042500b288819e962aa4002808095e9006da485a221b3c800040800f530052b080900818e4500009080500813f19000850802e08054f7002fac814a0642c0000c0800fe9000f788014064000000a24dc2c00200800c61002e4c801608038d700a0808012084b8d5000054801e026ee0005608018c7003c94802808001b11b090c800c080619300ac4480620800f7f0013e88046080d74d00078c803c0465840048038c3400440803577008c6c804202a428007c27c93000b008004b12ca55080dc081da5f0016c8808c080443b000580800409496800c00800a6301ab08812e84d6e400660800e870049108012,
  0x17421c008c08b78e100007c8012090832500002084385a89b004a208005150047dc803608013ed00558080200244c0000a080289f0028d480141f724c00100820741000564803202cd8000960251d400041e1df400120800407156f48800208016e11b4a14801c0804b43000624803c0800ad9044c04802a1d892000ae0803029013c5c8018080003d08000b30f6d2d000208531a900007080a8278840003008039ef0240e0800a0802273052b84802a3075a80044a54d3000828133b400980800af30299bc825e0bce000004080244100085880bc0811a4d000280801c188cb8009c053c7003d2080148d0822b480440818901000fdc800c08007db015b148006b2d9c000400805ed9000cc08002080149f13c244803a0825bf500055880240823461000480802c14a1a8004e080032b0b7a34804608e800014c080085117796881de583af400368b9ec0003208242c0064,
  0x165024000c0803a8700227480e0080015112525480120800305465f58800a080326f052a04805a08118fd00129081e6080204701956c821e20019800be50445c0054080042700ac74808a0c10b0003ea1a56c00c4080019108001b103d98d002a08020110025388038082ad1f00006880841a59a0001840af90001c07d7d80012081e1f3000a8c803208008f94097f0801837f100005808024af02a81080241c6b1801dc314690007232776c007c41a81c0332080014b08093080041032d80062080074fcf95b48010079b0c000e01eb4801b623279c019c08b7ac00600800119092934803805c28400580800359092db48026082223d0005c8804603618c003c080c0f10001a48012080051100d71080428d83f40068080021d14cb4c800a0802f0b001e4880180801567000be880020800a570051ec813008403c002c08000c10800125021fbd0016081275b000810805a,
  0x8000a30be9a48036212e2000080800d01004010800403c5580006081540900030c804e08001d301332080360800301029afc80aa08004cd0156208084031fa800a6153d44006c08236470006e480020810ae9003a70818608043e700e984829808012b50c2964803608054e9000eb8800e2913d4000a0800d3d019f6880740804fd9003af0818a08041b7000aa482b81c3bfc000e1221b0011408009850b1d88809a4d229c001a080146b001b40800408000c5015b28801408000892400b080a01580d0003208004d5005a34802e080020900b97080420330fc0024080359b00ea9c801405f2940036993a70003a08225eb000084801a01fe08001808023dd11fc088096c7669c001206d7180076080281b0007ec801a0800cbb06df78801e13691c001c08002950100148092080269f003a10849e080baa30002e480220800679009270805408093d70002e880320856c710000ac800607c2f80022,
  0x804be3000d2c805a0ce148003608026050045848038080120d290bdc81800800e8f00185c80425b7558003c01b290004208014590034f4801c03452400200801115043e4c801059bc4400180800047045954803608002a100d3c88014035350009c08004250151d8805e080090511640c801e080030100bdc08036060f24001a08378830000e0807008000b50954c0805008038570073a08058080139f003db082040800dc7003f78825808000b3038598809608018ad009654804a08000ad08000c51cf9b90034ce17b0031808003cb1d8020804808000972e2990801a08003d108006df004115000c3f14cc00120801e95000fa0802a0f87c400609382b400040802b1300996c801a42b7d0002a074644008a5de018000a0806f0d0002ac80920d6af00108088af950000e080360800b570026cc80060a89c25000008801808027b3001d1880280812e1b000108803e080236300074c80780807c1b007f64826a08423f7000038802e,
  0x800f0d01cf20800c08098cf002b08800c045d50001860c900001e7e40a4005408364c00a8039bac03aa0805c5102510880f008244330006e88016bca53400540803d4301bd5c80120d0320008a02abac00140673f4001c08002093e675480ae390e7004162954a4000a089abe9000030800e080107301fe94806607adf800421ecb84007c097b24000608003df3c2ee0804a08328690001b4804e080185513bf70801008d645300003082340800aed01cc9881380816f370001f8809033721800500801fe1078538809608003e508004bd00c9c500160800515175020804e0800ab5008ed480920800f530020e0804e08000a308006a301b375001208001b7009e2080ea12dbd4001231758800c6084873f00049c807c377d24033c0a42d4008408050470003cc80862288980342bd77e4002e0238c800321c1fcc00ac3cc954000c08003d100cb948024,
  0x54662402f40816123001c5c8050080027700d034803a0800527d55280800e0301e400120f76c00094080a22300046881fa11ac1400060800f47061cd8800c08003a108006c5004901000a12ffcc0042060408000e08004a31d2ed480161d3e200026377bc400300855f2b0001cc8036082fa590006e8800608348670000dc801e02a94000165c5f2c005008003770b8064801226dd1000e8342c00003c08017e101da48823c0800a3d0067108132100000bce4f8cc0b802a84c004408066e301fdcc80060802eeb001958800408034550016e0802a10fb240024080ba07000bf4804e08009ad0a06c880366a323c003204ef3804c254ceb4006408000f108001fd01692d00e00805083000a5480300856f4b00002c802e0806a370041d0801a0801393017e7c803a18b538002a5b176c000e0800de54e9a4880367871cc000a080025f236718802a7608fc000808104e7001c9c803a,
  0x8012c109a90c8004097c74004a281f380034080002b080006d15fea1029c080621d00470883bad3edb4000c08019150410bc803a08040bd020a4880f2080199900aaa48040098ebc00020802a4f007e40803008bc60005e080443f0006e480f80995ea700001480a0030e1c0002635f90000633154c002212ed60000c08000bf08000e303f349005405382000480800af36c5d90801e080031d126bdc8018404a6c00380807bd3002e7c8030080fe9b00016485d40800a31022c2c800e080014b034790802808000b59a2000800848bdb0004e0c4d74001e1a44d8001c080fe4b0003608024d95b58005a080b83900651c8042080cf55004ce08086043c8400940801807298cd4808a02014800360802519007cbc80080cd0453000004805211f74800b48ae79000ce04586c002a8017a0007808016e1000b50800c0802ccf017d8881120816547001b84819203e85000ea,
  0x80006b10edd480a808093110052d482d20494a8027603bd44017e080024b410d00801208007c90edef4802a080616f004cf8802a080a83b0009fc806e0a8518000409e31000180254a0002408026150aba38807405503000100811d53001ef080080800b15016f408016080187f00639c80f80e76ac0028080a0d90003b4801402a5a4000c080a2070002e4803c163744004e08001b7a35a0080b4085f2a5000218816008002810065b880fecb6914000a7f876800140800d2d0018a0804c10240800da08115010002fc807ca346c4013e0800de502efe0801408047c3002468807c80364001e608032ad0564b4826a08003ad0374a0802008015cd2035a080360812c950000f48024081228f0000dc801808456470002b48046080630d000570801a08002b30053fc800c29c4dc00820a9aa0000605610c002050a334003c088e140018080a81d0023cc800a01dc88001a,
  0x78a28003c15adb0000cd05518006a0268bc0038165d9401ea66a5c00104080159703dc8880ba64b34c003a0255f00014080109d007d488064191ca0002a0a044c002a36a6980080039058004e0810631000d7c81566b23d00016080a33100018c807401f7e400280a21ec00540800067232c2c804e050208003e081a47f0000ac801008004d5497874803c0801e4f01577480181b924c016a080813b000f70816e0809e5f007f6c83f402966400082a4874007208002950094888036080146f0011fc8022cc5688002a08430c004e0808369002778800c32ed4000420806ae1013344800e08045f5002ce0806c08dca7b000058810cb1ff3000fe080394103397c800a062e20004e162714002a10c8f00068076fa000341e232800442b30300066080219700071c803a04fb90002a,
  0xbfab7c008c080044533bd3480062da2080030d1f198000413203000bad27adc000608556cf0002708006080611b0061448036080eea3001e48806c12c9c0002028a18000d008029e30836a0801e05e10400440613dc007c484a4c0012120f00001e080f7eb0003cc809c08093a70073ec80200800a49084ea4808e080cd570017d0800208054e900406c802e08027b3071610806c08000650883688018080d1870005b881e60a815c011047e7e4000405004c001208036050137d080141e062800527b452400240801d1b004c2c801e080043f2300a0802a5e24a4006c08013af269724802008049e7001d14805a095a4002b0448c20010e08001bb10b774810802b2e4002608007eb027238810229a70c00340800115124fec800c43cc1400c8080215f10532c8036080204d003218801e081fd3f0001ac8090080721700034c800a4b9a680008,
  0x46ea38000e1185c4000457b31c0042086001f0000908050041830000a080293f075654800808010690039ac8016021240002c0446f80018355478004c081070f0004e0805a09ecb7d00000c819e116b50002a0800e7500141c80060879ecb0000f08096080300d00d8548068080130701be4481aa080074b2253808030a4d5e001e6082a33100041c804c080116304ba14805405a81c0008040a0c02ec08104b300300c80860804d8d019a20801c1f2468007a0d396c001c0311f4004408017e90127dc81cc0c984c002027fd3c00be0804c0f0004e0807e0dead40032080157f05dc80800a080026923df3c801e080010101cd70809c6395b800960801c73023a9c80140892af700002c805a05729000101446f0004808197bd0015c080500803259011860819808260530002308108d2662001440801fff01a04882160360ac028208008053700b88046,
  0x80011b1ff92081a0065aa001961b1ecc026604385801420800f470d43648002080046907ba6080769c497400788b581c00c60801b7302ad9881824d831c00040800c2f477a8c802075056c0018294664000a0aef78001802f5680020359eb8005e18489c0158080cec900016c802e0802fdd000b70803216f40c000427240c00b459888400200800fad068ccc81080802513000bbc82d620eea000b20800f250034a48074d2c64c0010073974006608087c70099a880064bd86c000208003710df318809a5cf69400504aa74c001004aa2400300809b270031bc801a0804db30064108010080076103c87080960800779027aec81a60806a910005a8836c0effe001c6080018d015534802601dc18000408294d9000180801a080043f080097100373d003608005ab00e6608004080742d002a4880720802b550085ec81e208003e5031c10822c,
  0x80050b078a5480300429bc0012080010dbd628080be38214c0032080438d000e608040082b8af000ba081d61efcd400121c3a50000a0805dd700027c801a13092800e8084baab00025880481655e800267f54cc003a7ef588000e02b5ec003c126d4c006ab33e80036c0823da9000f4880060807877000bf484220801b7f03c06880481cdb5800160800b5100a65c8030079be400320810c81000118801808000e513a8d880762dcf0c000c14acfc000608006fb002d7880320800755003a848048080230b00838c804e0801795048f588084178d00003c08002bd089b1880061c5f4c006a14fa4800381ff4780004080008b263a308024363fa800140824cfb000140805a0801a2f05071c81600800a750062f480300800d3d09c39c8020281c3c001c473ed400020977b00052080028708b3a4802c0323bc0114019a5c0076,
  0x1bbe78000c0b1dc0005e0843211000054803c080340f004df4800c0800a7f3ed21c802008008bd0208e480520808a0b00081080aa080128f002af481c008005c915216c8164080ddcf00208480280801ac90089ac80200800f250bbd14804608002a1a034588002080032b05daf4801e434228001c0dd22000545772d800260803161000bb4809c08e479300002c82b20ee4b00234d0665800160570b4001e080004307980080061b9cfc002c357ebc000a080187f0028f8808c0803871019b5080cc6281c8000a080006d080016705d54d007e0806dc30029588012092dfc00421f242001da027b3400d209d0b6700001880146790600042080080f343f9480700812b6b0001a480e407cadc000e0805ddd0038d8801cc36ae0000208005653bb28c802401dcfc004c6209c4051046a7e401446d1f4c001a08cd2000540800b15064cd8800a082b9bd00009c8050,
  0x805f5700841c80a083fe14001e025da0000c08002cf6f3be880300811a1f002b988026082abbf00005c802e080003b080003d209d01007e2ff9f400b6080149f1f9ce8805830ec8803900800761191b3881e801f83801ae08c6f40050080564b00a9c4800408003f5021ef480f608003a900ebc88032080ac2700229c800c136184001608011633241e0800e25160c006008006550035cc80d0384e34010e1de75800240800251008b80802a0900dd700003c80360800665016d40800809f339f000010804e0800a310065a4801e08013190f7648805408005cb0098b080300800f9503ffb08058c7e2a0027e08009434a389c801e082535700006880e80801ae30009d880c22b916c01f00800a851c965c818e0805029027ba88034080cd490004b0809e0800e71011984806a084cd5700012080080804505000c50801219229c00400800871002dfc802c0814d7300014c802e081199b0004c8803c3fd8c000ec0466180048,
  0x6a0780003a03e9940050080804100bce4801c08012290828848066080adff00046880d21fa19c0030039a440032080341b001900801802b030002e080468100ddf4802a081251d0004208042080b46500039c803c2710a4001e08041cb0006a8803e27653c003610520001b423e308003c6ebfe0002601f1d4001024dfd4002608103cd00317880423a6a4400c0041ec4007c06d1f4007e08000e3080022d025531001808000710800455070a410096080012506e5bc801a08009a301702080180886a41000070801229dd0c01ea0fc618032a01b2dc0354056664001408002f90a7ec4802e08072a30005288050178a1800a80806b8900a478802ec011040024082b3510002948008aae64c0048185d1c00280e4cb4000c0801c2b030a148002080d195004a088006080214111ba0c800a08004eb026c28801854ba1800140476e00042,
  0x8002230800301021021005e0805a7700342c808c1208d400361a5f600022081165f00255c804408028ed00134c807808006a30065cc8064080e0050029f4826c48bc14003c0e554c0040080019932af0c8072080058f242b68804a0802cef015bd4803c1bf53c006c85aaac001664231802f60803d9d0042f4804e0800853110ed0804602748c00540801f0103efdc8012184368002c080006b0e09608004080474b0058c88014080191b03c95080d608003df0f813c81f2080058155e7e08008b3725000280800257391ec08434101f980028aebc880062bdc88c000c061f54001c0819b7900075c80260843e670001b880121ab6940070080f7a500632480720255c000e008001670fbf00804c086a361000048801e555e0401a00653ec008208000b3515658800808001b108002d7025b8900340ac350008408012b502b968800208044ab006c0480423a6e20002a153d240606,
  0x8035dd004040805435e6b80076080002b080004f0891fd005425e81c00120804ab1007f20804e021bc4008a0800869b82d50834a0800c9126ec9c80840819f5b00025c8058172f1400300801849008b448522080062b0135c0803e215f3c0006080402104ab288016080030500c69c800817bd6c003c0801f9100314c801e08005bf0567e88004aa34c0003c0d9428004a0888d4b00011c8006080553d003aa8804c085a1b70000f0802608010f10191b4802808013d900a254801420ef6c005e0c6f30002050f030005808002a10acce0803e0800b650027dc819611e338000e0d516c004e0800653009440802804365000ce6cc3ec00ae021ff801cc0800de72be7208042081451300078c80060800851c337b080b05dad90005208eca370000248132081402f000d3880cc0804db1001ad08222080bef30011ac806e08007db0117708018080065b006d0080100800af3036a2080062c337c001a,
  0x800e59001d4c80146f6db4000a08003290078f080c808000290c9e008030080546d01b160802856457000060800493020c34804408121d9002d4c8046c23250004220ee8402b4097e61f000014809a0801343009f9081e63f8e8c0170c784ac000637ec280126081058300064480603118cc000a6676980026080040903c37480341f8234001a0f88900004099c480042080035b01799480300800611006ad4806003d56c003609f46803540800b570069f080021ea094006a080909d000fa880204ca8d8001808032f301c0d881c05edcb80332082425f00006480cc08c23c00cc03664c001008001af0800287027c2500602b7eec000e62c7b8004c7dbc200018054c30006c08000b3080015d034db9000c0837e170001808018080228700099080068da974000e03ff28003c0805b67001b50802aca5224002a08005150072288024,
  0x380b98001a8f2cac00a62612b8005a0ab144006cb1db6c0048449e2c001ea0e6f0000218fecc003a078d9800500afe88000408146b7001470801813ecc0000208010af048e2c800a080007f08000fb02c80900b413b3c0001e24de84000e0800fe9001e688018036ea800066847cc00123f7048000c0921e7d0000108010045e70004e08dc679000054800e08000c508001df045f59002a0800e57002c1480060800cf719c198800c0801b4f1f5ca0801c035c28005c09bfee700001080600800139033230803408000c102b0988018080040f1a87e880ba08a80400e60800a39002a5882161790cc02b8080118d00382c81020800b3f001eb88004080395b00b370801208000470800083057685005065a0f4008a18e248000a08dc355000054800c83bb84009e08030b9000650807008010e7036c90801e4d82e400780814a4f00012c808008005510040dc80ac,
  0x3816800125e252c008e08000df08005c90110e900306bff5800020859c9b00019c8024b25b5c0034080092f00c06c802616f868008215b604005008002590227e480520800eb9002850806c0801a17000c7881940802a1d0724108102423b8c001c080150b1304048036081a8f90000d884b2053c9c016e02fc3800de043ff4000a02b0380066812cc40018a4187c000608007450c0150800e7936540004080156b02ac84803208005fb006a8880d008023f9005d4880025854f4002e08000171153688002142f1c0018019d24000a080042500ab6080122a9084003201bea8001c080077923da20802c0801b6b0156b880303c8e4800a00826d25000648802408027ef02b3208042084d29300005480140b51a4004c080153706525c80120472f8000c67b7e0005408005f301cab882760800dc734194c802608005cb45bfc085b60ff5ac0036,
  0x2db97c0038081d65d0003348036213998007208004c70789d4836a08001e7013200801e080078d1028dc801a08002390800277029ad1000c5a12e801e408bebbb00003080141a05e8002810000070800115ab65890054080046902ddb080600800599129e1081626b24dc018608007cd0afe00802c080020900b258800c0957d000309e2d50006a0533dc01800803c3502b53c803226c408003c0874e310000808060091da5b000040804256b5040030080240b011a6480a20801f7b0c99b8809c065720006c08008cb006268802e62001c001e0802b55003c30804e0801b2f0331d48056035438003c0800977003230802e080f4af0005c4805408118510007a4830235873802f2080521b000b9480e601976800340805a5b000630803608034a5019ac480066d6308016408000df068c90803408186b30013688066cb469c01b2019e08000a08a75c003e080144524a888802a080f6df0027d4801e,
  0x8963a9000038802a0803cdd000b0c8018100002f08000b5115a850042080013d09bde08004020c2800320803fd3006704812408011154697f4817008004b12879748018080d63100394c84480912fc0218080549d000ff4800a105d68006c08030950009f0801a08e0b4002801fa6400320500a80024080298f0018808064082cc8d0005b8802c08f45e3000020807e04bea400600b8984003a0e65b0002a08010bb01656c8018080032b9912fc80540bc4840006079a88000e0805c0f003b5c80c406fd8c0012193290003208009f7a43654801005a624006e28d030006405d01800660ce61c028e0250e001f20da244004401f0f40066080004f035698801015307800540801b3b0019208056081c34300031c801801e4e400420800107015ec08040080332b048240809808036ad0030b080061063dc001e08023030475b88048067eb80052,
  0x6609180230080050b03347885dc080125f078b908034051a08003008001850c22688002080be07000f4c803008027d100bd4c8016080c395001ea8801a080501d01d65480160800083022d58801805cc280090080393d00b688800608000616e0a54c04e0800f31004d40803803023000340a77d8000e0512b4006a7aacd800140801bbf0014f08016080003b08001910648250012045600001e0a943400a40c0e9e3000004801c080125317ec1480601e71f4006e3e8058005a032fbc004608007db01ba388104139c60009a315aa40230080273500d48c820e080041b07b8d081a0080058f3e5e70804e054eb4004c039894000c08014e703fad480020800fa742e720802e033ccc00ea35c67000e408005a700985880b6080e311002254801c03f5340018087152b00009c801e16990800060216240030080010d048f9c80aa3b7da8000a0805e6900bc04800e,
  0x1af0c00840800e8f0057bc801c08000bf01a8148036080191b0059a0800c280bd800a8141828002008002a50deec88054c6b2f0002a0807e2b011c748016080486b000e70801e08021a102befc8024081d74002a08073e700fd9880140801085535cf080580801b6b000ae0806097f0200038019eb0004019ea5000240800653afd958800c080088301c29080780801835002460809808018d700469080180806d73019b808034146fb8004e08016f900a284807e414780004a190a2401b40937f5f00002486fe080363100b398806c081710d0003d0801e03d42c0024080064d3a58b4802a08096fd00a02880521215cc0006034188001408826ed0001008018080132d14f6f0803010e5f000366beffc00a61dac1800660c8b140060030a8c0036309fc00006080013700d35c805408037750131c4801a1fe90800365994d40058a08ffc005a,
  0x803b9b001a14801808008ad3f6d84805208008bd01fc6880800802ce100cda880609964d8002e08001b705f9648018080128f00404480180830a7900009c8008067304000a0803b1b000bb880780812761000168808a08000e5080013d0a7cdd005003efa4004608007d3641238805c0800fd300abe08118080179f0031b0851208455d5000484805e08000470800067061d71020a080485b026784803808038cf0009c4800c0803dc105e694806408f97c007a08357ef000698800406b910009c3fa008002686b3dc003c0808a23000a948084471ca4004608192bb0011a0809c01bfa80002051bcc003008001af013f24803614cf980010057cd800500800a970465c880962e13b40078080aae9003b74800a08003f13e1f48800c0817aa30001508164b2c6d800be080057700381c80980809f8f001054801e08020ab001ea0802808830110000f0802c08064f10099c8808a0800d8100ab1c80f00dd45c03a20800f4f003940829a,
  0x8011ef0027ec800a16681800140800f0b0028a080040800e21040818804294884c001808005abaa8a7c801e42214800260270d400241cb0d400be08ea9c1000018818877de18050a08002b3014bf48034124f2c0078051834003e084968b0003a080466d871400300b79fc00200b592400220805827000330806e080115f0015ac80ea08000ad08002ab01940100280556b0001a65050c003488d934004e11ae88000c1d4a2000262b2ff4005e08004a90339188006705bf400724ae12800068d2a240006020790001808000a72ddfe080a20802abb00102c800e0807d330002c0801c08009e300a9c88020092f780654080127d0022a081480800a81053550801e061c2c0026080e34d00179880d6031c5c0054080254f000e1c80364757b8000609579c009651ad7000140833d39000368807c08660eb000210801a,
  0xe228c00700802cb300abcc808620d3d0009a04113c001e056b20000c475608004a08c812b00001c806008001511f007c805a08004e10062c0823e5eec24015208cb24f000020824c0ece28007c085ad001be05b9b400545d9844002808008e11beb8c80aeb2dac0000c0800419ae9048800854c418000c08123fb000a008046a61634003007cb9c0042080090500303080060807b5500021c804405c4ec00340805cdd00030c801e7b99180068080017589105880b43a7a200010186f00000e08028d5002e9480b40801297002534803008001cf03fff483b20ba7c8016a06467c02e20805c0b0080e080520800b290041dc80300800c610015e4802010958c0046080160f0b2c508044196768007202fdec000606d2f80004080089b0104d0801e227d0c006c080bfdd0001a4803c9bde1c003e0800287aa2d0881b6,
  0x802149001914801eb54988006201b55c009c08965e300009480d008001330154748426431d0000b40800fa100f228802c08b9d29000040804802b390000a080014b013fec80e661913000360834c930000a4802203a56000020804b650016948004081fa3500045c801a080018d009920801808013d90011b080100800515009e7080e0083e46500017080360b90b5300000481c8b3c29c003008003ad024974803007addc001653ebd800920c6250500000481ce053d680390080550700f1d8800a034d9400420902cb500003080180829c47000240804eda532c000e1d5e3800100b5d88005408003ad5f3dc0801208000ad7e4404809e03f520019008125d10003c080a802ecb000b408028070020e880b097f8b800040971a0000e8630d4003c0802bfd0743548150086b7c01ba032f28000c08019b10188a080743ffa780010080009d08000d30286f9000e,
  0x12726c00320db088009a3f4e9c017c07e28c009a04b228048802567800100801bd90048488024080001f1539c08054043248004204a2a4000e0800b93004c2880780801669143f38800a0801e2f093ad4812208073df0007f080900841e730000708130080422f0061b08002080add1006c94801282247800643b364000321495dc003a080215b119298801e22ac7c005c504a3c00100800eb7002d84801a71e8e000180c98f000180802c2f006d408078057050037c08de8802de721fcc000607d17000883adb8000660a10d1900000c804e0800851019b188014b3ef70000c0802cb7008fc8802e08018070247748060080be21000f2480e60800d2b007e108018028340004c08001cf0efdd8809c08007ed005550802008039bb004390806c080440b00ed58800a08053f50016bc8008206e9c0046a1df18022a0273140058,
  0x4a211c0090080224f012834803206f89800c608036cd0018d4802a160f78001e0972ec006a080187d002148806808101f5000218800a08082fd00702c802408030c70088a48008025894005e8d03c0001208011590032dc80540800a490e801480620800b7b005390800a6a5d140026080011b054fb08012080094f00fc5c808e3bee3001b6d5c1ec00a208000174219e081260800cb50014c481620801f4b05a2708540080009775ecd080440800167a78a78801c08a5787000030800c082320900070880328d5be4000c0811ed900061c800a08040df00eb68801495fbc0004e334a3c000408010af001704800e3c6200002a08005cf080066500498500a2080043f018f58801e0805bf3000dc4801608000c74b900080140832ae5000058800601f4b4000c06644c00662c49b8005402a5c0005208000fbbc799c800e08003b307fb808072080008908007130350250066020350016008027af017a90808a,
  0x806a07017044802208013272540e8802a05151c0054cd7fac003608001a300d6e0804208015410019ec80ba08013571465f880720801f5104dd6c81760808b57000448806c080006b080040f051a41005401ef8800221a0b5c0032739ed0006a08028970006fc80540812eb3000f548014080bd8b00061c80ca080107b0427988078080092f05af78808608003c700ac3c800a062a1800240808413003de0802c08005fb014dc8805808011830070688224080416b000eb0811ac6ae1401ae080387100d080802409c2c55000018802a08003a1080058f00639d0138317214015208005bf44ed50800a0818883001284801e08003050bb080801808007f70095d0809c080016101bdc880f0c2dcd8002c0801ab1010420806c08173e30026a8800c0802fe7006fb0800a08000e501013480140801bd1002a2c809c089a44005e0817551001d4080140801e251a51c882e208001b1024ac4829e0287e80062040f4c0046080a6510019c88072080111521a56c809c,
  0x801a2f0012fc80204f6024001619d4780018080015b77dd98811c2059d0003a067d040084259bcc01ce090258005601ba6c000a0800527055fc8802c080025708002f900862100240800c91004f88804e08007bb01a2cc809a080993b0001f8805603236c00ac08939e900003c81ac080321d0172e484de0800e6b0284708030028d1000140800653008a58802808dc64300001880020846f250000d480120800125104750802a1d7cec0028035b5c008a080f7bd000588801205d96c000808020fb00079c800403ca44000656a8d00020106f30009a08051c1015d2c8056028eb000460801faf13fbb4812e0800c119beb3881a4080548f0270e0806c082caef00089880f0080150b02de38820294a06400260935c8001c13fce0001208006070e3dcc8042080075100d0f880063e001c000c07943401ca1133c0013808000ef03fa108210043b700012,
  0x83bbf100008c801208005bf00de688078080013d080046300c0c9004009aea470000188042080e22b0002ac80481886340008d06aa40016547e7802b40228500396080095946b43c803c080065b03f764800a01eac8006e185f24005e080a1a500054080420fea9c0018248f7c00324b8168010c08000c5070e30801a290fec001e6cfce000520800595002f9480d208129d3002418801808360770004f8802c0813b290000d0800c3b747800460801e25003174802a08019a3017538802660c0ac0034081f69d00096c801e08000c73a8c7882540800b1b002540816c075948007414458000ea79a56404de08cc82300003080020bec1c009a08009ad021c1880261cfdd4002e10f710003e08032ed021bec80120834eaf0000d0801808004090cc5c0801c0802c23010608802008002dd025cb8801006d518000608000e31850f4801e0a1820000e08f096b00004c8070,
  0x8e1080058081724500133880320ed65c0064080346300227480a858926c000e3fc710006ccf5378001658ad9c00960222000006228474001a080215b009ac0807e51db14001e0800f6b0240b880820814183002d3c805a08000970249f0808608000e5038fb480c658d288006002be8800103101b800320fb2b40024815344003c080305901fa2c845a0810b7d000480800e0c1e843000004801684f918008c1b12a001a4779ea8019264be5c017e0802a9701e9488024080042d7bca508018080177b0c5040802402122800081004a8009c161870000408054530058c8805408053ff002400805a080028d6743f4803c0219cc0006080ef270006a8803c08010af005070803208137e10004cc80360805e3900c980802408046f9021c98804c081b635000120801a024784004608003fd00aaa080f008003290b22008194080475d000a48807e,
  0x80269f000fe480b0095358900001480943d89cc000e06a280000604e68c00220803b5900099080080800449472a208016080085f0048cc8044080055d03ebfc801c123f6c001a08017bf14f200800a5f6ea40104080c031002554811e02b18801bcbc925000bc0868cab000068851c0d4a800040080008b172e0080c2080d9910021dc802e0532e000123da04c000208013d50022b880a8080328d00b4f880160811a4f000594801a080045500b51880780801ca307b77880ca0251dc00320802ea500b3e08024060a58000a080e915001b9c802a08002594c2ed0800208178f10016fc801c56a66c0014080394101deac80c049108c0070080007f02427c80e40800239040e3c806e03e9d8001c09849000c0080ce8f0029d08138080371b00282081f83bee9003668cdb7c00389e1f8c001808001cf01b8e48072d98760001c0cc3a8004a08001150127ac804e,
  0x499600054080bc23005b88802a0e81fc00a0080006d024fcc8078080dcb5006234804ebd6d08000c061f800068080246b000e30801c233c58003c080001708002b3603901001e256b540002c8b0c00024080dc3f0002a8800406363000ce0816abd000794802208021490023d080180a43a0004808001cf0c639083c01558b0030c1d8ff8000808553cd0002d8802208009f50081fc800c191d6c00329a41980012c7a4f400c608001e7067b8880180800c770075e880040801dd7003d8080540801f0f016c0880261afb94005208003b9080063d0064f900240800bcf03dce0800c01ee8800080800853002ba880361946fc004e0800b6f0025d0802a5e90e4004c05ca0c00a23ee2c00192080139f1fe0cc85be6c4fe000981f5710005ac96d040054080f155002d7c8054888004006a080e045005fb8800e0803f67004414804e08093b500bea0805e,
  0x803899000834800e34be20003002c180000c3468e8000a080003508000bf1d1abd0026a92c28003a9038dc00200511b400420818fb9002330804608005a711118c801408039cd07354c802208018770e3028803011dca80054145dd0001a2bcb7c00b4080319f000884805a3ee180002a0915940016cfe10000bc084f0cd000088802408007cf24604080ae2748ac004c05970c000201a4280036c39ddc002421dff40202081a0f3000bd0810e0800ffd0019bc804e37bd08005608498c00282f44d400c8ade3cc03d6080134308cfa08018080006b047730801a080016f080023b06c9bd00641c4ea40020c6298400300801d7d000ba4801608107950008b88008bb73f8005809760b1000018808c080026b060dd08028061c800066080021d01d4fc81e24314b00010159930001a179e8400180637c40006,
  0x8178cd001568804608003fd0040ec84fa0480c800720813df900136c804608002d7213258803608019150120cc8042081b973000f48800c0801a87000b40803008010212200e080cc08004bd01c878804208015170e1444803e08003a100dd1881180803afd02de888030046f38005008026590010d8805a08007515bf06c802e08006f1830cb88072080006b08001e70271d5002005dfd4002a33ad50002e139cd4004a08024f7023920816608015d704c20c8102080064904de5080380815c790004a0804c081048d00151880320830efb000064802203a86000325e69f40094080002bb7f59480ce0800b5706be28810808007610050388064028860000203581c00960804121001690802208031ed001f8c800c0801df90021fc806c483c8400f00800cb90836f4833005cc94000eb60f2000062d811c003c863b54001e99c8600012b802c4004c0804eaf002574835406de0c016218f1f8007e,
  0x68cd4003a08000ef080013912237101cea1f3ac001e0801025005ce880260807d7500143c801201e96800062160bc001c08086210141fc800203826000600d93a0003c0ad9080022366b94001204260000120bab94000263dc28000c26a14000222c768400241c143c006820da4c00420803f370099a0801c080337f027d6880080736b80058081af170001f882220800e87002afc809e01e3c800280d07880132d34db40320081e7430005bc8034080443f02772c800e41b3f0004c080033709ae48802c031900012008000ad545cc0801c0499f800120800b2d00249c801ad26a10024a403f4400140803b110006f4801889b1bc0064b91624000e0917e0001008021f5022d4080441a7998008e08031db014cdc819a0b3698002208011e70019d4802c080056500f304804e080016104c450803c,
  0x80782b0013c480720806367000490803608033a10036bc800a08002dd25b510806608006471e29f4801808007f70ca94480bc12e074005208004490954a880080800b93002c9880c40f1f80000c4051c80044bc53a000960810da50041fc80160c8f28000804506800840803037002e9080180800185028940800a080046305ffc4803808000ad08001151395ad005a080609d01aa688052080597b02f64c803004ee9405fa0800bfb268b30813808016190ec6a0811a0800685043bb4804207d98800080800b510220a8801608036f701395c800e0800acfbdf49080a002169000cc08001c1008298803c044c4000240800233006fa88032080296f03211c80420803623007f30805e76fddc001a0800623008660803008001251024c080180833b0b0006b0801e08002e30095bc800c08f5b85000044801e08000431bac0080068c65cc005a08142a900014080ae0813f270000f486b28506800066077a9c00143340b40174,
  0x324a80000c0805c87003678803008779ad0001988030092b080030100011903f6a8801408005f31998a0802a0c7e34000a080098538ae28800e082211b00052c802e08004a96e9c4080a28d6c0c0050080009708001cd0700fd0376080007f02e23082de080319100a39c817e08001c913a0e880188cdb580020080040fb985e880820f120c006e0806f7d015a1880580813e8f0004c8802068a21800460800be90cdf1480200800a1f007a2c800c5f822c00301f14dc001008063e9018b3480200802d7103ee04800a02ae4000186875100018080079f008760803e0801345084b0c800c0800e21084a9c806c04fe5c00843ce9240106081e45500126080380800469026b1080dc0807685000ca8817c080005905474080ee0805209013cbc85720800bf5024100808a4662d4000a08000591e91c8802c2b2f8000180932f0002223f1b4002ad2bd18003608004c727efdc802a0800443004e488032,
  0x2e640001e01e7b4001c0800061080011918cb95000208008ef6b08a88066027824001c1ddec40006080bfa10053b880845a7530000e08b81bd000034808809f09c0044071a4c0124080002b0a09ec806c08002cf4b4d4c80200b73f4005a682b0801bc080064901a41082520c492403fc0800779038c548052080681700be50806e2a3884004008004e15f6274805a8aac200030080086901d1c0807a0801069005a04803a20d378004e08006ad0a90748012834dc8004208012970136a48072478d10001e0801c1905280c8002080690b000410803609208b900001c8004c7e6cc000c08001990f5f64808a080085f138750802c0804337010be88010048d3800240b81d0003877042000e8a30fb0006c214e18003c029400000e0804b0701588480224aa1e0001a044194000608002099956608034080009531033880120800bf5469d1c802a,
  0x38148c000208107770024508004080009d09466880c008012bf04a71880b60808cc5003f1c808e080003b07bf60802642ac7c00580800eb70aad0c800c0800aed01004480120801e490135d8804e0802327035a3c804808030fd000ec480c00992ec300000c803804961c025028196403ec08000c501df0c80b8081041b00147c805c698b9c005a216218000c0801051006760802e063da400021e230000123c07ac00068b9c30001c299238001412b8f0001608116e700105c800608008272a334880540804cfd0086d0804e09a11c0008081a75b0003ac80225bf02000120440dc002408004d50301a4802c08009ad13d59c802e376380007808003cb00b1908188080007108003b90f028100d29e30540340080410900c6e4806c1e7a1c03c008009e302ac9c810e080074f02dd98804e023b14003607b1e0001a0804faf033e0c80060800d13168a608006080078b002404802a,
  0x5cb54001608133c7000a80801e08009ad07fa4c826608001df133ee883f60c6154023a0800f5b00335880c6077114005a1b59680016080026b0240e4800808008150440fc802808000890b7bc4800818217c000a080094d0021788048080009d02b81880080604d8007008006836791e88012481d4c00180800bb7097a34804208007ed005670800c09f0d800480802303001f98801a080188f07b644807c0803d030009cc8026080002b08000973d58b10052083829f0003248006080007115a20080022f2664009a8a79c801d0080095f002a98835412ae80002808005cb039b70800e197c8400580800443080048100392500060c16f80024080036d0332d0803c047118007809f400300001880500803c71009db88004c5190000360802db5047f3480482ff7540050083f46f00036482160548d8014a0b5264005418788c0006151cf00010111990001a44744c0034,
  0x82c78003408003ad1bc81080080800a67daa3208058080030500933080fc08000df0300d882600806b1100179883ca32d3cc00a408df44000602ae9000040bbf68000604403400840800d0107faf48026080013307e65880184cab18001c167ac0003c06da28009e080016760eadc8036080236300e26081187dea700008080041b0045a0807e0be335d0000048010482f340014080094333899c805e081a99f0017a08018c4fbf000740a7708000608001cd0d3a7481a8080004f080033d0c426d005c84bcb4048a0800685002fa080b4080c3c700733881340802b8d0005f0800a08001e708002390219e500680820135000fbc800a08003b3133a888012080065b00345c804e08000430524b8803c080001d18d9e080800800cbb8e046080060803071009bbc804e0f4e8800282055780050081042100275880d208001f700824c801c072f9c00901eef1c0122080321d000748801e0800b6f0137d48030,
  0x8adc600010080023919524080140f07b80054173750003c080063d004168801c4016400066352584005608005db008b288034080006b080020b131821000e22a32c00100393b4002c0807c730016fc802e081810d000ff080260801709042454801608010213e8fc88002094ae400d0032f64000e08062e9000a48804c772c2001ca77935c060608010e7030980802a080157f003f04805a024e980070080c635000f488018333618003c117e1000180267c00024814f38001e199674000c1b761400020268a000580800a81021cf0800801e920001008001cd40bfc0801eba51cc0038083257b000064806480d1bc00a20800ffb025db8800c0803e81049830801a08000b312028c80780dfad4011a080db670004e88100cc16f8002c0fc5c0000c08008270dfa38803a043cbc002a08007372a546080321ec6040012,
  0xcdec00014757cd8001c08016750130e0801e03303c00780ec844001208025cf03edf0803e0800409101ce4801c08004ff004a4c80020800c2f0036f8801208c3840036bf10b8005ec4559400060b76000054080026901e6a880540805441003990806e0802e9d04a53c837802dd34019e080bc990004288328080368b0079988024087a39500003080420818f3b001404808c08023f30032a4807687bda8000c08055d90271b080560827bc00120808249002b608034020148001242e2a400681c36f400a6080017b0277f88056081653d0028ac80420800059897f888004138fc0000e1619ec00540abd3400160800443006e708032584c2c004c08005952b28ac809607645801740800f29023c4081320b921407080203c4000e0802ac5005590801288183c00120807fcf008c38800408005177e38a0802a081ddbb0009cc810a0807a4b0002f8800c,
  0x8001330141c08014ad9758002208050c901cf14803269373000480641e000580800e7543af10800212ce7400280803edb002814807861deec000c01f2540078354174002608009070065188016456c3c00800d00fc01e40803acd013a1c80da0819b6700089086fa0800aab006384805401bc0c001405baec00240805683003884801008fbc8d00005480900801fa5002cac800c0dd5a4002a0810189000138800c08151b50017a0800608008f901cb9c800850932400040800161028b848026039490001206790c00108fc124001a129698000c080198100f160800c080809500026880360801fff025654807e080be150003a080280800515008e508092080035b04bcbc8198685424007008001af02a51c863e280ee000060805b97007b8c803c081d78900118c810808885b900001c801e08082430011b0802e080083f00e34c80120804e1d000f9080423e36c40006,
  0x50229000aa041804006a03eaa800d4025f4003be0813d9b000a8c81b808016eb006d9c804e0805471001ac8805e3a7f94001e144cc001dc084915f00017880c008008a5024068812c080fe2f003e30800c08094670012c8802403ded00016d0d964000c0805dfd00053480422ac2e8001805d49800020801ec500b44c8004080571f003cfc800e08031f7001b108064080260500dc68804208017bf0bfafc8054a69614000c0802cb3007bcc8006080026510fab88036081f5530001d480800802033001444801e080364f023b70800a08408c70000e480de08000fb0821a0810e1bc69c051c22698c032026689c001008013933588cc8014080d50b006fbc800c0800bcf002314802a082a22d000088800618d4ec00641dc094003c0803275000e7c80aa0806bbf003d48801e1833ec0006556c30005419e7a8001e02b864002204a2f8003208004690153648052,
  0x38ce800120806f83001c2c802408ff7c0006080001f07e9008096080002b0f387c808c080011b04f66480841e8eac000a0804549000360800c08025190a27688060080570700043880480800683002d48801a1bc53c002a01d6f001a808198e5001f2082b808004eb1bf5d0800211e6b40006030b200036082d701000074805a13154000840802eeb00fad8807c2f1b4002ca0800e8f00708c818608009550020a080d808003378cd4508048080269b07cce0800808001c1019750803408003c71baa588008080159700254880060809a1b002ce4802408054e9001b1c805a080078dcc1eb08022a5c90c006e1d76100012147f4c002a12840800a0535e48020c080006706062080100d56c000380804855002f30808a3267440036026870002a3bb544001c08005b30112a4805614f458003401fb300032080963d00af3c80220724c80032026bac000a,
  0x3591400360805cbd01e8c8802408079250014c0805804e0f0003808001070a9360806603e0bc000a747840003c0826fd500016880320ea7040058024c2400e0080025703f044803a141180009608000d30ca13480320660d0001c6374b8002a08037d50020948014080c4990005b48046400bf0007a082ee0d0002cc8064080049d0226ec80920800ab552249080c4080da0b0007c882901310c8001e4bb324002a0b9a58001c07fda00068024d3000fa09159c007e0677a0002c07fc180022080249b08d6fc800e08002870345c88076080094d1ed32c803e0848a8700008080120801c2b0dfffc828e08006df53dd4080280899100060080047f2656b0800e0563440030602b3400960800b2d009d488100080440b0028688248080020907d468801c043440003e08017270037fc804201fac000905b20e000600f37600034,
  0x8004e1679ec0802409e628000608e278f00003c81800801df9033834801a0800eb1005848806c080043f2b8160800c0802849005618816008007092f11f8808c01aff00024202a18002e080712100462c804e29a210015008000e53f2a308158080074b2eb7a080ee085e6d900003c80020801f9d0da5008082025014006002472c0020143ffc0066080013908004a900ca71053a08000fb017b9c804e0521e0002208146c5001d648056080cd250009d0802e2de694002c080094916ae1c80102bc9bc009208012290094e8804003fb28000e080015b07ea6480046144cc00242f58840038029614003c0807a5701358c806050fa640052027900009e0be9c4007c08e33d5000054801e6346500024080014b080032b013c69006c080018500aa708036080037300e79c800c2c217c00720800061041ef880ec08002230068f0822008006530d8a50815e5ab62c027a08006d30f7a4081a6,
  0x809a75000ae4809c8f767c003c0e7dc4002a085eb4900009880060680a40048080051702966c808e02fbe000d40800287012158801e04392400280804b0b00081c809c08040870005dc80d208013490b15d0804eccf48c0032080132719999081c8080276d0a694080600800e75003980801c0800e6b1353d88060a920d8000e0800595010b0480041c0a64003c05d4740026195820001c0823bf1000b288054a7f040005a1704b400b0b4b0fc0096062f80017237f9d4028e0802135006d80801e2518440030039fe4002a065d900030092310002c01e1e800421a5edc00400800dc71adfe480a80811c5d0004bc806202e540003601f4e4001c0af374002608002bd08953080666c25e400c65075f8037c080026500dc808014c28a38000a080051704d664801a095ed0001008001377d80508018,
  0x8007db443c80803c080dcb50005488046097974000608002bd005670800820722000c464e648012201c4ec0108142f3c024c080ca3700053c82620805e0d0002588018080003d09c318801a08001fdcc937c8018c5ba8c001c29ba4c0032098108001608000df2183f4804a0800edb002ac880a205963c002211dc90002408007c9652278809e080198100740c81087b8674000604609000b81c9ce0006e327aac00880800a7fda7204800606b1a8003602534400d408001190240a480b2080f26900525080d2025f8c0054080f73100504c80ec080b1a9004424808e08005b3018150800c21d5d8002608015370064dc800a5c7b280044080095901265081961f835401c208003b303f3c0806e080079d04c8d4800a080024b0074d0801808006bba33020801e083316100081c8002080080f0898a0803c0808759007af8802a0803e05000e44821a0800e8f02922082a2,
  0x8829f900008c808408001eb01024c80880800f47002034800e0832d3d000688801c0909c00008073ed0005e091a27d000024816a08016f901cd60832e031c8c010808020c508757c80b00805c2f003f748162080103d0086f080fa0505ec001e08001910bfbe0805c080bc330025888018033d18000c08aca000400801e250155a0800808060f50004f08028060600003008002ef22f56080300801181001140800c1350d8003c080059f0087f080020bb4b4007028ca6400680806e290005848060025d8401e608000f10b239082ac18f92803420800f7f0ec6a48022042c90009206b7dc003406d7f400668687e800502d743800a608029030039fc802a0800653b806c8805408004fda94f108006080078b00297c807a0800517009d7080060800eb908b57c804608000d30f33a88006080be6f000204809208671e90000288022d6fc5c00907fc0a40006080015d00cb88802c,
  0x3ee0f8010408058b50037c0805844f010009608012df009c3c806e15f6b8006c080043f0075d08082028f14000208001e701145881fe37399c02c435611401da08e78db00001080d20812469000fec810e16d030000a086dc4900009c8018c6f7ec00248a395400120800125020e808050080033501cd208052080028d01cb6c809c08004eb04af4c8014dbba64004608112270000f080180233a00060080031300f960801808010c906f6f08050020fb000220804787000c84814408001df01cdac82cc05ff2400040807f8d00033c803808082b100175480221238d000da080e90f000154805208100f10044b880321304e4007604666800721de5540074080419301d36c800408354790000fc81f40829d77000074816c08003a10c243c802c03754c004c1a9904001e0809de7001b78800e41680c00340b1a74008008013871949bc800a11a1b00062,
  0x8060e90024c081b20a717401260801fe7002a7082a6060b6c001c0807589002244803e08011e700163080160264fc0012080001f0837c0808c23c698008408008270a4d20802e17cbec00980800d2b00c7c480dc08011d1012f8481f8080011952ae5c8012b8ddd8005a080009d28b17480500800ac1082354802e0801541001b1880140801607007c30804008004e101b2d08110082b23b0001d080642e63f800ec065bd0015c080169f00f14880180805d9500092882e2a70ef4005a094430005412dcd800040801db700cea080720841bc30000e480840450e400ae08094b5000d68803608034010238a4807a0800c9111bbe8824c60c9a0000a08006f10031bc8084083beab00006c800ec9d65800160801e710c36cc8012080a12f00b3b8802c080089f91a600808408002bd11f3d88022080260f000a5c802a08002410800257008ca1001e0807fcf0024cc800821907c004c100007f756aa4801e080296f000fc0803c,
  0x800ffb0252408048080064d528cb0803a080007f08002cf01c3d5006e019ae0000c17c00800d6083a3030004448006254250000e0800ec303541480660a4b780070080005902c688813808001a505e608862c080241703968080540808fef0106d880400485e8002a68ddec003809df57f0000148018080224f00089c80d60800dab115ba8803601bb7c00600807f15005cac80180800f67002d54800608027e3001230807214ae1c00740802b1300059c80220800233016d408012043d64001402146c003c0497b400045e0194001a64ec400070080136917b02080060e9c34000e42d838007e07ad34000408000a3019a7c805a080f0c500318080980546b00222038194006408014a1012e94815e44d4780004086280004e1c7c34004808183d900009c806808199ff001e448010c6845400260cdbe8002e0801105001d34803e08008bd0436c08040,
  0xa8178000c041290005808018d906b8e0806c2a76c80048034f9800f208010c1001124836a0800b9b5c8b008006541fbc003208002772ff410804c080006708000a317fa4900723164ac00308cdaec0062087d899000050803021ac30002a0800907020d64807208215170004a8804e0abcec01ec1000029ba2d14c0901c8cf4000a0800449012e1080020803c85045524805a08015cd0a2f5880340804df9000ab0805a08005cb45735c800c0a6a4c0158080738500031c8070085c87f00021c80ea657ba00540035fa0001e080044f4ff8cc80181cb5640008080a4ed00035c803406168c003c3afbb400200808fb3005854802408145e700314c800a08012d1002aa88014080071f624bc0800c0defe800a0081e41b000f48805a08003b92a663c80d41f3edc0006080016108001a511710100e4080001d08000491040690054080019909545080d034aa300044131a380040081439f0002288014,
  0x802965022268805a08002a508002f900c83d001e080008b095f38814a2081cc002808079af0008ac8140080832900fe7481060800c8300820880786874380042379d4c003208037a9004e10802a0800be9001b9480180800175080022d05cc5500220802b3101ada880749b7f200012081a357000134800a08031210042d884f408000950251c0801821aa50002e0ee5fc000c08010c9064be4807a0801cc9043118801e080326b003c7c807c08012cd1e43148074080602300d1cc80040a4f6d900000c805a063c30000c3b35f8005c24af0000d2080179b00106c81062889f00044775d480048080cdbb001228809611b5bc01260801d3902df408006080f38f0018f4801009f4d4000c0817d290000cc806c080620901200c8030080142110a58c801e08000c108000df081d99009608001c900894c801a080098f004478801006b328001e234894000c080172300d8b4807e066ac80246084711100003c81c40803b59000fa4801e,
  0x81000f0036f4815a080065b01932082ba0c4d3c001e080428301b0708072087a94d00003480103f684c006e2a425001120ac554004e08000831dac90801208a1029000024804a1a45080076080585b01db1481f8118ac400f8080139300a9648042080753d006758811ece652c009662f0a000500c8d40000627fe840066080089b07c8b880ba0801b4708a9f480540800ad9002a7c807617dea0007208000c501bcb4806208000ef0c6d5882bc081c58b0006c0800635d7bc0018032934007a01cd5000189ab260001002afc0009c08009ad0d59a8800c08003fd0adfd080200800869002ff0819609098403d20b9ee0000c080026504b4388014080035920fc608028056130003e0b84ab700000480425e3810005a0800407020b04802a,
]

theorem S0 : RSFrame.seg 52065339000000 52065339997550 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004511041400404451510454100450410411551144451050510510014014550410044510410105510110410015444101401010050444410504510041051500415414040500500154050455154011401050411500411440510010515410014554511115515554514044514511454551544514515155151554115514555455555555555514510455554415154515514555504154510514514455555554154555055111511555515551155555554555555555555551515455555555555555555515555555555511555555515555555555455555555555555555555551555555515555555551555551555555555555555555555455555455555554555555555554555555555555555555551555555555555555555555555515555555451555555555555555555555555555555555555555554515415555555555555555555555555555554555555555555555515555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065338991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52065339000000 52065340000000 52065339997550 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004511041400404451510454100450410411551144451050510510014014550410044510410105510110410015444101401010050444410504510041051500415414040500500154050455154011401050411500411440510010515410014554511115515554514044514511454551544514515155151554115514555455555555555514510455554415154515514555504154510514514455555554154555055111511555515551155555554555555555555551515455555555555555555515555555555511555555515555555555455555555555555555555551555555515555555551555551555555555555555555555455555455555554555555555554555555555555555555551555555555555555555555555515555555451555555555555555555555555555555555555555554515415555555555555555555555555555554555555555555555515555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065339 * 1000000 ≤ n → n < 52065340 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065339000000 52065338991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065339 <= b) (hhi : b < 52065340) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065339 52065340 RSData.cov b hb hlo hhi
