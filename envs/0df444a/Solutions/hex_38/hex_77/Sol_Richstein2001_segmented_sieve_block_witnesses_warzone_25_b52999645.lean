-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999645
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:15.39108+00:00
-- url     : https://prove2.me/submissions/b173b8b3-e58d-4ea3-b86e-99e0fc170565

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999645. Every even n in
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
  0x843b3500004880429cee5c024001c674003e8bcf78004607ba2c000801a02c0012057458000c080018505eab0802a0804cf30025c4802a081755d00017880040800e7d1a820080240803afd0011b88036080107903a3ec801a2e184800040811d77000150801e02e764002c1c784c001e08005d5002ec0804208003d70cd4b480520800c2503031881b20823add00016c856a0805beb01d42081ea0435e400140803307001f5480d2080ae23001040807001b5a000141a71e8002e08063ef00552c8072047f28000608005d500a67480662b8720001232a06c003808201c0010086e7290000b48020080bfe300031c801e08111470002508010080028d2f6df080180d82a000320a5b14000c4214e4001c08034a5047274805cb1fe140042023ff000220801ba700e3dc80440800dcd2b52ec801c080064d12294c803e080031d00553080280806ffd0012609634,
  0x7a18ac002016853c00540cd8a4d000004807625c590001e080093500207c80480c43bc000e08025810030f88016022ac400620366880016080a29b0016bc8048080025100c32480380c9eec002a08f7280090080f40900290880cc0560000400080007f04f8008050096d6d7000020801068e8c0009cda88780030080052f00bd488012080187100254480084803f40064045f84007806060c005419eabc00b008042d3002354800c0814db5000bcc803c040cf400fa08000e32638b081e201a5fc0016080491f026640801a14592400400808cb1000414804441219c00060801ca50505d88024265b70000a0d0f44002c0800f5b18368c800a08006110602d0807e0800ac100dbfc80060844b4f000168801e096fb40032081f5410007a88052082101900018c8014084dc5d00005c80483a787c02f81462ec04f208053470156a880a8,
  0x5afb40014c4cd2c00364bb050000a0937e9900000c8006088c12b0000f0800c0803445002778801e342e1c007a08006bb0023a8801808078350009e880b8057888012e08107510034c482ec040cec04f42a0cec00040802e0d06f18c801208064930261008020080076182c840803007ade000160802be700258c800e03b87800369de14c002e0800d0f15b7f0801408042b50004b8802215894c003e5fadb800781c44c800be080d387000144800608023bf01b5d0801e100004908000670c5455003201e7d0000408086c300a6c88042080103f0d113c804407217c00720803feb00c35883b401be9003de2976c4009408310c004201fc68000803a7180010181218006e0af53400641fe78c007a1c7b40000a12bf4c00480800b6f05372480020800107028e288018080275502cea8800403ac20006c08162550002588012,
  0x836e7b0000c48202080738d00d51880721fde440002100003d7593208012081826f000c7480420802fcf00bb7880fa08000c7014844807208016a90cd92080b62c78bc000601e1b80054036f80000604c48c00520dc83000120801e4d050154801e0800065121bf0808c7e35d801cc08000530cd14081ca08001f7080055100acdd00f608038330528408096088e74004c080365900288c8030081a4790001d4803eba00e00094267108000208017e1000a64800455f3740008073fac00700239dc01500800115265d7c8030082f2c0002081230d0011f8801684fdec00aa01eba8001c0806f530003c08020393b800028080480100ca50806e3044d403c608025cd00125883ae08088cf0002e4805a1e94e80036467bc40010088034700003c802c08006fd003464803c086cb0300012480b2080006d05aaf8801e08001f701143c801208151c3000bb8803c1d4a20001e,
  0x5ce0bc001e3b9ad80018081bf910019988080035228003a080035b1461cc80320807489005330804c044a18008a080771d000a4480483984b400300800773004764804e08000bf0fcaf8802c0804831001d00800a080045d855894802c0849231000184804202ad900028028bc002120e74340082081745f0015a8816e60eeec00e4080003b1fa81480f2080207d04e6b082dc122218000a064fd400080804b07000c1c8034080098f0110ac815e0800b1578b5f0811e0b643c0038080aee300606480306df784002a08636c10000b0801c122b080012080177b001b6c801e0800e35001c9880322213fc002a080cce5000920804686f2740230080377f000ca4819c44850c00062e6ad000680824ac10011e0801c025218001e0806e95002d6c805c12ffa40046080050900bcb880140801a11002980806408022a30007688014045c50013251d2040090,
  0x261ac400d60802f83006b88808a080040f00372c8008080e755004e5c808a080f5d10027708022080e6ad00090c802a872658000e728bdc00d20e2f2800280800095166068801a0801b050031cc811208003ad0f7410826608ce5a300005c8010038424003208002f9080030101b2e1009664ac9c006a08000b57a32e08054080827b0001c8806e0865a9100010c819208004430e8468828c07c02000b008002dd1a0480807202f90c00421192d8002208119530001d4800208108f500359080221390ec007e080125f0172b0801a0801073039544800a0800b03293718803c08014710087f0802c19170800c40800e59029310804a080027701613c80580800b11192924810e0800a9f007dd0833e06f6ec002e0801ec1076e488048088b829000078804e3f5c3400840338c4000e01c538004c022fb0005c0ad61801862dd97c022208053ef00086880840a514000300781600046,
  0x8267d00018080c92f0008a08030080006b20634080122075f40048080004fa93c7480083519ec0016085a4e50000f0803c0801c2b037cf88032023dd4005408061b5000704809a54787800f60801d9f0017dc81c20804cf300367880801719f8024a080076d153ffc81463400b800180564880022080041b00a83c80089c2d7c02262c7b58005452cc500062080017b080049300a27500160800259022aa0808a3e3574001e080352d0008d080060800c9d03497480b0122da40012038d40004e5f5ba4005a0804f7b003d90801601d6ac005c0802db300199c83940800f4707b9e482061c94d800480826c290000c8811a050774000a06df80001409f2be9000008806a095004011a08004b1232cb0802a53a954003808007cd001dd480640801a1100cc6c800e0862605000038800cda2b100058824460007e080098535223c806608016c30032288122,
  0x8002d70055b0800e08104cb000e0c808e0802983037ff880120801915006654801a7f5c40019c08005cf04c4288134080110b000e2081bc08116030008c881b6080bb090002e4801804d61402c408127fd0000ec810e080008908000b39907490006080028107f7fc807c080a1fb0002348026080017b63bd98807c2eb660001e0b973c004208167890005a080120800aa905c784800c0848ad300012c80369adbf800184d46d8000c07d910000c01aa48001e080929900c4bc8024bf0dcc0024080205101d4b4806c0802a9d010d94801a0800f470b6380801001dd6000560800cc7001e8c801603337800080949dcd0000288004080cee700561080e0080ba2b0001f08022041c64014c16a254003a080002f08000831931a101700f028000b4502d7800e4080210d00b4d0807e082162f0005ec82f4327184019e0c2c50002808045ef0025e080380c6c500036043f7c002e08002ef0ccdf8806c,
  0x8755050001308022041fc4002008008835bdac480480a3a2c000601c970002408005d5016f2880f6a8ada4001e080001308001b118e201001c08009710871088020cd115800ea080049d06286c8018080ca370075d4800479bf9c0042050928015e083f9dd0002ec81ea0806fe300a638831a4e54340066699fb80012084b1ab000364800c08007ed6ff19c804c0801525017b7480020808c89005bf0800a08014b1018534801205be78003e08006df01aa1480600875e39000034804c4a5be400320808d410004a080100807e73005a0080cc083b06b0005b881b21ecb1400fc080cc0d0018c48156096f5b5000020802893aef0004808009f500c480803c09376801084cc7580258080139f003648824eaee92400060227600006225c2c001608d5b23000018800c080f0ad0003308032080232902dae4802208000adb64af8805ccd05500036080e8a90002a48058080280d0006e48042,
  0x45c940370080103f047b5c802634bca0000c03f5f80024080015d061c00804208008db006c64800a0893361000048804a01b9c4007008016450c8ab4801208000951cea50805a09464f100000c800208388db000758809a080065504529480aa08003c74bfbb082a60800dd301efd48228094ba4002e080109d07b048800c0801367005e8080660801b4701b1bc812608000ef0800265021c4900b0181df800ae117c1c007c064e6c001e05dd98001e2a921c004e124da0002a0800607003abc80143b7454006c03064c001e027790001c1dac78009c0800c9d011fa0806c198588001a0802e7f000c5c80a02dfc5400c2080361100913080a0140670007e74094c046acc9140009a59457c003008000bf03fcb4810e0487b000f0237030006e01b8b4001e180088007c08000b308001190d2c61001a080015d0220248070029094003e,
  0xdda0c024c062604026c08003f103961c824057b19400ac5bfdc40002c098e00024791168004299b60c00f6053098001c080142f094530801808002cf005b80802a0ac7bfb00000c804e0802329070f508002610394000a08008c3003348805a080154904395c80cc080020b05dfb4800e080213500a010809c08000e51c83e8802222235400621968b000664d53240256080033504e1388030035dd8004a08d7ac500004c801c08000834fb83480540a1994001a080671f001c70807c964e1801a4049f50031e0801c09001c2c82ae08115570007b880240609d00006085f119000154800c1769240066080058f6fe240800a944afc0008ad86f4000a1ec10800060800cb32bfc2c80ba0423a80024080682d00ce40803e080026907d134800a08002930075f0805c90a6a8005408006df104e30807e08004fd08006f10033bd000a080089b49224080da,
  0x800455b4f8b8809c7440f0000c0801ab90008b88006080a71500027c8024080591b001134807e080002f08006a30aa7a9005c0800a3d001b508088080077903a260802a0c4f2c000e096fd000180813d050005808048080031d02f7108012080289703d15c800c6e9c54003a0802ddf037a4080a40879c5d000038803c054c80029e0258e401beabeaf800420238b400a80dcbc40048286f9c00f60d4918022601a694001e0801933032910800201a5dc010208013d500d1d880220f4e3c000608004ff023d4880540d7790002c08039b3013838802408015d700ab10800a17eaf4009e08001f705240080480f80b0006408035990885d8800e0805c89000c4c801e111dd0000c02a14800163258cc00665ba34000180800305298cb0803285db0c003489d99c003c08029bf0007448116088ef4f000020800a08009890021cc80600800c6d00d1f480f0,
  0x8080650071f082be0807e9d00082c82c22b269000180800355d8c720806203a27400065fe07000de8c738c002a0805209000b008010313f20002a22b03c00780800071080028d1e7c750026081bfd3000f10805a08001d3007cfc8088080b58700014480320a50cfd000008802e07731c001408021970105a48066083c4310005d8802408009fd00229080648cf748002a08043eb019e24800c8801ac007ea1b1a0003cd8f588016808005d126dc1883bc3efae0000a080ba29000f6c8026080cdc1000ac0804e09e85c1000014814403031c00240802afb000604803a080074f00d3208036095a54003e622ad8000a4722e4000e05df38001e08043af014e84801602d5a0002a0801ebb031644801a08007eb005288809a08066410033b4813e080006706a428814c08014b705eeb080be080e2f300261c805c3b8414007c080755f000264802408004eb218f3482240805c7d0012bc82e6,
  0x845f59000348807289046c005402a534001e35efb0000e08017cb000d64801e0b066130000088028053358009c08001cf019950801408002570060988036080064d1b3b9c803c01b5d400280800269017e1482ea091d6eb000040802e080bafd0004a487080d431c000e32f218004201affc001c0c3a2c0020080b9ef003b2c80361217f00022081a701001cbc801403d22c002e10c338002a06a89c003c080286100c2c4805a08000a708a9a88032080f017006d4c8028080004f07b4448002126eb000a20db17c001e4a08f000040800bcf4c4ad880140205a000ac08014b10065b88090badcc8007808003f54beb6880ae0b1f84007a08002e300ca58806408004eb142da0805013150000d0088686900006081f80800e3b001bf0804e08062410006cc800e026a8800180800061080006d12ff0900ba888bbc00b801f17c001a080094f005f908030,
  0x8008dd122b54815408000c704581c83fe08004c1d467e0802e25cb24002408002e35c2e6c801291420800261602740004036864001e080085d0267a8804a0807b2b0173e4801e08001750355d8800402a390009e08001b126bdbc81ba173700021e314f9c000a0834e1f0001b0805a08000df08001990fca8d003840400c004808c2eeb00001c807e080023993c400802a080472f00373c80f46eb5b400361cc098003608006f7502824801a080138107e2d8809a080451103ae0c80020808c17008080801001bc60007808019b1000c3080e4080184d086c2880660801a2d094ee4809e036b6002860800d870050ac80080322fc00820382800050080009712362080f60800f170170b4832a080006d1467e08040080074536ed6080440803c010355e8800c08007edcff880801e0808dcb0115f4800ac4cef00050080878f0093b080420801c7300552480a008075f500aaac8078d57224005c080097103091c8046,
  0x80021d02d478800408001754eea0080740806a93003328800ac62724001407da04002208dc6c10000188020080146f0011f8802a0248fc008208000610a7700802617212c00ea0800419006760807e08c820700001481a213fb6002480802e39000c7080c002623000240800ae70096c8802203fb1c002c6ac70c00603572cc00883147b400120d756801a008020e70871a8805a136024009c02ab5c006c080017b00b9cc80360800301302f1880420baf2a3000004803460c1740066703710007e441fb40032d72bb0004c01c21800300800493008a18803808069170008a881da0800335080042d01a41d000a0802197000900807403a4180054d6e8f000b208002771d2be4807808cc45d00003c802a0b6448006c080f5210013b080aa080082706b06c81da0db9c800180801885015ed8800408116fb0016508006080078b0121a480060870681000048810a,
  0x8001373dde48c0b80815c950000a8800e3fbb94002ea87ef0000ed81d2c00104bbe2c00ae080059505dac8802c080080503b2c08114a3287803ae08009f7cd41648126080148d00229080c4080033733763880140803c1100334080d2080570b0039bc80e4081b8930001948022160470000808000e30458808004080bd0d002bf88006055974000c5bfbfc00081f4ec400ac080a7c9000aec802a0800347080043f00b4190042095de400621f65b000660823b0f000f148070080008901dbec801e02b21800480800a21070a2880180801faf006258804a08ce34d0000448172085287100003084ce0b7f54001208000c12f661080800800eed0d9270802a08005b3cd8f34804e08587750000808034080007f080017f035959003e19136c00241c3564000a08005fb04f440807a08d94e300001480d008001996d30ec81621069f8029413c8c00002080354100129480280844abf0002dc802c8abcb40006,
  0x251e800500800259171da8804602844c001408002e7338e84801c08566ef000174821208010390078f88088466458008c08003cb1dcde080182d0710004008002ab93b3d080aa02ce940046080036d045b1080082b7000000a08000ef336d8c80202ce8c40006100a200066032f140022080021d1599f0804e081b677000504810202dff0007208009ef0572dc802673fcc0006c039d28004e03ae7c0514334a7c002c080c3d300040c804c33d29c00fc19887c01b60803eef00e9d0805a166c44000205c288004e0b5bc400ae080002b080075108b0a10034080007f036eb8c02608020e314b57480060e6560002e083408b0008f480141d760400240bad4c0016080022d08002c503da59001a08a9efd00002c802e091088d00004880e0c8b7a800046e3fd0001a19205c000c080070906d27c80700800257b9fa24800c38517c001a,
  0x200520006206f6bc00480801f0d00951480c042aa5c00e202839800de0801e490034a4807e080085300231081760d8c4400d0080033b080033d008215006c080110500b034805a62c418008c05c02000041774f8026002d118030c080004342e780801e08009f50082b4808e08107c3001968801a43f07c001e08234d10000e8803c080c3950005c08016080368f0628a48018279324001e0fbe68001a087f3570001048180406a7401c808001af143ee480120801597009f40800630115c009008006df00366480780cc7240064074d0c002408004b100cfb4802c093734001eb4880000104885e000120800fad01d424803c0800fb5037644801201ad60000c080006b08000830232c9001244dedc00181732a40086365b4800ac080262900be508090081da5f000d5080420ad304001e080015d08001c90924f1017a08002d7007584826608005cf015af0801c,
  0x80856f01554080140bfa680022081085f0005048008d63c94000608b85e500009880780804783007df880060210c400060800083080018d0afa510076080097100509481820859071000040811e066bac0090206e8c004a105c50013c08007b5002dd8809e084c43f0000bc83a807492c014208001a30bb3c8803c0801ebb01fd1080300800599003a5080180be44000203c2c8000060319ac00b2289950005608000bfc9d46c81542b407c00302d37a40050053ccc002a0801a2f0a5358801c0f15300260080044905d430802808047e100726080200800773094ea0801c0344b8003c082b085000c3080c63fc75c013805c79c002c497e340126bd8fb00022080253d0300548042080c5fb002d48802c080768b0009d0806608011a70019048012080083fa5298081d408000c5056ba8817a0841b2100011c80e808002e3060054804a0809299010d80800a080352d00ea5480c6,
  0x8b3dbb000044800c0818f490001848046081dfcb000db08032082b80b0000948010080005908000d30387fd000c530cac000608009250e8b1880782cc89800720815df7001fd48012087c3f10000f0804e080085134cc44802a080020b0e10008012d905b40050080217300289c803608033a30914308046080bae30005f480f804da1c03dcbe1a8401640800b9b013e8c8088080d8fb000ce4806e0819f4f000c088340243bb8003202ea44001c080031d63888c801e080440b0004b08048262800003e0808a7900061c8024080062f065414804e08049e7000f20801008001b7013080802c0332080016080228501647c804e08000d308002810209a1002401e468002c080657100c5c080060802089002d94808a080042d029a20801c470fb8000c080217d001a708402080041b0036fc807e027450001a08064ab005e2480960e24500048046ca0002e0824157000084800e333fb800240800fa1002ae080520804c0101287c801e,
  0x1f365c004411e14400aecb6cc8000a2c069400620802d1f004580801208000dfd2f5b4803002484400404b5c04008468e3d4002610d428000c01e6500042a9121c0082080006d026d1880fc7b5cd00008041c80001e080c4610004c4801608236ed0000a8801e19c02c000818ee6c001c0805623000b34801408007eb00f254803408004a31bca74801402b69c02c4d753dc002274df9000260800761018c7c802867695c004a2949e0028808011c32158d082c40800685032ca88028080b9dd002f58802a02f4240030058674002a058a1000422f7cb4001a065498002e08053450030fc80a252aec8001e0484d4005a080179b000a98800808001191344f880280800b6546e0d880023e97ec00c608043a5004da88070081f29b0000a882721e707c0192265f70019e082dd6700047c8030,
  0x6407000180800067036be0801e080543501e31481c808455c026411f2240030081c3c90003c4802a08004a90a5898801c080b309006060803c04c818003208007d30058c4806608101590021e8801808321b5000058800a0824d5500084c80ba080006bad82c080aa025bac001c08003b303423c80060e1108002408004c7067f2080e608039a100042480f0086341f00026c82340800f7f00c3a481140800e2706a52c80c08a586c007e080130d0015e88028080004908000f1850c09000608009a3005fac8012456df8002a2451fc00c808001cf024b3c800608000b508002651557e9004602afe4004e081c1390001508066080050b1d559c800c080189d0a497c802a0802ea3007248801e01f7dc000e080034708c2008046051f3c00b001f924003653ae48006a08aeac01f8080011908001e7051d4501a009a175500001c832ec931f801324b225c017c08012370013f4801208010f3003c88802408142b10018808022,
  0x8002950129fc809608004bd006558802003900800302f0fd800700800eb10290b880200b56c89000008805a0935ec000cd539f400188396d400160800c0714889080500801acf083270800444c538003c03fab0013e06852c0014475cc40012055f780030080735b0056f882dc2c15f001ae0b2494004804802400060808207001548808c0800bfb053600802eb79264001e631788004e02373c00560fdd6000541badd800100808c1d0005e8820a08151190000b482be076758001402416000480800d6930dbb0801204df3c004608003591d2620803e096aac0040080096b009d148050080060d1e78bc8066080010708001510160590036021f14016608000530800061043a41017c1d2678007e081c97500046480640806ca9004b2480363b9d48006608000ef01641c80ba080079d0029b8801208073030011f480025c67500030,
  0x80db850058e0803008032b30009c0808c0800bcb002b5880067e38b4002ab450780138087aa803000486980028080004903cd98805aba570c0012080094f0055b0805c0b9bb8007c279d80006e0800161071bcc8010029a5400629cadc00586080187105be24800208351190007708018175b80000a0803925010c8c801452811c00040808617001b84806602acf000060ff0b4004a08034ff003fb0801c08003e559d528806008000b308005a7016999001a0beaec004e3f071800ee08017270bfc34803e081d9ef0006b080840512d800225eeaec00a479d64400660800b0300c8b0804e02827c008e0800709013e788150365268022ecd0b3c003e038ea0000a03915c00200235540042055c88004008002bd0963d880b40ccae003720728c401b808018c700093480ae080c8db000830800408003558862788042,
  0x8573970001b8801c5ecda0031a0801d890428fc82a6038ae0000407f3680012080027718ddf480200806f9b00cd6c80d2483830001c08b40c7000048800cafecc0008c25a518003c9e2d30008a035824004c0800095080018540bedd0084058b9c009e080146f004fc080400800551426cc0815e02d88c000a0d1df00008080067f02cf608048a7617000a043311000480800be913c500800e0351bc00060801efd0028d880240803023001810813608025cf001464819a08001df0234b080222c09f4004e08002575f63d08012080fa07000924800808013ed02aa84808e4a6dc0004e07f014002a0809ba70013b080c801aa400112151104013a0804717000368807c754d7001dc0813d2f0005d8808e0611340032db84b8003c080d50d00050080400801e4d002280802c16bcf800787cc8f8002a50698c001c055a040006,
  0x80543b02a708803208017f50447c48006046768003008030e503fed880c40800295022ef0805a3ef43c00420608e800420800eb9019c448104083f5ff0001f482ec0803b45001fbc8048088d4c00320806b23000280804802bab0006402a7c8001e0810c1f0005f480ec20a28400ba0bd760001c08017c90232988024074fa00060081d8cf0001208012080396b0024b4806e081db6100062080dc3c3738018e28443400540802db503e8f4802e0d7028000c080002b080055d062371002410558800860800329004994821a0803cdf000bb8801e080033b00ea9c802647c4e0000a08870a30000248018081267f0001148060080156b002ba48072080045d011088806c0804ce700db60806203f9ec02e808001f30ee984813808002ef00fecc80a6028d70003208614210000dc804008003fb0d71e48026080089f054620800a0806b270011ac803009dfbc0054080028d10c1dc803c073c74001a,
  0x17e2c801e6080023b08002f500b5650004080ed590002048054054234007808337ff00009c80260802203032a508022080055d15aa94806807892c00182a2c1400ca084726d000318805a0882acb00002480300800edb00dd1c8026080010d01bd2880a00c3258000c01a58000960802a2f0017f480960415f800261d9bc4004e0801b9d05d4c0800a080006508000c702886d004808020e3000924802c081446700032c803a7fee10000c028518004a0319e400240806c910115dc804608698d700003080600803445000c30803008003470048f08096bf92ec0078076404028e287ef802cc0ccfe0005a08070ff0003f48082603078001408096a7002c808034244398004e05937c007e08005a70ba780808c08251dd0006388244772620002608043ed0318f4801e0800083043a98805808104f9001428800c0ebbf0000808bd8000cc0805e2b0027c8801c080292300c7508024,
  0x8031db004e088024129b20001862ef90000a0800d2100179480180800287028d9480600801f910036fc802c39016c002420e10c002208046010004f88038081407500090880288acee800a40800191014fc0809008001670eefa08364080f0e3004a8880667ffe3c011a0809b2700fe28844601abdc0006080972b000d4080420362540016052470001e08000e301bc3c802008506400582280540062080051509632080120800f0d002e0c8006085030001c0800fd360be988006082efc002a0bd1c8003008b908001808003ad015dc8800208018d70050bc802e080229d000e88801847daf8000e52a63c001e0800445007f60802208132eb0004a480420a6398001a04524400720800281022a00806a080217d07721480a80800d2d7ca5d480b4080035f0134dc80480831147000054810208001a318fde0808c283828012c764e70008a0800139028a14844a,
  0xaa934c003e0800c95001558800408013811371608072083e71300006c8024067fbc003814724400640909c19000054805a2b7238006808028df08639881da0961ac01e60cd08800ae0ab6dc00b418fbd403ea1c15a0005e080038b26a4a4805a080abfb0062d08018081802b0000c0803c01b0d8000c4941f000300800f950136b080200bc51000c608414250000448052080011b080024b042c6100141184480088080122912e508806e2a1ebc000462196c001e01ce480032080006d0f59bcc00618ef48001c0cf5a001740800083080013d03d51903aa06247c00101e54b4000e01a2b8000c08050e3000af0802202313c020608000130d100081cc080017f041c8880020800aed4e37f4801c0de6cc0008116bc4000408054410002dc801808003f10106d481222750e0011a137b1c008e168b10002a08052610014ac80aa,
  0x8083ff002f488010080002f080008b8977690018080032b56bcc8803808dc39f00002880cc0802a2f01b7d080f416aad800020800d210059ec83720800ed137004081d208073ab000cb480540225b4001269fc300020037c70003a485ea400143c10cc00d0219e9400c065e62c02061df458003c0800b930039b08004083e4ad0005b880200302180010080024b603d0880540800a9359ba4080b41b3648004e08016a9000aa480140a213c002e08001a30548888006b4429c0074080f23b003584801c28c05c000e08034af00673080d812e14000c0080135d02c2408078080553d0037f0828819fe400016080032b0b769c805459433c0014331414000a080008b04b7b080b008008a5029f908142080065b1d8b9c816e1ec270011c080fd310001a880dc08001a5246780801a295774000608511a9000040805e21804c001847a5c40024081e527000d2c8054,
  0x802fab016bdc80045610fc00140bb0a89000004801008c361f000024803208043f901fa508064080023900a9f8802c493fd000241de238001808647f50000b8800c08014b709d1208070080035502838080620803577001a2c80d008039a1015624816a028f2800ae080017b08001b10192dd000a080013d08adf8801a084fb2900008c805e038ef8000e3920b4002e02d33000440801bd905f06880760801ae30d06748080085121d00038c803657ddb0003a1e12840066080a9d90002708074045d280022080006d08004b1073ac5050c0c33e6100000480d60800f5301faa0801838c790002630d1e40016080015bd8edd880141db750006a080011b04d8a481228b4248002e080076d01245c808a04ae0800d408004b10fa16080b202118c0030080009722ceb4808aa08c48001a08010510036bc80600800565403c248096083c9800e4095c20004028782000383b26900024,
  0x80035908f6e4800610db78003608002e7006614802202bf680042080c15b00144c80120d8c90008002e09000d2080d7570035d4800a2142d80084043a10004e1e4e8402126001d000040ffdc80114080041b0ae240817c5083b8004601bc9c011a0821bad0006a8815e67679c024048a3ac004c089fb4500002480500814f5300025481e49dbeac00140507dc0006082752f0000688012080a8d700376c8048d77dc40040080800b0077dc804a2bccf00016241c5c002402fcc400c222088800128d3724000c0b23b4003a08171e50004f880841df5e00014080170f0083a8804c0800db703192080f2074ce4005208a7fd70000d8821c08000430e256080141cf978003a08026d50a194c801e0806ff1000af8804808002331345f88042080118128eb64800208fd10000a080bbb10011c484560a3ef00296,
  0x172f2000420804bb5016f44804a196b98043808012cd0012b8806a080001fcdd55c80840a1b78300000c800c08005a700ec94800e23a608002e01d09400620b4fc1b000008803a4b936c002608007cf036568801608000e3653fc48050327fbc01fe03a52002ce02ea64001e0803401001878800c080016700c5d0800c08001eb17dbb88014081d3ab001210806a080b1a90099e4800c080550d00173480080877f4002e080eab3000288801e9dff74000e0df40000b40a9b4c50000088078064b9800b4089cfe3000040803408df180116081e1cd000464806a27727800fe08002f501daf481240802773053a8480fc03246c004e080026b010e00802c021208004254c0f401209491b401bc08001071283fc807008002a100b22c811602c020008a0830df1000244800406c42c008c0807b1d00021480d0db14ac003071e4f400141560440018,
  0x8b976500008c800cb311b400480803b9b0474ac805e1f3d8800380807f61000368800607b50c008a0801ca30177988004476700000648e064001e1c0938007e08002c500c78c803c0faecc001a0800bfb0d985083e20800fef3fc7d4801809e24d700000c802a08002ef7bd33880085b77f8001e08023e300757c80780800d3f02ba24802201c39800500333c8001008005d50084d88036c096cc00020800e5900303880be046e8404820807e410005a880405fcf8800c8080013d055088801e08037f700043481140800419a63414800611675800780801cb50289e8803ab68bfc00024f67b000280d8d200024080023b23f4d8800e8d8644001816472c01cc08006831bf78c801808047990034d480ec080082100419c8016080005348f300804e08a140d000054801e08001b701ba68806001e798001298b34400aa02749000de784214000a,
  0x80018505805080300964b001160802e93004f9480060824ecf0006988078099e1802b00802d07000b5880da059fec002a0b0260000608005290257848024cf8c84001c08001df03c3b480660802065000978806e43d51c0094063e7c029c0801069016ae480583a0d6400020812365001018800408001250209d0801e04f1c4003263cd70012008000e9080040704c751019c8d430800320802eb700aad48040965c04004808000b308262c801e0808680104080009755d0c080460319d4015808060bb010a6c806008000e90bcf8480a20801aad12bc80805804f0b0008a080013708001c905165500180d0164003e081061f000ad08096022dfc01e408c8b3f00002481da080120d001218800208007730ae65c8040084d7e30000fc80500bc5c0f000004804679fb4800840823c6b000a50805c080aca9008e4880821711440026080f8050011f883a60803d03000414804e0804c00062,
  0x8015d7013f54809608005cf00f5a880c408033a3020d00844408044ab0248b8808cc14f60018c08002f52222088016080455300119481b0c8b68c0032505b88007e1890640052080202d07000880320831bc001e01ba58001e18e05c007c08048cd0115a4802408031f7021ad480120382f80020026e580022025d1c005408005cf05ce5c80209f60dc0012085cb1f00003880060478b4003c095b9c0166080f92500229882be08de22300006c800e0ce60000a008059b3000840801e083e17900005480021da88000360c02a4004c0806a870006cc803e0809b4500d3008052081225300264c831202c71801d404fef0005cc8dc28002802a9180026020e6400181c883c000c7b2e3c007e08002873f1df8800a08002e700812480b6258418000a08cc24100006c801a0499f0005a08000c708000f10511b50066080323502b5708070,
  0x801ee3002de8800a0803217021f3c802008019ab036a4c801c08042f100d1dc8060081a2eb000a2c80fe08050c900043080900804ed700ad3080f608116db001c548216080a9bb003358802e8d687c005c08003b30078dc802a025ed001560833a0d00004c803008006550de19480460803095047178801e08fd9cd00005480380895e4500001c80280803d1b012f2480060804c3300063080600800827d51650803c080020903be98803008fb0800140871ed90000d08052080010f08008c300f99d000c0802c5900059480260801675002e1880580800b3f008298809208026c90012dc808808006f7002bd48072080061701ae2080d808000a33c3930820a1bfdec052e04e60000060a002c00424d8f5000080802db50015a080520806989000b04804e47fb2000143ea20800220800685037704801273d7f0002a0800407ce568c805608005997d3ad080602cb030005a080101f102404801244ca68002a0829c9900007480542ad04c0024,
  0x80526d01c55c834008067df004adc8098080796900034c80227680f0004a0800bcb038ec4802e0802ff9006de0802408839800140801ec11337508042080029504d47c800a080ba610014288002080100f002614807808003f109767c809408211a5000834804a08001cd0b1f6880ccc2bf7000ca3afc8c006211f7e8004c081d789000a20801208007d300d98c806c4fd72400900808ad70141e4842808bd0c0108080684d00bc9c81b00f49b4003c489c64000608006d906e8c080400800049080032b032341001a08005ad0c8564801c6c330c000e0815edd0006e8801e0e4fbc004c047c04003c087754b0000248072132a9800440804955000a0080580800b510bb470811422d7a8002c08079d90047f080640800de71289588042a854b400e4081495f00024c8026036bf001360d9224034208210b5000180800606c4bc00024db13000580801d5d04a4c0800803f590003c,
  0x63a1c00060be7e0001608003f1011b5c80b429af54007220218800e41391a000c608001cf00c86480fe76da5800be1ade7c00360733b0014417ef680060081a101000af880740608c0005e0fc11400140808b13001c9c80b8080061f2abd0c826450d7ec024002252400260883e5b000038802a1ce9f4004808018d9001ce4800c1e279400120bed68003a259c5c008a174450014407eaf80008080052905c3788072060d64004208013ed070d50801c056c88023461fbf0002608092d7000d0c8066205a38001019f7e800540800233080040f019e310008036e20003c31e868000a0cb28c002a0800d0f0267c080b009f0a0014e088c7130001148048196c2c001a12f70000342922d800303fc618004448ab1000243a19c80036abc39402dc,
  0x2c72c00ea08076df007540821017906005ee034bac013e0805d41000298800409fe400002022c1c006490c69c00123c4ad00006087cbdd00002480320807ded00d4e0804c5291e8009608050ef000504800e08001fd00e980805208003cb03eae48008080144d0436e48054080abc1000824800a08001330acd708048068b800038080bb61000550800a12b7cc004890fdd4003c082bb550001bc802a08001c109a4a08030080524500084080260cfae400d208031c7000eb0800a080ca3700099c81d01adcd4000a85e5e80012080006117214c803001cb9c008c0810519000244858cc717e401220807c8b009650803a0800259083844801a08010a30025e8807c08243f5000750805a086f5ab000024800c081fea90001a4807a0c5b3000423f3cbc00d8023374000406d9a400020807cd500523080340800aed005358803e080086908f93c800408003b3080067900447d002c,
  0x7fdecc00065543b0000c08003b3007918802a080aa95000394808201a94000bc0800ce300ec68801608004d532def48566080006d024910818008009ef1bfc5080280800115054a808014080df87000128800a080a0f3000234801a2ba470003608008410a2d848066a71ae8001e082d47b0002e4800a080044f22f3f88030081270d000138800c080005362f7f080624a524c006a2a4ff800442d1b100034cb76d8001808008831ead28805408846ef0000308312080155f000e7c82be06eeb0003c14b608006c080008920c9408318080016f0568b08080136d3000dc08002cf0222d8802c0808ad100038080100d10a000207829e0000c5055f8002a080161b02b4cc8028277d1c002408001cd08001eb00f2950002043fe80006da96140024040544001008001c91f3ac4802616e0880022441e1c002001a29c00180800ed102d04480180f41a40030,
  0x800b2d003ba8808a0321c4002415fdfc0010080038f017c048032080016f02e0888010080514900052880a20877bfd00015c800209497000b808010a3144300807aac588c00343407ac000808002591f85248052080006b031050802a0824f890004bc802408090fd00047480deb92bd800aa080f02f0022848096c3d6e801d80809d97000e58820c0376f0000c919808001608001cf05988c809caf60bc001e084d5810000a8846e02061c002a0804133000888801a8272c40004080008b080016f083de5001e08000651000097044f11007201dd3c00b60800eb70073a0800a3666cc0002063f08000c0802e7f001c30802e6c96fc00140e46ec002a0601880006080dbf700037480fc227f2c000a08039eb052080800208016b5001ed4806a08001611813c8803e0800d4f001b1c805408163f7000464804e0b3bb8002a05ee7c0006119d38000a08091c1008afc805c,
  0x8005f37be07c80186586a4000808005fb0e6f3c8028080365302ba34803626fcb8010221545400560802b9900beb880161f406402c05f7c440330080099b00224c80587c1d9c002a0800119020148800e08001a300a844800a3d2af800aeb730e4002c0803c35011f54801c15525c0018404de4004e080021d00c0c081204d6700000c036c7800325094940010080018d02175c800c0802c93066774806c3a9f74005a08018b90117c080b0080037100f5e08010035ac00026080023901eb84802e08005150396d8801a08122b30002bc805202a9c000140800989140c9880d20c3aac003a125e800044080187d002c0880220372cc000608038d70004c8802a08053870355d4807a080015d015fa0801c08010af00d8188020a54a7801680a4110300000883b2080184d00bcdc80660df9f8003e080292303283c81ec1f169c01a408003d12352c4814a,
  0x8070cf00041080300801433002090803c02b4c80010080025f0800745008d7900120809b5900041480200842d3f0001ac8054055544039c0805c09000d6c846823cd6400ea08000ef0472d0809c0dce88003c74d7400004333408001e099efc700000c803224dce8002408059f500fb9080041e82680018080042717eb78803c74d1e0001408feb1500005880040800265014970802a080082300d8e4801a08016cf164798807c01b1b0001208002810e3d24806008002830519cc800c13824c0030a0c62c001a08000c10405e080d03e43c0004895c61000300423f0003c1be598003e27af3406540cb2e4900000482d6065e78003c200000734f490803a8458ec008c0a0a84004008009e30e1054803008007cd00378c80085d2f2c002a18d6c000040801f6709b2988026046c540070080fd0d00015c802c080438b0019c4802208148ff0003308006,
  0x800223bf5f5080120807861005ebc800c0809841000ad4807e100000d427bd88212081e2d10009c48166c5e7b803d83a2be802ee08000a7080015104ac1d00440880cc00041dcc640036083f85f000060801e07caf400500781e4001808013f3000d64800c03e3d4001e08002951ddec08012080ca0700011c801c0443f400020804ecd023360801c080a88f00aed8801808322550001f8803c08000470ee5008008dbfd90003008089110054b080540801a69005c388018039bc8009c033880016e191be401b009e62c002a0316d004f00803c4f05ff1080a202dd5c000e12eff0007c0800d1f0018a8802a080032b5715fc806e080246b09d828801e08005bf003ebc802a08004079597f8800c09b6d03000020802408005ad531718804850f368001208029a10a76fc80160800acf135e288042333e1c0002080386f00055080048f9c28004a0db2d4003408024df003084806e,
  0xd37c4003808cb0db00005c80100800ac1050c9480f82f230c00e8077b1401f406458c0066081048d002e5880300800b2300b7e8807005fe98001208003559f83dc803603c67800082bf2080016183c54003608003c7013b60808608009f5073c3480101d826c004a8d00a002760800737006e2c802808487250002ac839e08051e3000d88809a0800b5100504c80268b65c8005208006df31f02c803227a2a0000c08062e9017eb88028ad8b48001a08003f100ad5c80362940b800fa4f845c012c045264002408011d7003c3c8018099150f00000c80120c40b0003c080151700b718807e0265440006aed4d000120f980400480cd50c000667ed50005a069924000e08000710f6e60801c2800080014059e00002e0800b9b0055748084099f0c0002034448003c0800bfb019ea080c0080087100fb208028,
  0x14dbb000d216af4400300c139c002e0802231001c5080540802911005178807209e34c001a24bbd0015a2090c400260802965022450806a08032590034a4802408003fd18bcf4803638062800020803551002fe480302490d4034c32196c011401dd0c003c080172302d234804208c73f9000018805012af7800221000035c9f6cc804a0811bc30010f081ba0802a2f00b364804208145cf0012488026056df4004808030df00341c83ac0c3744004a02645000100803d3f007530800256afdc00066e3b4000600800805006380804023d000007e0f5b5c004a3005f000640801a930053b8800c08000ad431d90804a08104990004348012508d780030080042702b3b880400807b1900be0880cc08013f32ea2e08024641028001abafc5c0262041be001d0086234d0000808262080015b0e262c800e679a20004c3457680036,
  0x8002f5055b18808a0201e4000e0818b27000718801c080010f0478b080080ba7a00024882aa800720800977009274800609fee770000088082083020300036c801816608c00b62c14d800e819a32800120bc3f4001849c3440050019f1c013c080004908001af144f9d04a0080327b00070c805a08028510072b88028427c6800780804a8f002388803208210730002a4808a0800d2b0014e0800a082791f0000cc801e0800b7b098a90800608004cd23a71480140fc25400d204dfd800a608030910034148026bebce0004208010f100f9348052080024107e1f880d408007cd00605080e40801835034cd880121df87c00463d159800720e781c001278b130002a088895b000024800808001c90443a4800a0dcb18005c080139f3802a0800a0807277000504840e08009ef008610804a08005cb0127fc80a6080004f03b790815e8bf4840036080107303a2688090438278000c,
  0x50415c00ba07f32000fe17095c000c047b34003c080116324e35480884b774c001808007d3554bd480260809ba700f5188010080049d003378800e0395cc004212b828003404cc2000186f093000a408000b30874e880400f2958004e0f9dbc00a80800a3d263b5c80de080551b007440802c07c018006408001f704d1608012095a0f300000c840e1000029080004f17eda10138139f5000020800d2100f7b4800a04c698005608000d30149ec803603bd40007608013c300537c80660ed01801bc08017bf0046b08054080dff1000468805008055850324e88042080bd8b000c74801e08207a90002d88066cb27e4001e08015490a550080543eff98001808002950883b88004568020002a08039e500057c80740801b5500bc848082080f121005be080ea080033509c36c8074080062b0333c484e0a7422c003c030b3c0096080015b080021d058c41000c0801877000c088028,
  0x8048e5002100803c7d4b88002c211df0007e0809ded003974801c021a44000c0848aeb00005480a422d48c013603b91000380677c000100802263000d20802a01bbf40084080010701d6c4807e07cc6801f2080064d00246c82120570400024591d88000408066d1023c708056080019101055c8078136c240046848da800141176e0009a080227f00bbec802a0c4158000e06ceb4003a080037717d13880420802cb700552c804a08437db00007080660801cb700b17481c8081db0900062c80b440a9fc00585fe20c00200800de700abf480460465f000305ba9d0001801f9e0005c080ce7b008ca8827c08a4d003b46520780018031dd800766de534002a3b15b8001e021fe40008122a1400464c6440000c19ed98001a08013ff00460c8004080644900ba0c802a080007f3c8aa88102,
  0x1f4cf40036080136d3c7140802608409d30002bc803452020c00aa087a839000068800c080042d01382080040f454800368eb9fc0044080015b08001eb0688950022085ab6900012080260803fd30004fc806605b2080058ac5ca80078036eb8015e0805f33000d3c821a0a4da8013e080d84d001a1c807a12d928001208b750f00009480363c94b8000a08079f3005814819208004ff14d900819a31df8c005e08013af03069080b608d26af000014801c080a207007554802037508c001634890000d48a2c38000a080038f020fc4801a164f90003008014b70124108004080008903634880267fd924004e035ec0000c29d178000c08099410002b080840832b8007c0800f67600b1080660894adb0000b4851e0806661007e68803056fb7800180932d9f000038804c08008db058aa08084080422f00e7188032080296900fadc815c08017d504168c810608044ad0013b08018,
  0x800d8b008e08808c0883d890000508030080296f021f50800408005fb019338803e0299a400d23c0cc80036080283f001d8482161a90b00010080153d2946f0802a0211ec000e08130af0019608150080017f08001a5010f41016c08148a9000b28800615ec1c008a0803b5900103880b60811ae50000dc800a0f6b58001e080032b0070448048ddbc5c002a080030501ebe8815c0b0af00038bab380004208576b5000304805a0a46d801c61c671c003c36750c008408005f343e5f4805c5216fc00580802063016b84820c0800bf54d65e48018080079d0047fc803608083e7001f60802a0801475027dac80360800f590086e082141dfe98002653db1400280b76cc003e1389e00066086c4400287717ec00420800773300780809808dcfb1000050801e080014b0283ac802a080025f009bc081d80808dd900aa10809203d9b401e00f017c00a00800b990014648120,
  0x819661001254800807703c00060818c8900009880720353bc007608000bf03022880c20806ebf00020c80820b76f00036080098f55fca4806e080119b0053d8800c08000c7037a50801e08001e706b65c80780351c40142023b2001a60802275001fe480a60f2d78001815c378001208009eb0092dc801408037f306426480600e3a14000608011e704684080040ff6a8005604e4fc042a08010390052088050055e8801840256b000140806f0d00032880ba0811baf00019c80360801ec10008188004080028100d800803002a1200008084915f0000b08046080a42300084c80ae08c0223000018804e080004740d6ac80620823d370003688042080073700f78480461ff81800e4031110008408000bf07ced881b8386d3800a61e936c009803b134001c08003df003ad48086095188004c08002770ec2208282080491f0005c480080819c4500051480540809bcb003be4811e,
  0x7325a000063ece2c004e080046300bb9881d60ffdf40024080003d0800095137f5d00160800a75b6b368807808000d3080011b0209b9008421fc60003808029a101a8f0837203334c00a206c758001208002cf080032901741d01080800925029c14800405fed4003c080087100a74c804a080029300a1008010083c94900042080980877d0005a6495740016080006b3a7bb080b40800c835ac5e8804486452000220806bbd0002ac819808006fd0029948110418a2400248fa5fc000a08000b3080050302f2b1000c08004e10d642880e60239cc00b2cec868003e089ac4002e08000a7080044301c471002c0803167000c68803a0800233736d4c80d2080056501b1208186174c2400a27cbf3000140801b4f002368805a080dde9000c1480303419e4005a082ccd50000a08066491e64000a080494500aec0805c2793c800041000025080003b0646810222181bb402f4080004708000e9570fe5001205fa300006,
  0x28ecc00ea028bc000980800a8b3f42b080485a5900003c1b3f88002e100000d080013d57017500ae081a6ff001d708062080322900d87c805a08000e90ae44880b41b0cb0002208002e300bfac802602f720005a0877c2900002c800608008ef15f620803c080a31f0010d8805410b880008a02533c00280800ad9002e2c804833a614000c08014e300161480080810d5300079c805a084e3a10001d080ca08007c91a0ba480ba0801597018588805408003a924ed00804a080064d00280c804608004a31d5260802a1a2c1401a40882f5700003c85b8080119b37e3cc801a269da0001608001f3011a548008080079f00526c80940803aa9028e548014055a74002827222c001a08001e704da10800408004190e5968801e04a5bc004a035e480042080045500682c808408006bb0058fc801c035544004a080016701e260801c08003fb0039a8800224884c0060d8308c023a0804a030005908028,
  0x9980d30000148004080dd57000534804a080008b08000a3131f91008408016bd002288803a0a281c02280808491000ce48242080401b015380828e0800de701568c81d2b751c0007a06177400160803ec903c4e0801a0832da3000074802e0806ff5000210800e0801b05051dac800a080007f0257a0809808000438ec6f0800a080003d0b8ca480144f18840052d38db000e40800d210795188036080c0d3000a5c803839880c001217942800221f59840020080009d395a8c805808001010139bc827e080013d01b0088126080092b0c527c805e31bd5000140800c6109c5488072081e2401c2080004720b9c0808a0800a7b00175c800a0800ed1040308802c07a0c000640cd0f80072080085d02ff6480f21e0550001609f2c2b00000c804885a0f4009608009050078a88012080090718d5cc80240801e2b001a94802036ddb400360800be13f15d080c40800c89002c8881b20801e8901ebbc81785b683c0360,
  0x80285100075480dec967d8005a080006708001af04bcbd008a1030a0025e080051700fa4c800a01c530000e6d7584002e0558d80006080058f034b848072080518f00e7a880120365ac0006080102500283880060521f40042080018d806f8880083d8db800160801835010b6c800e08006d914f890804c08018fd0016088018100003b0e7e88804e0f7a7c007add1658024408006df0084f0842e0804ed100a36480460800709071568800e0800bc307520c80c0080038f11f134802a150818001c080107b1fd6a0800e08003370159bc8082080076d00da408036080044908005ab00612d0128080a6cd002104803a08002e74e9e708006087576d00018c801a080044f07523080e2080091d4e6f2480300839b8d0004bc802c059044008a08000955f35c080b8080095900a4d0800e169bec007008000c702cf4c8086082fad1000818803c10fed00028862c800024080006b08000c1215ef900186552a800780801a2114a2288056,
  0x80002f0a3c50806608003fd00b994801a08011590d1d108126a3a11c002a080f0350011908136080004706222c8114040d1c000208220910003c8801008268870000d88036081bc370003cc800608034d3004680802c5f70c8001608048470037d4806808004095fc53c802e082c26f0003908008083b627000340801e0e3fb4006a2db6100018080006111898080324e472c0046080150b0222f080260802c2f00141480e8081619f001d3482e42ff4ec02da08019fd007818802008100790004b880189cadc8000a836934002a92d7e00020080028300e62080e4037618010c08000970800161031201023a08038d5001ecc801e0800347013230806808009f500bf80800a0802ed30293ac804e21f7500026a5d8ec00240800e9b00515c8006080e609000370800a080102b02ced480b41ab224006808ae2330000348012080f20f001dc0840809ce22f00001081140804735000a2880520807039004584809601c578010a,
  0x5f6b8001211bc2c000e080038f04b6c8803c5827900034080012563694880180818e800509f5608003608039af0390f4802803876c00841d9e2c000e0800a13005f6880e80331f800024db30c004c195054000603768000060800859007224802a0ce0a00024080048b0206b881fe08004cd07d4e48098080052f19d9e48142080003d129b28804e080f7a5000a14802a0810a83003eb880300804be9000e8880d229124c01e09ededc002003f104007e0800e87009e68816208000b3055324803419a3dc007e01d9700032051784000a062a48001e15eeec003608015f7003db081340836b470003b880480806a3d00429880281f41a8003c08047a500105080144013a800aeda880404f8060f7c003a080c3cb0001c8803c08005bf004d10802a1ca46c0012091754d000018803c080080f01d5e0803638f1b40012,
  0x8024cb00208483e46c79c4013e08ea9df00001081c60a8876300000c801208237f70001e0803c4acce800181915f8003c0800029080011b0b634100500808dad005ae0800628d854002808008ef71898c801e08000ef031e48800c08000bf062e50805a09202570000248012c2b1b8004e080010f08005d101317d000e18eba00010080026b0185408018082bf370006f0800c08000b505b1b8803008014e304cb4880121a28cc015c0802b4b059334808c1e32d4000a12b5500002c8f4c4007219f828000a302a9c004401bdc400f60804193002ce087000800cfb0358e0800c0800757004848807a080e2870001dc8054080679100052480220810ec5001f088014082fbd5000080801e080059f0029e4803c07625c001e080bb97000290801604797c001208001df31884080240768a8001a037f1c01e088aa8c00300801337002d4c802e080017f12a6f8803e09b26c00460800269c92340803c,
  0x80628d002ae4800e08001bb080044300f1890036080504502581c80042b13f4002a08217f1000150800e080224b002c84807e08021c7004478803a08000e908003fb02a11500380801525003dc4801e01e8d800240809c01000a90803608002e700faac801e0801d09001138804808000a715623880960800e7104f90c8004c7676400560800e59020cd8803608178f10000c48064080091d003924826602499800180bb018000a080bdbb0008f480060846c3d000048803e080110517c924802208077a700feb8802c244090007c0801297053508817a080606b00030c80841721dc04261145d0001a0801df5005d3480162da1d0006e080221b0beb8c8024080410904ae9c80ca04cba800180800dd50166f880140a8ce000400800bfb0103e0803e0800d8701c71481ce080357d00e39880706300a800260b0884001060a584006e0801f910081e080f00392c000280800d8d1f5b70801a0804a23006adc807608521e1000090803e,
  0x5590b0003e84cba400164333c8006008038ff023b68804e051a14001808070ff0002f48026628e5000d20800c2500193c80a80805435007cf484fc080246702a3fc801a363df000400801a7d0da3708014080240b0a22f8811eac3dac002c08004eb04034c80f00801f970221cc805e080249b001098800208c32830000648046082320700043880500803aeb05bf1880220a6c55700000c8012080032b080047f009e41001408005fb03bed880421878f400360800b1b0e162880247e8a2000ca0bcb7400800893a4004608002a1365f40801e08000bf04869c8084080149f178e3c820a08009ef00d1b8805008037490007b88070091a4c900004880680c773800041091d00020080194900b6f08018b646a0002a080007128265c806408001610168b4802c34beb400420800e57004858802a1c5cac001e0b1299d0000088084080063d003730816e1d9674035e0808c6f000228808a0800b47009c548078,
  0x800be1072690801e08018fd002004801a10be200040c780600014080952d004e28803c08007c3008a408004080139f00b688802a038e74001a08f014b0000508072080229d009a648022080122901b3a8807a0bf50400d009815400ce02c798001208001d383678c800a058c20006608325b70002ac802608000e914a298816877679802500e0ce80014080004f0d31b0803c082825b0001288040a1e9c80060080005308001190a08d9009c05a00000f80815b8900085084260816f2d0008d480305ebd6c0028080b4e300036c80360805387000f18803e082da0300010c800a0801ec1002ec880540801a171b04b0800ed77e4400280802881001ddc800608a5fe30000188018080009d06a8a8808a08000672bde1482480800d0f001ccc80ae35f7b800ea0c6aa35000004803a080000b21d680802012f8c00046434c0400060c70980056047ce400901a140c00b86022a4004e,
  0x2035cc00be08001e704b15080b008021b5000a1080304fd510007850fb6003ac0800ce506e0e8802a028e6c007e4d221800120216e4000e0808e75002438808208003b30295748030080033d26e22480180800c95001b84800e05f6c800243d660000280ee95004dc0824f290005688046289cbc004a080a6ff0003f8803c0803ca7013ae08010080006503b94080740800101016ec880184c032800160812bd500012c8026084468f0002b080400801b5500579080aa08004fd7cebe480104299b4004829bc7400800807a150024ec808e029130003208001cf8ef10c801208015b51fdae8801e080064701027c80280806811000ffc8018084c18100005480d208005e70cdc6882300800e950013e88048645d7800580f9318011608003b3035714801608000a3019e90801e0640ec00500804855003a9c855c6edfb4001e080013d010ce080140801349001138806a080043f8059bc808a,
  0x89a51700006080140806ca900021880780807ba101613881c875e848002e2ec0d4000c0800167beb80480660829e61000df880261c79840012080d9a90066f880dc0806c65003b1080025f1ea4003c09482c700002c807005351401dc08d6f9f000014804e0801b83005a20800a09817f90000248024b6b014000e08003970b07388040086469700019880c619d8a40072080ecdd00058880260805beb0005d4803a0800e211443a8803607f2fc003c0808e1500240c803609ec58000c024090007208b9d290000548038085c1af00008c807c0800277113c34807208016e100fea080f00800b1100ab00800c13369800fe85ff0400f6cc47000244080acab003228800e80c68c00b80d83b4000e504b30005a0800823dae9dc8034080138700195c8122081db250000b08088081120d0005a0802008140f300146080b40800e2f205d9881ec585be0005808005d5089d9080662fd504002c,
  0x6bfdc0044472c0c002e6185e80036097bdcf00000c801e080015b04c2f080140808a23001288802e08000e30198e48036080003b080004f063c01004808000a3080017f0356d1003208306a90003f4800a084825900028880080478b801b0080ba650035d8807807c2c8002208021f50feae4800608265c70004f880181b2658002a080245f01d394808a59ceb0001a54854c004c084846f00030c800c08000a304479c802a08007610261a8800698709c004e30bdf0000c080042500aed8804e080011927c0e48036080ce470001b0804e080049306ffcc80080803fcd01940c80160800833287d78801804f7e800900800ddb13d2c8804208004c101056c80ce08037ab0006b8801201cb1c002e0802897000dc8803002d8580050119578002e080236b009e04801872402c000c116f7c00c672ca0800b4100000b08000715eb5d101321af09402961f504001f850135000b20826b6d000bdc8006,
  0x82d6110007fc807208013bb19ce28810029917803a2080018500d56c80120803e2300e43080500820a550001f08016083bfdb000144801808016b500426c8050824f8c007222525000a00800265049830814c080022d23fb788024084de5d00005080040800cb301699880620826dfb0006ac802e080afa3000978806e0800305d82dc4801e08002390397f080b80b88c0004e080021d14975480960800a5704684880c0a8e838007a96554c003a080015d01839080560800737007cac81a40833f2900009481500800ffd0509bc818c0804cf10035fc800a0800251036150800c08001f3080037100eb69000608024cb002c34801e088643d000090808c0a673800842109d0021c080183b2673e8818604714400f4398f04000808011ab0299d4806a0890edb0000c0800c0832a95000258801e0801aa7071dcc80181815cc0092b1c628002a0320e40094080013911b50c802c08001cd08001e701b41d001008005f3111b4c8048045f54000c,
  0x8000d35256c080b408005270087788242080787900c22c809008001fd9e827c812061e5a4025202aef000060d154c004808f099b00001c805a080010701b500819c0806065001878803607f6ec002a024c48000e08020ab01d594804010f47c00027627580030080810d0008d8800408000f103f600806008000830800191043ec1006e41702c0004770b2c00480801727000a74805a0810399000228804e0805999027144804e080005904ae2080f20492040606084fc51000250804c08c4213000078805a0803cdd03474c801e026ef8003008001011e05e880320801517007174800c080040f004a9c801201fb38009a080043f08a02480320800b8900635081028c6dc400b208015c1020fb8803c0808f690001b080500806c83002bd0800c0800da30095d8801e08018fd000b2c80b4080009504c41480040433a40006080510d00078080121b606c0006080041b004230806008000a30fa7d08054333be802c6,
  0x800c8300e004810208009f5317dd8801408c478f000050800c08041ab001378802e080201d05220c805004ae6c00642188d40042088741300003080060800133078384802a08017ff066e708060a6b8100050080564b001370800c0801709074428805e18efdc0012333d68002a080044fdb8d24808c0800355080041b00d8bd00240b813c01bad434f0002a08000c1080052902007d004e19efc0008420977800b42cf37002de08020770a91bc80785c8e34005e031f08005c08051110005b081de1a53d4005008014e300bb84805a080c575000da080460829f4b00006c80020a5b9310000108022082c3e30001d4805a080150b04b9a880ce088c89f00001c803c1a3c0c00100d1b8c008408148310009b4809e080fccd0006e0804670056c000c080085f02022c8030887f34002a0808bff0001c8805c0802e330021b081a21d70e4003c19ea44000811ac740040062e740042,
  0x9147210000448004cec67c0020af5d9c0006080003d08000432ad5a100760a563c00142e33dc00a287f0c8002202c3dc013e0800a310070988008080071f347ee880a80853fd500018880960834ca900004480643e3e5c000208022ed02c2908058080164f0d8d8080d45b99d800220ac21e300000c80385b56440004080187705435480560fe47000ee080561700d824838025942c00640227340006100004f04c2c0802a2d72e4002a6d08780092080f80b004024807c09e6dc002c080acf10001fc8036080009d08000e31362e9004e0fe3bc001208006ad003218801008020b100bb98801201f4c4005c080ef9f000e8c807608023bf0050d0819a04960c006c080399b0018c483fc286dec00281d6fdc000e040460009a275ab40042080062f02284880b0510838007c6246f000360800a63007fd4801a080059f005470810276c4b40028,
  0x8008cb0ab080801c0235c8001808012530020e8806e0800a6f1a21b48042080939500705880b20800a1f2b96ec80143df0b4002e0804e910085b0801e08006d93c2ebc800e05c158006a391524010a0db97007981ca8600012080b7f50001dc803c1da88400342b77b40036869af000140800d81003a588010080015b027288804e08001c12aab9c8020849484007e81d030009a08000c703603c800608010511b5c10805008003010668f0802208012cd00474c80620472a8004e1910a400220800b9b001b788036988a34001e02aea0001e7767cc00540808d85001014801e0816711002c40803208031450005fc80e834460400140800d69089e4c81360800257036d98803003e1a800380801183002078800a6b7b940006311dd8007e0431ac002a08004d500475880120d140c002c023c3c016602db7001f208000b50d4c4c838c,
  0x81505f001778805a0802e850039d4808803855c003819437400a8032c5400461221a800208d44c80022b9e9bc002403d94400800800b295b44348052053b0800860264c4000c46ab0402a00a48cc049e598ce800040800eb9472dd080180801ee3006060804e2b2f3c003c08024d900506480bc024b140156080028700665880820803be10632f4800c08003d76ad634803854dd440022ab6fd800600800df3020028809608005b3317f348020084936900035c800a1aac48000c2ee4800038091bb00066080066503992c803c1c532c0028032ba4000e0f6e20004c080cac300133880d23757bc01fe03b08802e208007bb0327fc80b00800bfb01a59c81fc080079db2f7ac8104128f8c005a0ac43000100833749000090800202590400484a51cc0094152304000e06f328006c,
  0x8006f7006fe0803491a1a80038080722f00824880160308040012028248005058ae88001032ea2800320804a7d009284805808002dd00510c800c080535d0347f4801a3c20f8005e0a3d19100000c800e0801b3b001640805e08132ad0006248012080116302526080360800269054f848096865ff8001e0801d390042e480368b0860003e08002572f9f2c80184a19dc009008051230008ec8124080028d1f881c804403e7d4000c089b1fd00008c803a186678006616416c003287200800040fd8c0000e085c6cb00002c800a080062b04e2d0800c0b4ca8000832dc5800520f0294005c08053470018bc8046080170920d600804e08012df1b42fc84f808033a100a61483aa084e385000320801668436c0012080c197009e70800c2dbc2800380609e8003c08003a1005b1080180800119080017f042aa1005208001fd00d374803808000ad11667480280801c45000e4c8002,
  0x8031d5061110801e18d95c004a06d1e0000c080d8ad0002f8824c0801e8f0008f080600800ab5a53e50801c023ce8003803d6d8005486b66000062a1fc400220599d00012d7706c00180809d5b000354802c4c51fc000a0805d79006e708072080bc1d004104807e080042701a7308048057c60003c0800047080006d0ed0a9000c0800b1500d3b0807e080157d052c2c803c1c0b540024056514000e0800065025b88809a0803835001014809c5340fc020002496401d8839814026008010fd00161c8064080003b0635c4801e082dfc700025880081d20e80024080074501a140800a054e1c003008008bf00312c8098083284500005c803a080028d02f178805ac26484001a091bcdf000040802e02fcdc002c01ba540036080031d00bde080d008012af0ead80815c0800053080015b0694090050080018d0180e8856a21130400283b8254000e08006798e10188084,
  0x8009a913f528802e0801aad02f454800e080004708000650a81c1009c9698a80070445398006ca7247000f208003130a3fe4803a08015bb14e9988014bdb5f000122bbb84009a1d4078000c080103f037860816e05328c006e08014e700188880be38a0cc046408011e70a6c7c80820801f970056a0801a063ca400160800d2d04c980804237d13c015e080059f00544080100800565003ea0801a071b4c005499fb2c001e03f7880112398e14000611b3c8002c0804ce7002480800653a004002e0e0178000208004ff00322c809c08a19e900003480b40887a970000d4803406faa4003608001671b40208014080875b000238804008004191133b880920829983000bbc805e080055d88d5f8819235639402a208f283d000010804008307d500021080a412f3f800340c1680011604ad5c011a0691600004080e77f0018a880c2080006b02b1d48052,
  0x80ee58001008006d90304088012081cba9000bac807a080051b0c9e00801825a6b0005e08001f71ffdf48078038ed4007e10000357fc1b880140d3300001e05bccc000602f0a8001601f0740006150780003c080002918d3f8800e27eb84002e0274b000020800067080016702563500c6080011b03a40080280810f730002108002080010d010ff48016702a8000061f0c74000e0804ccd00fe08803008831b3000028819e0800f47009a8481960806e17001b308032081378d00062c803a448e18017c080f92500034080661ececc01060800e6b0051a8829ad9ca7c00205446c4000414fe1400260852ea10000e0802a0643540004081cc4f00048c804222e24000c23c27dc004c01ba8c046e97ac8800920810f75002e6c800a08041e702fe50803208018430b6e1c801c08048b90094a481b8a906c40024042b2c003c08001b70484b48006,
  0x80018d026acc80860eae18009a0800a75001d0481705046640028080089b13d27480200f90f40048085481b00004480ee080001f08001150a7a490006035a6c0090080166f09a17c807408039a1001a3c8114080010d09cfac81e0080bfd50007248028ac90ec0054080102500faec801a72f37000362c8f7c034e080063d088e88800a10f9d4001a080001f080007f086ce10030080010d1c3580804623da44003e080064102e8388046080006518b064803c08000350800089834385004e09fca4700001880d40803c29002b7080ac08008710062288008039b980022108264001e2f64d800ea0ffffc007201fd7000440800125022858803401d9a000080803c0d002e90800a82adfc002c082292d0002a480826d7a6000060802983001fa48032080006708000b30a3931000c080083300d198801e176804017e0801871007fe0850a06117c022a08073ab003578800a0800359052a3480201fe49c0036,
  0x4b6b7800a60990240014020b6c007801f49c00d608094b5001f988116021bec01ba3791b8009208002839b572c8024080035b00be848088080316100b9dc804a080560b0052d88006135ca400ee08028db0106b08188080028d08003470371e1001603c95400bc080224b0020e480460400b00018081cc750009c0809e062744008a080132705875080965ebab4011a06d55000ac03feb8004403e270002e080a4e10001d480020c30500016080602f014c6480301fa34c006c04110c002c0b0d94035e8b86d8000608001d308002410339b5006e2ac7900048080065b043be080b20803aa5000834803e0805b6701e380812c2245a8003a33bcc40062080160f03521081e60ae4cc001e080022d2066188028080402b028d88801808193030002b8807a0b33e4014a0842df900032081ae96e75400cc11235c001e050970001e,
  0xa95bb8005c0800665046870805a081a7f100116c80dc4126d4005408035650162fc83a2747eb8002402265000123856740020487c0400483628dc000c029c2c00100800823009eac8026089488003c480d60001808001a50e70b080d008005db2627d080f829f620017e1800005080008b8e8e4d002a0800e1d0143d08074081ba0f001148801808003fb0063c8820a79f064005a1363d0000403b868004a07a384002e0288d800ae21b1540170715f34003402e61400d403c32c0046080006b08003f502c521020602ff74000611a4d8002a6cfc14000a040ce000120b0d54009608038c9016e30802a0804451019bcc8014080009508005ad0208b501a2095e8670000308054080035986209880480800b29004ea8800e6cb20c004222883800e2080bcd100030c813e08002bd497f58813a08000ef0476cc806a0814347001650802c,
  0x8023a7017380800c080110b0ab2f88022080062b027ad480140800239027544801608000950824108032080095501f00480220804bf700559880508da328001e0800821004c2482b0080013701358480de0807b01003ab0801eaa22cc0062080187f038ab080b40dca18001c080006105ca3080261383440054099068700001c8006080013308001f700f7110034081381f000438804e0800a8b00633c8038a40c240004080116f02669480681f972c003006688c01ce08025e104c4a880de08147c02a6080535d00cd40800a08041f30063e48066093ba0003607ead400380806f0d01dda480580803071001a4c8024080081501bec480480e705400020801c130107a8801603c4bc00a40800c070612d480a00806fd30003b482c0080281300304480a8080a9370005b4801c0800da3002c1c801e2f91000036041ae400120827c790002d0800808000f1510b2080100807cd5003e40801e023f9400420800455065b80806c,
  0x8002a5009664800a86f8f8000e08dd97500005c8040cf56f40002080033508007790048f90016510474006e08015cd000dd0811808022ed01020082420a24f400120245c80028176f28001801a3580014095c0770000108030169a90003606ef5400220804b07011be0806008016e506ace080ce82738c046e6edfb8000a42c24c00380804be30005b4809a0800cc7009db08086083801100016c80221b95a00030080042d0717008012081f76f001794802001fdec004e05cc000046080d8cd00039c8042539eb000da0463b401c208045e3050c48805a08029e9001cdc804826a70c003a08000c7042c0080660450fc000e08013690953d8800c0801fbb054b00801c02c1d80006080f02f002484806c929b5c00e408000b5016134801e08040f70005a082fa0802a9706b58c833c1c18bc003c035dcc00140897cc9000104801622bc480014,
  0x8041110247ac80be080510b0003c082f61af92c02800a26f3100000c8002080d9910064f080280800355c6c780805409cf98d00001880cc0a6740000e08004930c55dc807808171bb00010c804c080cedd005acc801402636c000684cb68027408005cf06708080e40518880014081d5630001908022080100f51f2f480087b6d4c001e0801fd3001700803c0807c37005df880c00820545000128801c08000d3014250808c0aa104b000008800c08418f30003e080c608008cb5644dc8028272dfc003e083a19500008880fa5bcfec00125649f0000c080035900e6b880620800371080048b005ced006408075250011ac800203b8b8002e08010bb00a1f480f2102e78021aa071fc009606c318007a09eb34005208003df052bf08006080099b00936c80480664d400620800d130163f080ae080258100d40c83fa0802947001f20806e63565c00163ca518003008001c152a9288008479fc8001e,
  0x9c318402fe080226304e51080242ace28004a40a4c4004c0814add00075c803605331000fe315544007e033ed800c00800aab02fff8804e2b847c00545fc734006a080015b08001f7022441008c0fd83802140800233045d80810402f378001232977400040b0c04003c08006792ba40c80d80a49c1100000c804208009a963e5e0804487fd18004808031030142e8801c69e8b0008a28a94c002c08052bb00113c8064080027728b2f483b42e32fc001e02b2d800aa080017503982c800a0afc50001408000c10800233098c49000a083dea90000e480561de25800480800e3b014618800a080007108000970283d500200856cb9000034806a03e37000f2080beb500a15480de0a173c7000010829208008f9187d4c804e089bdd7000090801a0321ac00180834eb50001348036080118d2e9cc080ba1834b400100800e1d015d2c800608000ad1087e0801e08193a5000a8c8014,
  0x80384b000654808c0803f79000f14804808003fd0085948016338f5800142d43f0009c0801445016a0881ce080026901c01c80a6080dc9f0008d080481000013211ec0803601ddcc001e0802ce30accc880360802ff504137c8090080020b1ca7cc80201364b4007803a894002e08005fb27f600803214f1f400300800dff32eebc804208006c5094b5880ba760c3c005e473c88016408006830337c0803401b408005c0808f83010be08238084b1001ec080e58b002da880c8080a6c90004b882b07bd638002008003d13ae548800a29a24c00061231f800261bac5400060800d87002690802e08001f71c4904800808005d112f4f4800628d0080042080d96d000bcc802a07be6000161500fc00380801ce100c79c800a08001b700825080080646a00034080277700241880f002c8f800a40373f0002808029870123c0811409e958007808006fb007968803e,
  0x80103f3479c0833c294128005a080864d000254801e046d7800820820e330008c480183316a4004208001eb03c7e0800c080509f0344b8803e0e40740042418c58000c35abb0007c0801bd100af98809e080026518d39480dc08001c901853483d208000ef0302a081fe0801df50012848108084d2eb0000fc800e085ab8300003880ea080254b0087048034023ae400260802d43002bf08034080121f09c078801a03889c00580802921009c8480500800de50075648024082238b0001648042080148d3752f880720801e4d00310480400dea2c00020800283005b90803008003b901a410800a085d793000054807408036b9000b6c80a0659ed4018c0800be94ba44c800e01da40001e08c4db900002c80184af8f4002a08002650a348080300802a9d0041e0802a55b7ac0102080220912ddf88384084630d0001c0813608030a30029dc8036267af800420800209025d1c801809f052300000c80d208000c7031d108012,
  0x80059f002d78802a0253440002da2b80000408010c9003078802470263000540805cd700f2b8800e080179b0016cc801ec2843000ca0805455026ea4808008842ff00001c80b40bea2c00600800e7501cb14804608002b3008f2880540e88c0000808014750b0db0800c0d6a18006c0800985122b4080ee08002837bc5c480e61f36e800066e0f440018d5d4ec0022080100300baa8805c14482000a00801c3309c6608140cde3e0006aa4928c000208332ad0000e8811447e9a00048080416b009a10805e08001751321ec82ea08001750110808028080009508000c706ecd1000e10e59c005e3bd228005a1eaddc004210000b5059160c03c082d56f00085880a40800133345520812407fd28001408013f91071b080c0080061f13717083788f5e8000be0809a550001a4804419bc2c00220802ecd00553880780800c95001668800208016751315e4803a071df00008,
  0x291fc000c08002f508217c806208965290000988084045fb00046083e7d90005648032116fc0001606476400ba045a20009c081257d0002288248080074f0157a8816c0802185007e0080200800655025b40802801ff500050080d28900047080b80800b2307fce082f4080026b09ac0880960800ec308c28c801413e434004ec83d98003401bae0005473a9b800c04cdcb8000231a924004208007bb4c79b0806008265f9000b50802209653d900000c800e03d0d0001e5aad3c00586e2ddc000e055b28005401dda0005a07084400f00813d93000afc807e040090006a52713c01860806bef0004b080201351100060bd7970004c0800a57004d2880fe050fa402020818d15000228833c0800d8500d7a080140686c800907780d8007c0227a0002a03c5dc00080297bc0046890610000c,
  0x2345000e40aa528024c25f75001140800101068398804cbd7950006c84694800540877519000150804408029210398c8804601e474008a08007570a0458801808e1239000048800c08006cd003d808014080052fd7d758800a080786d002ebc804408002810800407009ff500164879b0007408017e11b81b880521faeec006228d840000a0802da903b7cc800e0801693033110800408794f90000a8806608005e708316c802a08049ab004b4880420808617000ad480ce08031f7009818806a03690c013a0800259010580848c040198006602b8f4001e0b3060001608178bb0002ac801208000b3a54a1080480800035080006111628100b60889fc50000a4805e08002f900a608802a080092f0056f48048080323500e0ac8078024e04009c0e2b24005c0800d3d7ee564801208007d3312fd0800a04317c003c08010a5001584805aa88970002008d25db0000508078080002508001f30a6401005408005ab0029c88022,
  0x11920800080ebee8004c0800139016950812808012c104ad20803a080052700acec80f008184eb00042c80201136740030080325d07a0a4802408005fb004c24820e0800eed00184880aa9617140004020a2400140b6c6c00660919d8004809d1f80006080220f001624802e06fe4000e008003710a480080f009ae4e3000020802eca386c0288080020b1985dc81980808ebd000f3c8030c2fd9c007e21da5800500823f0b000ea8801e080a7d1000454801209e0487000008800cbe29500060080022d643430802a0c19ecd00000480b24cbdc8017c03cfa0007c6380b8033c95b8f000ce2f94ec000a0806d93008580800c0803a15016d28800c14f130005c6eb408007205b7440016a2a1e8000e084800b000034802e052170003202b4bc00780417bc0046080154118e610806804f52003160801c55001dac8152,
  0x9a071c008409b88c01dc4ca73401b00834b2300088c81d45283ac00d20800265046898800a080051bc319148084022044000209411db0000388046925f8c00603f8bbc00800227240004097a91900002480300803517000474800803b8dc014208002bd02d2d0800e0805dfd0020cc80180802f2900f634820408094b500967c80a82589d400e808024d70622a48008080030501b67c802e0800bc300dd1080540b71980006080302301530c803c0254dc00480874ab900003c80020800e2106e350810608000ad0188c4c074213464053e084635b0003608008080684b0124308016024624004808007ed37f1c4800808006df012b5c8048d841140058080137b017f7c801a099d49d0000108028080009508000bf2652c1004207176c007803fdec029aaf39f8003c08086870001e0804802e110006e16bba4009c0800233030cf48154080003b06017480200819bb5000dac805e,
  0x80077352009481680804553000c948034080074500b58c80080803ec9006ff481804ec0bc005a0c3508006c080007f08002f509eff101d4ce46680048d7ca88000a0a827c002a01f23000120800a81003c2480302c507400305232240006080722f00eb808024080730d000258800c7046a00042080d69d00129c80f6080ed8b000b7080a808008690467a080a208001254050fc80180800b030087248032080025954c96880de08005c90077ec8094080943f0028d4802407c314024808034570016dc823a2108c800cc080098f008b4080d00cb52000e01c576000240800295007238802a0cbd21f000004804c0803d3f0003e480181436f4000208009ad3699e8801e0c7ab40010516e7c0014080089b53fe6c80463e7df8000208019ed0b2b0482920801459050dc0813a0800c77021914801c10533c001a52bc20008e06db3c00541427ac002408000130c885c8048,
  0xab1f800080800ad902b148808e0800dc900549c800e0854941000250801c08004b1025de8802a0f9b4c00b008001a303dd74801e0aca0805d4038820000c2b69080036095bd4004a14fff8000608009f7002da480ca0720d8001e01dcf4001208005b307c0f8800e086cc85000034801608002a16bda808014080010f141cc8813e02672c0028b4267c005a02188801dc729e6000be01a85c0024198e6400240262140026027988003c1617d0001603ac14003608d90cd000048834e081c8a700065480aa0818a75000a28807c08007bbc49b30806008003b30098d0800e080006d5c4394803c019e7c00402bd39401644a86040004080033503146480142441ec0048241ea4003a080429700f60080780807edf01221080e6549b8c0024083afbd0000c480ba01c9a800480a51597000008801208ecf570000148078,
  0x85d1450000dc80580801a3f015e1c8048080215f090f2480de795cd80012080035b07a364816a08097b10015a084360800a3d00297c8104080c85300026c802201f0080080022118001c0748b000082a69a0001e08157b7000284802208003f10380a080de0806343001134815e5f8078002208005bf3b6cc4803c0800935d2b0dc80920803b030006e8804008e48800e635ecf4004c39542400140800641006014804007c23c00200897e6d000064801c08039fb032304803618b058001403ad30003cba0fe80042080122303feec80180256e402920800ce30088e081da080b41700323481f80800d033142d4802c08036d1000ed480240f9ba4000a1ecb2800600dfab800b008005bf02cdf8810804a22800cc080085d0f040081ec041668000408005ad01dca0802420e518000c08003df027540807808003730890108008197bc000308a69a00034,
  0x8001af02e6908022080a757003aec8006080020b08003370240610008080001708002830a705100100801aad05007080200805ea50091f08036054dac0004080016703558c80140696c4000a0800137080016f188f41000e72333400162112480038080061700f848800c082009f0002b0800c09f4aa1000008801eba72d4004c080601100774c800208007bb03c580800c0811d31002f6880180800e8f3203a8801e08018c7000b14802a08004c7034af8803408013df0168c0803017e9e000a2653dfc00fc08004cf0e47bc87d6421fa800120c4a3c0034080240b09e64c8020080da5f004b7c802401af4400420804133001e208030080328d001d0080a2080004f03373c804e0800821024b60800a08007c30127a480060800427260100807e0800b6f282aec80180208a400382e8f340010080004f5d9bac80025335c0006c4018e80094bfa8400018080097111385080300800071119a90803608830e30000cc801e080222b003f78801a,
  0x7854400004020c58000c08092470038a080741d16b8003608002dd080055d00a88d001c0800e7500c144806e0f7ec8001e2e8124003c06a18c004208d50000520896d2700003c800c0aae5c900000c8050081c2a30007cc80160812e270001f8805002b6b8002e033fcc032c0801d53019cac83b4081724500035c81309956ac00300800607003a8c8006080120d00cbd08042080075500d1048006080002b080010160dce1003e73903c0012081058500014080120330c4022208022e5000958800623d2b400843e74f400420802755012ec08028080044306fc30803204a7ac006a080c1810022c8800e080091d03d79c800a08a81cf0000d8802c083b7af0000d0802e0803d790021e4800c0802203000b7c800e08011c502362080468aa25400180804f3f00042c803c037ecc000c0800427057d1480e608003b3080040700d13900a0084813300007882be08001b704ad8486a2d20618000c080833f0016508020,
  0x8000590663c8c01206a03c0006a70ab800120807781006884800c29419400280aca25d00000c8008080796900095c80060819e1d00146080b4080037308005fb00abc9003c080004908001a52ff981056801adf000084d3e6000120f37c400220908b8006008002e3023a488002231c5c002a08012cd0048e0808a06efb4019c080198106f894801a080115f00f4a08028539a90002006be9000361c1bc4008a08051a1002c90810e080a23100028c80240800e1706cf8c8004080753b009e64804203ae60002a7ad9240090b6aad4000608035d5003de0813e8e800c002408004b101766480d81911e403560800529924d00802e080042d0096b48246080214f001cf8801e2cfab4008a0800827011328801408016392e72a0802a094c09b0000348082080922100b328801a0802b9907036c800c562124006403528c01700bc462b000004809a08005fb00342080a8080c1790046508008,
  0x80169700228c8030080425501899c80bc0801ad500e68c80460800b7b016ff8809601cee400309ec9f4005ad5aa88016820df1800560892cc00a60800043080006d047c71013407cc88002e08007cf00818480540e961c00aa080049d4615d08046080029581e2ec807a300d900054080186700d2b88310089d26100004880861f37fc0016080064902f3d0801a0803dcf007274800c08007b50562e4807e08003e5004c5880523648540030080a45900ae84801808006f70b8194800c0868ca10000248056080019929969080de1147dc033c040f9c006c1584f40004d34bbc0048654a7400360801eef0777008054080142f088b4880120814e130000b4801e0884ed700007880900800b65005f88800e1cb83c0016080095f44e3508036068dfc005411f04c029a080063db73e58810e08034d30011648114081930f001eb4801e535ae8000803e888004c080032903b2208074,
  0x8006fb004dac800c08000bf08000e508409d002c05aebc001e2f1220000c080496d002dc880c60787dc0070080024b3f096c80900218c4005601dfb00030349990010805696000420800b570122bc83a208008710442d880340800239027c9080183eb8c0005695608c001e08002cf010bf880220da10c00ba085b1870001e081e202302400de0d9460001008005d10bce80802a026d3c004201a9b8000c0801d9f013dd080120804eb30006e4807208003ad003d38802614ca1c001e0815683002300800a093e7c002a3a8b88000808003a90800745007af90040080815f000318802408001cf0bbbc08090021d2000d808002b3098c108032023a14004e18419002040d95880090080092348210880de060f0400a231fce801de8da02c00300814a1700011480200805ae500be64801e16de1000160808eb100393c805c04273c0028,
  0xbc658003e230e6c00640803a5b00e97c800608010a526806880080800bc3008198806606faf400be1b24c0004a080631d003e3c832467bcc40096080c6a1001028809a0800c83019e0c802a2ca99000721d3fdc000ecada1000100a04d0007803ed60001e4588bc00a409082402f402334400a208004810129d0800a080c4cf000744804e29d84000140d5a18006a6d7e5c001809eb8e100000c804a08000d308002a101c401000a043e9c003c08016251c0614803008000e30a1f04802c0dcef4009a080074f050a1881880896829000028837008ae271000078801e2562b400320b1008000c2ea320007008121a500120080080803865003530800c43eb38008a03c8bc00280801fff0436bc802401c0bc00de0804d51001b3080c203b044003605eb80002a4a4764000408005036e5c7480360801a111351688216,
  0x8004c1007df0805808000f10708c0806e1f13240156081e7ed0002a880b4080161500109082346f77f8005e08029f3002b44806656aea000900812fe5000240808608011ab21dde480100803bf501eb94800e60a4f800520ddacc001e08220270007f8805c0800577677020800c08001fd00a418803a83ca24007a2f4f20036402e458008c0804c8d0008808046080438d003744800877266c00404892640030081278b002bec801a0240d00016080039700db24801e0306d800360ed30c00bc922a540010080154305da74801480bcdc00240802b8d007e4c801c024924008c080118302e24480b208044290468c082880809e8f00e670800e0c283400524c4070000e8c08c400f00824faf0005ec801008000c108001e7022f8d003c77690400ea1ff638006608024c5000a8c824e0801c99000be080220800b110014c48092d28bd8002a079c5400be,
  0x6d50d001740d4548002408002591342a08030086840000406fb2800425bf1c400240edb4c0006039c60001808000350f02708050386ef00028080bb4b0009c080cc0850c801140805789004980800e0802fdd00293c80461cc12801a611af1c00520c6f78017022d288001608046f9000324803c59286c008c0d0e5c000c090adf500001c805a08005ab323c808096080aa350007cc803c48181c00dc46f3ec02a8080013708001671a0225019634b9a8002608041f30035e4802208002d708005d100cf19006e08bbec100003480160804261003c3080080800139032e008076080020b08002ef00918d000208077710001f080580801b31012a20806808008c3001ed08010080113900ba90806e0dc94c01bcd9dc54007ca621d4000208042c5001220803a0ddd54018808000fb01e85c80349b1ce40012a31010002c08b53ed000098800408001fd023c108020,
  0x802065160a5082261de04400ce1edaf8000a028644003208212db0000708028080298f041d60803008051f7006d80835c52ac080012080137b03b07481240b7c6c00120800bdd0126d8804408013eb007e708006080013305eebc802252ef6000240803775001db880060800cbb003ad480442773e400100800ffb001b9c801eaae3980030b984e800080800209535598810c0800b6f0728a08296959c14002a0800c89001ba0801605ce14000e08016130060088006081684d00096480943c885c00380800f3102e8bc804c0800df301bb64803208018490a922880182e99580006aaaca4005e17bbc0001e08016ed25a4b4800e0775e80052c731f400142e753c0018176cec01b41a22fc008a0800773002370801a0802e3300088c805266b778067a0807295012cc480543551fc000c08026270db07c80426bbca0000408005cf005dd88044,
  0x8010a3098738805208015c5007f8c8032080aef50002e08030811dc000b8080327502cfd0814401c3080138086034100016880200808153000ab88060082efcf0000e88010b821c80036080c8db00072c802a080128f27ac688002456a7c00600800c83001a148036081745500014880580808af500ade8804436ac7000ca0800d2d002184803208009ef787b9882a0649d1801cc08000e3025740806c08007bb003228804e08012bf3d3ecc807a18c838004ec8d1e400221486c800080806ff100a0288048080017b05fd58803c080010f080013701b521004e08007f7c62974801c08028d9005d54801408001f30202048040080239500876c802408ba60b000024817c429e14005a0801ca301a210819636a284027c0800d850079a4806e144470004601b06c0090080a6cf00246c805a0680700008080001d558800801c06ce58001e1bbebc004a16eb6800d801d2b8003c0d97b00120,
  0x1f82c003a3565380014080016700c35080960800251027d1c80b8046a940018099f47500000c807808072d90002dc82fa112740010824f7b0000e2456540054063c4c0006765fa000160805e2100029480321e3a7000527aaa1401040800515004ec4801c0800b5d19af64807a0bbbc8013cd9ea8003860804c330075bc80180864de700007c80186844fc0010080843b00dadc80140801d3f0038d4801202eb98000a0825bd30000e480240800059032394802c08005e71bcd7c801c08015c1001c5c80860800b118bf75081aa080051705790482d44141ec0012aab5f0007a0299bc005a0202280028095fa93000018802634da1c000617d1c0002250a4bc000608004ff0ae630807e1c892400360800683b33ef88050a3a168000408052930007e080ce08f688f000034852808040b1000674800c08024df000b548016080580f0005d08044,
  0x5e9b3800347b87900042080035506e3dc800201c1d80040297dc800060928ec002c02628400400316740042080044f0523e0800608000b3080028103ad7d000c21ab84006208000a705147880040801633010dd0807e023b2c00323c9830001c1bfc780014080083f02bd30805e080076d00579c801e08016b505b9f88078032d78007a0806485010f1c802204d970002c04d9d800d0080013302fb988224080cd15002fb082be078974039c033e74003a0357d8007e0f2ba4001e0914e53000030800cc19d280054c0e1f0000e08092d500034c805423b174001658920000302438a0005c03d148005a1a0bf4001008006d30022ec802a02484000080801d7d16b43080340841c410000488012080024101539c806808000a3080045d023a1d0028bee1a4006c08083e7005994801e080010d035970802a0800a6f0322d48008,
  0x30d600058080078b7438b0802a01e9840006080854b011df0805008001f708004e100d75100520e8a4c0008088c34008208309bf000708804402aaf001180802e79000a80802ab9553c00120800ffd00af98800e0801cf3001114801c080118d03e2ec80361dcb38001a0800a6f0d09948028083e92d00003c805a0807969001b3081341044980202080dde700059480f808107e700134c834801bf94015608058ab00f78880420b7a9c000609ac88001c21dad000aa080022304681c801c63ba3c0032317540001c08000bf0580f8800208005ad006cac801c20769c00660800c5f136c8080300427e0009c08001b72aa9f88014082deff0009408022080b867003b9480326a6e88000c446b00001e0804db30086748016080004913411880c008022e112f948800608005950830f4806608000970cb0408050023860024607d45c03a29e45f00364059a180008,
  0x1a19400142043014024013553403bc09152c001002bc1400144df224001256bbc800283766c800a2025404000c0800db704e6fc801a08021f100bf48804817fa9801180805c7d025a588152080e7610025348016080205103adb8800c0800095277830805601d55400040801ddb03c75c806c080015d0ac92c807263d0e000380800209007a30800a080e1c10003848002845d08001091777800720800c89001674803e08029bf006f08806c0803bc3000e8080300975e000700800685008f40807e0800397c3456c80026160c0008a0802c87000bbc81a402fc3c002403319c0648b7da74004e080157d022d3080160807d63001b9c80081181a4001c08011a504f9748050081596700025c80d6080e219000bd08002095c0c006008735dd00008c8028080629b02088c8012080146f003828802408079c9000270807e091695f00003c803208031030061308018,
  0x811dad000368804c027090043e0800f7f245c7c81e00806b5700525c800e080930b000ea880c408057010003f080125947ec00386d3fac0018069364003c080c71b00769c800a08003773090008020081d3f5000bc08024386eb800f001d768001e0851181000334801e08007c30082a0809a3baa5c00260802dc7028a20803008038ff01f7c080181648300004080883d002538800e05770c0042354a8800dc83b9b0042e08211e10000bc818a63e0400060080348b010080800e1c513c00fa3ac8f00152cde2a40072080118d006998809002888800340800aed0023a08170064a8000040800c61153a688012082b9cf0005dc801e0ad688003c304260001e04b1a4000c01a7cc00200e6f74000a023748002408004a92cb9b0803207bfd4001e08001a500b590800c08561e30000b8801e08002bd0b57248046d1b53000f8,
  0x80166f0f8964808a258810004e0802861000ce4800862e03c002a203230000c08001d302c6d8800a08001010e5764802a0800fd101f6b08014080164f183ed8803008050d5002e488016085317100036c80185244fc0036080116f101e808042020b14005602e4300022761ea4009208000950dcb3883a20804963000d548012902380003c3045c800a008000350800509055ea9014c7a5ed002d01056500190080d8ad00129080122e0b0c00120801c550c6e588044186f200010b09580000e0802cad000c7c801619c69800260534d400160800025080051519b541001808016d30c1590805a08053db0172bc80080ac574001c080363b0008348044080018d03e00c801608003291a0220802a080085f00d92c80260813f6d000140802808003054fbff0806c040ab80086080145900250c803a04972802b208000ef08003fd04bce500021cda70004c1dbf08000e08d087100005c805a,
  0x8001b7021084800ed86bf800046ca860001408530e90000b8801e2556a40280042a14009283937800281284d800240f690000200c7940002408063770064888016d4bb9c001460be7c00940803c0d000bdc801e086bc0f0000c08024080013708001eb043399003608013eb0013a480720801c09157d58818e0802b3d00cbd4821a080cef50005b881fa0801e4900691c800608001c9080027701538900520cc8f4000c72b5a400cc080009715899480240a305d500000c80063729900030066270002a2115240008080037100412c80400800ffb0240248050021ca40060080686b00bd34801636c7200020080181d00ade08084b0ece80078100001da7a898803a0800191080044501527d01c408020510bb63c801c044c7c001a080b80f0001c08006027a1c001208017bf00eb90802a028fc400be08006d37613408054032fe803740800ec30020b0829a3d5634004c,
  0x1fa4800520981fc008a083514d0003608138080138b222630809806e38002440800f53001fc880960880add000084835a0800409099b88808080aa28000408016a90016b0802008029d5005210804e01c594002e038c2800180802db3010098806c5af870017c0800ffb0411b880166faa4c006003cabc006808117310002a480060804a3901fbb080340801bd7054a38804e08038d7008cf4800e08239c5000490805808009adb778c08050356420027aa62654015e11c6300022705b94001a0c45080010080eb61000618803c08052db0122a080140829b0f0002f880faa80c3c006c06bbbc00149fc49c001075a3a400ce07b368005408004fd2631e080ea08370c700034c807c08009490525548030080022d0339b4803e08026270658588606080113902ad0c80a608086210001e0802008008717fb3a0801608003710040a48096080a2d7000318801e1ec78c0024,
  0x800ab500b3cc80240800fb300b5cc80780251fc001214ec5800340800373133cb0800e327854001c20075400ba025458002008b628009608000e30280b4872a0800251025278800608004ff01a7fc801e08009059994e0802a0807e7d002cdc80020805c7500c938802417f5c0007208016c30a4cfc80100870f5500003c8002093668004e250814029eb4e6a0000208003d10053e48034080059f0038ac80260800c2500beb8802a339b4400600800b11013e5c8016029148002474f160003808011631a4110805a080883701102c802208000a70b33e880020a49840012226db0021408080e7001f68824e1398f4011808002590e6c1c804a080025700e6a8803a12f7d4000606172800860800d8d14005480de127540001e080026502044c80a608014b10019c88036080015d31bb948062238928002a0801ead01054c8004047c4c00320801993029d088078,
  0x8001cf4fc7d0801a080723b001d0c80060802f81001150806a0802f0904bf3c82001b16e4027608017d5000fd080580497a000e00800a6300b2a0810e0800a1f02c8cc81bc5637740004d7f61c0084bcc4b400060843c990002d0805408012713a930880120241a400080e57540012080144d0019d08022cbdffc002a08008410023588032098ac8d00001c805a08023c9020fc08022080006b187c14803e2b9a80001c6650880068080e4010004a88070088daf70000d8803c08067df0031e080361d490c00662f5008002a0805f63000324808a044e8000ae0428040350080cdf700016c82680800b8900bdfc807408001755ca2148076080075700e220806c0811171000438810e32f244001e0b06d000360800cb33d8534800e0937e8005a080039702b10c80401b246c00480802f5704d484809e080036d00f1d880600800e6b001688801e087221100005c807e080df13003050801e,
  0x8030710037f8801e08012b9007cd4837e081af65001380806e0801e890324ac801e098ab800961ffb140006080035b007e5080280803bcb01986080240800bcf0aea38803c0800eb90d2d20803c080cb87000258814408002e31a29e0800898c810003a0800ab530ff8480da08011c3062248801e0823d4f0002d480101387a4001208871ff000048800808006853d05b880580809c7f00118880a240059c00260800481254d2880de08006fb31f40c801c027cfc005607b4b8009a081dfed0007ec807a787c100094063468064e030f3c0012206e0800140806aa301d240800469cac8004a0809a0f003884803409b8d400960800133b26dd0803c08010c126284880200800097112328800c08013c30031408058081cbaf000b708024317f88002a080001708006491003ed003009b52c00140800a8bb3e7ec806033d00c00b2d0bd38001408001d308006470108e1009c080006508000d30dda2900180805a110147388154,
  0x6086b400ea080e16d002d68805401b1600004089c2fb000018800635e584004808276610001a4809e0807d1b000a408060080040f1d0c0080580800599021210800608d3b4001e08063eb00829880180f2598001e82ca04005608000e922285080dc041ce8003c08002697827c0804881e9d0006c1000029372948c084877530000c08025bd01b0d88020081ad71000358806a07740c000c08001c9b6a1a48008047d7400280308f40026082dff70000e0805e1522bc04080802cdb00bc1c81a4200a8400ea080023b008f28809608046d30295bc80020800293027da880462da62c007a2893d8001c0801fe1007170802c0800d2d1b9448803c0867cbd0000408018072710004c0800455008628801408026290562108030019e70008a65c7dc0118080065bc88c14806e080004f08def0803c080311906c27880b8080088303cf48801a05367401ec08048e502c39c8052,
  0x801efd00867c801a08001bb008558806a0812d2d0001ec801e080015b08001850288a900421000013279bc482660803d0d0003b881bc08532a9000170803408024d9001c98804e08008ef142d04801408005db39671c8052080099b05dfc080028a957400160803a310003f0807216edbc004208014cb016de8805644122c000c080472f008cec8028100bb401220801a2d002690801c0802eb105e038802607d734000a0802ee703ba48802a0660e400720800025080004f1a20814072080a07900a41c802a080030502e158802a082c7190003e4804e020f58002a0931b7b00000c807801a21400020801e2f03b7d08036084626d000034801e89327800be0800d2d06351c803c2e725c01a60806e8100020881540809e0b001680802a82032c005a080014b079e488020ada9e80006491f9c044a0800c616f2be88006abdf040088080e66f0010a4805001c714000a1ad498002a0a9759f00000c809e08051f700bb58810e,
  0x100ea8000c080f6eb0001b0800608051a70033cc801e080e81b000168802608006410669d480220800a7b002b08802004547800120805197017194808e0804177050ef880389c48e800581c22b800ec080065300260084960816e5b0005c480ec503e0c0312093f1c5000028804002ee480026080931f006cbc8012081169f00020880345146800012080085f00639c802c04b8a4004008070ff000bc480060427380014080474d00d850801808036af04c66080280802e1f0051f08036080993b000354808001dd9400120308c0005409fc009000008801c080003508000df3827a1003c081012f00016880c00803f3b04564880080d22a80016080141b00618c804233a038007a10af2c004e0a3eba3000008804c07a28000560800da300256c80a20a0db003180db3e0000a0800737065e2c802402c7cc006c086508300024c808c16b1e4000a0800029457800801e061a4c0054,
  0x801ce1009880801e08021c700cf44803008007f70b96bc8024080ef4d00067480a6080047f021cf08032080121f0053d480a220cfc8001208032f9001ff480a0080fc4f005604844004708c000a082100d000db08018087a52d000180805601b5d4003608002a1037e28802a086e65f00004c80240800b8d2b5dcc804008001c1058d1c80e6080082716f2808078294df00022080b32700068480240801c13003f548132c80820002acfc1a4000802312c002a0802e3f000a58800a0974b0900000c80080ad624000a01c2f000500803ff10005f080341e9f1801401ffac80556c1b75c02a808047c301d2848066121f60001e080a6f7000244802a278650001c0809e95003048801e1fabbc00081f99b4006608000e5545d808046160ecc005c0a93c40016080b9630008d080082cd100007625dba4002a08028db0075c080da080c2ff00580c80120258880040,
  0xc23b800ba08001070800265026a6d000e0800665008c988070080564d003048800c09b3100038024f20006a037d9400ae0804459002c708290029e100100531e700246081c2830000fc815208103db0003208040080006104f9e080260800779011674802e080015b0353e8805637d86c008250b2a8001e0800e27173c64800845061c0030404e1c000c08002dd0800373006c7d00100b1024000c032ab400260800a3d0047008054272348005207494c00d23aa0100054048528003e0828bc50001f48096cd8ac000de7c2524004806afe4012a080041b7d59e0810a55af2c00ba081b8030002c8802ed4b14c00e40692f401400cf4e401a8080020b04737c80420317a0000c08004eb14e308805a080089b2e3e0c80a21ad690023a232ca4008a08012af35c98880020800133080056501ba85005acddef00046080074f03de848062,
  0x804c4b00dc2c806e0800755006f0881d4080050b276fa08102080486b000f4c802e0805419000a80801a08004ff25ed4c81e408246a9000d44803808077d5010004805a08001990109a080300800a7f003d0080160912d6b00003c8048080016108003ad03c115003c080060d084eac80ce080015b080015d015d91004c1d3298005a0800455007614809c0800ed5119e1480120e7648001408001cf00bda080340896455000078809e08031ed003cbc808e40aa6001ee03199400645956440030085e12f000084807412525401fe08008ef003c5883ae02e48c00040806f650002f4806c083ad3f00006c801217cd480090223c0800320373f400280f76bc004e0802c0f0119e8807e044814001406b84c000608010a30065d8806403b67000a8d816e000060800ab519cfd48020088314d00008c802a5800002945de4c00608b05400700cac74000c5b1304006e0809f61003b2080940627780030,
  0x36bd24001e0802c410006d8803608003c700672c80e408038cf03393c81e20807c0701705080d808025bd00aee080b40802ba9005d0881fe08008bf0102bc808831089c000e33b4100022031c4400020f4d38000a0807b71000954801a0807bc7008c0080640800b99028c08801e17fdcc009808117370004ac80be0800a93018ff081ac0804d05010b08801808ba20b000038806c080da8d00025080160803f3701fb0c8054080649f0052d481ec080428300f74480321e29e0012c08065b901f018834210d11c003a08019fd0117f0804e1113cc001e080048b647aa880fca31640001a080201d0095fc804c0a164c001a081d70b0008c080de16cf54005a1d725000f608003e5009cac806a066630000e0803ad50005d4803408033ad05157c802c72a85c00be0245e8009c080000b47c70080180801ad700c6908006787ddc006c098124002008008ad001d7480be05feb00066,
  0x351ac400ee080906d0067b080560800737006f34801c3152dc000c08005150034d4801a0805e5700fe608012080397d000694804248fea800780804ffd01ce2880126215b4001c080006508000ad0dd5a5000e0277d000040800301023508801a05e5dc001208001257d4a90803c020758000a080055d2408648080170ee4003a08c49cf00003080500820c770001d081263a15e40058092acc026c08006b90f817480a20223b8043608018a7002454814408205c0014080eed500034480d87c73ec0048ae0f2c003401f80c002c0cd0c5700000480423d3078000608019c700b98c801608001c97622a0801e0801d6302f73c8024089e30f0000248068081e53500007c803a0800397173568804e81246c002c08016d3297b8c80d00800eed14373c80120830065000060801a12acac009a2dea18019a02a91c001e080605f008158804208000ef02f21c80283d96140018,
  0x80625f003060805008d5c0006001cf0003520801a0300c1ec8018080228700087c8020080373f0331948048080ae9d000184801e080010f00dd2080520800137035d6c80a40803d37000aac802208594b30000308002c4826c004e080044f0fafd0801e08014b10082fc805208002870223508044077a5800be08001d3b8320c82120803c53002948802405030001f643920c00120a8bd0003e427534002805e61400c002fed4022408026ef009fec820a03e3d8002a1714f400400509dc001e0811b55003d98800c0804043000d20803c218bf80050ad35b80034923520008c080a7bf0001e880480802ff90027e880a00800655009ca880e66d12dc000a080cbd70002e8802608010f3000d94804627000000500800133017da080ac0800f0d00952883a808012c102fc8883603637c800560238fc003676ffa00022080017b020b44807a0800c91052cd8801e,
  0x806ef3005aa081360800e59009f9c818008007d3002064808c0800409149e7c801e0800065032c20803c2e2248000408002bd16e5a080980732d00052081de850009e481ce08042190030f080740800175090b78801c0a815000200800be1019e10808a075fac008208044a502083880ea080a6ab0004d480200c6979b000004800408037c90077948038080e1d100031c80902afc8c00822dd8d8002c08004c70800611007f91004e034e0401f61bb7d8023c080b449001150801c08587d10000d88056080025f027b44800402c21400560218c801240800329015450812608028df000684806c0802abb000f2480aa080008b08000b306def900062725e40034732c2400200800167023f2c80b462c89c00340801fb50019ec802c080343706c04c80d6080064706fe70800c09c77890000188014086256d00011080b2080017b010ecc816a0800bf5018b18809a080402b005db480361535e801ec080074f00a26080303f7b000150,
  0x8039bf060d7080a808002c5072b0080160828fc1000264814c1cac24024a32557800200800d1300dcd8800608014b7001b4c80c0080258d0566e48054080ed5b00343c806a08002e31a18a08012215d840006129c3000263b2f0c0124088553d000024805402ea1c00360387d8003c080326f00075080240801433067ba8804202f52c001439f07c001c081a05f0008c480fc0800241017ae4818608000e301f0208170080008b0800119069b0101cc080838f0013f8818208356110001b480164aac180026080079d02d9a480485b336c009415a944000e087c363000098802a0e52dc013014cd9c0054030684001a0800ceb649d78807835c5880004080037718c2d0806008003fd0b2410812c22261800321406bc007e07551800180a12c470000088010080302308a018808008004eb002e28803408007139a6fe0804a02f95c0196052860010e08006fd142d348092,
  0x2bdf88008c3b7be00004080b8b7009348801e0804fff00033c805c8bdabc007640a418001a0801afb01051c802201a4c000480c5c10002c08015b5000a5882b2080201102c3cc829401fc9c0004047a9c000c0800313010194802c4aa3f40010080033b3842948018a808340012055da0001e032db4004e08003ad0aba6880020800641003bfc80ba080143b001e1080040344e8003008003d7041e38808c27083000d608002ef6a5c3c828e0800e5701ab6880f608282f700060c800610581000080230c0000657a8a4002401b184000a0800ec30026e880204b2938002e080567501b024802a0803c85001068801408006798b1140813008001014cd82080b0044c00036a0811a4d0003e48036097ec0002c051c88005208754c00740809bc004808116fb00031c80767634a0002c084a60b00003880581a6fb80104,
  0x8383c30001308006ade97c00040803c1f024ccc804e082603b000060800668364c001a128060001008000c1039a80849408012b305166880280800d030012a8805a6ddafc00080802d61006a548072025520000408041f3000d68802008002410800293040c19002a080a6f100025c800a02e7100060080245f000930805628b65c00940800e2f003c6c8006051390004a080078d0024c4803c59986c000a083b78300039080060b928c0002080003b77bfa0801801e3b001d402d50800b253b614000c51de9c009c080983b00345c8132080112d015c9081dc080c6f1001388800a0801069045894804e0ce9880084370c8001ac082fc4b0006c882a08e5418003a0445740038029c8c002e0804e3d006b58802a0deec4004408dcc61000014807601a820005608276e3000a4c8004055ee4000c2199cc00200806869003094806408004ff00906c802a,
  0xd367dc001408c7c3f00002c80880800c61007efc80d2082f42900049880ba0802441002544804408015cd04613c80180803e0500a80480100e060400ce0802d43000f4080420b5c0c005207252800ec0800c2f091c408204167b18004208006d900670c8094c3857400600c0924002c0802a9701dbcc80060803899000b088078644ff80024080586f00b2708022084d33f0001448054dc272c00b60b3df800280818307000708802cb16a9000be08025f902d1d480ba08224210003c080c2080025101720483a00804b250044dc801408028490cf0ec800a10314000080801ef7172190803a06d3d4001a1362c800287470a8007408009496858d0801eb4867400b8080189d05e8b48030082c08900087c803c08008592804ac80600800853004494838608014d5001b8080120b04d400480805ed900042480ca081d9b3000a08800808003f58f9fa8800c08027e300d4b080a036e8b00020,
  0x7449c001a080007123158080160db9fc0020743684007828465c001608000c7080016f01c60900861e583c00d60801763011ac0800808001d3030110809408001a5181a88819208000350cf6fc821608007c3031488816218ab0c003832c3a4001c080013d01941c805a080789500f5e8801e080005308ca9c807e01abe000141ab228015a2bd42400320297a000900812c4900070080360812be3000464801e080036d004b088046080187f006564803e08007eb0262d0801c78fb88001a047ee400c4328e0c018e6e5e4000ac0802e370015a88056080017b02d42480c608196210009d08040674eb0008c030b18040c080079f2ac300805c02910800160802221009c8481280800871001e1c80b4256b2c002e080132d001638804e0216e4002408011ab00978c801808008f5001cec80382f2c1c001e08016c3004b8880066595ac002227c9d8023a,
  0x80003b14b1e880720856fbf00008480181a3ba4001e19a7180006080138700bba4800e026ab0005202886c00720802ecd004758804a0811a79001354801e080038b007e28802409c5707000010801887aa6000340801675014d78801e0800455bf5f5c8068198a240790a211f4002c06dfdc0006446bb800608303380046027ccc0066348330004267ec5400240807a5700e0f481c8080b6090026ac803008000a3089694803e974f78006c08000970246408006055b4c0006080f01f000938800a1994ac009e29a118005e0807a9f00066c801205674800620806ff1005a7c803c08003e52541d4804c2c83ec004e0800097083b38800c31131000124d21340002080457d002d888042085bcc100008c80c6032278009624d564004802941400720731c802ee089c0c008208013c3002e9880e0080ca39008c388022,
  0x8003fb00af0c80062a43180022124b24001a10000b314eff0806a03e37c002406912c0002081b3dd000170800a0805b790022148044057544001c03204c001e0839d070004e08104080014b080038f05862900340bdab000963515c4017008f024013808003350164a480cc08054c500651484c24ceda8006a067b3c000c0836d33000294805a0800ae504f7b8800c0800335015d20803c05884800fc08016e100f330805446f7b8000c42da1000500802e7f004b50801608083b100a434800608000b306a8188002080083f00ce2c800c05c114002ab69ee800064c4d5c0030080026b08b82c80040834fc3000054802608062db002788813e0320ec01c601dca00314080164f00f758823249761c01880803cf1005f548018080030129beec80647f1cc4002c10964c004e6008d80004c7bab000380800065060d608028080004f080008b8c25310054,
  0x804429002a7880d210902c003c08026c30d278c808a2125c8009813a60805380800c6d04849880fc0800c91004fb0800278d34c0034080074f01c9148080b7c05c0060080067f00fb74802808064f7000d14805a080045d07b1e08018080030113aeb080260800bb90015f4801e04b578001e28fab400760817d110000c080f602d57c012695d3d80018091d5bf000018803040693800621f4c8400540af66c006c08255a9000b54800c03c3c40010151f74006007afdc0032080004f080017f4d5c49007e0f3ebc000c08019b500b65c80ba5988d000220801bd10524648438080065302cf9480ec01bbb4014208001371bd14080081954d000187d4700003c08038470011388012080033d0d988c803031becc003c0f1f4c00660800bcb01054081020869eb700003480780646b40010081215d00054c814608000610272e08040022e600026,
  0xbb4e8c00ea0804bf1006d0880081480b8007e566d04001e0818bf3001e2080a6133824028a0818daf000940803a080da1d000144800210b458004608006850051b4801a1e6478018a0818cc5000444811c3d435400d824b6e4000608002932f8f0081ba081e5150005c4812c08005ab10992c802a0801bd9001e608024035b3800480800be90200288008212e88002a080c70700065c801c08005d500549c805008001a506aaa4802a04671800b21e7a9400720cc570008c080472f020168808896205800b658624403c606f5b00294080327b044168807202a55c00d093b1240090199a1c006e080069dd017f8803c08e7500060080001d25b070805208c33a9000054804208003b311fc5880020801145038144800401dafc008a0800527038b9880660804a7d00540c801e08095e9000f60805008007db00c8c0805825a61000080264800034,
  0x24d24003408010af0552b485120800ddb224b10804620754c007208004cf0171c08006081b36b0000b480da0e7880000608f92c0042080037304e9d080120800dc7068d1480222097d800a20809f3b00072c801410000535ff284804c12753c00200800773008dd48006084807f000178802802ea8800d218545400ba0800cb504daf081320802b5500369c8032081808b00282880360801021001b2c8064120ccc004a080c1970029c0836c0c6d2800b80800449074988802a0812c1300074480687a4ba4010ea193680088bdeef801020800ac101bc3c80b608000e9018808801e08014bd1f570c80520960a800140800d210059f080348e7c880030080899b001b48802408013eb0905a08014080793f0019e880d208000fb08003a901437500d25f7d10023e08012cd09f06c81520800e7d003f708052218c4c0030032c9400b408000c108001390659650050acf88c001c0800329268d648048,
  0x480d8800601799a800c4080011503def0800cc124f8000c0539a000060800551027eac8072080124709a5308068079c6000a0080016f0332a08002174044000c107c84004608022a305f0b8805c0e1ec000be0528cc010201adc0010aaadcd40018080f925000164807816bdb4000c57b6a40082d44930004208001f712654c804e44f550000e29b4240052080047f00639082a608022850d460484ee0b4ad80024020120000c035428001e08051f70005d4800602f3c0008e162e3400500802851003df4800a174f30002a2db844001401e37c00124b41f0000408087170003188078080187101e4f8803808000ef05f7f881540477c00008080155f1bb9b0800403ad88002608ec6810000648046080619301cc50811c082332d000068806a080138b0958bc80300804bf7022284800e4d29b800c6,
  0xae270000e02e4240022075690004e082a5b30001a4815e644768033608043a904c63480122afc38000a43e144001e0841ef7000168809e080b33f00092c8004d6f2fc001a037ca000402375a0003c08a9d8004408001c10be0a080283477900014064078009428494000ba0809ba700683480960800a9f003d20806872dc7000e2059fac00240542f4011008004070056b4800a08004090051f08024080035b005058802401d280008c080c7d500080880c40801181008ca08026090a69500001c802e6d77180326080021d09fe0c82ec02cd5400182ff6c4000c136b84002c2a4a0c000a08023c9078ba080201db82000042a0d68004408018eb003df0802e039c8400362ecc38000c0807b1700063080aa0800fbb425ac4802222879800680800b1559e198803c0ae3700030048a30042c,
  0x87348100003c801eafe588003c0491100032080032900588480040802e25006bf4803c080457700105c801807104c001a04514800ba08001cf03640c805e08021e5001a288036080890900072c80d80858a99000144804407373c001e100fa80052dbdd94006c08038e30685a4800808220030005b4813027e58c02e459e2bc0436049938004e1f38e4004e080dd5f006e40802a0801d1b033c84805008001330100cc8030081746b000fec801808024d7011a64802a0802ba3043808801e08023e307946c8004080b41300026480060800481005c288062081a3b100049480780801607204664800a080001f0cdfb0801a08028130069ac80520808951002e68818e499844000408029ab00105c804208005d1069390803810f960005806ce10000c08215630002b8807e01d40c00500800469024be480aec05fe000d80800c31023ff0824c0298280144080009508002a1069771002808139910001808048,
  0x8c44a00028080010708005b301371100600807af900081080380800eef002020800408001cf06a488803c08279f500012080060800f1700afd48054a09d3400906aa94c0026080013305ce4080280803d6f005eb0808c2d0118028e6b7d04025208077c50003c8804808003d706cc28801808029c309ab38809a08008f900312c8020051cac00040802807025bcc8006396930002a08047fb00b85c803c63276c003c08001df0800305047fad0002080179518ea68809a080277f03774c807e03c918019e080025108547c801408013bb20578c80de0cc9e8001608002f976a9f4807842519c003008ae2b700003c803025f794001408534bb00002c8066080728f004718801eb6d94c02500ac524020002eb5c001008053ab00b7fc802a196098002a098504d00000c806e080029506b728828e0812f9b00056c80720804679000328805a08107fb00030480e80803c71002bbc8012082d149000240803c1933f80012,
  0x869139000178802e0823b790010bc8006080413f021cf0807a0810b7d003844803a0cc678001e0808b5d00b07c800e08002572013b080180801a4d097940800aa86324000c0943e5b00003c80900d20fc0038080038b02cbdc8082080086916d280866608008bd002a3c8150080223900735c803071088c007403377c00061f264000240800089080013d1f88f9005405c650003a0ee734000c62744400ba13ba5000261d869400667324b8005e08000e517301c804a01a218000c080004313ce50805e0806e330004d4801407f4bc002401d20400120801c4b001f008052d07154006208002ab02303881f064ecd80362027a4c00300800a8b0026e4805e0805219008838801a0dd8e400060800db7004298801013f7b8001402fad00028080002fa8570080721336bc0014791d7c001208033fd00b210802a08000c10146b4803040a65403de,
  0x80008301fa04800c03699c0012dcd3b80026080102b01904c80820800f5301972880200804bbb004628803a0fc5dc05d802cfa4005808016af01f5b4800608007f709a36880180873f130001388056081e1f100025c801e093a60005e0882b4001210000e3010e00801801b810000e0fbac4000a0886e000480801f9d00cb70800e0802ed3012184802e08001a501b5588008080c15b0061e8805a028e04007808336a900007480040919140060080035b00f084810a0610780108028c2802da1b52a40096080013d0ce2c8807428a3500004080feb30038288098078578000a08016390439a4803c0800581297b4c800802e15c00161a40f0008008219b500071080160801247000ec48012080052702da2080aa0802159003dac8042342698016c08008c300381080c80802fe70071e08150080266f06fa00813e13fa84001e531878000a080217d001a9480ce,
  0x2139cc001a080071f089980805e08000e93c489c804844cdfc000808046a9002f0c80161678080096085fd402f00635b4001608000530800427090b4100500ab7a00018035530000a72fbac006608000e5066d5080a208001a508003b900a855003808000a3080022d09375500b43c92ec006a08007096f222080a8100016101d61080f608208790002f482340801f670092dc80a23719b8000eaeb9a4001e13852000de0800427019b2c801e080109d021f98801e86bc1c00180826767000094807cac4724001806522c004e08518800f801f5e8004208015d70110b480221269000006080005979c35c80380805855002a4484f80800f430b7ecc8012082ca490000508028080181300ae60800e319db4016e216d5802ca0c02a5b000004804c01a3c4003008002bd025764806803bd7c001c08005990268a4800e08198950023d8802209386b900000c80180d67640030,
  0x806f8f000b44809604e608000602440c03960800409006920807e06088c000aa86390002a09b7e40036080c119000570800608000df080069d01c14d000256d200001e405e54000c3cbb040058080c6f10014c48024080139d11979c802a1f78e0007208008f91a62a480060800d4f0022b0812c080092f0460c8805408007cd00417082ee0967e5100000c81f40826d11000134806c080568900031c803066ae7c001c28614c000e080049302402080160800b5d001524805a0840b250000c0811408000ad080010f014989009008000fb0800649022b19003208001010111f4803a0800a7b00a1a0804408f5480144080038b02461080f40800025460e78803e08000e34e8cd48172082b64f00016880260bcb0c3000004803608345f70000d08064080a3310012a8800846d818001602c85c004408021f500e81c8004080017b037a7c804408002810cfd1c82761af63800d20804f0701ad1482a601fb58008259cd240030,
  0xc17a9400420800fb5020a08803a37bf9c000e097b98006008013ed0072c8804043d478003208014bd06332c83a2080007f08004e101e83100d8bbe940002e2a1554000604e7c800260800ce5261f2c802e03f7b0004e0339e400389e890400820e616004940eb1680022824694003c0d5654004a08019a30e99c8804205744c005e0800f250014b8806008031c7020808803808591770001b88034080101f04f7d0805008005cb004db080240802e7900e48880460815f7900168c80360800a311746f0804e08170bd00201c81c40bb48c004c25d78400500805bf3003f04808edb4f9800542ca7b0006808000d3080013305e281006a1a5d7c02f608020fb00cac080de01d3ec000608a209d00002880640801807026d90801e0801af3007e5481340800611345c0480d6d91d60000608191110004a480060803be30003d8801a02ba5c003a08009773b54a0806e,
  0x840b0100011480060800a3d0337808038057710000a08455ff00012c80727a4918001808006170041e8850c080059f1a76b0802a780eb4000a0802b5503ef28803808001a313560880066caf6c010e39f4700012080f7bd0002cc801601a58000080dae70004608248cf00006c800819416400d20811197003070802808000b31a05e080080829ac10000d0804c08004d516b76880420263f400b60800bc3002f7880300800493009d58809a02fd24000ecaf4380174080621d000f50800a0813bd10038f4801e0802923000960803604abec00322f8f7000a00273f0054e03a424022808036e30005d481b40814d410033cc80020800cb31f7e88800a14fb8c00242dcd44000608011d7006c30801e08005ab172f44806c0800a9f01e00c803008003351ea35c8014053da4000c04a17c001e08002a501406080300804ab10139c0809a080134300d26c800e08009f505e9908042,
  0x3cc650008a0805efd0006c4820408018550012ec800417160c0014080017f01aac4800a08039e5042150802408000e3014f5880661f188c01740800551009414810a09f62003f60800a63016dcc816e0806241026c48802a08074dd012fd4800a0fa050004803d920006c080009708000ad04ef49001e0800295b5ea148036080538f0007e0800608003df0d9fbc8008080013d029adc8066098968001e387304001c08017c900f2ac803c12ae8400248e143c00561090280016080003b08001eb20712d00ce545ad0009a0869b2300006c80bc080023302be948136080006d02e1588176298a6c01b40684fc01ec08e00450000248024080206309752480143ceec4005e08002dd013da08110084b29300008080782a2c30002e05fa3c006c0800185017c4c8074036b6c0040080224f02d054802006c9bc000c0801d630074b4802e1788c00014080040700c028801806c4e8002e,
  0x803dab044110801c035e980048080006b2134c880e60804cf30004c4804e88b4a0001008011ef2f1e40802675523c00820801609002730803e08068ff00a1d482c2032cd0050408004eb0ea91880300804c33011748807432a76000820800dcd0620c480366385b0000608004c70090fc80fc0813bbf000384800e0800ce302cf5080060813faf001d9c8030082e7290000ec8040080a9130077dc80142d49c40024080f8d1000c14803c48983c002a1d175800a80239680042083917b0000448030512a9400b44e1d24000a08132d9001e48802418b850005008037c90044b0807e080763300b3b4807e08003f51af8d88366080079f00364c821c0923a2d00001480340eefbc008c080065b002c2c8042022d90005408034a50338488046080015101403480120800a6101f068801208008db0411e480420803ab701575080060cc36c001e080007f03d518802c0801183001e70802e0801da7000e4c80c2,
  0x806d99010d68802230c33c0008082662d000154805808efec003c0803df30008dc801e071b800018080b1dd0001b0800803afc0002808108b3000c3080a82e5de0000c0800cbb4facb880de08087c70080f4819a63999800de125ddc004e08193df0002c080120800e570788d48046080064700483080a41c5a28019e0802ba3002e6c807008abffb00003c801e08279d10000f0805016cc90003c0805c770016a8801c08000e507ff20805a080d2a3000114800608003c70f0660806c253ea801460221bc002208002e70169f885ee08002810b787c806e100001308000df39e681008e08033d3037374801a080178d0694d080182bd300002a12adec0004082b307000c2480060800373005418801a10d54c00520800239051fc08012280974008c09e36af00001480cc26576c00720de118009a045ef4000c0822f99000a2c80360b8110000eacea34001008001a508002a100b0dd0002,
  0x300dc002a0800517636040808a07f20400282e19ac0056080038b07feb0817808009077701c0832008003a909dc00804202e144008e113760001a0801ebb00167c802a3fd7980016096c9c008a021e58002a080096b0c546c80020dd7400012d1e384007607bcf0002c08178af000458808a2790bc02560802b270007f8822808001379f7a28801a5235bc000c38bd8c001c4d0604001808ea04006c0808acb0002948008080010d6356e4801e01a0b0001009ba900068ba3e000004b252b800020af06c007e072f88025c08000dfdbfb4080080803b7b0015508048080aa5d0006208096080080f00a4548058080a37b000a2c802a1831b0015e0808a0b000284830008001a510819c82040801bef05dd94817408055e7002cec8022080043f004f808038026ed000160801c81157164800c0d151400240b3b8c0026,
  0x80013d01082880423671140024080404500049c80040803d9700d974804a037900002a08a663100008c804807d8b4002e0698400524044108002e08008690859448002080c767005b4880280d8fd8000208076b500f22c801e08021a10013e880540800059080035b060be10036080161900302c824008010874cf6b481da49514000529e6514001408004c1003cac800408001cf9d6fa48018080cbe9000abc800c0ce3f4005465d5340018080f1750010d4801e0fefd000060a80cc0050080055dca5fc4800408c7ae300006c808008085a3004c7c8040037f7402661dcd5000700e7810003209905e30000148016080001f0800463139861008accbc9400b408002691d33dc80fc08000ef2aa79480380c78140004080092f01302c806e08005090323c8800c0550c002b0080019100cde08008080011b0176b0802a11d07c004c0475bc00142ab59c000a08017e103f0a8804a,
  0x80114703d1bc802a022d38001e1089bc0096080c02f0001d080f608363c500043c80d6026988008c080555100a1008048080772100025081000800d2102a7b080fc52f5d80140020098002808010b11b80b8804408001990415a0805208a05b3000084803c080001f07710c80660800eef000fd880080806fe301c1188060080078d009b988010a411f8004a050c840010b26cbc001ac900e0016c021a08006e0e91d4004231c56800b8080008b0d7358857c021540012c884aa8005c01cb10009409a758001408003050e3ba080341992180018558a08000e11dcc40006146060005448edc8001603a85400a835ef140032028778000c080a175005f008016080024b07764c81522b273000120803f0d001b8c80100583bc000e0801073004d50804208002a105137c8010080035521537c800e0802da9010a508054,
  0x20733c02540b2d540070026db4001a08002ab010918804c7d14b000080806d3f002b40802e08001eb03d41c80200803259001c84803006f9ec008e02c3580080087be63000038802e08004cf225474802c08cc54002a9a9a20005408000df0800347097d49003c0800137014e008076234684007e06b8f800367a0b14000c4f61ac001210f110039ea2475401243c98940012080431f001218807a0802cad0017fc807c0800199080047f013a050210080071f61359c8014be7ec4008a0801acf00118081080815aeb0007f081d4080268100d8f8802413148000480803463008570803a996054003608003a1082ad080120527c400a220b0080084080d6870047a08026080232704ce5c800a60eac00084916cf800080801eef00bbd880e2085a9e90000cc816e0898f2d0000a8822206abe401e82b17d400060800a810026f8806a0800fd100be148014,
  0x810691000348800c08004a31032c080120812faf0026ac804408055fd00403480721cef10004208001f704573480240801a3504e974800608017e9169f188052136a7c000608079cf0012d8803608695fb0000fc80ba0216780072c88524045c0800269dafb448056041b0000420deae4001208013f9007598801008009ad19a778810e0804cf10239ac81aa08011fb046cf8803227d51c002a0808785000e3080340800e7115b688804a0800dfd00c2bc81e4043b54009608008db09dfe0802001b46000420254a4001808006fd01cdbc801208004ff00c9e880122407ac004843fd740030082bec50002e4800416167c00262a65e0004808073df00413080100803f3d0356108050082b29d00037080780804e3702d32080e49cc118035208005cb01223480cc08128a50008dc802a080004f080020916cea9001a080016102ec34802208001e701e7508024080335b0038b88098117aa800c009dd7ff00000880fa,
  0x84ff4007e1cae280024080b107008660801601b5f4005c080232f0016348036bdfa90007e58577c00040802395006714801a22c2f80058900408002a0a8e35b00000c809274c750002262fe8c01d6080055128f100858c08048f70003d8815857783800f0084dfc3000098802e08005270150b48008081ff01000784801e0785300030080051100f7d0800a080001f080003536818500120691080078101088001e0800565003d5c801e1e5d3000480800853011ee080080d6490000408006b9081dc88050083bac700015880280806b890002b88050028648006a08005db8d3fb4801a08632fb0000d080a80cc9a0001601e36c0030080b99300068480020803217007af0805e41a45c03120800bdd2376f08036095946100000c800e080d099004dd880780804f87009248819c08037a3030000815208013190027bc802a0800a3d0b4148825e0806c6700161c806610bb800094,
  0x800859040e10841e0800355014de481dc08007cf216e2c8016080000d08001bb7f4131004808002330235e080120808dc5000384800e0800e9514a62080066b35dc002808012530701348002223600000a080f20f003b7c800c080f035002d848026080074b0020d8806073da680018080206901b7788102080008302842480280817d490000b480542382cc00380801e8f04b08c80b80808e250002ac8260080032b0085e482940800049080032909aad502aa0748800062081533b001bec804881f644003a080004f341268800c08ce945000060804e9ef48400060800ec30c0c18800e1845c4001c0c42fc004e0800b89053298801a6c39f4005e0811da1000498800c0ff00000fe02a16c003c01bc5c003008004eb7e0944801208006fd2895888012,
]

theorem S0 : RSFrame.seg 52999645000000 52999645997996 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000115451004014441504550400454404005151044051444414410000000444110540514414015414110400011440015401114540450010500104041455410411545154414415550055555055555511451555515555555555555545555455555555555555555555555555555550554555555555555555555555455555555555555555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555551515555555555555555555555554555555555555555555555555555555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999644991808 0x0 D0 7586 = true := by decide +kernel

theorem F : RSFrame.finOK 52999645000000 52999646000000 52999645997996 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000115451004014441504550400454404005151044051444414410000000444110540514414015414110400011440015401114540450010500104041455410411545154414415550055555055555511451555515555555555555545555455555555555555555555555555555550554555555555555555555555455555555555555555555555555455555554555555555555555555555555555555555555555555555555555555555555555555555555555555551515555555555555555555555554555555555555555555555555555555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999645 * 1000000 ≤ n → n < 52999646 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999645000000 52999644991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999645 <= b) (hhi : b < 52999646) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999645 52999646 RSData.cov b hb hlo hhi
