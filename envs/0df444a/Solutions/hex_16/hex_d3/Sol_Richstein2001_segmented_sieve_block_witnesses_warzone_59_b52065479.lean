-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065479
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:13:50.140487+00:00
-- url     : https://prove2.me/submissions/e5a06e93-c9c1-4fea-baa0-3d5fedf69d0e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065479. Every even n in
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
  0x8010bb0ef4188014090039900002080040805999009d688008b748c8001e24025c00127838a800a2080790100094c800a08389d50002d0808c08009ad2ce138802a0da9d4002ed61aa80072080152b09e1fc80240801fb5000e7c804a0458c8008208021b3001e0c83544e8f94003608000c5066c9083e0080149f03e21080040804a7d000ee8809e0800fe90024ec80160800115c4620080d8080023b008f70800c080c2cf009e8880020865fed000034802ecbb7b80008c5b8f8002abfae14002243b9f0003c08001cd0100988062080155f017cbc803a080025f08004a300f7810066080050b16adcc804e5dc8e8005008032cb01439880401055e8002416edb000140803f79003a48800c023f30002e1580940032080030100bf30800a085424d000324804231d718002416ca10007a0802ce9009cac80660bd770009a16d784000eb9b64001500c2a2015d4,
  0x1b33e4003208071210087b080100f27f0001a02b68400420804b1f00c1488004080003569a59080248eea6800320471bc00701e75cc0074022d8c008208005e708aa08800c21b6a0003604272c0054080061f0193bc80de0e7bd0015e08000e9080033d063a250480080474d0003c481f6082dde5000468805441c640000208d06e5000014801c4e84cc001808152bf00024c80480802e1f013cbc804477a7ac003001d98400120801f0d0437688040080961f000fa880323fa1cc0012080396b003bb08012080015d08006fb01234d00ac08052a5009a7480a27720b0002406403800144d2700004c08170e70000d8801e0be32c01c2b1fc1805f4080045d00fcc0825408d9d3b000058805e3acbe4001e081b7bd000de08018080010d4be250805a732ccc00149f13c4000c0a39fc0030080260500895c800c05c90c001005b98c004e,
  0x1031ac006008029750320dc80020e5e38000638dae40006022f3000940a6de8006004207800180870b77000138807808006171ebe68801215999c002605e7c800b8080129700c34880b60803e41000b74815c08013d91149a480300800a31a1282c861201e0200004083b017000138803c080a3fd00cf60801a0802ccf00482c80221b20e8003e080683f000514801c08aaec00320800161045850802a0800e6b01b544800a080003b2fd2588054028b00001a08043c7018f4c80481c1944003408b6aaf00009c805a024d2000440800db70038a880a008014bd276fd88026080008908002bd01bf1d0018080873500065c802e0803c17000780801808008f9bae790801a08dc3400160800d011a2d7081320a7ad8700000c8230112ba40318041384024608019ed010f1081c8080020ba986a080100285c00042082c08900030c801208001e703a48880060318b40062086a98000a,
  0x8019a9001d48802408002ef008b90803a0601740008231c3400664e3be0001c08004cd06376880c20832e87000184813c08028d9002ae4805a085278007208014b703e5d481341102fc00c002341400d206810802e2298ad4010e487978019c084dc27000030801a081c5c700008c801c5c33040042651240001e08004b16c77f4804a0a0876f000010801008000a70261308008055040005202ab4c004208d1f9f000078805a01ab44007808000ef08002a502cc050018021f9c00122fe260004e0801349000ec480200da92c003a08002bd030b108014087a149000028807c18429001fa0f5b0400640af3d4015e081a4fd00011880dc080003508000431cf981010208000610a7acc80609b288400689b38e4005e080106910053080322962cc0084a970fc01da0800347977810801808006f10060208064290c28002a08030ef001a64821c,
  0x801d39005664800219bd30001e058fcc002e0c33480032082237f0003d48070080fd9f0000fc807e38daf8001e0804297000d8c80a4355f5400840801da50021148180046f04000a7755a800360802b6906fb7c800cc29c94001a080130d058520801c080017b00a9f8800608004cf06b6dc8068d8d0f400283d6bb400b608012b30014508048c2c9c0019017bfe0009608021d7007c44806c03d554002a14bb78004808004196922c880540835f0b00015084ee080137b010054800c01a684004c0a7e74002408002590ffabc801209a938004e080035505157c8036074c1000ae0806ae70074c480c20801ab9016570800c0800fe9014c688030081215d0009e8800a080132d1347fc802047fc2c001e09ede8000608096d300ef2480460800083056a9080363431c400bc0800ed1001eec80120801073005398802293ebd4005a08032ed02f790802c,
  0x804d8d0006588022080028718cf9c801a199de000ea080079d003bd4800a080432701f4e8800209e6263000014801e01ddf8001e080015100b5548012cabcb8002806e8f80006082a1c0030026d0c006c08003f1006edc804866624c002a03a92000e6080008b0f877c81204fc15c04ce08053b90316888016080259f000714804a25f4c8003c7541c001380840d001f80809c01008e60800601e0dc003ad0dee0001e080033b0caa348066085e4d7000168802a073e54001e080055707498880120416f4004aaa927000100c7dd0004e08034f101aa24804208002ab08002e702edd100385423600094082e3570000a8817c1bb9c001c20815a690003948006570290005e08013eb00239480244aa3b4008a03a2d8002a1e8bbc027e0bbf8803c00800fa30380388048080005308001190dc299009a08082fd00eb5c800c87a3d4000c,
  0x865dc1000218801c08003fb01167081020f431400380800377042a9c806408016db00153c806c080e73d000ccc80c80887a8d0000d4808e01a79000c81ca080034e08024d700896c826a62779001740800fd30211d880120fde6400040801ee30019a4800808007579edc5c800c0800c73246d04804608004814fdb08802a080006d08001d327a9a5007808018b300329480122006a000c00803e1d0424e080420802ec300bacc806c0806c29000d4480068bfae80018037698004a45f5a40196863e38006e035a1400160806a87000f0080180801b910f75f080080810a330001c08028189870004808083cb002220807e080015d01a8ec80301310f400a2080003b08001cd1d3941017a081bd930006e481800a6f5d500000c8368019ebc003c080a7c9000284801e0817645000218804208009710456648094442d9400201eaa8c000a08009070074b880780800b65644bc8807a0800e17092984803a080030507dcd0802c,
  0x1c86000ae1927a4014c2d59d4000408068990025ec803e08013070836f880300803b53007568802409f200000a08000e9080024b0253a501ee080863f010c90817e080508302c9ac8044080928d003be48028acb4a4003e080102100104080a20855f2b0001248264080345700371c806a080064715ca208134080087102c33880220800043080008931380d00e475e874000e1569b0000a1bdbe40008082997b00016c800a08002c5485c28807e844b0c001408726e500003480a60801ad7051be883f0080040fbc43a8816a6045bc00120829599000bb08028083e8000480801b4f000f30800ed1101c000a08036af00a5c0803e11ec340028080335f055e9c80e4080202d00276c8018ac790401229da1c800280fad88003808007130038988042777bfc00408de3c4004a08007ed001be080300800a99085c00801e9384ec00360810c690011d8803c28e3a0001808068ff0112908054,
  0x6af78003a70ecb400a81a7f84001208008ad017790802a313a94004a41b688009a02412c000228c2b0002808000471fc9808084080156b033bb880c012a3c800322475dc01eab3a6c00012080469d004c74807a0800445022b38803a763a640146346a1800be39c3cc00180808a1900117c800c3b97540036080dcd30001988002080007f037294805a88f7c0009a0800223022b9c84fa08001bb59064880180ac798002809c1d2900001880320800943003c7480280800b3f01d6c4803e4581680018110048008e080314508a1ec80f008000b50221dc807a08dbba10000688166080eaf500021c800801b67c0004425a240026080085359ee58801c01f560003e08d425d00001480a008048a10026348120080fa9700011480c236ece00166081800d000564804a080107b003080807c08027e3000c788018081cdcb000108802608029ab01f0f48076,
  0x8059f501cc4080580800b110014708014280cb8000607d38c002e080050908fa00803008001cf07326080200f99e00046080050b00c1a480180806253000bdc805c93682c01840227ac03420800c890136e080d40aa8381000008806008007bb169a6880180b82e8000a043fd4001a0801bef0917808066c7d654001608022e100277880120802bf3002bec80381ca62c0064146cf400065a25e00026080047f004b1c8058080016f00a794808c04f22c005e080a9df00381080080800233074b40808e099b93d000024806e061388014808072d9007de880840902a5500003083140812aff00054881140800cfb001a6081da032c84003a082b4c3000258808a080089f058f8c8018080f8630053c4803e060e08001c080074f00dbc0801e08007c30ccb04807eaad3d8003608009c70093cc800201a048001ec35c3c00240800cbb0a5e9c801802780c00121721c00174,
  0x80025903e548801207660400280800287013c5c806235bab0003a0648b4002a08000e9129cd880020482fc000a080621701767080200802b5500daf08060296e9000a8080009508003f503c38100880800757024030801a61ad8c00040802531034374808c08002ab0187648010020f1c001807fe84003c080008901ef9c80860a79c8000c08002c544b33081f2080cf9b00023c8132080062b002fd8813e08d8e27000034807e0805ba30003d0810e1867dc02f4d67b9c001cda9d6c00660800ae500dd58803208fa3e500001c801c080443f02c9048012d0afe800b45364c00012644454005a08004074750088024080062f00f2a0800825abd0001041157000325f935c00220801fd302f388801e08021f5096b948042061e7800180805fd5000828802a1cd63400ea0805f090003308006bfaffc0008080075735713481a2033f9001da0808c81000204806e,
  0x81e2d10008a8810608000679ee6d48012812118012e0800b8d168c4481a226e4580110080058f007288803608098b10070ac801c0800b1b2af7d480c007c53c00f009339c00f802702c00300800035080006b19364d00d20805563000d70803a34361400180800a85001d3480aa1e0d5800160a3ffe300000c8008082140f000ebc804277042800060cbc65b0000048004090d48f000024802a080310902b4d0807a1b302c0066080074f0feef0828608005db00f30c800c0be8cc0014084f4ad00004c8064080010706dcd4801e0e8560008a06b79c012e9a2110001e4a719c0058080c6590005dc80a20cc8400024080062301207880141f62d0000608000fb080014b01e4cd001e080063d2abd58800a080403f01ee1c8362080085100e15080360800acf002b4c804002372400200615bc005413cbf4009a06f49802fa5c925c02460802291000df88002039a04001e,
  0xcf5a1800bc06904001ce08017e900367c802401aa04006408007bbb6d9248012080015b02bb30803c08559f700013880b6080038f080048100bded001e028190001e080307d000c9480040856657000144801e5ce11000380803a4b03836081da054d7c013608000bf0552c0800614436c00cc080002558d7b480740800119080011b00c9a5000432cf34006008000d308004930142bd001401f25c0016080062b139578803c080122b034320807e081a69b0001bc825402ae5c00306d59040016046ad00038080a5d3001b8080040800607024ca880120801df50029c480260807e6100a988806c0800af30111b080640893941000018819a081a17300013c80b4080175d0080bc80dc080166900417c802c8ede7c01ba0d0c980074d6f7e000342fb6680008080010f010568818a0843793000084807e0c1818000c0800067080006d0342c10002031274001c080b9e700360c80202d69c4009681e4880090,
  0x8038cf02f79c8030080d7150004a480201d4bec00cc092a28300004480c4082dc4f000654819403aa4401fc080056500a944803c08108af000144807408005e7013994802e080059f010ed8805a813eac00680824ee9000764802e08ce8d500001880e001e5f8007e080146b041d1480ba08163c90016a883520806b23016ecc8012080118311fe80802a080568300198c801208000f1080022d069dc9005008045a30018c880100a807800300812eef003198800608028f7003e4c8020080059900ff648004053dfc004204e570004895c2800002078a84000a0805b6700d00880262303e4003c02aa6400480801ea10016c4801c39de54044c0b3e040082134c4000121a886c006e0b91400004080034701e2e88008022388004c0863167000030801a0801ec1007204801819eebc0048023104001259d118000605744c003a080ad5d0011b881be080188f02232480e2,
  0x32dc3000240801619042d08800608007d30035f4806008367f1000744808a0800bfb00211880f208018f519f0dc801c08148a30005ac80420800dd34598e8805608001b108002390484f5000a080046303e8c8805a08079cd0047f4808a0b922000f67da2f4001405373400180a840c00220801237005d1880240edf90000c080183b000bb8800808019ed03b468801646fd340054080004f07c56c80120c77100044228328003404d4c00048052c50028a0801fe702412481900800af100969c800e02ff6000060850c8700002c819e0818653000188802a05440c0048080080f35e2dc82c4b04a3c005a080207d06c778800a08024bb01c944800e0481280012080102b34f8d48208080115f03a2848044033964000a0833335000618800c080025f008a60800644bb9c00200807f1500a2bc80520800c950061b08006080010102c334809006f4bc00260858f1900002880640800115276a50801e,
  0x91551300001c805436ef8c008e0800047db73b080ea5ba5bc000e04df20007c6f5178003c08006f70eef508062080142100d91c807008059b10137648006080c6eb0060c080060f63b401080800c4133fc9c8074080189d0ed6ec802e0802225019aa0803e033ecc00340ff33c001487879400f0082449f000914805a08000c708001a303814100760808d2300f6e48084080269b0011f4808c08027550025cc821a0800b030e7600803008136330005a0817008078d9019f408024080062f017f088010080083f006d388020c7fc58000c1db6000036084da0b0002fc802a08002a508002f90085c101a4529888034844f8b8001608280d3000ef4800659b6b0003c0800bb90e45b8800e080975d0056e480282037cc007808006c54d9d3c800235c158000a0800d81001aac80f814086c0046080521b000af8807e08004eb02163c800602b8c000c8ac8b30006c2c243802f40800f29010cf08040,
  0x81410d00252481c80813a57000fac80c005288c003c20227c000c08263b10000bc80340343bc0030080044f188f04803c080169f00423c802a1dda50003208010794c02dc809c081b70d0000dc800a2a2c40000c06da28007e080959f0041f48536090a4c5000040811e0814e1b0031a4800e0804445003b788066022a6c000a0800233080031d011629004e080858700027c804208096d30001f880660809ea10005dc805c080b8070002548016435b28009008009c70078a880720a1bca700000c803008016c3008d54802a0800151080016f00ed0100b00800a574ec3e0802a08000ad01a23480d618ada0001a06c0ac0018080206303d36480640995040134199ce401aa0967180040025518001208450b90000b4801e8a23e8002c0800f2500a580804685619400cec4407801bc09a3a002d037acc0001808083a700a0908004080782b0139c8800c0800a8bc626708032081ab3700013c803c,
  0x3641400260800a810fb8488060080102b07967884e6080955f0039048010080f60b0000fc8072b8408800120800065032fdc802a555a20009608005b334f6148042cac4d0001e499164022208003a922cbf0824008000d3195ff080367eff9c00180201b400200e3cec000c0800b3f02365c802e90ed60001a08ea540006bb792001080804369001b10803612c74c001e09fe6fd000008801e0800161278a5c801601d8800030083f2ad00006080ce5685040042080044908005cb006e01004808e0d8300007081ae0ae6840210080759d001b6c80080835c030000c4802e08006230d8e5880180c904800a41ed2b00106b56c1401aa421350015808005d500680080180800e71091ab0800c0800233080035f01d0d9000a080062b003804805c0d921c01020de7d8003a08e9a6d00006c81ce0612d80120080015100b4a8809233929c00820800377bea0d08026,
  0x661d0000608b69330000348018055f9c000c068efc00360800ef9014570800608004190774d480040812973002d0c801808010730010d48056080035f0afc60802808020e301575080541ca178000c6283b000140802441000d488046305214001229fad8006608009c7003cb480360807ca3007680804e4daccc003c080595d000354803c08069b300a1c4800211fc50004032f43000cc99c228005a08042b5001c148002558c200022059d3c03ea0a96c8004a0801ad70011fc800a3b93a0001a08001390800223011b35000a0800581018b28806c020c40002008000b32aad00806602f44c0030080675b00c9f48046080014b26806882e4983c80012c0928bc9000028802a0800fd307d87c809603848800480630280078076618002e0808baf00b70c802002c8b4001c3ff444002a08010032bbf008050028b2000100800161362c408006,
  0x2100c000e0857fe50000f88040080405d002ce8803e479014001601f9200138068e500330080017b01b7b080188f07600038080020b0313308034080016f01cf388060064ae800840803f910003c0800e1975dc000a0800bdd027b10800e08671c000c5716c4001e0820377000fa0805e0802ff90415ec804e4529e8002605ecf4006c3a09fc001e08069bb0082a880060861cd5000184804c0800a7b00f564833e080066549347880de0844f270000ac824408002770d0b8481f408009a9013c4c8106c8d87000a808024d90087c08026441e840028080103901827c80020800a8b1cd9208046080a58b000684803c080011901a13c8042da878800062323ec0050081a7050013cc80225e54380018082588b000138802a119034000e0804c2100ace8807c2f0250002008018670021d0804208007bb011cec805405c324004202d460029409b0780594,
  0x489d4009a0800ae50030d8807e7916c4001a43cda8003a9031ec005c227c0c001e080489b003d40803602cddc001c39b8d400380800c9d06448c800cab575c003c34581400c00800b1b001834800a1347d8003261f67c0142080016165fee0800e042314001e0a0246f00000880040393c000f208000a70de1dc828e08041bf02014081740800af15502588012080546d000d24802291137000800802b7b008c50801c21b238008415e190029c067978018008919ed0000f880460807901016614806092190c000c080f0bb00029480122c4e10003e0c3b54006404608c003c08043eb04f68c804812c78c0042080009508003350bd721005c081f5c10000c8801811ec78000a07df7c00380806fa3001b1c801602fcb8002009bae8005e2b82c4003208157800dc0809ab7000bd0840a08031390032bc801c,
  0x8cbced00001482ee080ec0b0008c0800c24386800464878cc001215ec5800861d00bc00220203b800600800c31007578805a3c84b400080214c4001cd00854001808561f500006c804e080550d00102080d49f89c8037e083efe700004c8174ac754c00ac08001152bc8cc806051bb8c001e08a3c0000cb240580002080059930008c8016049ab8006c08000c1071460800c47bc980062080059500467c80a60800fb55bf5d88024084c7b3000030803c08014330ad0b8800608050d5004e0c804a04425800c40800125076a70803c08000ad1b28f881e0bd22980086082b2a90002ec8030080e6530003ec803008d644005e080060d0030f080380800fb300faa080300d6900002488016800b2923b2c020a080032b08003e501d941046e080736100471c800c080004f0358a48008080a76b000274801e0ce8000018080026b006cb0804c08013af0180788056,
  0x542f0804f0021d9800d84754580018080460300a09882180a630ab000008803a080046920fc1c8014100005933361c801e703df0003408031730834488060080021d47ddf88002af0a74001c0816d33002b5c800e0a35b73000010803c08005b30185a880121c24cc007818038c005202d240001a080023b065234801208002c5080033500b96900dc085cb00176443dd4026808004e101311c81d00816b1d0000d4810c02af6c011c9cab8c0078140ecc005815f54c000c01ee7c00800362840046059340001202628c0036080020bc342f080b00af730007008000a3028b308002b006d4001003b9ac00800add1c00dc42816c009202191000ead3e9340010080050b0c68c480600819699000384803c01d9ac0012080051500fc6081a408010a5007cc881042082b000063b0494004e10000b50cc96880c6,
  0x7ccb4001da0800aed0018ac80728475b8004e138ecc00580209c4000208008710031d880160593c400300800eb900300c803004cd64002404982400300583bc002428d1fc001423fccc00be01bdf8003c456ba0005c0938f0b000028809a080139d2d654c815e080047f0bfde8802201f4c4007e0800fb3006d68803c0803341075180812086c1c001b04a0820027ed18264007e0800f5900743882981f4ce800380dfc18001e0800ab50597d4805e081cafb0002108014737a380010080cc2b004a58800606f6fc003280cc980042636d34001c0308ac009026c01c00d41678fc002e39997800200b4128002e04485c007a08016150edf588030afd19800180800c2502a568808a144cf400a80329b40010080037304836c801a08007371293a0802201a5ec0032,
  0x80a32b0039988006085c89900002c807008138ef00021c806836fa04002280db28000e080020b0800287021d3d001c08326a5000384802c073c340088097a7c00aaa6466800046ccae001d4081584100013880ec08009074d8a20805408001334259188024080a2af0004308096080a86d00036482e60800209007ff880f0080260f000ac8807a08004b104f6c48304023bec001a92fe28001e715f34001e099a70001208007cf5447ec804639048000360592d400142948b4003c0805ffb014cd4801005a6e400320803b1b000f70802e0365dc00261c6378006606af6401b40800fef166aac80200806227001b3480160807fcf016ed8803c4a0d9000087c36a0005a12ee0c004208035c303b3d881b4080013901fc808012080021d0077ac807808006b901f854803c0f306c050001c9dc0048115064002408082f900620c80340800cf105e98c807a,
  0x80045502ed388070080152b0a89d88014cad8d0001c080006d08000712a0fa900260809d5b0015ac80160800239080045d014461031899e37000ec026038000a08000ad03f024803608032a7000d38804e853734001e080006739a800802008384000120801b65001784800a3991f800020ba9a4013608586450000a880120c984c00783f3cfc00800831b4700016c804608041cb04f87880c808001df080046300c549007e080080f021d0c805a080a5e300132882a6080082301bab4803c08022bd00196c81f2048530001208086d70017b4800a2780280074080eb63000bb0804c08017e11442b8803c0b54a0002a080f1150016a4803e7cba70006a08007f708811c80182c93c40032080051709e848827c081685b00037081360800aab0c939c805a081c445001950803208022db07ac2480582116bc016e2eb7e000f00800e5901f740839621e49c001a198b20002e0a99bc001a457a90000c,
  0x8016db020458804c08736ff0001208096080444b003eac802c1cfd740016044cd00096080078b003b1c80260804fcf007b588028125cb8000c080096b1101f08044080eb5b00023880160804d410003b480080807f790019fc801e080039776d210801c08001a5071d1880a87c5b5802580c9ee800926a5cdc0010065b4401b61fe6a8003e04afec00280800e3b001554800205826800160c429c0054024e1c010a081c1d100137080cc0800e6b0015e880ea0cb7c40076080247f0ac1e88036bdadc400a4080058100946c80ac0d4d3c005c59008c00280811f39004764801410c49c01980801127035c8c814a0615f8001c0d9c2000cc691f08005c080a3db00a25080108c019000180800c613ab0c080060800ec3046f8c80980800b2300e0bc805208076550017a08036080008b033f84801a01f3c0016c08011ef0647b880b00806be10035f882b8,
  0x80015b44a32480305f1f840024026e140126080634f00ee08801ec63ad400020b0ba4f000008804001e378007a6037f4004e08000b3080024b08c969000607960400421916f801e408000c108006d3013b91022a45d04c00546e4f94002417149c0072081cfb50011488060085961100008881b40800265931500800608052b100ab54800e4dc348004608016cf005d9c806c11037c00500802b6f00136480be080144500a5d880264049e400720801ad50b613881e6c66d94000a0800133013308802a0807c31000234807808006230043d48024080071f002c64800c1f77b4006c21fb7c0182082cd8b00042882f408004450f0e60800408066470021d8806e423dfc009410fc44005a080035f03afe0806c0808d850125e8800208056830042d4801005f364002ac140d000900800bc30078908018080016f049080801e3e2e3c001a588cb0004001c1d0002c,
  0x1259840004080007108000ad15dadd002a324ba0004a5b8d54000a01e1080014080a74d00b5d0807808011ef022d6081a40883e1300003880c40bde7000bc08040310081e880880810645001de8811c0801fe1001610802e080009d5dcc24809209b9b000780800da313b6e080042b26a8002c080045d009d0081da080003d07c45480300ac7740046083cef90001e080de08064010007d4828220586000560800e5d004b8c803408093950002f48030091fa1d00003c804408004490038e480883af95c000608000358781d880a83f9588009208606c010008000df09f7a480900800d2b0368dc82a8080aed100a5ec80060f31d8002a238dfc00126f36a000161e6e4c00500801cf909f4c4808e080075700cd9880440802c930051d0805208111e500015c800e0834de90000d08126090004022e080017504602881060806b570004a481aa1689a80002084403f00008c802a32ac500052,
  0x80016700e890802426a548007008003b302305880320876af50000348024cff154000c45db34000c08058270006d480100802e97070584808c0398bc0016082604700052880480c2dd8006208023090c830c80760803445022f0883a4206b6000580806791005df080060800907321bdc803c08002770d503c83d80800f0b15f63c811a08001b700aa28802008051f500716880661de7ec002801cca4002c080080f2a8f2c809a25b96000560809b630048c480040803413083b5c802606aae0001c0805fa1000d68802c08009770dce7080420800cb32e6b44804c3f48cc0078080028101e4a4801276c4a000420800f592cf064800202f698007206cb8c00305f924c00120800923bfd790808e37829401280800fef01766c809a08004cd03d8f0831202757c00360d6d4000800804a39001040804e17b8d400ae8b7e880024080002922e4008034582168000e,
  0x807beb00023880160807967000a14805a7933080044080062b02822080960816a2300154c80820800b116dd250802a0812c130005dc830c140b2c001e080002b08000b3553279003608005db005c0480440803a8700115c802a081138900010081482433f000a294d0ac00380407cc00580800295085dac802a0800761040998800ed6ebe4007e08004cd788020801e080741b00062c801808140090039648012080c15b0013d0801208b57e900001480a208007c3056cd880a85affc802d012f63800dc02580000080357d0006a3c0414002c3c7e740040080af75009fcc8146b056e8015a080061100bdfc80ae088b8f1000138810e080009701ef9c802408124b100017480aa12ca70003c084e0170000888006a6f34c006c04352c00ca110d00000c080510701711880ce0846bbf000344802e042c90024e238d1400cc38824c0214557ae400bc2e31fc0006,
  0x89f98c006a080259d000b88800c0801e2f062340800e0800aab043d9c80400801bd105547c809601c578000c08011150ec9a08002092274700001c802808035b70028d480300800107556374800246d67800249da5a000520e723400140807c690001f4800a08002a50868808050081b6470000a08046082b2d10008ac803e161c1800a6080510b02d81c801a3b9ac80078080028d02a518804c025ad00596c4efdc01021b66a00004a976e800bc08001750858e0807211334400cc03e23c001008002e300858c8006080095f281838816233de9c000858040c000a080015d01029080980800199091c60801e07d2c4005e6e28a8003c0ab330002c0839b050005488064275730001ab0f59400640814b39001f8c800e08100e10002c88034075e10005a08000b5080028701eedd001a0800139015298810c03d65002d661755c000606bd780008,
  0x8020b1001b3c800c0819c8700021c8044082171f000094804c06681c002c01e0d400100c4e9c000808185cb00016c804c09462c003c08003e5014a84805a0800b8d106f9880480861a45000258801468ede0002adb1664000a0802983013ed88078080014b06640882d808001c107884881020a4104014a0800b9305a040813028fce000bc0802e93001ce880586f1428002408006c5043050803608092e7000f8480660800cc712cac88054085b86700003080cc081eb510000d880480800059590cb8800c086b5ab00003081382b67a0000e088f1c003402d83400020802a97001f588048748aa8003a0802077034c2c80026dd5700018080042504bda0807008000ad0bcac0802608b0bf700004480409258cc000211a3b00324085b2d70001a88550081fbd30004988072080207d0be02c8008152534000a080002551bd0080c00859249000180801208005770194c4803e08add01000020805a,
  0x16dfe00016080007f08001a3347a25007208001eb01a0108150080281300555081b6080006b1a183481eca432ec0066080305b04bc608008024d10000c0800923007528807e899a1c000c0800b15a262b4801e0800199016be88004080011b097da0803c0800355018be8802608019ab003f7c806a08009a9d1e6688002024a04001c38d48c001e2226f000480800bb7a51a40803e0cbf95900000480de825e68012c0804c55001250808a067e640010083f5ab000144816e080c317000ae0804e036b04003208005ad2b3520801608a4bcf000054801408000c1080013d018e55018002c414051609d760003a0800e570f930c80549cb58c00127d0460000201ddac0012080de3b0001b8802a08012472c35fc800a0554d0000c0e34d80018080d04f004f68802a084fe40084046254008405a78c00120817a0b000600801e32c39400bc0c803c001e0802273016fd0803a,
  0x1a59ec00120887e8008a4816d4000e0804cf300e2488064080103f009f3080240801d4b00c138801a080227f0e5964801c080033b23370c801408011fb0040848028b402dc00309b931c009608004c7003d68801e080163921573c809608000e90220b08030d8345000660801807233a0c801e1acc28001e08000df0821f480720800647003cd881a0080151f00179884267f0f4c0066080014b039e3080a8020de0000608138430007b48070025ecc0012cbc250001e0802cef00669c8024b8c26c008c080f0ad00023c800a01ce60001209998bb000024803008001cd113fdc804e08000430bb2c08014022e58004815d1c8000c08119ed0004f0805232afcc000608001f7024cc0800c08005ab00c978800c08026150018308012080013d00e004800c3ae84c003c02502c005408011832e563c80560630e8034c080ed3d0002108284080686b00dd488016085344000e,
  0x802ce006240800727027558800e080040900b8f48046080687100b910800e0aecd4001e38b95801b404fe3000720800b150098dc801a02b078001801eaa80010246d3800382c09d8002408004271094b0804e25318400480818cb90001cc80160800a63343878802608001a5031d6c806c32f594005a309e2000162cd15c000808173b10000c4802e01cb7800080806bdb01c9788030080037112cd48801e0802735016e7c800a081883b00043880de08040f70265ec801a080017b02376881ce080139100bbe4830684aa5001da08018c10042d48252d57d780016082c3bf0000fc8006080ce0b006ea0804a01add40064080c0d300531c805a08008bd01ed50805005fad00012082fc710001c4804c0800301035db48056081714d000d18803c12c0d000460377f4004e31ccc80006082d5a70005ac80240a6d7d300000c8078863124000e0a6a48005e,
  0x5bb3a4019e28fc1000460801d1b004d7c802a080a4cb0039308002080094f0749a4805202e9980194686d400136cc8964006808016f90cd8bc801608010f3003798800e080346d02a3348006080033b0fec508012080014b0123ec80605bba040028039b94001e0800dcd05e1408072080046300900c80386d2fc400900806c59003eb4803a07be58002604d20c001608120a90010e080c610004400740800ef913d4d48042356a3804f033fa080272080040f00544c8046060f18009e08019cf1149048028080004f0833ac803808005cf333b44808a0a1ecb10000088064080010d35cac0804408004bda02788800c09210ed0000208006037634004001ed8c005c0a577c00420800ed1527218805e0801bc5002874806c0802ce9000ffc801a0dc49000467b4f5c001e26c178000e08029a70017a4800ccd306c00221896f000c00806ca1000ff08138,
  0x800065086bc8801408001cd28d9308022080769f0048248080266f0c02c801a3dc02d634f710001208002a1005f7c8038b5d29c001c04c6ec0014210e9c000a08004930058f8806e0800d0f0021948066087875b000040801008001cf06702080320800925273fbc803c08002f508005b3006cad001e050ed800700800a9701eb58801a08005ad00babc8016a18a88001408003011cf5208076080043f02415c8002613550008428b778002403c560000c2e0ce8005a6a5f7c008a38000020800101b7a78141da07f66400ee0577b0011608643b700013c816c080082703b4b4806c340ddc00900801b7f00257482ea08000df074c20809a75003c0018082a9c50005f4802c080eb81000124804808002dd01bcd4803002d89c00a0080100313908c801e0803565003fa880841f38f001b808991bb0001008196080d7b1000b04805c0b9864005208df217000018801a22516400cc,
  0x85d82f0002288152029af4008426a47c05bc0800779011904802c154844006004cc840054038384002840ac34006006bae4001203a5f0000c080038b6ca0988018156e88006c053730003c0bf2680008171308001e29cfd4005408a90a300002c8018080025f5815fc806008000ef0e2744803c07f0240370827fac004215d8a800120800959062844801e2c2a58005616bab400420802333007e688004080312d08b3e0803808001010e2a90801212bedc0040112af400560800e1d0c0520822c08002f9092c8881b2098e0c02322943c0003e12be94002e0bbe48000c0802abb007710801e08000ad0800455020b5d001202523000180800d690c1440808c080022300a6e8801e080650b003d9c801e081a2db0000b0804208003590544b4805a080fcc500012880fa0800b2d004fd4824e0800fbb007d3880d6080f60d00018c8012,
  0xa175e8006e029c5c0004849bf40018c868d4001404b8a4001878881c001e2ca5e000f6080130700472482dc08000c708003ad01203500300813d47001604800a0558a800360800abd004e6c8002080135d00fa18806a1597bc00260296c800c008004813a68f880124b6b54004009cbdc005a080078b0099608006815f04002c4a48ec007e08000f104e500800c2298b800f408004a9062d0081163a330402e20800df300401080b844bb600030080095500fe40804427cf6800a07e5b08002a080021d01032c803c080031d7096d48012cb93280096080006bbba3dc800e053e40008208003010db1bc80060e3fd000bc0808a4f00146880163b2dc400300800277007c448036080f5290024c08092080748d01192480400802b9903ef0481340800a6f7f92d4805e08152ff0003d8802c0890035000020805404163800060802209004fcc8022,
  0x800599045834802a083495500078080e60801bd100260c81ec08023dd023f74801c0800d87001734802a085ac55000030800608038c50084fc800208051df01d740807c8cb7280012131ea40122080035b010c60808208035bf00246c801a0805fd50003c8801e080655300587c82d606244002c2080249b0014dc80140841f57000154801c0800f6b00a76480060570f0003c4bfaf800cc083dac9000540803627e7cc00380f46cc00461621f8000656ac540014080124100bb7c800a185070003c0800a930230e88008098038006c08cf50005e05a4440006cbd4c800366fe4fc004401bbcc00a20a1ff0010008341950000f081740c97c801288d09080042080010f08a094804e02f0c800a0276cd8002a0800bb900219c800808000e30a43a4804208eab9300001080d2565c6c006a080050b01e79883240800a6f002bb0806e69250c0106,
  0x875cd700005080402bb5d00008080009507d600801e1303dc001201c520007008002590d9140820a43484401fe08001850be5308026674e24001e0a148800420800223015bb480060800b15053308803608001750494ec801808002e707c6f48006150410005a04e1cc0054827d1c007608003f5006b58817408275450002408060080ac9d003300809208073ab0005fc80100806241000294802c64925c0060080020b037064800c92f92c0154029a3c016aa62e50016829d7c0004c0800eb96be6f880c0c93ca80120080dcb7000d9881ca08a08c006608001a300a8988018080013707c8b880280800607459798801a09cff4000a08003ad597cc080320802a1d04757c804e39c1c001540819c5b001e48805c8b0420001608023590588fc804e0244c800e63d949c00c027c7640024080760f01bc1480900cf61c0082083b45b0000608006,
  0x1940ac009c01cbe4001a0a2c20002e08004a909faec807806ea3c00264d4218000a0801d3509a14c800c10c3a4000208016d30874b88088080187d000978805c2fbb10003a0801c19000c5480984e4634005a2d89f801f20e4f740462080031d00bef0800c033f58001e192124003a0216d800301de1580054080050b0366c080243dd2c8000c0802da1009ba0805c080a75700bde88028bc86380050065fa800ba081f8490000948048080786d011594801601c6c8003e731d1c00040427bc00ba774f3000680802d43000bc081f812bed0002805d18000260800aab02308c8136080c031003048801e0819def0000b4805a64ea380264080264b000630822208417cd0003b480de643e30002a08015f70022bc8008081a64d0004c4802808010b1169be480027a15d800a6080179b07098c800e0564b00030,
  0x4866bc008e0261d8003008000a7022818805a080019908001cd04a73d0038082cea30002ec809608061b500225880061b0cc400160803229046a1080bcbb15e8009a084b02b00014481ac1ebd3400760800a21143e8080140805d6500bc48803ad69a4c000220eae0005e0810d8100033c8056080002914fd98803a0802a730161f480f6080010702cb0882403d3128000c10ea80001e0802eeb001ecc802015c8bc003608038ff023b2880180818125000ae880121eda84001e080ada100ae8881ba374874012c0801b65006b0480d408164a100014c802431838c00480800de5013a3c80100802923000b34802c081e92f00029c802a088414f000110803601f17400101b15e40050080c9d9003e3c805802c79c02240801345081484819c041ed400a81f3254004a080083300515080a608000593249fc8062082ad8b00062080ba08001d300e0b48072080065567de48804c17d0f00012,
  0x2d2d0006e0803f9100049c80040ac43400c20844de9000088812608039010036ac81ae080615b001260801a080010d0284b4802e53cbb00018a9eba0000208002f5013dbc80640800287025cec8018082714f0001ec801a69d250001c04eee800503b3188005208009e329f8ec818e0801bbf00ad188150081a6050012c880183244280004080028d1e600080063cc1bc0020080024101a64480840badcc00062fd4a00096080026baf900c804c080321700c3cc80d2189bb801040800107627cb08378670e4001920805f3b00031c800a100c680012080094f0190d4800804f4840022083610004a3aa7a40028080665b012984801e03f63000780d3f8000ae080058f00444c806cd35edc00720801d3f0648d88254080003d2240c0801603c75c009608016cf05350880200500f80078083d57d000658801808004a301950880fc080c2e3000190804e,
  0x80c6a90019c8801408034e1002e90821c36c6080142832a1c000608422a5000048809608000c50b675480140802033000f44802808035c3006654800c08518e900003c809008045770186548018924aa400320e7bd8003c07612000220800f0d0089dc80c80810079001ae4803409a05c001a1e18b0005a041834006433f8c4000201ac50003c0800469a4025880b40c32f00042080160f025034808208574bb00004881dc021f50021608002dd01f3ac805208037d5077100801e0801a5105f6f4808c0805e8500689c8130064d6400a80848a91000054805a0213a8021e0d9b940042546a7800d608008e900a734800e38e940000408000bf080016712bb99007e2d6c240020b4553c000408002ef07e2f4800e154718000408013490fff9080140800419144598801c49b8d000260241ac0028045c6c001e08005f30800761004879003e0800ae7b0bef48316,
  0xcaf3c002a08002a50305488004249990006e08286d500087480462be5e80096095339d00000c801a2b5ef800545c7980002e081402100227481800823a670006fc8600041064002c0801319176b7c803015e5e400120800d4f0a5c588064080002f080015114f28100120805083005e44806e146c800018c9d8b00006085514700005c806618ab28001e08028970011e48004962034000e0800581294058803c08002bd30aee080520478ec002626dd3001360aab4af00000c807a040510001c0804291039ac8807e12db84000e0803e1d00490080cc08077a7012b4880060811081000c34800608004a30087d0801e0513bc003008005110f1c24801208008bd00b3b0800410ca88002408000718a53408026caaac4001804febc007608012b9053d18800808031a90005d880ac08003a10347108014349d38003408092210004e0828a08087b300121483040f8f940006,
  0x2c8d400180806efb0003248024080040730f12c8042080006b0b3d308096155e14011608000c718ef3885c2080044f01ec848218080c047001094806408060f501095c80960bc73000020800f9500620c800a080003508004b10f57a900200afcd800101638a8003837f2e8004e080927d0057d4801264b8d8000c0800e6b050f30803a080016f71631c801808017b31f12148006080023907cec0808c061e68005e080044307d43c801a070dc800040800dfd001f5080443f07e8008a087c03900008c801c08022e50044948036085965900003086b0353d50013c08009eb5a151880306b6a780024116190001e10a64c000808012c1004a84804c0359ac004a0801813078818809c1ab9c00018080c00500031080a6052c2c002c080f4af000b44801e2fba3000100800829004a70800e0801b310ce2f4800a067320001a02c01400066a106000a6b81c1c0044,
  0x7ba6c0028080060d00249c80428e4be00012093d34500000c804201b048003204c8bc000c0a74a400480541ac002a0805c0f026d9880582323680012080025f016404808409d674004e08004a904f92080200f3220000a0800ae70c9294802608015650f80c0804803b93000460b5ddc009c6b75ac00ea08002a1024ac8805c08bd4b5000020800a08001330141e4801e08002cf2b28d0818c080ab110005288212b9c0440220081a60900009c813e0803341059a1882ba0d9cc4006c08034ff02d0c48060080026b008dbc80420804a7d00287880340694e00038049bd0000a0804d590232748032080009d0258e8800a0804ccd0004d4804a04129000060c4244000a086c1cf000030802c05f2e8000a0804831005c34805a08011d70bb0b080080800593030ac080120e693c008e0800ed1023280801208059e3000c84808c023b3c001e0802fd1002768802e,
  0x800355005fe8801e0442a400265ac8b00024373988000a1e2acc00420e6a90009c49e738003e02d23c001e026240003c080d433000418800c080052700d7b0803c080670301ef38807c081b05900024080ea0800065030e04810e080c98f000630826c08287470000688052207e640054080139f001ee480ce27abb0016e08020a100c4f480dc088105500012c819a090d58006c45f8f000100803feb000e70801867c560003e080062f5f549c804808005fb6880f4802408765a90000ec80068acec0019e0e1dcc001008000ef12c9fc803627ca38003c0800a57009c00803606780c00c63351a8000c08077ad00165080208dda900018021080000a08381790002ac80660804b0d000d208050938000019208025270cf07c8100080065b02cd3c83120800a1f0096d882de75aebc006008853510000a48060080038b03e2c480d20361280012,
  0x8005279b9e0c803c0806b9300094c801e1ad1f0004e08023ef0571b4801e0800b9b021e188072080046958fa548012080015b045d3080c6043afc004211266000280800d0001412287800be050a84007e034e900068a99760012008255ef0000e081c0080008b08000c70841210122081125d003124844a1e88d80028089ef8004840ec78005017e0a80066080af2b00179c8064808c2c001e081ada30002b8800808000c103fea8808208006490bf8ec804808140d100069c8032080037108003fb0162d100308e283000be16d244001207671000a21caebc002c23d094000a0809ce9002880804a080269f03afcc8028080062f86072480140802cad00275c81d80805dad004d1c811a0800295112d7081a6080ce7b000b8c81680389bc02f42abc3c010608000ef0b14808002080040fac145c809008020ef03f4f4801008051070014c4802608024cb091b7080a635cd9c0006,
  0x2964000180890100054161028012008373c100007880321f7e940012080bb270001a08052387e94011c68e1a402b608034c901924882720278cc000608020c30191188072082957b0002fc804e02e778007630f9e400bc08006fb01af9c800492454c0006b10510002a08044fb044124802a0800313194f58803c081263b0007b0806c03784800a408221bd0003b0805e29f1b400320801645014cb080520800209388d94800c080165500165c8020080042559150c807e3911d8000c0801ff300d88080c0080016108007730103010012d1abec011e0806d5d0073e08246080009da8fe1c850408019491db4f4801a08b72510000288090080148d0022a880040386700014080187100eaf8800c0462d000160800e1700405c80c008000b3026b2c806c2908d4001e88c230006e080222100272c801c1a967c001e0800043041be0802c08025cf008df8800408001a3080062b010201003e,
  0x1b720003c08377b30000d8804a080058f01038480940800305007a9480260800600088080241900ecd080f808018c1002ce0830a08188290004ec802c03a934006408004e108880c80080801b2f00db1c80760800a61a98d50808017fa500270020d7001a2080141b144f9c8030080016100bebc801e08469000660802333095484805408002d76fc6e480120800af3215bc8809c080029300d1a080500805d79011200802e4dbf74000e03638800ac080007f08000df07611100180801eef077400802608004ff0455b4802406d39c005a066448000408002dd04bab0800209b5e400a601ad60004a07a36c0046080118109d8c08074082a70f0004d880dc080959f002b20845808597000841ae23800461be13c0014129734001008ae54d00003c801e080010102a73880b60800f4705b4ec8096080224b0374c080ac080a7ab0083e881d008093110008d880360b76dc008809a8cc0006,
  0x800d551f94f0803a0804a7d00f63c800c03536400540f582c000e0807673000b208078080ded7001010804c8f44f800062d299400f806f5fc00065bb190000a08039a10112a480420cce280026047bc4012a08004550045d880a802251801dc0801387002ff080400a13d000560812b350004048018086f7f900013c808e4de9c800180803e77010db880802b0df80048055f58003076436800580800071072a3880c814912802e602f154010a2e662800a0326e080014080755f000c708010080038f5196f08008041800002e305a24009608033eb088128803e98ee6400ca39973800304e52c8009003fbe8001a0800d0100c7248078080044926c5b480ac08016930110f4800c18354c00f009c084015008007cf5353a4800e0d9bc800360804165014644805a5787e800ae01a104002e,
  0x80d6bd003a3081cc08002f5007db8800e0254bc005808c656900003c8020513a9400120800833453698801c081e445000090803c080055d00dfc880367370640116080110b01a540802218e904001a0809a5500129880482bb2c8002802b9980030047a1800080850a800482b87480094080d8fb001ec0803e030aac0016758c88004e01ab4400620800c0713e8f881c80802dc7001238806a080003511cb14812084645c00de080008b0435a8808a2013e4003e08013eb020d2880e40802e01012b8080523758ac004402441c007008018f50913d4806c03746401b226096801421740cc012008810f700002480268266a8009608000b308000e301a39d00ae39d3600022080079f00624c8002080006b029108808e0804b770006e4804201a058004a080025903617c80fc0801391047d34801c08001751e921c80208396e4029e0800ac1001a588104,
  0x9a7e1d00001c8010080186715e4fc801a0800013190570805a0804fff0005fc802e08000650800313027421001808bd70000e2448f40016db166800482961a80042dafab400900816d39000e6480c608005a70a7d788030087d46b0000488020080d9eb000e3880fa08004cd08e7c480aa0336800634080531d014d78805007d498000a08004631493348002080004906572080700800101babe80801a2333740054daa3ec0016096198001278ccb400f00800b5d0bc8bc8092097032d0000108040080351d00aef0801aa64e3400060801ab91eccd080720a5d4c002a08d990f0000288016121674007401d24c002e080d661000198800611ed4c0014080387100472c80160801a1711f778800c02745000420800f6b031d1c80360583800096080055718da04801a08bd81b0000a0805208051cb009c3c808cd719ec0142080135d0c95a0817c0814707001288829e08175330002ac81ee,
  0x34e140010080014b881d3c8026081a7370016f080404c611000d408017b30b60d8806001e578001c0831bf7000210801408227d50000b8807e0800823022784804e080014b022d50800c463478001e08092b90016cc80ea5c5888018a081db0700011481be01be08005e0802821001a1c8014080187d0024c48066080055d0036588060080067f004538801e082605d000cbc800c0ca43c004808009890e4bb4800a080470f000d50803c1b0408000e059c4404de0b9ee00006080ace700b1e4808a216c00004233425400142593cc00061337d80016050f04001403608c0064080486b01ea44800808004c10e8634801e08c1a230000a0803c02a69800227da78c02880803c85003edc802008041f900397482525a8ff0006003fd10003a080002f06b34c800608b445700003080500800115272b108006411e5400cc2d29ec00100803d19001e6c8044,
  0x8020e3000dec8062080210d06efc080d808005770035308010080377505cf10801808015410e6f40801808007f7065fd080c8081b10f000100813e799a3c009a0802d4d05571080060803f4101b3b48002080132d04f84080760606e4000c080006b08001af07167d004808093a700f054803c1909bc00420801d1b030570806c08000c7080024103ade905c008017271ff4c8800c1dbcc0003414b2a8006008003710126d88014cc01f0003a0800fb304ee648048080076103fc3c804a0800595003ff8806c080f599001480800c4a1868008808006bb133d28801808005033020588012080254f028a04805a080a7b90062d080060ff9cc009208007790223a0803608011c300278c800438bb6c0032080052f102b6880660801583001dfc80cc08007eb069e0c80b8080008307e1a4818c1484ac02be0811db500096083d24069a400061bd890001203cb94003e0800a1fbca1d080122163ac0034080266900129c800802a754000c,
  0xf9168006008140770012d88006b9facc0042080082708ba8880480800199abc0a880aa0226ac001c14f15400540802e190134dc80248977a4000e08052e5017da080240802419000de8800a080031d08003a900f6cd000c085a64006c08017b309db0c80082072d4006a735090004403a0d8006a37ad2400b40346a4004a037408012a0800a3d08594484f44ef2ec0282032a28001808021b5000cc8801e08001e71b6ff480280466bc007e256f200030673080004803ac50002a141a8c00240807fc30152f4800e01cf8800d2080023908002ef01a3e5003408094e7004aac80180d8d2c0006080074fcd79d0802c97e9280022047b14003e3abd28022e06cae4001202915800460800989009f24801e08090230002d0804808004bd3c390080bc219f0800e40800c61001340804608010730055a4807e0800c6d04beb8805a,
  0x8116b9000594801a0800a210185b0805a080186700157c80160809bc5000210802a4bd1f40068080201b04f684804c306bc40074080007f8f8e8c802208fbc8006c08005d5335d90804201fddc024023430c01fa080038f00f938807c8f154000aa3826dc01120800305033dc881ec080675b001d1080140519c8001608005c905358c800c06d20c0018080a6ff00033c801a080157d000e20806a32beb4005c0207d4002e080042d00727880148378f0000c4c51a800fa080003d0b23a4802a6565b0001a0819b9d0001fc80160805e270011d0807a0d4974001e03466000787cbfd0000a80e4dc005c080095f054c94803c08013c328aaec800ada7b88000e0804b4902363c802216b01801ac08001d3400060808408060ad006a7880c4080007f0800557035311007a080194900332c80b408003f50079f4812c61dd5c02280cfc7c02d69c43600004,
  0x2230ec011608003130082f0803c9b56b800460248c400182fd0fc00ba0988c8000c0596700024080010103e2c8800c080009d4b2490802608012fd00149c80ea08005ad0719f080a608000e908001a30e6a6d0108080028102652c80e608046df0008c8823208001df00fa4480181e6bac002caaba0c00c4080e58500444c807e5b79880024057d500078d2ac800032091a3c002a080021d2eabe8806c089917f000050801e08152d700053c80360d7ab800960587ec01180821a4b0000cc815092a84c012208005e700507882800802db508fe088054080006d08001bb39d4a1007e4a3094002c08016150224bc803008003133ca09480d00800f0d000f3c8014080068501cc3c8016c92628003808019451ea328800a496df401b2039730001058a370000e0800ac1009a94814a08014a1083600802e080074f19dde4806e032d6800ae0800a9300f2cc801c0740040018,
  0x14832000569cd5dc008a52456000b409311806060f666400040906cc000e17d038000a0802cff0009fc8060080021d0adc34805402634c003c02694c00069251880018080045d015d9880062e1ed4001a1435d80042086128b000064803008030d701649c80160803c010215e8800c1265d00062080018500eb6480c62a91a000160807f6d00083480360800335004ed880ec01f130006c08008e9003568808208004bd0251dc80b60800359007058800403d320000608029d700830480503fd50400825a0a50004a0808ab5000a948088080040700e1b4800c05a86401a6080166f10d9388190080029546a1a881b8082dbd5000148802e0801307007314801e08019310b7840808c08032c90041c8807208014e7000efc80104a43cc00660803d33006558801a08003a901d0cc8006300e18012003672801b0336688010808039a704d9d880d6,
  0x81b91900153c80900433a40198084f59b00030c8138080018d48516c80746ffc7c00ba222e48005e080aa35002154839c028584002667ec3800040313e0003c08001c100dc38802cbb17d00048080001d6ca840802a091a85100001c80100729cc00020800f31022948805a081906700049c803a08008f93977a080e02a2c60004c0cd7b8003e1398a40072080cca300024880580979d49000018803c08000d308001c918edc1001a0800a754eb56c8096c72ce000540801a4d00861880340d3890002629fa7400345df60c007208003fb038988850408026d50009308150131bb000ce083aafb00004c800a05a420001a462a9400301361e40010076b3c0054080094f97d964803209062d90000208052080742d01368c80800962b4000c080b0e900105480160253080014080467b00187080d8098d811000020808408004c10cd7a8801608001391737cc8006,
  0x9c5200120190de000d20800935168fd485160801105007cf0805479d79800d22e9414002208087c7000240800608225ad0006b480360801b2f000be8804e08104ed000ce48012081c7b70000a8800e10000a7019504800a01db980012081dee7000ec480360801c2d002b08800618eebc004e080842500042080061378bc00a80a5204007808065e3007e24803c279144002408040b1000bc480200800347006f04803c080169f0015a4800a08018070d6b7880a46ef480002408023e30006b881920802b4b00297482f4d5dc6c00280aa65fb00000c800608000fb01cb9081ca44181402045e942c0028080160f2b77fc8084080120d00495c808609d735900001080100be050001208061e1002dfc805c0c349c019e080632f00044880105b777800120808143000f9c800e04f3b8003a01cf5c0066038b680026083e87500015480280800191098b5c80140cc9ac0058,
  0x4a2b00005a081fd3f00051c802406aaf40068080024b0232cc8010080c01100684c802c0ca174000a08004a3003ca88032080078d0141648024080083320e1e480040801d1b0072cc8072080823f001a10802408799b5000138804e0ceb140024048a8c014c08002a1239d1c805408008051c5fa48628080a3a9000f3c80f01f1f1c007a0801855058780801608051d300096c801210000ad35925080480800f2505d960806e08006a300e834801e0b61d0500000880b2080062b0026048014080031d03e434800608001e7018910801049ad3000080804e9b002d4080700560a000320e882c005a0808911013ef88022080065b006ce4804887b43c00500628cc0084a85914001e0b7dd000160800209038f1c801e082591f0004988054031e00004205e6bc0012080003d047bc8803c083f93d0000608038acb97000280b5aa0000c08079b700034880a8080056501f3688096080042509c78c8056,
  0x42f060007e080144d06162c806e08531910001e881060c042c006c08013df00b46c801e08001b7d29078800e20692c001008082f9001b3c800208000ef44a90880640b5c2000f8b57e1000666b231c001c080327500219c809801fcfc040e3af36001a4afbea8005208001a300b07c801e0ecce800141b4db000580800445cc252080380801ba7001f10805a08004c1003bfc80e413898c00e4080153700178480ae03509000224fe05400360804b49000ae080086de7f000340800167080047f00d2a90014043f40000a0813f3f0002c4806662f22000ea03b9640024039e1c00120801d53016ce080120805ca700030c801e08000e3080041b038f410156080079f00a73482300808a5f009f64839430ab8400aa0800649002d08822808016d3001e28800c780d90004208010694e84ac800a06b088000e0800c8916b0ec801c46edbc00362a7ab8003c,
  0x800305010bac826e093f9c9000018808a1aa15c002008008dd005aac80d80800bcb3651dc80ac08024bb001b54805c3d541c024c192d34008a08016af00ed0881cca4100000029b09cc001008002579812ac80180811813002eec801e07fc50005001c67000280800aed64b48080242d3eb8007a0800cf70585ac805a31a150010eab41a40154241cec0002c3bb780052342bac003c7968240092063cb802520800a7b00dde48112080007f01ecc0806808005d10674b0805202e29c00060a2e4000180fbf700054090679f000018800c08000b31b1890802611333c000608840610000688004022c5000ae01d3c401e20801fd30007f081446beaf8012428aa00004454cde800360800065023e5480a00803f6700282c8104029f740028969834006eb40cc8002e2648c4005a0208380054,
  0x80062f008bd481100c4aec03fa09c6d8008a080026910b4a480020249e0003a0800065032c1c8020385124009408002573dd57480bc0800f6703da4481680801c8100a2dc801e01e580000401bf480008081f9f9000c088096311bf400ac084c8fd000054803c080010d02b1348024080035908649c80208af584003c30be34000c0fefe4003a083d6001400800be10465a080dc095808057c08050710026d0802c0800b5d02a90880160800b2330eae48026080df2b001be0802acd290400160800089620a6080aa080085f01409c80941a5be40002080018d038f2080640801cf31779a880780808d0d00076880080800dff061aa880220c1a9400f6047dd80008080771b0002d8801e0800dc7002d048004101d240074080154902cd748004022b84000c0800469008b5c804a0801a23002848802a1f72b4004e080296f00bea880182290b800a2080062f4f0d8c8030,
  0x801a051e179080f60ec40401aa080015d08003a900a19100fa0826c1d000ec4806807352c01900800c110016a482d6bf5fe0001408005ab00b4c8807073f7b8001a02108c001003f77400420800427096f00804819d2b00038080003d0aa800802e081e34f0002c480901a8f4400d26457200018060c30001a07099c00224e9ac8002008003dfda2be8800608027e3079414807c0802f290049a48026080130d00f45880340800f95089c4082300800551181f608148080051100cb10803808015c1017420802a0800cc700aeec80040996cc004e080007f080018d05d64903143f854001c02ad2c000d408012970048088016080134901a4fc808402f5d400365ffec8005c10004450175c0800c04b6e8003008006bb00a4d8801808126050017a8801e08601400060299f0001c0803b7b0060a8803212cbbc00720c7030003408015d700e3e8807e4fc28401b0,
  0x800cbb4dabfc82580910b402bc08000c10bea6481d40802e6f003414801e05ffe800060220bc006809629c0066037a50003008001a50a71d0800a02cd54006e080079d02282080040805387000918801a0801eef0487fc8054081e8bf000454801e0226c000522ccbec004e0817eb5002400809608008dd0031d4814608026830242f881600807217002b9880664ac7e4003c04ab740020046ef4003c2043ac010e080290300a39082d60800ab500b2ac8396cdde18008e092c56500003c8012080010f080021d01e6a9000c080017b0dd7c0800e080f763002584801008022310336e4800c0dacc400d21d2b78001403c020001c2cb938008608003e50351bc800408004e115dbcc803896f874006a08004c708005c9006bd1003c080050b003d68800c080006d1eae0080020afbbc00180801c450057ac8022080326f00d1e880480800e8f14653880080b45f8007603b3940026,
  0xd127c00520801bf7001500801208098fb004524803008008bf0222848072082c1110001988080ce3a3801240800cbb16191082a802410002fe3bba3400d408134c3001d748016080653f0059d080ba08000f1025aac802a272bf80050b4f3e800ca0800dfd0042b481a60804c1b00515880060edc4c001208885890000f8803639bbf400ee142cb00036080037704710c803c08463c000e0800acf21da30802a08002b30125fc800a080051b0138a880366868a4002408586a300003c80300800c910bdf3c804808007e121ea6c81d00c0854040008002ef0183fc811c6dc00c00060821da500058080ac08014750129a880028be7ac00340806403001014802608001fd173cf080c4033af800cc027b10000687a2cc00e61a8bb8002ecb886c006c021654004408001990096648082851cb8002a08f9f4000201c2e00042080b32d0016e4803c,
  0x142368000e0806d4f0006dc80780a9eec002a0d29e8001e268ad4003a0800a7b0c60d880080d6178002a3208dc008408a424005404426c014a08055c9000dd0844e0804771000e4c80145de864001608008330759c080060dbc0c0006025278005a082d0fb00051c8042080085fb1819080140d4be80030080024b00d198807c0800d1f008010816e080120d00c1a4805a080010f6afe60802c08280450000f880300873a810001b880544cf300001c9241c8001a08008a50031e4802808003b300636c806e0807f6d001178800c080191b05857080ac3a08d8001a02b834006008002f500703c85ec01af7c002a080016112b0b8800c081a6c9000cc081b808006bb02591080180819021000b6080520800239010fa4800e14aee00028080ab9d0009f080265fd3dc00247616ec00822520480018080004704084880560b8073d00000480420ce69800ba,
  0x8024df0a18a4801a093958004842e2a8009612587c00dc08008213311ac82964c5b9800dc0805e8b006210800608001a501e39c8066080133718c10880a4080169307afb080241dab780046033f5400200809ef50021ec802ab38e88005844f32801fa0801b31065a3482f208051b901d340802a08000c708003cb04203d000e0852e47000070800a0801c4f07a37c802a080049300b1a880204d6158001e02a22c0010081f7cb00084c806e58261000240806d2500a978804008010930060d8801ac89734005e0800e6b0015d880660807edf0007bc814c317d1c02080800445021dbc81b037be0400380801de10a90c480220802975000d5080540802e07001e18800e080d661000a4c806c0811cff00238c800c083c2630000bc80128a7d480160068a4802be080289700512480ec080295d034a6c800a1d32b0005008003d12bb79080583f56a0000c08143470018d880201206680010,
  0x8013f3002ae4812c0800cb30a0a64802602e3f0002a080021d059114803a08000fb08002690227e9002a080033d014334802c049dec011215d8d8001e150bc40092080090501919880280d23a8003210f474005a083541f0006b0812089f090025e02979400060807fb5008b4880e4027f2000700800e9501df4080a80800083512df0821e0800293007d5c804e0802b3d00afa8803a0802dc502eb6c801201e600008c082c0390000688006c95d1400b8270714002a08043390003488012c64eb40006a6a448009ea6478c0052b05ed8006826ab08002408018d9099b90803a0804643000984802a0a69080012080033b2417f480a8080006d08002770220ed00f84da73c01f8080f2330001dc815a3058200006803ea4003808002abbff5f4801609bf78700001880560c188c0016080961f0001e080447e7e2800480801c0911b4f880040799800012,
  0xef5740018c4b9e40026080a247000458803c0317b00012080ddf500026c809a02ba58032a0bb91402400800185009e34800e0800ce5005d58804e08a374001c08001fd018b648002118430000a083779f0003b4805c126a7c0018084e7210001948054185e3c002a082022b0016e88018080015d08003290108c9006407d2e000720ff2c400a2080ad05000ee8811c0293c000700389a00048100002f6d5d50805654b5fc0036d0b338000c080009d080052f02ab610012080041b04127c80781a5484017e080c383004b3082d806d120022e08022730fb6448046085131900034880f016c218002c08005270988c0800608cc2410000148090080058f00496480120800823021650803a08002d7006324800e08018430012a0801c0800d3f009f48803e577b2c00a003d6a40036080008306f000c02c080092f0244a88076529464000e18c260001c0802ce1007c98817a,
  0x83a5cd0002a0803c0801b65000cd880080803263005fc880220803cf70005c48032b824100100080108513be1087c80800c073bf160805c70cf2800040800c6d00a7a0803248ec6c0060059ef4002e1cf7a0000e0801da507ce64808208017b31b1bc0802c080071f012d28804214540c00280282cc000e33d838004808021c7001108801221c13c000608005a71663d880100800511017fe880200328a800960800d690020b4802a082088001e66fed4001c02a57c001a40c930000a898efc0002080008301b2d8805a51629c003408003776f2fdc84800836dc003208005f3027068816c03b1c001100800581016c60821a08021f500c90c8096080003b098040802408005954b3c488044906fd0001c09f9480020078c28004e080015b08001bb04d2c500180788b4003c02ae440012211bb0000c0801acf0dfdd88028080f377002c288042,
  0x804ab101357c802a083032b000068819608044d70209f480a8202b54016a080017506b4688018038a2800060cd064000402c73c008c35af8c001292d09800d00801da7044fe8805482b5d0005008001eb038cb080a00800d8500b010801a01c00c00de0802965074c808016080c0f10004148042566490005c08003a14871d880de0252bc02ce01f5c0003c0851b80084159e40001e0800577052e9c801a606fd001c00332d0016a021b74000408001d3225384801a150f400022080417705109c80060800f0b002850804a0805a0d0016dc801808287290000bc8010080469d0038648132080c0b300124881a6081c7400d0080016731d79c807a9860d8000c080122b005990804e2e462400600b0a6400be08000df01e7c88072705174002a080045d00b3a0801408149050005d8806a983f64004e0a3f0800200913e80034,
  0x81e8cb000340813c0807ca30024188018080067902b968800601a7fc0008053fcc004808001df2518f48076082e52500090081a002dd40002e0801f8501bc248008080310909d14480360868deb000088802e0814515000e1c800e02aaf00010061a7000ce080013d017474803a13df400236081cf690000ac819c08046250013748138080490d01605c805c05fddc018475f81c000608004073deba0800c15aab800fe81655c008a0545f8001e9c7f6c003a1000029be4cb88162330fb4000616fa58004a3422b4003c0801ecb000ee4807c08018b3003c8480209af7cc004e08104e7002b8881fe0807a15001d0c819688ba5000f6080011904f0ec80023f9d40001608002592016fc80141136bc00b20809e47001db880140803a6d00052082b0080741b000780804a03cae4011201ff08000c08011451fd79080501515d000160800ac1001b848014,
  0x8020b905daa0801605342400500fff2c00b408023290064348072ad7568002808003a1023628800edb668c008803725400b40f714c04500751bc0030129c9c00200712e4006c0805e75001144801e08008bf1eccb0803408004b1009cd880660800397616c2c806e280ac0004249915c003008072f50009d48042059eb80012109abc00480ce7ec006c07fcf400fa08000890e662882045f7a5000660800d8d097fa480020e3780000c0800ed1001168802477e8e00096cd5604004e28a3180054d6861000880801e13076aa08002080003b06dfc4801e0800dd3482ba0803a0801d6903c414805608f4e4f000040800607b41c00222fe7d0006c08006ad0148688092812eac01800814da30000f480a0099b98900000c809e08012c1002918809a08002e709ba9c818e080035f09a4d880100e47f8012c0800b29b7f8d08038,
  0x805d47000dd0802a095164001c080a82900131480180802875005b148002080119b001ab0805a080050901b344807c08033c10061d4801e0800089080018d1054690020080253d0185d880e401c9a0005e083cb3f00006c804e0817bcf00025881401276b8035a08000a301ae04856a0806073003e008022081cc51000084805a080a7d10002e8800e090914002a2052f8001c0804609014ca0800c333f78000e0800923004b2c802a08005ad019e38801c03a320001a08024cd04f00c801cdbda4c00500803707005c2c80161000035c9f228810408290ad0001a08082080a3ff00ce9480240806ac10042cc806208008bd001a3080f008004b100afd08510100004311b4b0805809336000300807a270003c0808a080065b003a14803808005030800989003155000a08058c10005b880a4080002f08001f31cbe61006ab1339c004202488800780827dbb000168800e89fce4003a7a01a8001408c7a0003c06b75800100800acf06c0788194,
  0xf841000a0080d8670002108012027e64001e080043f00ecd080240351a8005a080ff65000264803802b76c00940b5704005a08007bb0122e8824e0854b402640326b4004e0198c8004e08002830678048070079f7400240803e630018e480f6080c5a1006af880560805bfd00939481980a8b3c002808024fb000abc803208034d30107c8804028d118006c08003a10141908054080285b0122b8804408b7bd1000020807008022870009c0801a080088329dde480220801b590e6ce8800e083ee9700004c826408025070028dc80400804f6300737480060885e6d00007880660800c0b006bdc800c2111f4001ec9c9d8005006a048003603c0d4001608002e30f4b0080aa1e607c002a024668001c080003506c6608066080944f00e3ac86920808e8d0007f0802e297e1c002064e194000c051994000a21d09800120a04dc00020f14c00018,
  0x8c659b00003480882639940018080563f00c36c803c06c4a4007e0842e3300012080240800bb900352880ae0800f07001f7481b20800b6f00a3188316080944b00642c803008011ef05e4ac815203a148000ac74184000266ac10001e0277f400120800e3502a050803408004a90e5f3880a42f57c0003a0927ec700000c801e08016691ec51081160800a7f055a14809a080f8ef00033081040804c0d00348880c408001f30104a080b447ea28001213d70c00380446840046048e280054925bf0000280294c00160810181002dc080060a8e64005c524eb4004e0598a002fa0a272a3000014804e0b9350002208010730028a480061a5380003601e7ec00023c4cf002bc88da18005608009251ace1cc06cc0d144002e1013b801220800aed002ac4803a039f00002a08024af05448c8018387324004a08261b9000ad8800c,
  0x260dc8000c0826b99000200801008001df66b520801e080017503465c8020080172301ee5c8016bbdf88003607695c003827ad9c012a0806e89012558818e38b24c00dc08000e383f0f486da08005d101348080120800971036ff4801ec13120001096b1000050056620004608080f50037bc801803ad3400080240f4003a08020ff009de0802a08001990c123c801e142170000c08421cd0002b880260416cc00120800241058f18801608003d106219c8078100004f04e69c81b808012d129449c80b208003cb014148805c0800a9f159e608034081c8bf000a9881040e6770003a0800251569c1c821254aa3802620c5544025a08006552248a08010080102b2f6f40801a08049b5003874801c083855700006c801a0915e0002402af280018080ca9f0030588022076164000c0800f25002fc4804e091d10003808008cb40fdc08028081ea39000090800628d5740008,
  0x1a6f0800580800bb7011bc880360806557001974802608006bb0028f080760803e05001ac4805c11614c001608024dd00bbe081040803dcf0018b88012080092307880c804e08049370081f880461c8aec0006080116f2402408018a0d910008c5fd5080168031b58002e0801da7017f948012080108500f04880260879a5300008c8058064284000cc9165c004403c4cc004c270f54004a198620018008000c10800509021a61001ea1c9ec06dc16c1ac001821bdb4000c0803ba70036b48014086601d000164802e08006fd69df2080140801079006ec88016080006508000c1120bad003c54ff6c01500801e0b137a24803e0801e01002008803c0dfac000520255fc001e08021410056a0802a3fe2bc001a08000b308000c706a38900b8080f80b0005e88038080002f098a58803c08239a5000500805e35b41c00620828463000380802a080075500ee1c8018082c5ff0000ec8016080016f792b10805c,
  0x800277019794800806d9cc00421000011080006d2358d1002e475eb4000808005cb1319448016080007103220880080810cd5004478804208007db001dd4803c080774100055c80b4037ffc0060082982d0005b4801e0800971c1fa48803c0a519001380805a67010c40802e083bcdd0000e48048080016f0180248032085ae810000508052081bb83001e6c8120080067f00909c803e0a00900006020e840046080741500a42880f20800035634c64828e6bdf5803b40800b3f0f4d508016399aec004208250b500096080260506b4005208001670d2e108048080f8f90037e0805a0800a7b00228c808425c47c006e277258001008003df05d8b8800c080149901cfb080c01800013c9435080b40801bf7159be880f00804819002e08802c082094b000a10801e5c012c00482a2a74001c02094c00060805bf10242a08062081abff00025c80a808167230002e480be080005305d75080080800049d954c0834c09610801e8,
  0x8001b10d1618802e08006c5009c54800c099607b00002480d208000bf0b2cb0802a1944e4004e0801a8901e900810208052db006c0c805408003ad03f42c801a02b2a0003628ab84006008002ab06a9dc801e10dd08006c129a60001808001e7012f1080a2080016101196c80c40bf07c020c08957c0150129ea4002a08006b92ff0488012080062b0037b4808e0a01e8000c0857c7d0001808006528564000c04b09c00300823833000c6c803029643c003c0800a970142d480361cb7f80240080015d08003d70316f900ce60c254003c080606b0014548060a70f44006c0b3d7400be080222b0e6df0802a080f067000f3c85903d447c00180805cc3000cec805e0803847000630800808000c7027a60804802eb10000a0800779028434800c081d80f0002dc800601f338002c0470800028033e10001a46517c0004207534009202d2300046,
  0x1388340056080001744ebe080060800b1500152c8082024db0002004a63000120936877000014802a02a0b80012ae8fe4000c648eb4001008035a100b424806603e2b0005a08104bd00111c809608001fd01ca70804408107650007b8801608001af0673a480020809dc3006cb8801e0813729000194801008007cf00534c8038081b1f30003c4801c0692ac0024080044f57c75c800e08004070273b080580800b47017340806e09e494003c5d3a04000c0800ef9000f2c800a11a9c00014136228001c08000a708000e504506100620be8f67000004800a08004e1021eb880f008005e77e6f7880200800293017318802208051df00093c802408004c100bb4480500d35a400dc0803a2b0007bc80aa08009eb48b110804808000298db1e0803a080013d2a6cb48008088346d00002c86820744a8000608000b5015c0c8072080083f32c028800608001bb04284c800e08009a31b86808004092598001e0ac794001a,
  0x889c88000a0c909c00260aec6800f03521180016080686900c00c8044080004961a4a4801804c4bc008808000950408e48068080006708000e504e1050018adf104000c080015143d744803456774400260ab92800661a87b40006db10600060aa60600148208ad00044081809b000c08823427332004b00814507001dc08172134c3400180801543011334806e0611900010080038f00489080128d774c0008080118330aa5c802805d2dc005a0543a8005c08046a90005c080103078600020028820005264a964001208011591810c8808c14000000820801669011724802a080028d0fa87880140666800042080249b0040f480cc08040f70022b480280832d7d000084809208454490002f0806608024af0026d480040806f1f000204816e080001d12ad4080080800b2d02c450800c080349700354880840c85d0067c226c980006,
  0x1d950000280803c5b019fb0800608047ed020844803cc4aba40020b935ac004e0801ad70008b0803408008690037c8809e162f2c00161ebb80004e0800a8b08df8480180801727008b2c807e08016550bff2880380804bcb010628809a080ae710016148104080035f015b5c800a230c28002408002e711ac30801a080706300fab4803c0801da7001aa4813806851c035e08ddf80038264b480018299018000a0203f4008a0800f6b000ed08056075ac400360800b47108118802408005d15fb6708024572db8003c080011b53a350803a0802363004cec80601bde84001808026b300f45c80121e5a78003c12fed0003c03c9d800c60802ff9000c0c803e0a32500274311d7800a2019974032408002f50800469009b7d034e0805cc9006ea0801208000ef0110c4800e0800925067ee0804c1ed6c800140800fe938d7a08016080163900e5748002019f30003c,
  0x1f637805c81a3268008c0817239001900800c0801b91115b08801235f3a400f4085b2c700014480240802ce30079a4805c039cdc00280fca5c002008018c703a07c803a05a7c80026261b3c005208051c1019ff880240800683017fa0813ab693bc006a081302b003a0880680b61baf000008801c0afb90003239d15400760800da301440080320801ca30068548028080045d08f13c808c080015102ad94818a0829b9300006081f4144418012c0804e350224608262027ce4002a3aa658000e03e21c005a0dc7d80066080035901c35480762618400036080023304acac804208002770431d0800e98e94c0016077e680078221058021808000df05dea88048bee32800160800cf700b3f4806008019a3187f2c803270235801120800fa7399c54815e0203f800f008016070213588082392904013a9dcff000f40833fe900067881f4,
  0x84a5b1000064800c33d2ac00060800af301ca38803c08019330139d0801602880c001808015c100b8a4807408005d550e024805408003351269bc800a01b6f0003208acb0d000034805410f3fc0016080064d16a6e8806e0e914c003005770c001e081b82f0002c080eaa45b5c00281a27040530022f24003a087a94d000048801a0ca5dc000604da08000a3b76e400860288f8001c0da4f000661155b40038025ea4005e3a00c8015004c338005c0805a0000c08156800040801b6b03fb40800e080087100745c801e08008f506f0388006082b87100029c802408287c90000a4801e8c29e8007806bb18016e0800e4b00184c80040800fd101b71480d8080017504365cc0440800935361dbc800aba6408001808aa08004e08006470051548026091723300002080060800ce52138a4805a081b01f001fa08096080004f0319f48006,
  0x85acb9000104800a08023e30020d0803008008ad0027f0806e6e89cc011e20f65800383219c800540c01600136080364f00c66c827008005d500c69c81b80805a5b0086bc83100802897002a248008080a04f0029cc80340800883037c8c8048080023b00cd7480308d7614002a0800c91001e188032080153d04b9bc805a0800175012a90804284b264005a9d343800301e1be800460800ab5cae63c802a080335b005c5880b60801391000cec804e082f92d000050801201d62400a20826245000938801c17b7700018c2bda000327cb16c005a0800371030578800a080b755002b7480248f8b24003c0800e170127a4804a54d0a0052607fcec031801c524002a080003506c87080b40800a9300472880440801c55002b60802e08001c908005570099e50006080546b00a78880260802a730050fc800c08002d71aeabc8010078ec400620801d99005110802808046c9017220812c0c01f8003e,
  0x892a7f0000a4800ac98d600012080406d04dae48032081ce9700048880820801e4d0956648314196a1405c8084c259000054810a09caa800120871261000034801e08f76e50000588016110bbc001e0566400042081171d003f84806608038a7004410801a0801db30869b4802a18ff88005208003cb1adec48012080811d0001e08008315350007e26f09c0030094c34004e4e897800640802983003390803008001f7774090800608009adaf4fdc804ec8ba28006c0804d8d01d1f0803c2a0cd800263c4d1400fc1532a4004625a508036802aec8047a08018d10034fc81500800427003db48004078504000c091cbc004416e52400160802f57097ef08012080040708004cf0073d5000647e2c000143e17d8001c083904f000060801e5745b4001e080026b0087488032079094001e361808001208030fd0010048052080013d6efd00809e,
  0x801a2d11c6b08024149d68000a069984015c0800a990025ec826c0817e5b000d54800c080a3fd000364803a052a28000c0800c9d09d2c080680802141034ab081ea080016f010e9c825a507aa8005e0802a830007a480ba2347680086059bfc006c4ac5fc002e080a55b006d98800c24d560000e0801f0f05440480120802911000b20800a0a091eb00000c806e08000650800647044e91002453c82800cc08370490001108024080024b06e8d880040cd380002a0802a65031cbc81260823743000120803e08710400729eb1800256019c7400120801b9d002a308096080337905ed948134080308500108484740802fdb000f5c817229ea70001408006fb00bed88006087294900004480040800f2902d96c800c0e1744001e080092f0120c0800208004d5183f7c803c0807e710021ec8016305988001a1e4bdc005201f14000200800047080031d1975010028b57190008a05c8740014,
  0x8002bd01752080080d1f90007c0801675001e18809c081683b0002a0801a08018ad1e139480720800d030025d88028080062b01e94880603aacb80008081544f000f98803a0805975003264806c01ed8c002408000ad03a9ec80f60847f2f00007881a602ac7c00be08000432676608014080187f001d98819233945400244e03f400120800649005e48802e5542bc00ea2d66d800fe1854040010893a6c007e089d51d000060801e08003df007eb4813208001a3457a4081ac0a3478000c0801e95086e70801c080cfc5002a78802a08000b5297a5c801404739c0018080201d00079c802820e0d4001ed9ff20000e0807c6700d8dc83f608228800c008007c909f3c880107f6ea8001808ced61000018802408000350666c0808c0800a7f06c0e880540aed00005e0846e3700027c8038817f1c001e080a91300140880dc080933b0002a08092080a56d000dfc812aa09f98008c,
  0x2509800560801343188c0c819e08011270019c083ea08b3201000014800a100001d457ba8803e11c914002e08007cf1b7500805a2fe0bc000c080f48b0001a480020e80f0003c08015250027c8804c080085900cea080060800b6500267c8006080008308000c11fc189005c0801df50132108184080010d04c158817008015430195f8802408003a10287e0802e080159700198c802a21ed9000120823d950000b480cc08061f1006c9c801a08006650d7c8080f408167410017b880260988bcd00001c800a0d3d580026a3b77c003450df3c0008127a14000436ec7c0062086e03900003880ac0800dc96fce708198080007f379fe080f603cb9400e60e7598000a08002dd14483480200800251080029503b72d008208047b1005eb08032080065b012764811a065098000602f4dc006608000fb2e7b608004080013708b9f8807e080008907b4448044080031d3c5edc82200810b79000264808c0804c150021648240081885f0000a4808e,
  0x32cbc001e4da620003a0801a110038ac8024080035b3871a4801408007370acd9c8076265fb0017a129c2400120a8ac8002c080340100f620802408044830005488048080007f02e6a88034b7f1200218080080f883ed080b408091330019e88298080037111a3d880620808911004f24800a080009502aa80801e3eba340096080127d006e28800c2d7b000008325730001e7649a4002a59a520003410dd48004206fc84002c0808a1900091480120f5408039009c35af00000882f80804c73000d0880a4510da000220809ef90034ec8008080d5230022c48016019c20001e0baabc001208001bb14c940806c0817437001908803846a8880060a9e09802640801cc9017630801cb655a800084d78980010080038b017a78807e080169301db14800881e56400640801b0515276c81080800ae5028ca48006080c9af000768805408003778244f08024,
  0x800f4d014c7c805608000c70a0d988424081e83b0002d0805008018d1002f3080228d48cc0030034ac4003e0824575000590803a0812adb00147c800208027b3015508801008023d50164b880081e1a3800a20800f2905d55c800c0801f7b0044b480e444fc1400042c99ac001408b19bb00003480be0da1a800620802ae3016e64817a4acfe002d40267a8000634cbb4000814a6bc005e08002a5006d20800208002d708003a90052550046081fa390001b0800e0bbd6c00a2080020b08002f5029591001c070ae80054080169f0080d080082639000052778a6400a2075f780032936964004c0805345002db480080803b8103ef9c814a0801d7508358881960576240164080025708003cb008c3d00820b1a8000180803b210144f080300805d6700a770800209617a300001c8004121f8c00020800eb10074e080183d7f9000ee08017ff00485481461169c802d427d3200062,
  0x8002510069b480980800f0b005a74804201dcf000344787b800364fd6640036082401f000390801a0b950c00280801e6d04acdc801208001eb00850880021a14b4002808044ab015f9c806c03fd4400ba08066b900226880baa6479c000e0801093156988800601b62c005a080827b0031588042080380504720c82a00bb1b401b40806ca900d7ac800c0bb56c002c14e88c001e100000b6c820080a008017c910c2c08050080079d00a9a0805e0800d010044dc828e0800cb90c4b78805c119210006a080206303b5ec809858f36c001c08026cb001194801401f87400343011ac001433fc4c00ca08020ff000fd8802c0550300036082320700130c812a08006a10339f080f8a2ac00027c081b5c3001e588028027438004e100001d95636480c629ef500014081c1b300039880348acc00002004bbc0004208015290020448064089f1c0018,
  0x529d4001a084e8530000e080100800fd90317408002433f34001016497c00062253f0000e080071301db9c802a455f60001c080925700f67880b00802d490038088006206c3c00ac0800fb500a3ec80080800d8d0027c483f408000830374f4804212b3e8000608001338cf1b48086080275508e97080b808025d901dd6082a80818a2b001670802408bdccd0000388006080c211002a7480d842836c002208000f168b3c880cc025b9000246110280050080166d001138800a02f8a400aa0800a8b04ade080041d80980086080bbdb000cdc800c08037ab02e0fc800a06b8e000124b16d4009608010af0ff1b08044080891b003cc880f45b7b200072257acc02e40b7c440004081183d003eac80260267a0001208007d397a5ac803408008411093d4804a0bec00012c0800c3100f0e88004ba97e0020c01fc7802382610d8002a0990e4900000c8030,
  0x807c69003990801e0800175038ed4809e024e4800340800373062df0805a080064d004b6c8008088f86f00005c804c09d1dc012896e0cc00060800f7f001ec8805eb4a43400c8080040901f664808802cde400b4080005908000d38d410501ee07fec801980ab489900000880820824ae70001ec8476080802300f8d8800a2550b4000e01c508002208005c972c1d4800c080f8b700015c80783fa914002408021970010a4805c080024b098b548042019e0800163536940032086e2b1000028801eb0ff5400300801b41073bec80162dc8a0006602b6bc009608002cf3d65d88056080033b01055c805e080003b35c40080485c86b00038080010f03250080480803cbf0185f08334080836f00064883bc0830d5700007081540804417000a0880a2080045500eb148020029c8c00160800301015ee880300db0a80008080098f77d328813608038710005dc80142df4c4003a08026830872408096,
  0x26912c00720801ec70157308040aab83000028a581c019008000d308002b304467d00b0080c51d008da480120814f2100044880348839200066081d98d00009c80260801bf712b58881028c47ac00160801b65106b488242033e5c007e084fee900008881480e14680026080926b00097481fc09784d500000c80fe25e7a80048080038b29c0c8802e0800f6700981c8054802be401e8082060b0014cc8124177edc001e0860e99000120800808000ef08001010f07f1000608035710159448004080682d000da4801203a458004e080262708bd0480140809991009db4802ac0d640001230167c009a0800b1502f74882ba1763e403841c997c006c08009230146bc801608090430057a88044082d9f5000220802208040670036fc805a080548f001cf8805c08001a302e690800a080111509b3f480260812c2f001b5080162f0244004e091ca6d0000188030080b7050001688050080e3e1002698801608001eb03d6148066,
  0x98d32b000010800602e5dc001024a7ac00d40833ff5000134813e08002c503b60081c63d5ccc006c0813e6d00018c803008013c31921d480e008014bd00649c812c08007c30043348010696b1c0032080cdbb002260808203ab9c005a08010e703e3288066cb9a9c026008099fb0002e48138080c18b000c14804e188f3000160804dfb0004a4801e080ac630012a88006080867d001b24803e054e20000a0204cc0062081fc97000188804c38001001be06a48c00281201ec00a228f0200084887658003c08099c7005ee080ba06d0ec00b629bb80020e08653030001d480180d3e8400020d3670002e08006fb0a4c0480860d99d8000a3126b40062025310001e0804c730005a480d093374401620314d000a80800655002a008030c27360000e081089d0006bc802e080269f002148802a08b164900006c801408120b3000164800c,
  0x46d06c001c0800853602bec808a080009708000fb05517100060802f8101b38480266df058002e8c13fc00380801b65000e0c80fa027d38017c0808699005480804013ad00008c3dc568002408004cd06f3e080b8c2d51000f2c8738c004808075eb011b6c817e08008ef0060c0814002eb4001446a52a8019e08018d100253480640800f2500249c8002c5c930001e307754005808011ab0415d4804e08005770e3d7880122e4e1400020800377575800803408005fb2f3178803c2125200024080092504618880725e50e400320e1d3000466e8644001e080058f75211883fe0d5d6400540c717400fa02ec500068080004f08000530442610016080137b09b3c480143b0fa400dc08052bb01319480c608134090005e88062080121f077984808e08935800f6080015d024d5c810a08015b5063cc88040080345508452880323840f4005208064090014a08008,
  0x4927c00e42037ac017a08218b70002f8801c553d10005608029c302b10c80940800ffd000f0c805c10781c008208002b337620080420ac224005c0800f0d0835dc80e401d6b404c808f69a100002c807208005e76480c88028086a48000608009a3001c2c8090193e0c00060803335001b00801e0802363090b94801a08001070118f080a02babb000486e5d40027206e32c00ba767b4800300218f8001022e198010e0bf6dc009217b798005a080052734310c80c4080cd9f001af480541c6974008a0800761002b508048080010703cf60807e08092750007bc80da2f785000060801855000ebc800a080374f0065d0803808261fd0000a080300800dd304978080b81cfbf0014a08022a30058ec82f6080204d09ba50825c0801d8903562880e00801f9905a688800c0801ac9000a00800a0801345004efc802c0800107028cdc808208000e507ea50808c404798004e,
  0x941bff00002c80100f089400300335ac00140295fc001c0620340012066b28001a080087100af1c80540803dab0067cc800c08034a5001d2480a0190e240048080603700d2e4805c0801867006104801808003df00647c8024083cef90000a480b21e5760001e9a9bfc0044080009d01b4f4803a416aa8001a4afeb400040800409118c8c8104120efc00780808bbb0077e4802203969000c6080017b04a22c847c0800f070014e480220804eaf0017b8804408b7e000400814f3b000c6080320800053ac0b4c8036080079d53599080b81db3e0003008047ed00b0408078080035b0087f083421c6a34005408d82c9000054802008013f31c726c802808033ad0464c4800e0807217002128802498d230002a080d7bd00671c808e08052db0093c080120801079582dbc803808003370fa5f480340cc6b4002c3ff9ec00105adb9c004a080fef30008388012c324ac0048,
  0x14ed640128080134515fb548006081a4c1000f0880d8080036d04ebd880280851f2500016880445b3b800028051cf0002408011d703e4788012082b4a700089480ba8693d0010e59493c002a08001b701a9a0802c0b55e8000408005ab0b2680800e063db40030082448100067c8064207b64003ea928c00082080187103e91c80ec082eb3100009483c60807c49002c18834e0ba644003a080e9ef000288805408011270011a08042110e14000c08000b30ae6b4803c08067030016448026080378d00e8c0807c09b2693000018801a08001a501249c800a080009d033600809808012290039d0803a080151f0dab2c805c0f4e5c00720800dcd303d408042080405d0012ac8012080e035000368807008b68df00007880c0423d68000c080028702e260802c0661280028215d780054080eea30030f081565095d4009e05fe5806100801c8d032fe8801a080413f004e5c8054080179f005c548018,
  0x8c0851000084809804e6bc00280801bbf00a1c4802c0801a7d00676480b4083bee10000c480040f1ac40030080b04b0005dc80201148fc006608003b9320590801c086b0800260801dc505a104800c03a0cc0012570fd00300080006114cb10811833e7c0002c0856483000088803a080125300218480787535dc00ae1df11801a0055618034c0802b4b0460b08024175908003c08002b30381308032080286700224c800a10000830631c8800e3a9474006031699c000c08005ad7ec1fc803c6b746c001c080109d006cfc8018135c3c0026276f58006a0801efd0021b4800c08000670d10c4802a05c628002a05532c001a7962100004024348004e0800821bb2fb4806208001013666b88084080059500bfc080f65c054c0070200000795039480c2080156b00139085b0080038f012cf080020803c35064fcc80e2080058100b598802c12dd300046,
  0x37fe8c002e557ad80008080d69d0023988006c3361400483d1b34003ad65d98000201d9d4015408003970048e48036067f800050080139d00682080f008007b500c200816e090b5330000148034083677b000054803c05f10c00c60823e5700007881f4080030104e4d0826208514c00780802d0700092481a4866dfc002ca9438400220a34b8000c278ee000020808ac1003a04801e080326f0188e0800a080595700294c80145b2fbc0088080010d02748c805c082920f0001cc802237b7f8002c0809ef900c5c0800608008dd04c634800a083c5ef000060801a3723640018080135d2ef01c80dc038454054e080149f0628a88012080b88500033480700800a9f59811c8020080127100200c801e31fc88001003b088004e06b844003c03a7f4007a0801b550010408124080675b001de880f00801279002778800808018df001ce880120df94c0040,
  0xb640cc05e421e95c004808008f90d39dc81bc079f94003008005290419a4808a08026c90028a08046080076104e2dc802c0803a4b0084ec804c01c05c004e0800fad001758802408000072a3480806c0804e05000318807809e8b43000018801e0835c770003b4803e7b800000040807507000b88800c0809103000d2080360803c9700054c800808045bb001a9c804c080035f0083dc800e0800373004f70801e0806b9f0002848006085b9b7000158800c08040430368308040213e70001e080c23f0002f480363f1cf8003615a2cc004e2923e000fc08027ef027108808c080f91d000fd083480801da702ac80802408471290000888006080d97300019c801c0800fb30165cc8042080ea89000150803e069a3c005208d3f3d000030806008003cb016830800cd444c8012c0800a6f01e960803608000bfd0d034801e344c880054083a8a300039080060800a61001f448036202188007822f8d8007a08004ff08069c8030,
  0x78cb1c00600c7fec0008332b7c011a0ffaa0008a080017503556c80660801b050431c08040080067f6b13c0803805f8700058080006b08d420801e0562ec00240f428400062fe3b00012087739b000024807a01dc1800180a14dad000008801c08009d9006b10806008449dd00009080740334880046080017b0a51bc80140815eb700068c809a7e240004280823c050004f080a2092c28700001c8088081e25700029480300801d09153bf4800e751ae0001c0345a80066aad6b400ce080026b16d840815a4eb01c00b0508034001c0800a5706209480180800fa358581c802608c6e33000028817e080416b022c74807e54e2800056b0a55c000a30fe4000bc22f9b8001c080016f00d110803c080052901a658801808000670c694880cc08025e10057f08002080046300c92c800a1240f8000e05762c00640f536400a412f8840034,
  0x16a4e4000608013ed0755e8800e08002f500b9a4801e07a1e00054164008010608019a90049a4809007794c01280809caf0004ac852e3c65e001a4080123101385880460d59e4004e02325000540800b930094c8804e06813c0036099540004e080c989000c548044560d4c0018577564001cbc1414007a089e3890000408090080017f6b37e08036103c3c00820800641116df08008140d20001c0c84a800060800d8700561c8012d7b5a8004408025d901207080160807295006a5c8002080018508001f7009a01005817ca90012008005e700e1f0802a8c87ac00240800d6906542480064f63c8003608009f522605c801e0800047080064d0366c100060bd75c000608000c70b6d78807a045c94011408004e100478480520832f9f00034880f2a5ddec006a0801b4f0260d08164080229d00111885aac8a71400120800281026010804201aa9c0024,
  0x80010f08001850190f90020081282d0001d881ea05753400bc01da7c002a0800a99001be881360b3c9401d408005170aa04c8186080014b02be78826c273c4000060beceaf0000048046051318003e0800b15001f7c8034080098f45198c808c194bc4002a13d9c8000a08001af008b1480b0735c94001c08013df08fd3c8014774b3c000a0800611c279308018114240007408044db00258880360803bc3001754803a0824b87000168804e080049300660c8042191268000e083d0c90003f480ea560ae800a0126d38003e084488d00013c809c08004c100330484b00fcc4c028e08260c900006880040806d990030f0806e02d3f4004608098c3000dc8801e0801d3510932c80360807ef70031e0800ccce508002408302db000780800c080024b009dc880140806367000940802e08002390093fc802c0811b6f003f148010080017b08003fd024c3d00ea3102d800c00926845000018800608387400e4,
  0x8781c10000cc8030132c2400304c85c4000c080476f00063c803e08005d500d83880400800083080058f01cff901620802501010dac80060805d6d007a88802c1013c0006a61e65400600801d23025944800e08081430003b0802a01d0ec00724291d800280800469011358801408c9bc900002080720c7f7c00606d97d400ee0affe0003801cf10009a54582c029a06e6e801aa04da3c0068083712100004480540e47f40082191b6800b00800e3b006628801e080385700d18c8060080010d080016f02084d003c0d51340018bd778c000c08003a125b8cc803a080166d1f6cf88036203de4003c08223ed000324818c7a06c4019a080069d00ad38818c0800139011020800a01b4ec00866aeac0012434fd28009608004ff0800551006325000e0805b0f001cd0803a22a24400385cdd6c002a080007f133468800c080743900bd20801008002e308002f9012b410054,
  0x233e2c005a028878001e0804b1f0043ec8012080004903c8e8802a0802011005de4805608029c3002858804245ca640028080007f080032b022645005008080bd000f9480e20800151098c1080840800043036d98823c0a96d00358144420002c0806ffd000da880280803b9f007638801827b9e8005a08127fd003a7480200718cc001e081bd9d000b18804e084e4af0000d4800acb200800203441580102470864019c7a8e24001808dd39500005480385e220c006408000ef05508c800201b7000016023274013a080274d02b3608028265b9000540828e3b0008588032027464005a01a5f00120080205f12fc50805a0800eb16f43ac80d608294c700027080141c6c28001c214b9000020803a8702570c802208030d1022ed8805c0800427006b30806408004c112b08880d408009eb1a05a083000816087000fa082640800bcb00824881c008000b308001df019939003208008710035d4807c,
  0x4c8a8001a08047c3002e3c8058594d44003c0292bc0006080001d0a68c08018381c90000c0c9318002408000e502e770802a0800dd500180c804803030c01b8ce0a4c0036bf9e90001608b0e2500003c8044cbfc44002a0803edb007148800c0802fd10899f081326b5e8c00c412368400300804d3300033c816e08007510725b880f608008dd37581c8014056a4c005408008ad013cc4802e0865e1f00003080682783c0002e0b51f4006878133c007e198c3804e611605401a40ec7a4002408003010487b4801008000bf080016f0fede50044080157d01bd0c800a024780003e080e749000cbc80180805ced00133c800403fcfc001e0802f81017eb08006191d6c001eb1ed1800064c6044004e13f4a0001abf98c4000a08001a302dee88014461fb0027003c2b0006a22ec6c001a0801069106cd88016,
  0x8014cb000cf080240e4d080072580be400060929d33000018805408015370259b0806e600c1c00220800313032010807e0806b5f00f9fc802408000951d145c80d208013d5014f88806838bce8009c457d80003c08039230005988414080314b00baa08420089d423000020800a080078b002b2c801e071c7000060a1c3400080804115000bb48022047df0000608000e50800119029f1d0048687b1c00140800c9d03c3d4802208ea88001a080233500152c80400802a25005394801808138010000fc80600801a6900fd74810422363c002e08002090094208014441cb80072080545300266c81860804787004b9880280801af300b088801a02c72c002a08007b5254830807623625c000c47964c003c080a3e1002fac80ba08004b106c300810e08003e500c48c80e6080eb9d00185885640800a6300a330800c08011a100197880361e04640042080030121653880780801e49079e2880040800f4d023f708054,
  0x256a84000c61d4ac01fe0802923003d308364080cd3f0059888048080e97b002358800c44a6c0005a157d1c003c088091b00005482e86b5a0401da4c7550006c2553780048b55768001a04b3ec00460801df90011888020adc8480012081f0f30016fc805a08356e9000530802e71bd7c000605d6d8003208004936bd5b4801e4e8e78001c14a150002001dfb0007c0807b1d00e298800e38a28c004208037610252c8808208003a9017ae4802c0800359037b1c83c608005f31fb3b081c808000e50e2f408162093a1f100002c8180080c6cd006c1480660802fed05e330802202b1f4001209e838001e674afc000c08001b10496d4802608041b7000f3880460801a89042834800c0803b89000864801e08000f1012dc880d20aac7df00000c80680b2c1c005208009ef0267f0801402b04800580818a91000288802a08040bd003b4c805a0800b150037508030,
  0x815bab0001b080080802be700f52080f60801d8715d354801608015490ab0188018029d4800240200d0003e02198c004208033a300097080720ab074000a080359901a958802a0801d711bd67480e00800a97002114801808043370050cc81ce08008830092d880f60803ec500d91c80d20ca4680034b532c000061683cc001a080783500038080583c0210002a080157d05bbcc80320d449800f00f91d80568043ab80006ccb01c00320801d39017fd8804016ef48003c08001fd896a008020080676f00a640801c8c6778004808012370314e88044064df0002e0801a3f01bfcc80680bec0400702faa44005c0297dc00a80806713000ba480640c867c004408040db00424c800c080008908001c10370dd003a41b980005a080006b0800071026ff5002c1a7b140030080079d00498480400862f0500011480c64e6a0800560800c11008f3c8004046d640008,
  0x22b00002008013c3001b4080c008009c70398c0801008001190880e0801e0dd8ec003c0803d21000d5c80027b1fb8003a0800e1d040b3c806c080ba6100020480420855595000288862608103cd00154c805a080013d1dfc488006adc1dc0088d554e4002a08023450139388008080002f080008b0955d9403408974890000908026080128f00a8ac80280b34fc00e0252b540018080098507c1ec802a03fd900028080001f08000a308c2810002080067f00b14c806601f070002408003cb02da78803a08000610297248072849ff0001a0820340010080013700c21c801e080017b031c80803033e3a0006c0c75d8005a091f06300003c8030ac92cc001e080038b05d498807a08000fb038e3c80400329f4010a08006410d57f080cc7b738802e00817cf3000d98802a080141b22424481d6036028024c98918000fa01bf6c000c0801ec70347f4801e08008230033a8807a06343c000a,
  0x80ef2700029480500802239000f1480760b3f400188080535d00b090807c0f4c98001248b33400240b1744002a0805827000348801408055790014f08004080274d0226f88054165060002022556000041f969800440811651002270808e59cfdc0008085468b00007c803a08001bb08003fb02d87100121874c4001808008bf02688c806008084470022d4806e080546d003dc08046092a24003e0212c800900828ad1000088807e0823e670001cc819e15c6a000b20545dc012809738403ea06e848001239743c000430df14018608002dd19e120800609d014000e04d108004c08004cf9a152080320c23fc0010b8818c0078082b945000054808a10d328003827d2b800663b4fd400d2080538300a43881a808005a700edd8804e08008bd0165fc805a0bf598002a0818221000414800e080a49b0008a88024080055d11a2208010,
  0xe6d84003e0ecfa8001c01a8b0002a0804e5f006e7c80620806ca100246881840800233008730807401b6c8058c08033d30007b082b8080007150be008078080003b0800161114db1000208045ad00743c800c080025705225c80067cce28005a0546dc0004100d04007201eee80006080df090002ac80240800047035214801e0800d85047568800e162be400040a0072500000c805637fdd80006080b39b00042480160800dc90d5270801208017d50b4654805008009eb00628480309043640016080166f1708e0807201bf3c0038820c1c007c32727c00fe0809f7300026880280800de500a2d880e0cf233804b648419c00ae0bf8c0004e0839bad00071c805801ea7400f00833bb30000e4803e0800a63065f18801608022250047ac806c2afa4400080803ba700103c8064087e3d700015c8020046ab4002808322e10001a4808a0803191000a688006080075100501c8060,
  0xd17f00050080230b0028d0804e09b9a4000a086028f000060804408000c514ec18805808042430004c8827808000473112a8c02208007e100717c802c01de4c001e081c50d000f20809c0801e7105ea48801c080446f011b50805a0805411010a64806c0358a4005a062610000c08000252af0188006081e44f00015c8056706f60004210895c002808000431d7504801e13f830014c67d6780094080052931281081bc084bbab0001f883a8080183504fe4880080641d8000ca3d0e0002a07544c002a0e2c5800222d078c00661d986800800801979000e988108080079f003058803008c2b8100002881625c8844016208007e100ebd0803c05edc8000c080016700d160803a08207df0007d48014084d06500009480220dd94000489d2ed0000e0806b0500824c80160801c33001428800201d0bc0042080008b08000ad40d7e100400802c0900216080426bf1b4000c,
  0x85fecf00003481f0084716500003c832a14b338002005ca88001008028510b56c8800e080aac90003048016080b7f5000fc0801a0828693000dfc80be0800cc72d89d08090081f841000510809e081703500013480120635b00036804bec003c0800bcf6c20a4803c0e1e3c001c041d6c006c22626c024c1abb6c003e0802b310234b0800465fe98000e08080470022cc8072109df800341691a00146080ba5500017c80ea4cf3c0003602d6c402280f823c004e01fa38004c0801511012db080f808000b30800377091f6100c40800a3101e3a8805094f64800ca080061748a0bc8012080732b001200803808007d3003590800425e348002a01c764001801b3cc00180800061080033707068d003663b23801a0308fd80072080041b0039ec800608008690060f8806a09e79c0072080003b08000f10ece8101803dfc8000f80800e571775508138080017f29f96081d8,
  0x8021730eb9b8800c0800aed089cb0805a031c54003a0813c1b000d68814c080c23f002350814401d13800360b080400240801aff00082c81020334d0008e0267cc009c080051b0418d4814c08121e10015948264202d3c0076080183704d25080bc393c580034080524b008310809210099400ba273838001e0ba764001c080121d05a3b480060805dc70075d880540800fd301a07080480817a5300018080c20804f7b03375480100800709006594803c093258900000c8008080a82b000a5480580805b4b0004ec832403972c02d8355f7c02040801ba709b0448006080ce7d004118800a1e9ef4003c08016bd002424802c0ab614000409d41c004402141c005209af8000aa03a664003c08016d30fec8c80dc08002571001f480c60800053080022d1277d1015808021f100ca40800a0800d8b0032ac802407e054001e08030fb005c588048080004f08001c1068fb90008080017b0c86188036,
  0x8000952a141c8032081e743000140809a0800e4b001c7481dc080ee630024f483b409355c015a08026c301981880c60eb6140074c6db5c0016082f447000078800e0ff5cc001808001c101001c805e602790004208304130000e4800c023c1c0018080e43b00036c8006080025704e4f8806294d33c008e01dbc8005a1ee31c008a0800125070410803608030e5046c2c80200801a11026b048054080336b08b5bc803c12f81400060802c170009f8800a1d241c0008301a3c006c082025700058c80c00810be50005a482bc08001af1bc1bc82b40b201c0030080078d00381481020ed05802c802bc38008ac23cc4003e0802b6900cd588006080380500ca0c801e3d5e90001608005cb018d44802a087727300003080a20800065080010d047f65003c080e14f0003548042080011b07aa30800c0802b4f005d18801a080214900b014800a0800fbb011550802a038cac007a0af6f510000088060,
  0x8023c901f4148016089cfcd0000188002080091d14924c800a08002a1077280805a3e258400c814281c004e080433301fe20821008070e5001b8080b8318c90001e080003d20cfac80385990d400580804c57000da4802453418c001e01983000440801619006d4880580801297049458803c0801db70007808008081698d0005b0800c080111500a3488052b79b640024080079d1d97248006080561700a1a0801208024a1082c74805604cab0000a093c1e1000024815e0861787000040840008194990024c080980800db70028708190a5b970000808009d9b9dda0800a224724001408044c900124c801c0214bc0026081a47f0002e0802a0800ce301f50480580788f400c80890df700007c807c1282a4014a107580007e0828caf00075c800c08000611a31b4800e1bf3100010328a70002c08001c10096b88006024194001808358a5000094806008735fd00008c809615e5f00046,
  0x1f6bac003a94a670003608500bd0001ec801e38701800501d2a3800160354fc000e080559701cb40801e0800241027334802208028750006c0809c084f29b00010880746f3f2002ce080d4f9001c8c802a7601d0012808009070447a0801208012af000e6c80340245f4006e4d83e8000c18fb2000ee08082f900099c824608001850800277026b09006008000d3012bb8803244d0640084bd7cac003008009e307f604802a08340070001b88160081eb1500031880060a3254001e082e8af00009080320804c8d000364802a01d0d8000c07c640012a8a0e1c030c080014b1146e480bc0db01c0006081437d0018d08024a192a8001c080201d04809080421f56fc006e0803c4f00cbb08004059e08003c080058f00c81080b602632c001692854800020800d0100127480a60800443064488808c08000253026908210297850023e0884f40008,
  0x2d4944009e1ffa6800fa08003013a6614806e02b7780112080072718bc34804a6b0d70000c05a118004e17a70c004c0801a2d036a2c82ac0800c5f005574814a0805e21001cc880320802329003cf48046080410904f60880e60800df3007edc8048084953b0000dc80120b95a8000a4a8764006832cdf4001694411800240800ceb011a30800e08003b3025e4481000801c5503735c80682475a4003c080fd7b00091480e20800089080017b06484902ba04bca4002208ab7690000908030080059f006bd08032080049300885480ee0311700020cda410007808000d32ed1a0801e04f1b4005414db8402d008003059ed65c802808007db101fac80424992d80138080017508001df00baa90074080049d4f6f7080b80800f074aacc0805c0800a7b05790880301529d8000a02aaa4002a0802c57001440804408026c906fc6880ac0811f630022208162080094fb809bc83267fefd00006,
  0x43cc1800e8080be270006a8805605888c073e0334900010164970008403be9800a408014990e8400801e3d4abc000a01eed0001a0c3b2c001208001f3011ed8803408000e9041eb0801208018e50252fc80421995a800fe080808f0004b4801e08001910b9ab08052200000728e20480029ff778000ad8e184004408074dd010d74806608004a307d200800a18057c000608002830520e08036080014b0337ec80265333d80018080010d080031d00f519003c08002ef006280805e0808041003c54812e093968004656205c016208009fd001de8854c0800035080032b1e078101ec08000293592988014081da170000808006080443f04c42c807e08d778007e081545d00193c804e080026500c02080048430d8005608002a13fc6c4801eacc0300010198e100014020d58002408002c57fc6a0801803bc5000041c7d18003209bd54d00001c804208012b30022c08076,
  0x8003050149a48082081262b0005e8830803d7d80130080161301f0f8809e0807a4b0057bc808208004ff43ef18800e084d4550001c480100824a19000f3c8054095d240194035fa400160800167c8e560805a08003f5009e34803e08001512e51f0801e08372d700022c800c0803c1f01f1b48012080016f07e90880de080c1790027ac808a4f86b80010080062f0087a8801e08002f900b064802408000c108000e33edaed0054080008b08000fb375625412208002bd00f8a8814408188a700025082380d5a20032408004a3005b988012c9ecf4002a08008f90e166080ec3530180012adad3c001608000ad014d48803e084ca4100037c806c04c874005e080227f00085880120800869005454805a020d9000200285700076c385a4003202540000100607e0000e0800ae504b0f4803008316990000dc801e08024af0011f8804eac36c4001e080249b0017b0802408001c9425cf880060809ac700797c80ac08123bf000bdc809e,
  0x2a006002f608005d54f70548102090331300001080100802ce90990f0800e08068ff0004348040964adc0066085b4800900a7a18003808010c1003b4880540801cb7000a108010031b30003c084a5750003d880306d0518005a0807b8b001fbc800c0802c410008948012082aed5000288802a1d832c0038ba6cec010e4c2b3801de3781bc0024080a1110081cc800647fdd8004401d930011e1139dc0050139604021aaa29800048080d015000b10801408018430009f8803a080134500dadc8020073874001c095d3c0008083b609000104801e5b103001440802bfd05f158804008004fd1d4918803c08310c70003f081b8080024b08003b3015fa10040055260004408917a5000028801608007cd002c04802475953400c20801ab901bfa0803008011ef0323c0801c08162a3000af880d208008ef0039248014070dec006627ffb0012ca3e8c80066,
  0xbe25fc005a0cc520001001ec00002cdc281800163d7dcc003c065cac002608000c5039bc8804c08003c70a39e080b0080006d02e7c080820803a8702b05c80020d4948002e1ee43c00b65926d00048225da0003c080a5cb001958803a080f0d900012c8110080178d24b884804606fdf803200605080348080c4d3003b988016080114703743480ea128898003609ab0c00620c7678003408011d714fe2080320c7fa1f000004800c080033b08887c80120800a850164c080246d3718003c6000002b50430c01608c24400ae082d1ff000b5880a808002570723d880240800071182a60800cb2bc1800300800371025308803c46d850003c08006c5089208800608009a90e92d4807415fdc4000a08015250717f080320801d23058afc814a15a108026206ac5c0032317ef0005e48ab3c002c617e24008408065b9003ebc80ca,
  0x445cc003c0830c9700065c80400b841c0042080003504aef8806e0801aad0038b481181a2bb40054026de4006205bf90001c0745f8017c080008308002930f0ca103e40801583002848802e2db43c0018b90cf4002c08728f50000948018080010f34c37c801c08028db007b0c805a08027c500fe88806c080088306204080d20801d7d01c6bc80180800a9f00f054803c1686b402f417589c005c288b740040234fcc0008083ae3700022c80124c0d60001201d17400542723b400828c6af0009c09f10805e2080139f017d24800847bd44001c0f945c0014444b84000c0800e571bac34801c140c1c004408017bf00109c803418f7a4002c68c9a400360819201001be08036af736c001223929000040391680006074004003e6b7340000c0800043640a98806c082c64d000470803c0801ce10117588042,
  0x8d8e4d00002081740a935800ea081abe500047c8064080045501d55c80720805c39001008801a083a6a90001948042080048b066580801e080079f1d4d7c80ae08001f713380880d0064d8800021186c400120800101010fa0801046c500001e08003a108006170076750006029e38007e040fec00364fc11000ea08076630006e481e202375805ee3b2a8c0066080268f001130805e08076db00876c8036028218004a0800623003704802a0802f7d034f00802872f99000800801b5500ab10801054bd30000cb0a2e8006208041ef0013cc80100805b2b00104480120800aab001c5080200801f390bc5308076080158f1a3cac801a08006d9006350800c08adc710000288022080172300428480149806540006080277f002a80800a081023b000a8c800c0289a400d2399a500074080e7f10002688010077e08021218edec0030081839700115c802803707400d80fdfec0050,
  0x3dc988040008133010004f8803c376e9000482f8e60001e02466c0090080028d030054801806110400180800f17023e2c808008010c10041b480041fd96400180802db50055bc801e08000add099b080660800469008a8480020d9ae0004208b9dc002408049370129c48088080006d30bb148008a50acc00726ce9b000ac031158003c1113c00176080018d039e6c819e08020ef007a488696080006508000676ae215000a6f09a8000c1a5a40000e0800eb10e8474800428a9ac002a08022751335a8806c08000130d0710c02a24b724003c08006fb04ffec800e081cfd30002488054089dadb000020802a07ca9c002a082baf50002188160080109d00196880e40800649004770805a08141ad00096c802408023030086948162085017f0001508092295094014e080003505061080440800293007328804608002a105265c805c080152b110234804c0803eef01431c80600813c0d00174c8176,
  0x4f5de000120800b470048cc800608001a518ab308018080d4890009c0800c08001b7009dc8800e080092f088a3c805e977fd000f605cc1c03c2080005903c320801e082a71b0000648004088fe2500006c80f0080110b002694806c049704010e0954d8005c080f925000130801e0800577019574800608176f50000c880300c8c1800060800a8b029a8c801c194cc4001408ebd51000034801230b3a800d2046834000c028a2c002aa4a3e8011224729c01c808001a302784c803c0d8cb402ba4d3ab80184080026b03246080c6080267b027edc800e360c280124080baf10001b080ec08004a34a3288800a080328d0648848008d12984002a0808e63000460801212e8e4004601dc1000380574c000223c6da40014577edc019e0a4468700000880100eb3c800200803b23011cd8807808014e3008b88800a0802fed001d4c803c080160f00acbc822a,
  0x1940d4000a1235a000d2083c00b0001bc801208002a11a49d8817073e3e8000c0858c030000a083ca23562c008616c54000820822cfd00006c80080800d4f7cbafc804e0800d13391ed080460800c890016bc802a08023b1034c50800808000c173082080662642e400a601e738000e0800dd5494edc800a450f48009e0198ac01bc3d88740064084ce83000054803608000498523f0804808000a33ece2080480803cc70034b0810e08004cd924cb481dc0801f0f173d5c841459fe6c000c0818c8900177480282ca42c003c080552b000e1c8012080069d01cd70800c08003350081a880180220f8001e080268f00303c803c0800a211111bc80aa91fa8000420817f9f00030480540ba86c0048019dd400520c4da0003c086dd05000048802608003b901d254802a2189180010034a88002a133ddc008a056280005408005bf59b4e8829609c8d40046,
  0x1f3ecc0012080121f0484e0800c1576c8004408001072f0f80802808002cf01f7708012080045502928c801a8d00e800100801a510523c8809608005cb008304803cb63e7400020a3c1000f6022924000408000593e08ec80920805e070019188006081387f00022c803602a88000185529b000585c5260014a173d2400300ba3cc002c08bf56700002c804608011d10023b880380802333009a7880160ba9b4004ec1dd90004a080b48b001624801605cb50000e02bdb402a0080008913a2cc8316080159b010f68804e8a4b6c000eb868d0006405083801400805ffb00215880480832cf900042882341774f000640802fc3016428803c0867367000030800617a9fc004e0c0228005c01e4d0006a08002f578adac80303da99400060273f0001e080df550001d480300af3740006081001b000678803e0ae77c000c,
  0x80705700e52c801e08001370469c880723a54a4000c080059321e034805a08003cb104e0880262b9ce4001008001e70df68c80020801bd1002af880180801511010aa8801c14db4000120801f9700102c800e080033508005db007601004001e480000e080079d9e353480820f5ca0005608010f302ea1480460801d71000ee885ae0bd85400fa08018ad0020288084080b7cb001830804e2abdfc003808022e1023ccc8006047698003c04bc40011808000a308003d102667100080817639000b00803002ada0000a03cfb40032162da800120800d0100131c804c1f074c001808011810116c48024080368b008784802c1e826c00f621479000120a672c001c3b07cc0084083fdc005c6c327400d6080023b00b6288048c5c9e800080457e8000c05fff000b4080332f0010b880460198fc001809dca401a008010a5003df4831856f5fc03ac,
  0x802c770067fc80b208005b300b4c0801a0808d5b000efc805a0802a9d0005f8808216ead401c2090018300003080560800407013b8c801e0f0848001844d668004e0cd0e4001208003c7003ef8803c0800061026480800c73c5e80052066bc400380801525007c9c804832ad9c011a0e7a1000900803b03009fd0802408025b100a1c880f02590e8002e075ef4003e0803c4300ead0806a1c341c001e08002e308003710092a1001a08001910800293021ac5004e09fe30004808000a302d8008022ae38ac00360302d0002a10f49400ae0884e75000060808c39830800640819def0008408036c8da7400ce0ab7b970000088556080002b2b99d4809c0801e0b001c5c80b6081e5bd0001a8813e08002230125fc80ae32cfb00006cf8ec4001606fc18001e0800e1d0800dc802608003ad0471d08054081ce190001788046080003b0429cc8096093f98b000030801a311f3c001c,
  0x8012710062408066080041900dee4800e080ceed001f78802e0805a85000ce4801258fb180090059148007808000e552a1a884620801ba710c62c8062080025f006ac080a60800bc3089e44803808013690057ac805808d43710000248024080004f0800065074e2d001e080083316839080b60800f0b0019dc816237d0e000e2d6c7ac001405e3e4001e0801b4f166a9881540800b2900d6b0807a1f91fc000c31529c00420811461000140801608187af002664803810e5e400180800185072cac804e4188b8000a05814c00140803f0d000d84809a08004d513ccf8806001c9f8016a0823c6b00011c80b43c838c001c08006fd08dcfc804403c74c004c080070900203481f80800fd90046bc8192080046901a400805408002590e28788042092caed00003c81022db91001140803ae5008ec8802c74cdd00022081e38b0009cc80260805aef0017c0803c053cc800403dd958008c080025729e7f08006,
  0x13f29c000e080538f00bd70800a80df0c00140ef44c01da0800a8104b940800a08077590008948038080051703781c802a1590c8001c080166f008e5080200821973000af0802808001390fe2e0800c08b1ab5000018808002361800160800043333d5c80d8082d9af00006c800c08006550e5efc8002575110008a08609f7000244801208004cd003448800a59475c003e3d0978025c0800f07002130800808030d700c700819c08019a900517881320800a1f47d114813475b89c011402067402a60802f4b0004b8800a08000c708003e5069a2d0002080010d0338908024080064916b3b8803a2eda3c0024a8aa0400421e18d800201053e8000607bdac0084081a3f300141480460802821009858803e04ef04000a02527800d8080871700ad58801e080020bac647c804208030fd0011e8810a0808207005654817408298750000f4801e0802e0d045730801204dabc002208003c7ad90888054,
  0x806023003ab0805c0803af3001d38805808000670f95e8801a0802a97026e3c80420800dd307af308058080055d02808080181724d0003c080023300d1588014085d50002e08001eb1930ec803c083a3c00360800337ce81d0802406b448005a0800883059a54801e08156d70001f8801e5259fc001a08019fd0016188096081330f000494800439b1e4000e080006b07d54881020804e37001c0c85e8080084106ca24826e0c62b800561435fc003a083ed290004688020114e780012035d44002e03e38800120800d8b00bf94801e0800239048498801202e98c003c0b69f4001e13e930010808000a7128ca0c0180417900018025740000845c950001e08085a90004c4802a0800fb50216e0801001ea8000b0080189b004ea080304618c001aa029f5c004008017b908d8dc85487f0fac012c080433303535c809c52abac00280800a392c20a48018,
  0x80574d00198c80cc7c3ee400062453880096a522ec002a0756a8005c0800c89001780800426080800060250d4008c0804e3502deb4801c0455dc018808027b3001c64854c080018d083e6480a8080048b005ca4804207d620001c13d598009e0805b3d000dac802208000e3035f28807472a600001616647c002a0802c7706588080060800fb5025b0c804808943c00200256f40130093a140024100f74004e08129fb002220802a1599e4000e0800b03a292f0807c080c2bd009198803e074984002807df9400620800a8b377858801c01b3f000320801e71002f44800404166400366ddef8016a40f57401a803a1940206080142f0096b880ac082e3ff0001b08120081140b0039f0802a0531b402d848087400780f82fc00120dbb78000408022bd03f6908036053c3400321fa6e00028,
  0x14a0b4001409aa24010e080037303fb608058080035f0068d080b008008bd005090817a0802f7d0025cc804c294e34007e0e6d78000808001c9235468805808075d10005288008085e7ad000158801656859c00180801087004a7c801e069ba000380df6100028100002b9803a080180809a91000ab08050080055d01f15082d008c510019e04fa2c012c0800f311f6cfc8010080033b043bcc800601ac70000c08013912eb5e8816e080016708001c101aa0d0018087a74009603e5e0002408000c534b108801a0da08c006c08fe3c00820805deb0052c8805c080007108003a902c21100a008008c300f33080567105fc00469b36880098088c2cf00006880880a0698004203f18c006c0806ee3007fd4803e02c50000100800bb7385860802c080203300b6788064020040001e08003b9174d7480b00aeb1400285ae5ec001e21fa98000208001a30641fc801c,
  0x8acce5000024801a08018c100d52081065c028c006c0800ce31143248206d3c55001240802fe7001d88804a088a49f00002c801819215400041c986c004e0801b3b012480824208506510000a482e8027c3400163c4500003c3350e80018020cb8008655ce64000a080055d084498805c08338000244ccef800be3496bc002c080230301ac6c804c08006ad002b5c800e091b729000010801c080079f3c7728803c54a500001e6bfd0c004488a734000a0809b9f000ac880f2ca2a8400881060a4001a0804d9500670080888e2510003c080226709ee08806e01efdc0082080189d04dc88810808020ef011a78822408003019398c08444073d3800582089f80030086de4100007880129a6b9c000613a298001408121cd003370805e87570c001e20ea28000208112cf001f548096080008308007c901c3b9001202c02c0070,
  0x85c79c001808010c9004b748010befdc4001e023b98006858836800ac08004b11df5b080aa0afeec00a208036cd00351880162ba84400428a54a8015e020abc00d608000bf02f6a0804a0802359001fc480402457cc004408059e300058c802a08006fd00319080060809f230019fc800c275f74000abec5a8001e08040250003fc802a08011270539e880140800f59022940809408015c10078788378170298000ea4dbe4000a080458f002178809ea6de84005408003f1203944806c9dd8b4008408000bf080011b1e1665000608191d70004d8800c0802903000fd080060838b6f00016480720c1ea0053a033e8c0004b0736c000802908c00120800a39123590801cac81080018080075713ca88802408035b70777c080180801f670d311080382027200010109080002cc07348003408003370ac44080260803a6700488c80060898539000088800a,
  0x76523800840cf53000a208008ad010ec481c0084aeb700003c80d2a46d4800501e9e48001208038d7000acc818a22fe30012e08d09bb00005c8024080006708004e103a46d004807084c000a0801f01004818800241092c0028080006d05fa2480120801163001050806e15691c00480805fb30009a4800a0802329003c90802c080012508001fd01bfc9000c0834fe1000500815608055970173d480100800ac10c629480f6497a1800aa080031d38171c816848b6bc007c02d90c018c0317c401026a0650028a08868730000448006080137b1255d0804808440210000a08004bb39f80018051048001445a400005204b654005006da9c00360803be3022e1080220801777068afc802a04459800141973f0004608002c5032dfc806c22dbbc015608000fb03d68082e40800059086b788016d28454016e080080f00f150800208001af00aa1480280652d4002c,
  0x801a4d0204408054080025f009488800408020b1000d50802a34e48c011601b65000c4080092f13c908806008001bb6e5ed8806809eee800280d6008005401bd800002080325d0561448004080258d001ac4804a0843f070000e0801815e290002447f1b8002a0805a770136dc80540e2a4400400806da50005ac802418000179ba6e480085afdb4001208012d1066a30801617fcac00240cb3ac000e0800cf700e8a084240800bdd1df3e8824e15fc2c003a081bc85001428806e0800dcd74002c801e08005bf0b27f08040080009d080014b1df25102e40bc5d8006a08000fb039b34801234953000a4080354101a618802a0f281c0024080026b08003d10278bd003a08001070bd138800c08002590d05c0801254cd2c000c080406100a104800e22a7c8000a523fd4001a08d0e0006c08032f30024c8802808007db016338805a0213b403ae08008a502b45880c6080061100264c8032,
  0x8041bf00261c801e08aae000482d8d900012931b6c0002086f0fb0001b8802a02c05400c4080c11900041480a22edf880096054eac003c08000c52d74f48018080043f0063b4801808079b70163bc81741283c4001e08007d379a5e0800c04b978001e7291bc001a08001af00e2d880709291180012198f9c00420800517628e30803601dea40024080015b08005fb012c250068080059f00504480840805ddd01348480b40802be7021b2482e61d2a70017c080792b007cb88010084b3b50002e8802a080201d000d5c80ea047670013208001a508002bd033fcd01b20800175022a18808230bc94000e0a5f98005a08002d70afe4480a0187434001808007cd03507c800c080062f00f09c8026674a2000060806fb5012c34801625bc78000c8f5950003e2e871c001208414bb000070804808013ff009f2080e4081d66f00009885d408000c108001250f99f10018850b000020,
  0x1cefc003e5320f0001c080440b010a888032474f04001e019778002e08008e1004bfc80c2aaa518002408003d1026d1080cc2d55e80234080494503587080300803367002cb080540c60f800041b91e0002a041b2c00ae50781000c808057af020aa08220081720010e080366100053481500320ac01c8080162500783c804a067640002408029bf01547880221af0ac001a08000b30ca580800408343630006d880362e2b7c000c0805957014d0c80302067e40014b6628400601db0c4004c03611400a20800133778dd08006066474004201e9c000f0080073702bce080c204f88c0024080035900cc44804e17985800424d942c007e08040310177b882c429f65003180804fff022640819808002515bfab080060802507000814807808003c700a81c800c0802e3f001fcc808408000c10b49bc8016a03c080036,
  0x81bc73000304802e080a7c9003690800608000a3479e1480120bfb20000c08008f5002568802607c7240030080bfe30001f4800408003a92fdf0c801404580c00f434e47400e009676400760801795032988800e110c44001834e14c0042348958002408000710b98c08054080289700117880100802065000708802c08099cd00d2e0800a0805f47015fb480540806c350017648032080b885001d80802a080028302cc2c800cc0ee34001c081ada300092480360800097080090501f411001a08008e91defac80280870d6500003c85b8085721700006c83120820ec90007f88014080013305eab0805a08026590834648072080047f004b68800616e11c00360804bbb000520805e08155d7000114802a0800053080012505ae110012080353b00a2b4804a021358000c070640004e080709100f214802a6434500054080352d004ca88018085caf1000298801601eb1c000613a4c0004aaf08c400047de7c4003c,
  0x8008c3010f2080a8302370002a04aa840008083b02f000064803c152c14002801abbc0012079d40000265d68c006c0801181376e3481a801d90400422c57d000141ec1b800fc06685000180801fbb000d4081080800ed5013a90802a088101100008c855ec36620001e081c7390008ec806a10f770002008006470025f0801e0819787000494807608269bf00007880020800c2500824c80d206e800001008008e9168c6080480807a0f00f4b080180703e00038080037712827080706b96700134081c20b001bf8804e2d056c00040b0664000606340800240800d690012f080181d154000ae0800f0d013eb48066091818001e0802ab900053480060802d61004290802c08005fb0754788024080017f54ee308016080055d1442ac802a3f9ed00072080553900dd94805c082557f00088486ca080097783f88080360ab12c000651b2c8000e,
  0x34a4000ea080017503554481b8080b7cb0013b4819c3dd2ec0080312e5c002a080026b00f890801814714000040801b7304e3488020058e2800540800e8f0da170809645bf6c0024da8cb4006c0aa29c000652a048000402c25000084b1360003a080008b08003f108499d000208016ed09a178803a08000d305886c801a2011c0003a0810e4900053480140605140024080076d06e0a482f2080023908002a5060a090002136ae4004208004270133d0801e028474002808058f1009c54804e0802a5500a24880f608002e71a5e5484f4483cec0066438f58001c02a9f00026029fcc000464f1c4003c0801541000d1480366e0bf8000c046320000808010e70010f0807e0800527004f6c805a058c60004208005ad0037dc8040081dff500068480120803d03002e3880080811b13000fc880280b5ab8004408009070a5bb080102f253000a8,
  0x804d2f00f620868a08075d1006ed481fe08002ef011cf080042f5488000815fb0800220b889c005403c8c4001a08029c30032f88022084aad100011480203d6684000a0808617001e0080540b54b8001a01b1340016061b7800140a3a9000a00802b9700063080202182f00004080121d2613d880424344fc000608bd580120080047fd2b9b8812608029a10066b4803c2e72a4006e0807033000248800c08015b5000c408010238b60000c08141410005e8809c02cbb0000e084611b0000948012641b30001c01a50800cc02eec001ce049c440030098924500000c80380800cbb0f2b04800a080107b0360c08240080005908001a526cc410180,
]

theorem S0 : RSFrame.seg 52065479000000 52065479998580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110010414400104514004514004504400110514400510414104504410004500100410514104414104114010114410514510510414500104514404410414004110014455554500511555515514555514554555555415455555555555540555555555555555555555515555555555555555555555515555515555555555555555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065478991808 0x0 D0 7633 = true := by decide +kernel

theorem F : RSFrame.finOK 52065479000000 52065480000000 52065479998580 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110010414400104514004514004504400110514400510414104504410004500100410514104414104114010114410514510510414500104514404410414004110014455554500511555515514555514554555555415455555555555540555555555555555555555515555555555555555555555515555515555555555555555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065479 * 1000000 ≤ n → n < 52065480 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065479000000 52065478991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065479 <= b) (hhi : b < 52065480) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065479 52065480 RSData.cov b hb hlo hhi
