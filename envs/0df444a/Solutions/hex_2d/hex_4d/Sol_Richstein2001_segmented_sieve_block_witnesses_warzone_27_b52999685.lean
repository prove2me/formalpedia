-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999685
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:53.688383+00:00
-- url     : https://prove2.me/submissions/4799fbc7-bead-4389-ae02-a68c495b2fd8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999685. Every even n in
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
  0x8003ad0201cc8060086b65f0000b480720809a1300f630801a0802173025634801cd709f4003e0804c0d001ec8802a080518f010e4c801e0800107080017524b8890088480a9801383b2f680014de1cf000660800e1d011f54806cb55be4004008000e50559d4800602184000800815fa1002d40824a0909ec1000024806808b680900007482a001ef6400900b7a0400580eba4c00c6928ec0008c04f538009a0c63e4005a08566050000c080a40420c8005498d0d000060c56bc001608003fd22e6d88026080077900a1bc80ba033728005e0800aa92fab7c80140a52b400100804bdd017e2c8008080c6a10041fc8048080eab90001348082080095902dcf080140818f4900041880180801f4b0055d8802e1a72ac0042080004f1123f8803e0c96040016ba35d0003008009853c03908062080125f001e8c80041ead6400540800b47001b84800cab840c1636,
  0x442d8011804ab38001235172c005408000400540800065080021d2ee93d001e0f616800060803f7d00057c80060800623015270804818dec00062020a1c00a8684874001e740ab00054087e32f00003880d2640a4405521a968000ae04dd4c0010080cf9d00183c802c13909c00422655080082083bc7b00059480d8080026500774c8120080055100aee4807a13ccc0004e09e0e4000a3111f000484e1b000002037d74004c01d52c0006080033d005d18803817324800120429bc00280327b4001a084f271000040800abe383c00245e48a4001808000df0800119016a7d00360800283080037300814901440b214000b406bfe8049802d28802ca0802777001d348062080046900cfd0802201f43400440804c0f000ed4800c0842a4003c4b64c4001808103bb00264480362c15f80052,
  0x800175080056501928502300801f0f001e948022086bd6700003080020801f51003f948022089e3a1000018809c08007bb1145d08036081dcab000264814a0804d330344d0807a02b174000c08035b700388c804601b1c8000233e70400363d4ab8003c070f9000240812ddf003238813c0800d8502661081b807b20000cc0805cd101e128812c093351d000010804c67da18001e08013df03b1b4804e080103f052860800e0800175256d2480640801475009e94810a0803635000e1880520800a67641c3480ae080169706e92880c208010c10016ac802a08000e30bc2f0801c0800ddb017508801e0803127004ee4800e1ecac000882adc500168080046901122083b008065ff001a0081ce0a3e7400be08004e1019e48805608001c10134fc803408005cf02d78c802039356c000a2281800030080025f1321e0805607c624009c17ed2400761f1430005608001b10098248022080017530f8a080120803f67008304807a,
  0x8642f100010880840800025080010fdde1410002181e7c001e15ac000052163254002422da6c0020d525f400944125e4000e0801b310ade90801e080010108001df09532d002e080032b1a1288803c0800d130c468080361f017c001a035660000c2af6f80028521f2800200800de70e10e8804e0800a21090d8480880eb59c00c8080025908005a700f9ad00220802c0f00a15882300d736802e67450ec03140fe7bc0028385074002403e7fc001e02db10003c0800751024048807a02d8fc00049283ec0014080156b004e64801814b55c013808377b300010480183fe00c00cc0c9df4004623c400000c08026dd000708804e78465c010a244ec8006a080005922518c811a0800df373edb0824e13e2e4000a080044f9a2d808020080159b1564c080b208000b50b3ff480020800a8100266880100807e55005d48805c08024b5002b008196,
  0x80052f0800611006cc90058404e08004401bd70002831ae8000c008001510ba9008012080086906e04c80246373a4006008028d50014dc800c0805aa100e9f4808ac3f528002c0800047118070803608027530a944480fc09f62cb00001485ee0812f7900013080060807c69000694801208079cf007d20802e0810dc5004dac808408000fb03da7c80260213d000e8107520002c08333c1000538801c081a55b000750801a080006d29431c80fc081a2810003d4800c0c9044008eb172f000380800da310f400802808006550031b080020800f29029c2c80707a66f4005018f53c004c08ff34000c08006d3006564800608011a10b7db0801aa6f3dc00100801145007cec8012051fa80038080013902d7b8805e1e0d7400380807f63003dac810e080d37b0037408004080092b0a91b886ce0fa154000c08054550042dc80ca080009d08000a729a75100060b72dc00121fcbc0000e0be754002e,
  0x80029315d7f0801e15698c000ab9e500000203db44003c08f5ac004808039a70014ec83d608009a3009a9880ce09590c0004406ee4000808471b900032c802a0739c0004c0bc59803d408000a306b80081a20a764c001808004e10108cc804246e7f800740800cb50054e0801808f6d55000010802208000e959c85c802011f6cc000a161b68002407b570001e080085d005424802008048ef016b6480240cc134002a0802597001a68801602154c000208137e1003c688018402ed80178923fb800ce4317dc026a080153d2ff54883fc0800b3f8c5840803404abc8002a08004ff034a048006080006b1688b8805608002e302f53480223168d8006e0800a7b001fac800c01b454017e371da800440800e7d00f230801e0802263000ab4800c080663b0008ec800a080145909d3688012080142f034fbc8008080285d092dd48004080c5a100060c8032,
  0x78755c00102b9cbc02ae080233500eab0801c0800eb9008ce88020080dcf90011a8801208000f1080014b01865d0108080a1400302e895c001c4f599c000c56357400025d5f5000e208221e300018c80660ff5a00086549bd40030048a3c00b20801bd900339080182c4d20001a03d5a4001e7dde30001c0664380054084fc2500003080020848d43000044802808095bd000dbc80360800265094b908018080e1bf000a20802608395e100006480cc083cb1100016c806c08005b32aa2048082234de0013e01a1e402520800b15050d00840e0e3e440030068ed400e0d6936c0012080008903da20801208006a1005654807208001df022e888054080045d0523d080ea025d4400460805d4f002d90806c25c128002a192654001ac1d0b0000a073dc4000c0406140050080262701237c803c082caef00026c8036a164800018,
  0x801d69001854807e080258d001290806008032b70026708144117d6800923e59f403600810fd9003e0c80c40801e4d18b2448020080016f0e1c14806a481f38002a08527cf00003c805c0806a6700c584801208025b10194d8803408eec810000308066081d23f00096c80082af4c4012cbe33dc002e0804159008580803c28bf4800960803e410127ec80321c09d8005e939174012805513c043e098f900004090e8ef00001880d80800665095ce8803869c508005208157670000fc804207e060001e4f512c0048080364d03503480a89f3f3c00de080aee5003f48800c080047faaaed0804202520c00201b91e400041ed704001208300df0000c0800807607000ae646294003008427f10000bc80120801597001810806c080067900702880d80820c530016b8800408011a700204080c808003130768d080540341f8008220d24c00ba081f6cd0002708302,
  0xb22f4c004c7cbaa40068088834000c0800fa30f11bc802850e59c007a08008e10186e081540a28b802fa2ef6ec02b808000e9080017500f99d006608003b901129881aa0802f05097a64802c080202706a1d4803c0830af90001fc80300803299029324801c026c34002a08005e70056b8803ed32f74008808017a50df2cc800208011f501c5e8800c090d681000010801e08008f90020b4803c035644005a08000fb080022302a0b90088625c9800140800233008a108066080405d0029cc803c22112c001c08033c1066a2c80668ffd18004e081378d0011ac8014080cf7d0013fc809008004693fb84c802e080094f0adbc880a4d018a000e41b537800280800cc700511880260816655000ca48054080cd4900025c801208092ad005c30801e08349cf0002448048080085d00225481d467c1a4001e0f35c000700800313016ce08020080025f033ce0800a082ec6f0008dc80369ae4e0000208046d300094c8058,
  0x3a49a800b80800af3147978818c0800ab533b640802444c6b8001e080001d113eec803608097b10088b0802408301d5000168822a08019cf002ac481969f1a28000243192c004e139228001201cec40006081085f0043788006067cb400480885b2300001c802808046a900f774801e08001fd00ae90805008015d7007e108156b7e09c028ebfcbb8002a080011b080033501fb950046080667d0054d8809e0806011003db4803c1ab7b4005e0800eef0583c8801208004250043bc80180812c8f00261c80180800bc3001e6c810808000594a1f8480c60522d800480804025029b68831405c080000c0919a8001612d95c0026080cb65004190804e0803983048044801208052150109d080100fa1100078100006d26616080420800b2900b52c802608139910002b0801603f444001e9031980008048938004808003d700b7988090080017f080032905102900281db158001e080063d0877a4811c,
  0xb4f1c002a0cc2f800420800bcf84dce48126071998001c080002b081090800630930c004a604f7000060c654401f6080022d0800239027949008a080004f0d5c24816a0a7f30000408006231ea03880b4080899500354080bc080c4d300038881ea03978c01f20908d000669c2cc4001e08001d3020808803e08001150684ec803009bca4002a08222e90000f88054a907f00040172bf000064d1a44001a0393b000a608208a30005dc80908955b4006008000c5080013d0b043d002c024afc040c080007102b1c4800212d99000060889d7f00007c802a08001d30479f0801c0800f5b0ce5388038345028003008387950000888042083a8a300009480e8081782100012c80da0a16200096080005902f12c818a08071d100036081ac091a9cb000028807001cf38000808043a9029c4880540c1c90007c080142f05deb8801e080010104020c8018147aa40002,
  0x8017e905fb74805a6b1dc80038368eb800308667c800a208117910000dc8016080061f0a97288060cc2fe800560815e45000434802408976a500008c808e0800727002478804e0800083096ce480b60a34b0005a06b9d401846488f400fc03b7b4010a0803acd0720e88502080358d019a6480840802a55000714800208009f7004408800608302f9000064806c080059f02d41c802825aa9c000c081727f0000b480cc06d64400ba08021f100ea608050080102b0026c08036080080f00554c80060f1658004e90f874002808035b70009fc805008034e1001174800603d990007216ad7c00cc080320907258480a00317ac03a89bb14c02b40a92a400e401a72c0072089034d0000b080120805873025684802808016c3076df480020805b800b20863f070000b48008498dfc0004080042704647c805a604d28000608041e702a99c8024d377240044,
  0x800dc7059270803c080004710f80880302b65880054080a3af000170800a080033d1c32b4801408007cd00a7ec801008083d50133448032080002f08004c1073cd100129a2f8c043c0d254c0114604a1c000e09582070000108012a445fc00160802ac501b2a08024c6370800680800f470019e8802409b20000544467e80052080006704a88c80249d7394000e101e30006008002091bc650803c08000a708001bb037529004622e8f40020d9622c001e3f6f70017e1233cc00da878c20000a2b97040008119cfc00f012e56c000408138a700060c801a0805701015c20803408216410000a88020080329f0105f883600595180312080f80b00569c801003c8ac0044208c54005e0275d000622fc024003a0800a57648438802a0801271066d8c8050ad97ec00700800a3903d74c800612bce8018808000890ac4688058a55658007e,
  0x80298708bf508018080003d080018509c0010048080388f018330805408000bf104bc8801a09a90c0052080028d022c50818eda06ec05b80800e9b3e295481c24008e00150625340001208039fb000764806608034d30136f080460802605000a14800e1bb6c8004c0852ec50000f0800c08009c75cfda8802a1aced400242318c400020792280024080095f00491080222f08a4002a0d76280036080cf610037d48072082036b0009a8806601a2a4004e0800bb7006b40801a08411c0016080031d005fa0806c0800d0101456880540805fb300e5e0806e75c08c00066565e80040080553d00649880b4024e70001e080015d08001cf04cf5d004e5f02f8040e08003132162ac80fc080023b43874482dc0800409274134802a081a737000108802c083ee970002c0801804eb30002a02ee94005408020fb001d8c80363a0088003406b04000620e8b8c006c080394d000e9c802a,
  0x800199d250f8802808000d310fa58800c0804417023940806207211c0052256f08002408063430002d0803e08549410000a48064179e74000235e5380004080048b012cc0801e08001fd007e24805424aa1c0032080f635005198803c022000001606cdec003c0802f41001f44804e0802c590066c0806c0bb878031408007eb004f4082320801039003da4804e080149f001440800e0da8fc00242120d4001e279d60003608009a90dd884802e0808c6f000678803e01f4b4014808003b35ea37c803602c220003c08007d3003e288002033304007e08ae917000028801c1f2510033e08003b90d7a3480162d15180036a5eb5c000e08000b5081700800c080732b001298800c0a37f830000108016081213f0000cc8042080033b062ca0807208009ef00e46c801e02910000320815f53000284805a080045508da88802e09144d900003c803208ca40f000028802a080a69100598c8052,
  0x8004b1002fcc8066120fa0001e0805cc9001064802401a14400120803805012a18804c0801d63027ae080080800b3f03c1d08046082aa6f00042c809212ab200016080332b000a8c805a08001b12e7e80800261eddc006ad920480074a813c0015a95633402820829c53000108859608079670002ec804608013810024308026603754003c3d7c3c001808036e9000af48064080141b000b64803008003d101e6e4803c0800a8b009c84806c080010f00d944800862fefc004608077a70039d8800c03f75000cc127ea800080801837076538802a0800d3d6e4c1c8042122870001e08002c50bf57c80a20955cd70000108030080019101abd0803a08101330030b4800208015bb0058488012106f0c0016082f0590007f8818e0806a7b00154c8226084deeb0002a0806602c40c00320c85f0003c080f17b0059d880b40803605069af0803c0891bf7000028823a59b83402a004b02c001e,
  0x80004908000533ef1a9001a0800c0b0023e48022080038b02b4408056080d315000124808a081f5c10000808030084ee0000c0800061080069d041099000c4c7330002208092570007d480480800409010c5c80140803143000884803a080023b0217808042080045d0b1bf480502610640018d7d57400160800f0b05af00834a147fac035e919170013a0800359005fe4802a0db038001cd9a97000060802a9d0008048068176fcc007023afb4008401ac04007ebe3230007a0904a6500001480f472fbf4002c90034c001808162550004dc800a08000ef017e38803c080006708001a34b1b01000205906c006408197bd001584800e080013308005cf00cdb9000c08018a700140080180806fb5006eb080b8062a600090207540032c0800a8b07053880b4080480b000580824099250000dc3fe328019e08001cf022d6480ae080005908004090e74b10036080a7950002f480021550c0007c084b8290001f8800e,
  0x84e76700003c800c0c5a840146080166f026de881724bfbdc030208061b50005e0802a08002bd12a5d48028d6d454000c0801bef0032ac800c0800053080048b0334a5003c06fef4006007c3bc000e0805083000e98801201fb04015411157c02060801b3706022080582de430004818e8e0001808000299211b080320801f85003acc804008000bf080052f02129500060800f43004bc0800e1a4644006a081634300237080440800a31026ba8802a086859d0001848006080003d080015b1dfa3900480a1b9ef00000880e801cd580266265b4403220c3e88000c08005574549208044087c5e50000c8800c08004c10128c0802e080002918fe1c804208004810037e080b0080006d050780801e0791bc000408030670741cc80083aa31400600823fd10000d48016080004905ab40808608020890035bc80a008043bd00527482e20800089080033b030e1103540800a99001db880c6080028d0103a481e6022a70001a03a0b40022,
  0x15d85400380800b99002abc809a08000ef080050b01bf7900500802bf3001e0880601e1e28005a080035b00634c801608a720300004880080802db30368f88048080009517d988801c0802ce30089d0801208039410004a4801e0805c4b0083d0800e0800a7500af7c807608006df2134c88044081ac95001ca080f619153400a608025cd00160881347402400004080227f004f08804e0800d8501467c800c0800191290604804803f8dc0026080234503f8388082080844f014a6c819803c12c0062099b8b10000108142080023900a79481d6080181d166480801672a92c00961b3f48013803463800561652ec014a08000d309ecc880340d1e500038080037100412080220800dc701394480201216340024080030100931c8028080093500ad34800e0803469003cb881a41caf6001da09dcfc00423ee268006a080006d04f77c80140295cc0054085077300014c800a7644f000123dbe340030,
  0x800f0735fa74800a08002ef2619a880b00809d9f008548801808704b9000088800a082296d0003e480060a4bc801b0379518012847d05800100805d55005bf881d40803e8704848080aa0800191590f8c800a72cca80050080051b0b333880b20ad91c01f80827617000084805008029bf0072d480540800a9f001dd4800c08038d5000e9c800a0800dab0a09b080260447ec002808007d303ae0c80c20800b5d0c2ad0801608000e505790c8060080c1370096b480ae080014b0b869880500abc08018c08002dd08002e7006d1101742576d80186c0305c00e4080c49d0006a4812008a7ec100001c802e18fbe8006c03a9200062080010f2863c48118080028d7b4bfc804a4917c800e247e1040008080277f00086c801e39f6f8002e1da0b4004223b06800129866940084080211300279c801498cd1c0052082c3470000908042080148d006fb4805a082457b000108866e1053040028,
  0x31644005c2163bc01862fb59801920822df500038c803a02b7a0006e0810957002134810268f080004613515c0072035fd00050098cdc7000010801602105400d20898e0007808001a3081810808a03054c009c02ecec003e9d839800300800dbd109be8808208009e30125c4804236e400001e080127d30855c80244c3c2c0012086df6d000138809c08000e901e2a08036080013d08003c7038ed500fc08164f5000d5c805c0807b0100581c803408000a3bd8214802653761000120802bfd00346c801601ce00006003294000321e1a8c01000816a95001aac810208023a7022398827208077e90004cc81da0807beb018940814806fdb0004805f7600098080043f17aa90806a080033702f5bc80aa02dc58004e080328d001184802208194890002b880841ea560012208003f501911480a609f6f0000e080d427004ffc80040803491000b648038,
  0x10000610b433c800c080fdb70003548038b095dc00401428240006081410d0000f0801e0803b89000834800201aed000240803d2d065db8813c03a1d0002408005d50f2aa880020216140082180000bc236a08008202ab0003a03167400920800049053c188058080091d0049f880380810d1b0011c881500443780114080cbdd0025d080760e781c003e080064900e85883f608006d302c71c803c08021411414f482162fc198002a1acf5c00520800cb90292e0805a08018f5000bdc8042080044f0100c880420a8d5c000608024d70020588014ab4eb00040083b50001e0801849000cfc8012080119b002a90805c08001cd02c97880240801a890019f0809a081267100033c801e080201101092080900803259002100814c0802b4b007dc8800c42cd10001c080024b00bbf8803c0801bbf000960815c0806b2d0005e8801408006ad3c7c40803415d8a80026080d62d00120480060490000022,
  0x538ac8003c4c6b40000631a6bc001c080047f02f31c801208005c9370b18802c6f9880003c051488000a0800641008574804e080050900e8c8807a0aa8b4007802dbb40012080006108000a3042791003c0271b801361961ac053008019790f6f7c80180807e6b00baec802e136c800084432ca80056080102b0060ac81380ec0540292080134f01429880487937b8003e051f5c001e08765530000d0803a08000bf08001330e76e5000e10d02000100c8640009007dca0000e02e33c004c08af121000024800608000df01446080140800d8b0200a880482e3a6800640acc20015608046270114e480142e373c035a080366d003f68800a19cc14003208009f5012be0804e0801d3500094c801c024f9c001e081111700219080200a069000582233200066080012508001f301bfe503e0020bb4002e2ab298003208004439f15c481a8,
  0x801c4b00c9a8800c0815ac30000f0801e08062e900e934803608009a9003a0880ea04d4b400060801a3f0009788018080431f009d38806608008e9012084877008844670000f480220800f0b0057d8802c0805ea5003bf080c602b55c001608016970012d880060807c370139ec80b408029870d3fd4803808043400962ab1c8000608048e5001aa48028082044d0001a4803e5edc300016080510d0112a480c66764b800381f602800040800d2d02a960800808016f907d5f0800c08002f90575488016548d540018080bf7100180c801e0369600098080011b019af0805208b7cfb0000548014080029301267c8016080d8cd0001f880260b275c001608004eb48618082ca08086a7013974820c4deafc01d2080009508000dfd0eb1100ae080f82d0029648026083f3af0000c8805201e9e4034804869c001206c750002c080551b000338801808058df031838802e07f11c000e6dc93000360a9ea40006,
  0x8004ff0115988014846bf0004008000430529b080ba0800e9b001ecc804402f3ec00280800007206fc480980801087001664802408002ab0800925006cad01ba10e558009e572eac007c067d64011c080273700584c808408b5cc9000064808e0803445000b28802608005272c9ffc801e088cc00046080183502574c800c08007370657cc80023f7ee8003c04a12000423919e4005808021c7003aa480200800e5700cbd480940800dc71440b483c60fdc38004a41ff84001008010fd00243c8086080033702223880280759a8009008000e50ce9e8855a080e92d000214807e025e98000a082330b000f0c802008001b1097edc801809709c000a080007108000970f9001000e939544000c0806e15001054800a0816ec1002aa8806208024d7005dbc804208034910016f0805ea0e804003c0802c3900066c803209d149d000008811e0660cc00a4069dcc00062db5d8001e08e5140022,
  0x80033d021d4080de6b439400d0036e34010e0800a813b9868808c300110001608009f5001a4c805a06e13000380801d3900b5a0803c080c7d5000218806a02490c003808131950031c481da7d88b002620820357000084801838217c000e0802d4d0041208066080109101c2a48006081c46f0002a880040800295981180801a0801085001e14803401d3f400202f4dac01260801607003058843c058320003c0802f41096228804e0800175017cdcc02c21973c00040800b23415a04803c080207d01524c800c0800119090024801408064750006f4801c2b740c00aa08d4c9300006882500801525029928815e080007f0800239097f05018a073ea80024c3a9b0004a081f2cb0010648012080006708000bf262fb900ac08006ad0039608030081199900060080200819a1b0016c0806002d500007c13c6980026020d04001c080028d08002950445d500329354e001180801a171b6750802a080096b05cb748372,
  0x8001cf03f858801e0800a634c80fc804824bae4003610cb3000080801c3308bcc0804eba9eec0112085e0002d607d6f40102080115907d610803e080a70f001ff4801c08069e300c324805a08192bb001de88056577964007e0418c0004e0803ae5000d2480360209d80010040608003ebdd10c008a82f44801141346e0023e03f5c4000204646000467c9aac004a17b94000368bb09400160294780020080044f9057e8801c05aa5000260802da900063482028a5d6001b808046330088d0824408097eb0035b880f008021dd01b40880440801cb5023500801c0487f800060800ce3005bd48038080127100aeec800a1599d80032c5d6a4005820a564026608021970079e880ee08002ef08e224800218d0d8001c0855c0000808006df01a5f0802806c5a000208bd8a000b408180d7000ed8803c,
  0x86b4df0000588016080016164014c80d80800fad01df4c8066080025902a870802001a9b000422010340112aad46802240801cc9001c4080d85505d002fa06aaa401da421078000a02346c004a718b4000160801ea100524480182268b400141e097c00a8080097701dc24802e080bd0d00039080480815091000f00801e080181d010a7c800c227afc001e0c0ab000a2082b50100005480067add200008aa101000b8085d9c5000060801a080319f06da0c80040812ac70025d4809c0801147002844802a01b828006808042b500c488815c0290f000ba117c640004080cc430001ec803e070bc8031208011d10080d480220804e9b003630804e080006504e3b480061cc8a800b069d918002e080006708000c11a11d5021c04c91401ac29ec040036dde150001e08047cb002b9480640800f0b003f9c8026036740000c09af180010,
  0x80023b0a1ca0809c0800827022a88800c08016070086d080120205bc00320800fbb1c1fd8801c0800097075c908066352f8c002a0800377080052700405100445ebed800160998bdb00000c8020080290300a55c803c08000591191d481fe052a48007e09abdc028c0808785006bf4809c46de2c03260819063000170807e1a0284010208015250d0c3080dc0a02d8000c08000fbc72360800208019a30a151c803c8c9c3c000c0806f2f018af480c4068484001e080142f0038b8801e08064c1011ae48026080064d00cb00802a080317f01b724801e22e4d000162d8814004e08000c708003c706d6c900180803a15000738809c0803f3b000b40804e0801bf712a86c827241114001f808cfb00106080305b001af4802608022b70029388016080188f02bd0480e410000df178d34800202918000220cd59c0026080015b4688f0800a0812adb0002c48096080c659005b5080304d8050003e081429f0001ac801e,
  0x80b2490003fc80320800e5d046258805208001cf1ba14c8008909a34009a0810993000ab0803008005cb0047d0804e1d13fc005a0ef10000080801aab00293080041ddb58007a050c54006c1d69bc00281fcc44003808186950002cc80c008006fb002a1c81e001a05400d00808bd901404c803c063dec00600469d4002415e244000e42c0e00420026b6000640809ded000ac8801208022090ebee48014036e6c00160b1c60001208074ab000e1c80369c27900006080003b0a932c802a2db310004e080576d003e348020087dac00123a3fd00096196d140072080040706cbe0817203902402420803b21001b5880460800101015a2c80260801079002960800a080103900276c803c78c8f4011c08e61f100001c82b80615ec0064081c2400feb7c9680088068478001403ba7000105312100078,
  0x183874002e638d7800625fa034000608002bd282838802209576c0074081b4250003f4804208004bd0049e8803a0802a55004fbc801a02a98000281be0d000500804de10005908040082cee700015080c01059f0004e0c96cc001a451fc00028270030006ca0b49800560a483c00660801bd700bae0810c08008ef00334885d6080014b0173c4c18c08002410112d480020800ef90332c08016080001fb6931c800c0800e8f00777c80683385e4002acaa828002208004e1018e4c8080080f36700011c802444894c00361875a0000a1a40fc002a08009430d4958800608007d3001cd480264ae360002408b568001e50830c013c08006b901e294805029d9340012080061102fae0802a3914e401900800053080013d05fdfd00e0088fac100001c830015271c032a080011b0267b8802e55d2440036090e100038080013300bc608052,
  0x84502f00005880cc0800b03003d70801608001e706351c801a080119b2878f0801e32e31c00d00802b97000edc801a080038b00862080120802e5b000a9c80c40894f4b000054800c080233302826c810e080001308001914308010098080b27b003a30817abaf4dc040e08011a100304081265f19d40198080a06100026c801c31c23c003608010af0042608008089b4f5000050800a08065fb0203648008080380b000b0c801008000970efdb481580223cc004808002510800355008a35000456ed4c0036ba1338003e08265d5000cbc802208032b70045788024071bb00008122480001028062000262bb6ac00520249900038080042d91eb0080040800a850018488030080263b00bf8880300800097030048801202f9dc009602e7580072080461301766480d2100004909522082240801d41006c988526539f0400480c5814000803775c004809c7fc004808033eb005a4c803a1b4ab8004a,
  0x805d6d00c168809c02a0300032080016f01421c801e0f113000040d8a0800125e3e6c003e0802dc70007b880120782a4002408004554b703c80640fe94c0042080b6830008d0806e0801ff30082f483b201a31000c6968094003eccd9b8001c08043bd025950804a1324cc002e080008326a4e080500f6ec001740803aa9004358802a080823100893c803c03323c01560802627015f20801c08000fb0cd4b8803c056a30001e10457400f008001610448448026081c0910006b88040080040902f17880180800d7908c8f880020800337369494800a0807781005a008012080e7dd00474c80180803f4100dfec80b003ac7c0024084cd030001348042080022d012e8080e48bb1e803d00f0678029408026c3005c708086261a54009a08001c110f6b0803e08146650000ec806a0b5860000c0a3848003208001a516aad4800c175234004698fac0002c,
  0x80028d00ab4480280803761017c1c8050083575b0003dc802211e5a8000e080230300178c801eb70190002a080092315e0cc80b208050fb0027a8802aa70a9c001224852000840800e27035dd880683ec0a8004008017bf01810880140800ad936e120826a03640c005216d65800780808f650075188014153ef00084540d1801ea049d34026a04986000141689b800c620397400700a8d8c006e5536d00010081e6fd0001b080a2080008b04185c806e0808900028082d74f0001e080120801591000c248074175a6c0028080157d008fdc80366c98b8001408010fd0050b08060110450003a0800ceb2e304480f22886c8009c576b60000c0803bf50033e880a001cde802720a3c0400a6022b48018c080138100348080023275d4009408069010003fc805a926ee000d208001bb71576481e808000b304dbb481d2,
  0x8006fd0039008110097be0001008005d5203dc0800e080046301760c804c0471e40026295e40004008005d10303c08012082827d0000b4805ac00be80012994e0c00fe077e88003a01c7640032081853b000b9080580800af30072c0805c09569f700002880700800f070ab6d880200896a801c01cc12800620800191012034810c0dceb402a0081f8fd000f3c823c08015d7034b2c826a5c4400001c08015c50066d880560ac81c008808002bd971c4c804436361c00361fc02800161a6ed40036047e80002408014bd0077b8803036ba18006008001f7bd4b78801a0b8f6400040800c5b0076bc80200c4d240016128b5000c60802a8b00d1c4800c080005302fcdc8110066244006008017c9038824808a08dcb801b00800de5003c28849c080133719e9c080720801aa70129248014080918500a2d4802e13ed6800f003b538000e,
  0x3531c011cae7034046608001bb008f58819a543e840018082d6c100046c803cd02a54002a0823101000a28800a0800a3d0015cc804e0805bf30004f8804a08023c50136f48046080078d041e98805a080247f0a16c4802408121a500212480600801e4f0195cc800e080065300548080480e6a50001e0f03ac01f80c883ad00000480b2080035f004fe08020080313903d96080cc92256800180809f8f008798801c15d1a00012080946300b54480180800c2f1ab17c804208536350000d8802408002d708b80080060801aad112074800209e8100034089e4c70000a8802c0800883002bf081120804bdd008d0c802a0803b9f0049388096148884004434700c0204582a24028e0800d011807a080640807033006468800c0806c5501d70080540800239017448800608001850f0024801854078c00ba08000e902317880060801ec102531480540800fad390414800808190610000ac80d002bd7c006c02b1dc0036,
  0x12c29400620801efd03323080069f12ec001834928c00220800083080041b064ad100240803085001038818616ca34001408039250088c480100ccbc400360ae8b8000c3dc110002c080107902eaf8803c0800407004300801c080110b17e668801408030fd00b2a0803008000ad08003fb08e1c1003a0b0ed4005c080061f02696c8030cadac401ce431cc802ec088237b0000c0802a0800b99806484805a0800455007c38807a080555b0360d4808a080136d00bdb0824c08001c908002ab019fb9019e02ca340012080a55300d408800408001cd02c8b080a43b3048002e0800a7505ef8c80069dc380000c05e428000c8ab130001e357fe4001808025810215dc801a374570003608ddc9900004c8004100001f3ff90c807a02ff3800400e73a8006802766801d208000a7080010d390f25001e1f53a800320d47ac00841df984000a08002f94c52e880b4080102b0258f080ea,
  0x588e940276080232900105080020807f310019b480180801c4f04b7dc801218c5c8000c080083f002b0080d201be140010080169306ccb48018031044001226fb98009218604c016c2b0f8c00140282ec001e080438d000428806c08006fb00a550802a079474007e6c8260002408034d306f0f884c008136270036d880080b7526900000880220806c59001f8c801a0800fa71e6cd080540f4b68009c026cb0007c1000047a081c88014078890002e08121b7000504807824fb7c010a03c950008801e5a000b4080040700403880de0800fbb00801c804e0c9ea00026080370300be348084081460f00161c8012080293f000ba880a0080050b08007e10039d9004a081f4710017448066633c680064645600005668009c00540835c83000134801e08008414e3650801008002e7086d308054080050300be9880ec114a90026208004a9006504820a080006108000fb040ae902e2,
  0x80019108b0b080682e3ea001501b1480038e081717700102c80e01902ac000409d9fa100000c80140a27fc001809bb84006a02b7d000ba08000bf01860c803c0805a0d00135c8006080041b0066a8802a96f72c003c0801c27004a04805a080170f11cd788188bcbf28005808b461f000018802401ca100090a6f4d0001e0804dcf00a2fc802a1f0ec00008602e10001c0251e8014c080adff00076080a23fc98c00244eeecc000c08d3b8b00002c80104e336c00f276dc9801ce08004d507e63480f0080028300ac048190676d040024080006d020e14801a036fe0000645e49400224873b000320804369005a2c802e0f753000bc7ad30802020844fe700006c81740804a870131ac80cc080bcff00033c8002080046318bf5080180af720005e08004691bbe74809c025434000e0f0d1000ac08002ab22f7b8804e,
  0x8008dd1319a0817008057a9004c4080a208005030111f4800a0803a79000498806c08260f50000f08018ad7ae000540800419009078803808014a100cae8804e0a1ad4005811088c001ecea540007a30517c009422877401d608a4df100002880400801543001a2880e00646d8006a9661d4000608034e102131880120429fc00f208021730045b0804608007c308e9a480080805419023bb480ac0800923c267e480d20801b6b03c52880a411dd30041808000a313464080320d6bd4005a05ec7800160e9f4c006e080004906a1e0804208047a5004c0480040a5984001845b31c011401a12400080734cc007e0848cb9000470806a0801b5500d2cc810a08005f3027358815c08010f1028f90800401e3a8009c0800133080014b13f8910038080080f003d608010a4ed40002609a4ffd00001c80064e50c8007c01cbf0001e294c0c0054080d321000174804e,
  0x10e9c0006804ac3000040800a8508e5788062094f70700001480700800a6707a844807a4b463000ba0825feb00006481c60800e9501965080063b856c006e08000bf040e988160055008006e0800d8d287a0486060802777046940801008005db00c1208008080023b1d4b30800a026244002c080107902ab3c803c080615501948c8058080cfb5002db4803e0f4b80001008000a3701b208068080015b00ab70804c067c68000611145c001808003d702109c8002080014b02fc3880120228dc000c08038e300c5e48036346f100090080181d0ee130806a08002950204248096080003d08000530a21b1002c08073f301851880040811651000210808a7dcf1c0090080a5c1009474803802ecfc00d212234800365446b401a40bed3c03a008005c9303d8c803c093086100000c80d2a81668010a0a615c015008016e1003dac801045513c000844713c00340cdf140066,
  0x80082100986c802801bc9c00021bfe4800820807e6b00a5fc8074083b7170000d483f6080033b08004a900c521012a053a0c005a0805a8502c358800e0801b83003824801e0812a4f003800803a0800841016ac48020080114527857c802208046e5036528803603795c00240bba4c003606b2980096083cc250004d4812c08012290011ac828a080d0210031908010084f6bb000210800e067784003008001cd019f64802208095890057908086080044304508c804c080276b0a3b0c80426b27b801041516c000d20800ceb34592c805ad243a802620800da30c97d4806c130a3400060800a99003540803c084266d000108802402aa80002c7dee38008a083c5db00016c800a4a1600002008030b900d04080060803517000794804ea36058002e095dfc001a36c15800360803f6700197c802208006b900b80880140d7830002a0800161014014c01c0802a0100d1dc80aa0993500088,
  0x8079c9015154807c103374000e080096b45a7c880600780b800700803379008fe8886a10bcfc00d20230700012080fd550004bc802674432000182342300018870f800040080015b4917008044117998000c4d16a0002e08079390059948108080771d0008f48008084f7ff000064800c08000a31db48c800a347388000c0810e07000360800808129d3002050802408042610008f880102563f800380800727008278805408053f3000e50805e08002cf1cadfc8068084775500041c801e08006ad11657880240803263000e0081f802059000880802e33023d00841608020e7011dec820408006237ae6e481ce080f21b000130804611037c006008100f10001448020359d8c001c1bac5c002408046a9003b64801a080067f3f52f0800c510cb80034080194900141080124768bc0030080044f02c40c8090020afc003281f65800b82a6e28004808088f3000438806e,
  0x3430001180809743001b30852a05fc0c00a208c7b8005e08003fd1135a4800c0803d3f00083480120e9c40011413243800440800551123610802a083756d0000448004080729b0009cc801808fb8c00020800a6f3559008028080015d68a1b0803c0409f8001e080023308002f904467d006c08961c0002082060b00026080240801f67007cd8804e083131300089c804241771800d20cb52400760800445180eb8800c01d910000880ef0000520802c8107b294806c0801f9d002a9c800c0806c2b00929480ce08009f7024c70801203130c06ae0800e1d0850f080cc08286c10002d8814231bc3c00060807255000e88804a08002d7041704804eb6bb28005a2a325c000a0801f91001470803008000713347d08036080010700fbc4802c0852d7b00007480040debdc008a080d55f0006908048083c7b1000060808a01da24000e87b8f00012555124000c0801bd904498c803c,
  0x12d338002c027af0007c082a58002c0391000016081d0f300018c8012b8e8100062404d0400a8484db40016080144504029080620800dc90ad6e4801601ba80006c08f6e8003801b0e8007c069cc000141080c8002807e678000e1e37e400580803a4b0003fc8014080028d054f4c803a0800425003720800c1d6e38057c08fc6c700003082160800b5721a1648132084072f0000c0800808003a1007870801002f4f0006e0800a6700168480180800af3004954803c080bc41005af481740834e290000448010b64b1c00260a2126d00000880240aa71000040805c1d003288800603009c0038049124003020dc14003c29878c000c5b3c7c002a080060d11fd58801c2e2b100012074b74000e08089db0009d0801e08083290014fc802a08022b703cca080d2080052901e8ec800a04204800421137e40032,
  0xaec6401d40800de7110534810e178de000a891dc50001c0800083080017b02c0e900062120c40036280fe0000205aeec00528aa938000207ef74005e080446f001a88800c4df3a0001208003cb0840248036080089b0d329080440803413011f08803c080083f02f710800a080b27b001e3c805452a5a400aa08081df00a6c0812a4c8d2c00aa0831aa500005884907c594800020806f4d000cc48166080023302eab8800c08001b1188430805c084a417000298803a08000ef08003ad0580a5008017cf3c003c6a381c001608003e532ebc080260ec9b4005a08002b3005b408072609a3400400e4a8c0002066788001c080014b4cd520804208010a500153c8038080a82b00088480120827eef000268807010b37803560800049080047f03680d00ba05d18800780802c17032a28810e01c0340040080178d006bc480ba01c18800300807a4b00a7b880966ca644002a,
  0x81eb5f0000cc80f808008150fc01c81d40802e1f0007248060080886100a4848028a89834004e08006bb5cea58802601b38c000a08006f7039be8800e0818f9d0025b4800a165708009e7992ac002e0801ba7004c50812208009d90042ac8010590bec0078080016f0141248036067b300024137b380008082eac50001d88006ba1f3c001608168d9000f0080020801b910013948082551c5800503cd73801cc08003cb0090c0828a09a1d4009408000e903591c84220809b93003f40800426f178002013eb48002e24abe40030080154100afa48056080280d003d70801c080f653006438805a01bdd400302b7dfc0086d89f580040023e98000209f1b400583f57540042080085915b280805601e8d40018080169700b7f480282c637c004a08003550982408022080051500bfac80f8080210d06a5a4818a081c98d0001388248080170f006f588222,
  0x8000bfa0e5ac80021ee7c8001c08004d5016b30807e055d64001a080121d0075208082552084000e080962f002000806a0322ec000608001c90800281032fa1003208013f300e2f4803a0419e8000208010a50012d4801c080b46b009684800c05beb400cc2d89c4007e0800a3d2cf2e0809e0800a75032f2c800a0802e1901263080a4080058f00a408814224876c000e080038f02c8888004080010106af20804e08003fb00830480180801997082d1c80180615b4002a08007512e12b080140f6ce801cc080021d0375f083324879dc01fe08002391a8610800c0802c230248d8801208040a9001a248036458798001008819910000a880200666980084098fe0007008000b315954080c608379cd0003e480061415880084a2cf600030025d40001803c090009808221450001a080d6080204d149bec800c0a404c003e0805c4b0006a08046910824035c050b4c0190,
  0x8008a5124108801c0803d9d000ba080a808051f5005cd0804808000832a54008062080340f000fdc801808375e500041c80220801de1116298800c1f67100036081d197000114805a090d5000600803b450011d080500f09b0001c601ab8002008ad1230000288016078b640032211148002a180cdc05d6083fbe100042883540805a29001b808012080e257006f14802a0800e3b20fe18802a16861c00160804831001cf8801e33a944003203597800600808ed3000988801e40a86c001cac8714008408020ab001374804a05bbe8000418dd70001822d160003c0e2cc8005a080009d02f604800c3b6fc4007208010690020b88078080014b1ab7b8801a150c64006a08000c76930c08030887b20002a0800c8908352c80540800d21022d4c801e080018d051bb8803c08003b97d18d0801e08062a50060fc811ca6a384016e0800925004ea084b6084819100035c8034,
  0x8ad2c006c0487bc001402824c004612f9c0000608000f108c81480420800e7d439950811002d0d0000a0802ba900066c861a0370a800422792b4002208000171008008032036b74001c08073f300036c800c0803c6501241480548f661c00380805903011cfc806a0311a0001e77d2c4001210830000244e9048003633d0a4007e04d1f0000e04705c002a310ba00046080010f215dcc801464696400360809c650040c08022083ea5b000174806608007f7005190805408005ab077b388030048a98000ca421100108100f80002008003b90125c080341dc9e800aa0824fbb0004b4801c08013670463d4801e044bb0009808010fd0dcc6083000a6360002a086a4cb00007484743f7c9c009c080056501091c8052080013d803a1880480800097080032901b0490030081fd03000078802a08014cb00114c8012080018d0b18a080a4,
  0x897a39000054816208011d70519a8801e0807d1d003e4c80740dbdc400725f2d6000220805dfd023ea480260800e9b0145f0820208017f5001f44817c083b97b00025480900438ac002e66fe58001408001af076fd0803c082b2b3000c68806008025cf0012988058080127d003b28805a080071f004ecc802008000bf08001bb0231a500346392c403200805f47006f3480e2c52e1800142db6c000de03262c0046080926b00ccd880bc0808a7900aa80801e0e9f2c0010028fec00060f65b8000c0800355aba500801414b31802f8061158006645af1400144631cc0004078c54000c558174003e99eed8003a0388740054080122901709480ec65723c01c2046be0008a07beb400d20801ecb00204880cc08008e14c2970803008000a3085f70800a4c0a04002c08000e508000fb6009ed000a0802405003c308036312624009c0b652c0060,
  0x814afb0005dc801e080028d12165080440801475294038801e04fc2400ac080078d00245480360800cf10233b880420805227010374802604560800c002b1d8008208000df0800185058d05002a0803a6d05d54081e60803bd701536c801801ce9c00060808003001878803208035bd0018448064196efc0020082905d000154806c083b5fd00032c805e08009eb28fd8880c8080177721f0f882b80815593000ef880ac2752e0001408ddd8005e83daa400320843123000098809649e07c004e0b7650000a0800b9b003864806608016db1a82f08056080014b08005fb01dac50040186c9c00260805c870037b8800a080042d065a6c803208110f5000e80810e0cbd740288251e6c007808005cb9c744480040802af10006b48036080934300093080480800d2b5447a0803c08001f700a2a880120db6840078080017b00c384801808010af14400c80300801079001c5c80186f612c006008007570c35648030396eac0024,
  0x895bc003008002a50165248024044c04006008165650013ec8072080094d00c180803c080165504df288024080006515fcc0c00e0800a8b585fdc80221f46a00002269a44005e180000d080002563fc61006e0608bc00281306a4000603a458004808c297d00004880925c57bc000a0800cb3866d60821806a0f000cc0b0048001036763801d40801d8700303084ee06526c00060800095155d3880400800067022bd8801a08017ff0728448028080100f1b051c8012080042d005400803e080582b003cdc801215abe00054080f937000448805a06b3bc001c08007ed005c1c803c0667ec0054080047f0131048032080f751000ff8803a0a5aa400a8082fc4b0003fc802a082e9000120800287103e0c80e00800653086fe4811403ef44047e0801da70014288048b8b048009e05da84004e051bc0002408002ef017438802e0802a1301971c804e0800dfd005880802a,
  0xd5e3c028e080092f25c3f0810e091d10700001c809008002b309f2bc800a080006b080020b065641001a05840c00de08001252066b080760a719c002a0805d310130b0801e0803d7b00047480180498fc001e14eb1800120802a2f01569c8042bffac0001e0801b7f18dee4805c08020a100a6f4803c06269c005e022ab80006080cec900012c802a085b26d00028880600802b69003cd88048a63998003624669c00420800dc70012488032081bfa10000dc821a0fdaa0005608047e1014174806c086df403ea08042970005388036080172300560c802810d73c00de665a300012080013711d3cc800e51989000160808f2d0013a480302c3a54001e2b7f880044361f0000dc087ca8006625778400744153b400de0dc7f8005a0ef72c02ee080b2fd00737880460802ec3000a8c8030945bac002402ccac000e01ca680016,
  0x125d0000240802f7d006378808446b630007a08000c508001c902482d003008016551b22048046100001308000bf798ab1400c08025b1008028804208480401b008058bd012b4c80620804be50030b08036080871f00626c8042080404500152080243c8cd80022080059300b13c80f208005c94aaa1080340800119092538836c0b145000d49a17f8005e0b5884004a028ef8007c0d1580001402bf5800e808002390974e8807408013930a1860803608114df004cc48018080013700ea14803608350a50000f88070080046322e64880120681e40066a7e4e8001e08004ff019f2c802408091bd0001a4803e08005cf2578e88034080050b025c20800e0a2fac000c0807faf0003d480660802f7501666080ca74bbe4003208039fb00461880062847a40040080402500234c8038022e34000c080011904b97c80165d8058002c08053870042b080480803199002bc0800a08001c12a11c482002a2d5c00c0,
  0x8bc74d000060806208014bd0ff76c8058080023b0800529006d8d006608002a1006360802a079e540048080079d17ef2c803c0c318c00320801bbf00646080104a4fc0001e08090fd00083480440824b810000ec8046060d500074538c18001c080d12d0013508098080076100586088140801d1b0018a8802a08028ed0083c4800636e2c8003c0802353047220808a0800b7b016974802c08a0cb500002c8006081bf91000358800c08656930000508004080092f0321488014080808f004460801c06fc1800961174ec00480800fd3009804801a080b58d0005c88040080146f00e14880325a0a34001c0b571c0062080652f00746880c00807d9f00042880ee16317c003e021d000190080009d08000d30663610020080042d08004cf004161001008003c70d458082060804a8f0438d48024033ac400640383ac0356057a4801ae0af074005a08036e30022688002add694000c08008690306ac8028081a5af0018b4801e,
  0x2ae0ec0058082993b00069c801a0800c9d0106488006470524000a712308004e0800f430a154480ce25b4700018a9b38001360c995402400802bf9001e6c833608069d3002238814a4232f400500810a83002f44803c08002e3013d44807054a6a4007a09c42ff0000088006a4cfcc001e08000e30800295033221005e04655400120805453000a8080de0fc804001a158150005e08000e308003a1076cbd003cbf580c000608014e32eac708018080618b000660803201b14c006c0bf6995000004805208003df18cb40801a080132702687c80040806e4501a754804449b11c00067e7fd0000c203348002a0880293000094806a0807f5b0003908156205f44006808041bf000464804c08011a502097c800e080cd49005800801e080023b05305480064d98d8005a01dd9402c40808717000fc482b20447b802340800d7958883080060856b2700013c801809d874000a,
  0x816ec50000d4801808d02a100002c8016625d100074080092321a5e8803a08002d7014a548020347ccc019208044a500d55083705dd7d0009c08017cb0387d8800209313400360800071072f9880580801669160a8880240803e110008d08074319cd80018088c58002a0a058c003006839c002e08b1b4500004880f8080112d1516a881b00802b27031348802892a19800305d532800440800db70019008012080b8550001fc806a0807d3f0094f8810a08015911b9e8c8036066bf800220800347067dc4810801e5c4025408088430008cc82be0ed17000160f4c8c007e24cd980054080061101ca40803208000610544b4808e3d0740003208044c9000a5481e40251dc0038080443f04d62c8010080001716065c8032062b60001e08019810010cc800408001858ca054807403b54c004e062d28001008001fd1db638806825e2680070059718000e,
  0x80172310f540801e080097721299c8016077c58001401aad00082081f6c00080815d93000244800a04c06800300567d800380801c1900119880b85dfc1801c208047170013d48150080056508005cb00716501da08004070052b0803805b000008208018d90028d4809c01e474005a080246b0008708014a4c6080018a9725800124691e40030026e6c00780802a6b01d86c8096080152500f3e8803004f4a8001606534c0044083f28900025c802208000a702de4080780800d870050d08140080224b020b30844e2a93e400c8c3da7400240800bb75d217c801804ba04003c0804193002f7480426c1e70000a086690100003c8014080033b03e24c803a08002c5080036d00c901003e0b11ac002208001b7011040801a0294140082080028d034e1880ea082ecb700005481320800949015db081ceb7bae4000c0801b250898ec803c0e7f6c00060805c330022388026,
  0x1f5c00054bf9748003c08009250b96a08092080062300444480160869a510000f0803c08001d308001df021e59001408002e303e17080580800313016b00800606465c006004365c0054080062f0027cc8038080058f0a6054805459bf4c014a0805419003ce08042080cf550002bc8046176790031a08cddc00b24c0b18038042ff08009008009490261c88034174c900044b1a02800300800151030f9880484119380012080465d000794800405322c00124c6ae80012080042d00362480261b74c8004608019310036fc805408004fd002ebc80bc04a9fc00ac15a404003c08001b750250c80206d4e9c003608012af00c430804c07cd28006808029470101d881c80801bef000808811e0800313006cfc81220800cb5006ce880a2082f9650008a480b2080069d026d9080a40a175b5000008826208008532d19bc81f408006850023248022048e88003208bd91300002c802a,
  0x800191159cbc801850e544004629f0700074bdd8c8005e080026b0192b4839802500400401e21e4001e08212ab000a208002081153900017c8064080035b07c1dc807808d66c01e008004c744118c80cc081b5650004d480ba082dfa3000258800e08011390fe8b480a84a40dc002433581c00840568c4004e043840000a080009d080049d028f7500200ba07c0070080032902c964809c0803e0500597c800e08068d70004e8801008889070000a8803c0be3e0003801afb0003608044bd02149c8144af574c000cdcedfc03fc0809faf0033bc804c0811fff00030c80500803edb003584804e0eb378007264eddc008a0804a390168a08054034478001c0b190000120bc5d400020828dff00008880a808003a102762880d00366d800d20b68a400025146400046080010700efc48086080166f002498801008260cb000078803608006a10d85dc80ae,
  0x1d2510028c080563901615882a208077a700dd0c80ba95f6600046086ea4000e08002ab557d08807008000b308007ed0173b9003008000a708003df018f190056759cbc0036bd3860009c020b1800a608007cf0950c4807208015c101fc38801a08001f321f2b480700800eef08835c805012964c004208002cf1e314080460a31aa500000c809c02910c006205e6a800f614f7d40004056dfc000c11a00c00060800a99027f6080088eebb0014226b3bc0014080052912d9dc8148bc874c002c0801c09002824808e1000071cd4be081400a376002020be02c01ee08008bf06938081a201f914000e1afba0003a08005950e9664803c05ba4c00480828c130003cc805a18f7b000740810b950006b88066dadbcc005a081c6ed0007e880e40802e3f03bec080120d6c6c004c08008f5006444815c3bd36c0020152a8c012a097fa410000188026,
  0x80d4a50001e480340818a310000e4809208040a9047c208094168af8000c37c62000a80b11500084080035f4a9b388026d15c840036151630004602cbbc00260c744800340802d43000b70802610a11c0030631184004c1632fc01f40862b400d0080079f1ab5848164b08094002a080007108000c7cbc25900180800335174298805e7adb6405360804043024650801e0800e2100236c8082185cd0001208016b501449c801e08004cd0f69f0804a5c79ec001e080006145b02080280800e59001290801e45768c001e90a66800360800ab5004a048032171118002a0800137201e6c82ce080004903df088036d1dce400200b0074001c0802c87000c9c80780d3d1c0062082ba6f0005008012048d34000a08051d3024738803c11b5f0001808002e7bc00a0805c369328007e08005a7017b9c806608b61cd000020804608360430002048032,
  0x805093015360802c0806f7900888880820803f0b06357c801e06868800320800c9100122c80280815f3d0001748078080035b0b4fcc805402f07c013212ab480120081d9ff00067880801b8618009a068fdc01460f962802160363c401f80d1a14001008001e706ddc4801e080103f0083a080180800935641370801e080031300f51c8096aad7980024080015b2a9600809c06c31800120802bf3003e4c8074081f9bd0000c48064154fd400800354340034692ba400142e810c000602c308003c22c5e0004e02c6fc00060ae838001e70d764007e0800089080008b124301001808002bd00bf30800409f266b000018800c253d70001e08000836a30ec80260800cfb007e38800a08008dd003054811c2076a400660a5ad3100001082c40805cbd004c48812a08006a169e39481a63d205801960806c290027cc8036952cb0000c062b980026,
  0xb0f0d1000008800a08005fb117444802c06716c0052080082103bcb882c00800a85001f28807639ef4c009202d008004c1f0f50000e0800a57009cec8004866b740006087cc510000c0803c0e0c580078080004f46fcc88032023224001608011f500b658802a54cb0400200841dd300004c80041f3824001a0a7fd80046030204008c2d26cc04aa074080029403401800c40801f51102030803208055b700095c808a080e801000418802e080003508005d10678b5000672b610003c087f17b000108800608b5bc50000b4806629c6a00020d7b8e0006410ca5800300800b5d1ad5e8800c04ec6000360800f5b03c8f4800c080feb300021c8008080042702b10c80dc03345c00364ad348001403b8c0001208019b5119a04800406087c001208003e50111f08024080033b0442f8800c2ca51000660800dcd001944800608105e3000228800c,
  0x8001670273608038080085100e690801c0815a990011b8802a0800e2f012b94800e08014b100d4d8801808017a50027f8801e1b66f400700801c2700240c805468ea6400360800647062f2880e40803ee1000d20802a04146c0002097418006008000830300e880c601b434015a08005d1dc4a1880b01c635804720807cdb002f7c8002060b80003a2f48dc001497ede400220800067080017f055021001e18060c001a23f71000fc08001cd080032904418900281352b800780611e8001e080149903f2dc800c0802b4b001b54808a045150007208015432b7004816e60cb100054093244f0000188014084da970002008076080d2a3006684807e0800b030289f8800208002d700a424800a080001f08001c907f801002a0804b0d012b64803221030800580323e800441034300046080463300e3dc80142a8224001862510c0030082a665000104800c718f9c05a01271440066,
  0x7ec63800520a5db0100000c802473edd400fc4772dc006e08000df01137880900804b6d0003c8801c080223112342080140250b800480896b7d00003880224fcb84003cc1233c0084080079ddca6f4803287c80000b80800e750093f080741cf778013608000950bbe5481e8083e7ad0001b4802e022ad001b808839d1000160807201ca9c0070080041910145480e603ba10017a01bc3400401a5e840044057b0c0016080041b01c5d8803c0628b000a2080c02f001a4c80320822ce7000278804c19df70000c31d29800129fb244002662a9680168733ee80006023ffc007602c8e000120801edd0092048090254e5c006e4353400196080562f014c1c81ee5a1808037656241c00a4031f3c0046b16b5800088ec418003a1a98d4003603fb28003ccec7300018,
  0x1a074004004557c002a0ce58000300c64200032080ab9d00a4b4801603c6300128085aa31000140800a080115f05c9048108080010d0a25c4801408630e300011c80c408002950092f4800808004cf003d948142080018d092a18815e080025f080030103c53d003408220030000cc808c081d7cb0004dc81d2340bd800209a0088004e44f83c000602b0d003120805d650009ec80040800cf100c054805008015c506d8ac80be08017d50190f8809608015b500ac8c800e08160f7002980809c18bcc8001c08018df010350800c5d3d9800300295f80008080038b1d7a1880a016e2e8003252b41c001629cce800a85ad458002c08031030014b0835a2f6864002a080098f190b38803a0684240032080067f005770806a08001f38fcc04800e08088fd0001c081140efb1800ca08015c1002b5c814c080f38f00022c8012171ad8005203d22400660826ac70003d880b0,
  0x161560005a081643f0000ec804c080055700a08c800c0801fff00072c802608094970023f08022082d28700018c8008146b0c002407edac0046080cc89000888815e0d0d8400340800d6900684c80323a40800064019ed800260801505004b74800a111cd8006e08077c500811c807202e988003a8696c4010208001a30800277064ce1001a3cdc54000608001eb3c8a2080e8080002f2f3c70806208001fd0cc77c821608098410013a0802e0800b8d0125348188080048b008bcc80be0802359000eb880141e8b9000f007127000162b8a5c004ed47d38009201d05400ae0804f090005a882400b2288006408fa96100006080426cccfc00780800805005a6c805401b00c001813172400120800493096a50802601c1b40004083010f00008480240800cb300d44c808ca5ff94008208003b9008268814a08004b100306c80aa1549f0000c08010f30161988012,
  0x20b62000da0800493005e9c806c32455c0034080016101f02c809008093c7011784801e08001255a6b708032038a8c002e0692d0003c08018e5003e58808408003b9a53db08044054718055e0801d890778b4800a08009a900235882ea08002a165b7ec800a235b90006646c074008a0800337a10c70804808007d3009ea080325f234c002a080cbd7000658802e0567fc005c08008050915bc800c0804c73009724804e49bbe0008405aa580022c4cd940036080003b08000e31b9dc9000608011fb002e5c80200800bf50075448004023e8c0018030774002a08001fd1a22f08002083f2830000448016080017b024060808a0528e4000c30b03400b00800371005bf4801804b7f400d60800ffb024858809058f9c8007a45fbe4000a0800175015d508042081b149000a1480180801807008d0c816e0801d53092040873407c7a80004022350000608013f90095648032,
  0x59db4009208027370018708060080079d03b77085760800f5304601c806c1bc9ac00346e13cc003c080017f09498c8002083664f0003688028089fe1d00001880420801d4b04914c80123975f001bc080146b00637881d608080410001dc803a48fcd8001801a3b800064103340096d51a1000d2a187f4002006c22c0006080863f015b0080823d7b2c0018088976b0000e480020969b800240800a750386808018093939900001081440a2162d00000882d00819d210004a881e408366dd0004e0804e0d5174000c0a5f22f00000c80421750380038bc51f801320852dc02b60800fa7013638801a0800ec350b5a48016093bb8000808002656af2e880360805d6d001154803c0457940028136524005a1183500018c146a00048609a50004801a4c0000813b7300054307148004004a7d8001a08023c5001d5c803a,
  0x8006410e77b4802208000e50764408086080052f023dbc80820805323000b1081b88257c0002e13854c004a09db4e300001080940582780080020df8006a09b78400ce2c99f801f8080019922f3b882e00800cfb09d008814408111a3000300803ca4f7d8001208095b90017f4800643a448009202b294000683c408000c0807807001670800c0801e89008c388036080132d001d8480280fc9fc001e086400004a371864004e080017f03bab0801209137cd00001c8082080e507000108801474de8000c43d18380018661b48014c080092f03359080fa06183c02a208001eb00a298804005a3a80114080025f576270806c08096fb009738807425ec50003602acbc008a08008dd03151081a806d8c00114080050b19c0f880200805903002138800c08016330014c08040080119b004bc0803e080387d0042a4801c01e4440056080d7a70005e08076,
  0x800e5d027bd0807e08005298f970c803217b57000760802f75005c4c800608f459d0000488024080019926eef0802634432c00420267e0000c02e29800400810a4b001128802c039910007001b5d000680f0c400004080d957000eb880661dc43c015608af6570000c081b0080754d000660815e4b67dc011e08023c5001f68814c08466e10000d081aa21234400ca08008290117d880aa0cea2c002a0801bef00be408030080006108002a105cc6100282f4810002a080006736570c809e0803a5b006680803c4ad9b8006cb4cd900004080c3a7000d68802408e020006e3a99b40072c87a6000f60861ba900002c80ac1280f4001811c154004436af0c003a08356f90000f0804e0805b7900b2a48192080cd93000870808aab6144027608016f715c0f0815608027c50edd8c8008080161b0012ec802a08003ad01022080120806a070064e4805e1f1700003e,
  0x691308003018ae78001a01af8c002404370c003a02d3d800fc789b4000380800191080019904b9b1000a557e2c002a0802327027ca8803ebc460400240805387025bac801e0826a170002a8800402b4a0005001fac0014a0800fe900764c81b60d7840021c6d65b8024c089e353000050810c0933dab00001880a43352f0004e02fecc0004160974002c08001b1cba9c480c408018710462b48032032b2800100800833034d28801208083a7002bbc802008893c0028080001308001e7455665000214d9b0005208002cf080042500d17d00060800049080004f3cee210018080043f0043b08074087e0b5000028801c52b6f0012e083797b0003ac80521894500024080135700f9a880540806a7b0110a08278771430000602a5bc004608002b3010068801e08004273f09e4803c21bed4013415c8fc00ae0e67a003e408028310009b880527aa9cc0012,
  0x800581014dc88010083cd2b000168800e24855400b84ecad4008c08260530000c483c41d8cd400620808bfd000398801e0743ec0046100002b08000490d8271001408032c902046880341b4980008a40bbf400140f422c000a143d9000a2062dfc002006a97c0006088fcdd0000a08016080360700381c803e08001b10286e8807c2a6300002417a468002402c3d0005a0803635005424803060446400a20800397007788804a09402d9000034804e080103d000f0881e65138cc0018048d040232419c88006c2eed50005a023ebc0030080159102655c806e0803f3d0107c0820a08002832db1c4804c03af2c00ae03b6b802280806bdb002e0880b423220000500805171000860803a33b0f4001e080d265000b70800c0a2768002c08010a30155c0804217f18c00600801625029d7480122b7c6800ac08043ed008e8081bc,
  0x85e4470001d0814408072a300ec38803a080094f75347480540800167d1a39c8032080132d006548801c0801237046a10800c0810e8f0019f88222080003b080023909a3450014404494004e0b66b000722b138400b2026868006203256c002208000a3020a008020080289f056d4080b24c46dc00966b0eb00092028d44009c08f5cc022c080152b00a9ec81040804ded001b448094080064da5ef3480fc089d38100003c804805a2dc00a20814345000a80806202b9b400288f8d1c011608009ef57e2c0805a08011c50435bc801e08018710072b0805205903400c61f8f6000b408010bb1c2348802c080c4f7007a608006041384002a586f00002e08001cd36726c802c080109d01b4dc801e09fc21f00001081aa080265900a3cc80f6a9d830020ea7a33c004e080008b5570e8802408005bf00a6b080c28702b4007e03cc100024080044300b9c8801c22e0300074,
  0x6f838000415501000180801fe1010f20806608000493ed65485de58083800fc291aa001e677e0fc003c0c5c7400300809f7d0002b4805e0801697027e40800c08006490391c880320818e6f00118c801c09b69a700000c800c7b2e2c00180d65cc002adb9ed000262124dc001630a188002a4a073c00208ae57c0064b34e3400540800fa1017e7480660bb4b800960801dd710ef3c8008085853d00002c800a0911a91000018805c18000070800065b185a140d608004e100a0d4801e080397902146880f6398e74001e08001390b93708044ca7d6800480c5cd8011249cddc002c08225ad0009a480be029d00016a09b5dc003604d5c00004126b88008c08082330002e0805a4ca4d40090080013d022fb48136075ba0012e081106b00124c80d60804723000768833e08018f500286c80340803feb005e74802a1093e00038,
  0x810111000f1480cc0800d79001a6c81fe0800dcd0028a88544080060d4e59a080620802581002e7c80660802a0102c8f08016082d4e10000848006080010d08001611034e9004e06c414001aaddd1800420800107026f0c80300801835001574805208e440001809ad10000e0801b47010dbc801846fed4004e086d61b00002880b20800fd3022d04802a08003ad1b05d080180813c790000c080a40b4038002e57e7e4004e08013d5027480807a0801d750b49bc804053d06c002a08000bf08000df082a2900f2088cacb00011c809c08021c7000aac8726105bb0000c01aba80022abea9c003208c72050000708010080bb0003c0e53080026080e17700020c80042759640020080023b08007730070350076080254f001f9880240803f65051a50801828110000320353ec002e081799f00024080060843fd9000084801408035bd0018f480c4080156b318d8c803208040610154a080a00221a000020c2d9a50000048102,
  0x9463cf00001c805208011a100493880120efc9400a80801e4d1adf9c800c08039e50605348042063f780006080a459001c14806c764acc0012080062f02607080980800dbd012d00801008012cd14d1e0806e82c334000616f9d80006080007109cf7c805891d1fc003608000a308ea708020310450006c0800b4704b0b8801c08008cb065b80803608009350020f4804421429400d20800dd30031e8801c0800e715b4730806808013670024a0802e08001cd03645c824608005a72e8f788132135b4c03c00800a2100539481da0796e0007897f9b00006080037301d814801e2a7a28001808002b3016ba880021bb50400240804ab10217b4801208041f90023f880241a6d4000240805dc10012e88016080002508003cb1e087d4002080008903ee78802843f608003808087c7000d488028080319f09f2b8803e561d04000c0804a6b0170ec801801a674001e31bdd800720804087003544806c,
  0x813c15000a44814004afb400a22e45a000a20c0446b00000480061088b000160801933175e6c80507dc044004002d714006c31a2ec0042080131928ba3880420800e4b009864805a0802d8900a8f080440492580010080033701bc78807e08037d50269ac80260802e1f001880801e0802cdb0038d48058080015d17118c80300e4e7c0212080f4df00095081620588bc02dc84e5ac00720a72a2b000010812c080298300330880f0080d2110023a880223b9d3c006608020ed020598803808006470053988004087c1cb00015080380808e510011808052080129702d93c8044080775d0041b4803a08004fd087420802a080023300fa1480140808e790003ac805e0808b2101159880060803db505b20c8078080387100189c8012bb045800980310d800e80c66a80050228218002e1334c401c4a820b4066a05cbb0008c04ded800481bd29800180f8c380036,
  0x8db1c0084320fac00201e6fc4005a280e500030080065b019010801c08001c1027b28801208023b10154d480720d23300030080011903ac5080aa08004ff02abfc800c2239e4004e039b48000cd94d5001ea08092cb003c54804408000ad1b8f3c80340efa0c005cc33c34001802ef4c007e0800119125e788022080142f00a89c857ea938f80198080017f00c9e8804602a984001e080010f038550806e08000bf055cc4802e082520d0008b880380982a800360801e2b00205c803491628400123cd290000c080c365001068806c558e40002c080567100389880700a360801287b60380004153ff00008080006d08001370e0121001691a12400920800a8b2ff3f0805208030290053c4805608003cb8e810080060483f4006a068a6000bc084a257000178829a0800623004124831c237bac00020800679025a78803c08068d10002c0802e,
  0x81eeb10000a8800234fe0400ac7fc194001224835800626b22ec0034aa481c00bc0abb0c00d6080b6ef000228801208d7d400502c6b5400640ea11402d89a0dec00880801855006c9c803816754c00b20803491003108824008001610140b8807408010fd1039c08028440250004a0bbb15100000480460855eaf000030807e3ed744002c0803ec500082c8028c3f234002c02836c0084082bac9000064801c0a9a6400203c9394000c08000ef01103c8066100006d024a3080280800a39007e60808c080100f003dd880be08069d300435c817c5584f4002e116688003c08000490b1e40805a080008307685481d408767f3000024839e080d7150007488076086d02700014481980a116c000c03e39400080803f91003304802a66e7b00030080021d10d0b0800c08013ff11d268802a7d983c00d808025310006f480120534100052,
  0x5f9da80086081f8910002a4804c0806a7500e844800c5c7bc40002067ce8002408000c70cad008004080033500568880960802543002de48078afc524004e08040f90039c08026080098faa4fec800a298560000c03751800420b226c001a029170001e3bacbc005a080b56f000920801c0802029010578803e0b6254004c0373d400540227dc001808eac4001408207d10000bc80340e6eec00080800493039dc480a00bafe4059c080283103c98c80f6080026b03b8588022030b9400424a9d9000081538e0007c0814ac10003d88066123bdc011c105b5400c0162de4009a0819507000210802408132d90002588078080018d01d9e8800c7adc60004408001cd6d70688048ad6f180016d9116c002c01fb8c001e080125f011de8800a058a94004222ca10003638955c0018180fe4007e,
  0x80094f01d738812608008bf04affc81bc08003e50140ec81f20801b2f1158a081560803f0b000764812c080446f002c3c801008b662d000054800204779800340eeb90001e24873c004208039b3046b30805a080451301ade480200803c530009ec80d008001eb035e14802a101d7800260d2bb40022a1ee7800080801a8901a978803a0362dc0018080050302fc64804e080011901df88801408007610b7520812420ffb802ae14236c005e996000004208071950093248038080102b00185c80360800ab52d5de08006080154101af5c800a0807a0f005880801e088435b00006c80720800a7f0040e0803c01e558003e0806c7d00c9048106080c72d001920800c08006c5006f48809c08022f703057080140802ce10005c8808a03d934002a080489b039080801c02446800200800bf502efb8802225c94400aa08049e7011330809008001bb053a1087aa022cf40078080177b066184800a08001370271c88078,
  0x291900132080011501fe54800808052eb03869c80780f2e6c000a0802f0b0086e88026080232f009164805a0800089081538801c9de480004a080033d1bc5fc80b40f9dfc001c08057af00bff4801408cd4cf00001480128b6400002e08001c10d8954801a26e3f0004e080560b0002fc8016080201d0065b880620818ead0011d48022083616d00012080740810a8f0000f8801e080018500c604811a080018d1f75488064080eb090007808020080047f9bf24080fa0807e9100026482467dae400008300fb00282085e3e10001248418080006d03ab0c800c08001a3196a6480180802c4100294c805a0804c0d01ff808018080737f0014d0801a0800ed1041cb4804614c070007a0a93e4006c08005cb00c7cc8016201228002631ed4c00220801609001cc8802008051b90136a8801008053150004388018027558007408006f10b1850801e0420f400760802ec1048a68800e49789c016e0784900114,
  0x80cca3003e9c80420828015000770802a08003f13b338c80040810f190002c4800829c61400280791f400060802dc5004098803c082a10001a08013f30046848018055cfc005e19f350005a0803c0d01f3d480500bcbcc0046186450001e08007790199d4810a080085f0311c081b0080f9a300226084800828c070002e080c67fba0c001612c4c8000c08027b3045990804208219eb000a8c800c0801ea1007fec80502007bc00460802fdb03b6e88050081188d0044f881502402d8001804487800160801b83000a2c8014080036d006a84800608001f70790b8800408002e3080046300c091004e01b624002a0800af1048000802608001c1191b6480160800d8506265880ba0821deb0008ac804e75f228010e02c69400182df774008a0800287c9f1f8800e0582ac005eb1b4c0003608000c108003370173650006080050b2756e8809c0805921009e1081a40800ab5002fb8803c54b3100450,
  0x287e14002a5d97980024080e78900555080020894bb900004c8046080135d0086a0804e04860c012e08035ef002df88184080035f117ba0805a08004430d767c805402fa54001a080474b00a69080220804253014afc808002e6f4008408250390000bc806a113eb0005a080b70d0005dc806c080e2ff000444801e082fcb10002b8811a3605c4012e0393f80186080051500895c80a00800f6b044664807e0801c1301e810800c0800a3905bab88012080036d080043f00bd6d002a04998000c27c83c400186537ac002808009ad0354fc8038752a5c002408001af0085ac8018141d7c00580801a7d03696c80260801741002cd880220accd4030830ee5402b008011690027b481fe055e180140080031d00d05880e8082c24b000078804408013f900b330804808001a30bc98080541de5880058051228003c0f9ed00020206990003a08011a7002a9c800c0805d5b02b1f48008,
  0x800191020ab8809660c614015c3a2e2400c00801b2503bddc803c0800773107654803a08036ad0177788036080296907a5ec80540eefa400722f2e90005601d7ac006002e03c001c3846b400240800a1f00f6fc81bcb2aae40258082a94015c101bd4002c17ccfc009408003fd119f3480c60e3d78004a02c3b400780ba8abb00000481c21f1f5000d80803d37000640800c080217300a8588094080013d080022d034f81003c08cb267000078800e469924001008006cd013d948098080307907be8480120ca828004e080e593000284802e181f80005408115e70020b8800e0800fb50028ac801008000c5904cec80ae350c400002c1c13c00a0522e4c02ea080374503f1d882a60800419a04b5480401f371c00140800a850289b4801e080f121003e78801c0801cb70201c0802c0240e800403572280042080030103bb5c80084a741c0064,
  0x29df8003608e534005e080ce15004e008032080011b017a4c8028087f63d00015c80600803b7b00896480020807597002918800a2740d400720800115013a7080721d60ac009608051a1000a80803808006c500aa3080220859c75000084801a08082f100036880401b89280024086e67500003080a8080001d08000ef8296810008507c10001804e7c00030080629f0011e0801208001cd0129bc805804e38400ae080289f002eb080b40802ccb02af188348080006b080008b289f99008404b570028e081d8690000e4805c850304015408001c9080026901746d003c08003130097a480020822ffd000098804c0800191036c60806e080d40500103c800616a34800c417ecb000023b44f4007e0800685255c50803444d798000208001150129c4800c0800e87006104807c08002ab01e0848020595c7c003a08003b30cfd808014031378001e4ae9f400060ff470006c08006b90071f8800c0b632002c4,
  0x7e7f800de080022d080025105d625003005ff04003c0aa3c4001408180bb000af48018086bf2d000034802a080170f1c2fb880e4064e40028c0802e3701f3688018082a1550000d881500810e1d000108801222acc40020080042d00736c8078a0fb340076080f7d300046880320336f400120801b05130f10800c053e78000c0803901016be0809408001b15e8438803c08002e700b4c0806208001b701e794802a507118001e62252c00060904701000020808e06aeb401e2080076d5f290082b008110bd0027608084060c7801160800581167b3c804608064c9007da0814c0801349002108801008019db0078a8801a08004c73539d4801c08000d302519480121fee88001e08020ff004d9480080800c610bb4fc802a080049d07c358810c49206000020573dc00540d937c00402d5694001a08002f5067a80801806433001f008ae2c300009081d008251db00103081b010000ef023d708324,
  0x800301102c38802801c2d800600800fad0060a880120a09b1f00000c800225f1b000464eebec003008000ad62838c8002723e8000763a344c006008008bf741edc802a81b28000a20800a7f002f4c8170080cdf70002bc82d409b22c011c143ddc00362a48d0003c0715b8001c03fde00012083204700009c809608027170b0cd0805405fe68015c0800043074e50803c082c9ad00007882b40800b931dc330802e080004f60b4b48048087e08900003c800e0800b8900f548803c0802a5f004a508006080020b080024b00aab500220800137034b00802c08003e502bac8802217a1d400140801aad06823c800a080018507e348822401a0e0009a0a0d2f500000c803c08015cd2127b480ec08063770057948112028e1800c2080084100464c80460869df30000488006331f74001208000e3017508800808035d502843880180813c910000e8800402ed70004a02efac01781a754c02b2,
  0x8066d10090cc803201a5c000361f7f9c000c08053630002cc8046080123100747080320804d2900187c802208006fb8ff6e88018080463d000e58802401bcf0002a0232bc000ecc81e0002205e62c006637d0700050080071f002d50822605948402a2080006d1791a081f8742f10002408063710005688022cac674006001a394026c03ea34006c080bd19000aac80781a335c005a33b690000a0803745007e6c804203a038005401d190002a36ad4c003c08000b306603c8006108678000c086f7c7000120805a6fc75c001a09231800480436e800820800fe921251480f208000a70800167056241035e088d16d000024805008007ed00326c801008183b900030c808003f5e4001808009a3005d1480100b883c007408277e100010c80040297b4002c20824c006a0800779004bd880f208052610007e4828e8abde80018,
  0x3fb404004208018eb001658801c01bdb0004202f34c006e01ed1000d808007ed00de80810607b864006c06ca5c0320152f5c002a08011a7002488800a076bfc00080802285090f74803a20ac30006801ad20005227633c004e03b520001e080293f003c5480a20afb600074035908011808012bf0074b8805a0830bf900021c828408023090062a48006080017f03700080181fa11000541da878004624ebd4000e074d8000b44a1f6800ac080011b03f540803c08003b915a9988038080026500da48804008007270ab2b88038080033b04bed880820836fe90006cc80620544a0001e2d137c002817f24400cc04083c008029930c0160080d943006b4c86e608021e9007ff0807c080337904fdb880620213040030b7418c0022080169f203d90802408029d5042c78802408001b102568080aa276d940004,
  0x80048b1efba48034028bb4009e09b230001c084ff31000048803208002e7067e2c800c08005fb003d54801e081456f001180800409064800240803703003930804e1cbf3c00060881ed7000048801a0314fc001832e474007808041f90007c4803c03043401c61b0bd00006080090513b6fc800e242a88003c08018b300313083a86ee04000f0081736b001ba0801c08035c3000df8800808002dd011fa880220801c55007e3c807806fbf4019427de4c01ce080013333b8a0804008010b1006f608024860178003c08183430001e08018080038b0235b080063909cc005008030cb02173c801c033cb400240847d5300006c80126001e000600848965000060801e080002b180b4c805008026d500f2748180125b340132080033d080050900fb2101680800581043f70801608001b1195a8c802a08001eb049b30801e312ffc002421597c0006080191b13158080ba0802e970771b480e0,
  0x800b65050c3480ea080013906efd080360810b7d000534801208001af074b808090408660004208001b70086c48050029d4c00f017e18401020aee68001608008c33abc5480020841a7100009880101ee1180002080015d0b6c748034080a5f7000d14800208148df002638801c0801acf000f608024094be6b000018803c2858a0000c0602e80054080092b219a20809608006850263c480c60800e1d63e74881fa080469d00a88c837c080220f0452f4808008f32d100004c80647a63ac003e082616b0001b880168514e4001e0cc3f000022aeb04006a081ba07000e88806608b7dc002008337f100004c804c417e0400320803ec9039e90801608165b50008dc80140362140042087f393000058806a08020e702dbdc801e03730800c6087f0db000054806e0879c2d0001a0845608002cf02e87c81c0080006d08bb3c803c1046f400680239cc01a2080083f144c48801e08001cf22268481ac,
  0x369b18000a179b14005a080abc500ce70801a671e0c001e08077ef001400803001bfa0002815ee50002a08065530237e480266f27d0001822798000120800295007f948078080b819005b54803a08044ad0007c880200a07f801060801d7b00caec8038039d0c0126080179b000ef081c2293b9c02080819aef0002048594120bc4000e01ac7800186e3ca8002e080152b0022a48038080042d0a279c80f42264f4001a0800649170200803c0800eb10b3b788004073080003208016f700d5748036080039701925080166c2dfc0030044c4c003802b3e4001c0d2c3c0020080435700158c8082080f043000408825408020c30014508084050ab800240aa540006008007cd80948083120809815000b5482a6080c9e3000ad0804628a634002c15a27c006a7c79880036086677f00009c800208019a30034b880422995dc0040,
  0xb63a000900801aff00aa408026080276d03493c800c01e3740018080f50b00047c80c40801aa7000c2480420806e890023a0801e03e5bc0002080016100cbe0800c10c978000603d324005a080ed410001b8805808000f114e518801e080d8250013bc83a8d092cc04040bf3b400d008007f7007a9480a808004a904962c806844bf54003008000bf0d3d2480fa816e10004808622a90001208002081afdd0005bc801e9fc520000608120d70009748048080b5fd00047c800c8322c4004e0803ad500a6d080067b9b3c003c6f496c0016081d7410005a08018080058128683080243baa3800662c33ac00ecdd73bc009a728430061e08000c512066c819208002e300a5f08002130a8c0048080766300200c8054080023b27b48c803c09c3bc01260803f91000970803a057bac003e9055c000240849add0000f88042080020b08b654800a080018d026b208014,
  0x219a580054080976f0001c0806c08016db001c188030080025f00624882620802bf9004e84800208000fb080013d35134100603575800006088602d00004480fa080003d235080805a080118d00455480ae0806f6500057080240a99680086087869b00016c84a80806f1f00c774804808105bb0019a48038080642b01315c805ea1cfd00074d1165800100800425080042d00433900185af0a8009c0800cf709fd2080d80800dd50510908014d534780072080146b19c574800a080078b0671d08026080625f0008148006080078d00779880420d7134000410a6dc003801bb440088252b64001208040f7003498805c14b6d000941924c80194080067f2a3bc0806c08000bf0d842881560adf3c03c00c4e5e3000004820e170e20003e080275f000adc801601b678003c080747b015300801e08013430028a480f00806b750038c48006080834100037880981932c8000c139db0004656808c0012,
  0x8fefb900002c801008037ab04425c803608019a300b10080120801faf00fa1480200828b7f0000bc804c3c35f4009c080aa5d000ad4802c08024af00065c8054aeac84003a0808d290054d88062081402f001b7c814a4ba40000f00890bd10000e0801e080152b0441d4800a080acf7000c90800c080138722dc88803c0800b513d02c080185c03d0009c77c92800c8142d78002aa895d4003a080a9310007808050080002b0e5f6080b20800481105d8c802a44e69800660801ad70a8f6c8048a870a4002ca47fd4008808000c115362480120a0d40000c2b93680036083f57b0000548072090a729000018803c08000c53879608066080051b2195c480f008516fb00026480722691f00014382928002a082763b0008d48090080132d0a7efc814808066eb01b4ec807e0c43980258080023900b5c8810e736bcc000c0800259070a1c80020800581127540800608377930000ac802e08d2280038,
  0x1a763c012e72781000ca080bb09000b94800844681c002808001f3034044802a0801feb009198810a087d9ef0000bc800a080048b0d0b00806807ef100016080003b08001c9282dbd017a060b70050a01f6ec002a08e7971000048801e2b9efc009c0803d790014dc801808011a10013a4801808000d3126f848020be34e4001208002a100f1d08084080015d019a78805a3125a4000c0801763001724808e080006b080057706ac8100060802c2f00567c801801e8c40006023208005c36de80002a0c4b6401ae080bb690026d0804408a14a300003880600b12a8000c080121d176c908084080008b0800119071789008abffe6400fc12a8140336a42510038a0867e770001548028080a60300adac801e0801f0d0a90b0802a08003470c741c80060a01d00054080130702bc98804e080006d02cb8c80122cc118006608008f503e724802a080c4f1007ab88042080155f24af1480068023680026,
  0x8f0d45000018800c085bf00096034464002c02e214001608000c108003550186010002667874006692b910006a0800edb010644806805f54c03d201c8880012092351500001480b210f320000c555ca8000e5ec924005a7b37d8001015b05800120801afb0118ec804a080a3e500dd60801c080207703937880260e7764006a1b3fd8004e04aebc001e0821c6d0003f08044642c3800b8080201b01b708801a0800b991ccb7c83d2766120008e589f44004e0801cb70031c8805408080ad00114080420800a6107c8fc800c3346a4003e7d09a8004c08047cb000390808408076b500a48883b0053558006a305fac000e10f4f80024086f4c900005080583a08c000ce08051cb00268c803008029ed00270480520248a0001a080034703661480280800d69221064800c05a1d400300804d950024cc800e1ed6a8005e,
  0x8005290d45bc8002603950008e01e96c006208007090061708016082b84006008169030005dc803e082f117000058831c38bd70000c352488000c2c34c000f208015bb0415f4807c1925c40014086e2810000d4806a080103f00724880c25a650c0022080006d08000d3057ea1023c080038f037318823e08077e1002a54802a080062b0024188030080147110da18807a019fdc009a0800f3113abb0801a476ddc00ae0211400006873c8c0028084d89f0000b4802616c5c80112038de4006c08000b504c374810e0802ee70106808062084460500016c807005e704000208348790001d8802a0878931000034805e0801115019b48810e080071f008dfc80200803f670006a4802a0a9af4d000008807808030370079d88012080035f2ce0fc80304f7dac004808000c10126ec803608000837b83f880f608000c5065194801c080047f0442748084080010702bc14811a08134d7000d0883bc0210d00004,
  0x80006b08001a30ae3b10004280b48000e08011d1002cbc80060800641103580803408003f1424c0880500810a41000208804888a87800300808159000cf880783759880046080040f2a303c800e080903700421080280801069003f608014082ee35000158804208001cf3e44dc803c0890e400a0065c3400720cdb78008001e7280046080363101d78480420803dab009a98803208004c7015cf4806002d7340036324f58001e3899cc007c0868287000054800cc040ec004a54b0080034080035f0278d08062072cdc017809c090100000c80ce23596000543a13680022086b12900008480d408c5cff00008c81c2cfe158021c0fb7700238080051b8f69a080a408076f1000508801008007db06d2a8803c3385800018029af0002601e35c00360ad64450000088078139238001c0806e9f0128d080240801a2116f7288066066fe4004e692c400066,
  0x9675e40032956348004e302c2400d608000c1023940800608006d31899fc808c080044905824c8018082f8d30000a480600b60240048080074f39506c800c08010af00ce3c80c4093f43500000c80cc080e37d004104844a08000ef111ed0801408a7083000028803001fe8800603c78b800300417e80024080521f000b60801e080c39500185c801802f4d4003003b27c0018080016702f4c480b80679a4025a08002ab2713c08018080599900193080220800b292b865480140816d39000124801608000c5134d1880080822f210001d8801e15bedc001008006b9216b04802c080152500188c801812296c0012080161501d1a08052090ff7300002480080801517051acc80222c8d58002c11f330001008000b51c9bf0806804a860002223898c01020801a510061f880b66876ec00340801273000e94808a086a9002460a5d48500000c83667635a8013e02e32c00b6,
  0xd60c4008213bc300014080a1c50001b8808a6c9e2401e40801d950008948096c0ae60026016c6a0000426a768001208357d900024c8060083bc6500009c80ae081350700010880260802e3302bb74801e1ee0b000fa2a64bc004ad92f58004e2c3d9400a0043f5c004804fbfc003808003f10db6148028122244016879d93401bc09e0bad00000c802c08049b50003dc801e080100f002840802e48bc4c000e08001cd01b638800c9ec05000542b8c5800421e36ec00360800e6b08ac3880780801d8900392880be08220690001448438080051500b424800608007c300b310803e08009432a8c3c80160801f491907288026d6f3dc006c439acc00280802d7100558c80080820d11000d6c80960352b8006008230d10009f88010080046309fc18802c13b92000b808063ef008af08032080011500efbc803c0806023005734800cd347940028,
  0xc056c00340290c4018e5f5ff001080801f990b6fe083e23b082c00e608903410000d0809a1df19c008c08fa3af000044824604fac8004c2189a000020802479000b8c801c138684005a08015671099b08014080066501b4b8801609415a100000c8024080139d0058a4800208d54ff000050805e0800907039534800e080abf5000ad880160341ac002aa66668008008000617d55c8802208016bd056754805a17e5c000240801d7d0e35f882f6082b1890000f4838a042c08023e0486cc00fe3ff400000a080016704632c8044080238f05eb8c80368a7b9800060803d6f001004801e21c370002208017e10ee83c800608002b33c9f60803c775d58006e021b9c003a47f3b8000c5b3380000843f0f0002808185e10015608072081e649000f24803840592c00040ab558300000c8174d285a4008c08630c500009480b208002a55938e08026,
  0x20001400dc0805b97000bdc83ae02625002160801517005a84802c2ac94c001e08024b500d5b080044777080012080042500d3a48014080045503f23c80780debfc000a0769f8004a0810aff0007fc809608001b1080049d01494900046a63b0000202013400644e960c0014080024b05b5a4800408004cd0102e4801433fcf40012636b78010608666eb00008486b6128650003c0ea908006c084bcaf0000a0801c0800851005fe8800e0862ba30000f48042080183717db3880060800b1504f16c804211e5b8003408008e100d830806c0804ded000d98805a0804799000564801e080004f080017b1a7e590012082190500014480480800fa1004ca48066080006b6d64b88012a894a4001808002d76ab5ac80b0080035905308480520378f000122c8b8400200c00c4003a03838800320d3504006608013270a3058801e774af400c40c6eac0074080080f013afc8024,
  0x1f6e6000ce49815400ca249a5000080802a8300d8a0800408012790ca728800808049ab003fe8807c08002c5080037102aab1001a08003e500eccc80520800e3500dc08803e080046378c1cc800610000590bfdb0809a01d6c400620801bc500c7e8806c03d5e0003c04c888005808285c10000a8807208026ef00384c807e080034721ac38808c050f80007c0801f0f0e5a58816a0323ec0628080023900f3fc802a081351d003bd08008657200001e0800a75002cec800a08001072c7630800c023cb8001e080597b009954803e0802e03086620806c0801d3f007ce880125442dc001e0801a870729e8805485790001ae03336c0090bbb90c002a08001c9080063d00eb510020080177700265080120805527005c6c800c08025070016fc804804f15c001208002a10b7100808a06ab9400462afc60012208054eb01c9e4807608493000d2080ffef0010ec803e15f1d000040801849000b2881b2,
  0xc68cb8001e0811d4d00266480600816a410008c480320c01580004b737e0008408000df0209588032c9c94c00187b1f0400420a0a80009607b3bc02d01d5814001c084e8530000cc80240827b29000d2c800c080005905d08480204867e4004208003e51e9098801602e20c001807db1400060771f00186081c8530000b4807a0411b0009c080595d0003c8802e08b29c90000248384080fd7b000dec81c8082ad1f00030c8014080015b0139348012661e280064819330000208000a7cbde3c808a09bd580010077d7800ae24e4b4001e3250200020080089b001ae080180800049327f70805a0a901c006c080178d003314804c02a894003e080028d009dd08160043d70000c08b0723000048802c08002a500ed208046c8b8b402183e0c0c004c40d5bc040e032df0008ccad998001e080096b031e8c805e,
  0x10bda4001401a78c00065ad618036a0801d7b04f28481760800509003d78803a747e94002a071580000808016d90598308046080007f028f148162080757700e460801408006d3003998802408003fd00b590812a083938f00075c801a01a21801ea0800b5d1886f4806038430c00020804919008bd0801c080107903abd880480907c7100001880b6081a85d000be4805408056230004fc8016913db801080808ba3000318813a0801dd70086448106080116f0425b8800201d864005a0f034001d8082451b000330802c08b82800480c23a800403f3fa8002c85bcd0001008012530068d0806008018b309b910801e0877a2300003c80360800ed5590f5880560324c4002808001f30c222c8036083d7f50002a0805008000b308000c70ceec1001c08028bb08bed88084080957500630080421c63bc00143a51c4008e654e28004e064974008c081b1c3000dac829408016bd02281c82aa,
  0x84535f0000bc804c4de644000e669370000a0583bc002408005810ffa1480120a3050000eab202400840806e9f002ce4808810b33c005c05689401982c890401da08057b500524084860bf1d400460b7be8001207d33400120b08e0001e2d1ddc000c08002cf0196a4800802e36400100808447001fd4804408005db0951f4802e021738001e08044d7010c8c800608094e70001b0804a0806ff7006b14800408006a303c86480960eb0f8006608000430422f481280803bd10025e48034080013d013cbc8038031e04000a01e8a00072080d9c001a15c6e800be0806c83001b0c800608000950bc94080689f2bf00054080244100302880600801efd11be3880ba89cb6c006a0800871004ec08096080cbd100099c8002080621d01d5d082500407d0009c0811f89002058803069817800a40244d00052086421d0000cc8018,
  0x801231036f588006042974001202c578001201dbdc0058025584003c08002e30be50c80020807e6b0022d8806c0ad230001e0812c2f000c4c800a1689c00036141384017a37f32000bc0800a8107844884840828dab00006080c80800ae700205080100ab2700030088cd73000090805c2208f800760800859004c448068080bf4d0007f480280800481061adc801e0802e37005a3081c20aaf70f00000c80141258940048082d533000344801e257248000608c09df000014804e01b8900006081063100217c814e08000df0188b8805a0801a7d001f44800e0800e5d1dc168803c0803571014e40800c08021490008088028d005780062801c8c002e0835a7700073880d847d6d8006201ab9c02c4183d6402920660180054080015d03eeb0806208009250019b4800a080010f49e1988012080072755fcec815008001cd03ad64801a01f22000360805c89001c648078,
  0x805197038800802437acf8001e08002ab0ee00c803c1cb1b4002a08000a7050dd0801208012cd042694802a08004ff14db78803ccd55c000760ddf7c00c827e5fc001201e5600048083e42f000050801808000bf052fa0807808006850035b0801e0bf5b0f0000048268072a74011c0b63fc00fa08020ff10c33880540f6030003e080799100b644804608065a50007f88050704a6800d608038e3003984807808c3577000054800e28c570000c088797f0000c88082080040f00b43c83500eed84000a17622000b00800029149e00c0224f3dc4001a8881b8001e7fd224004608004cd013bc080500800829669760802e0800755004c2c80140c0a1c001e0e4520000a0800e6b0031ec80142489d4008208001150100e0805008003fb01f18081cc157818000c0804be9000990805c034928011e138c24010811e23c016e06f4500044,
  0x804a4101ec00806006bdc0006c0805527005778801208000ad02d9248350080351d004354820e54e53800080816595000478803a044994000e08006f102396880100801c55158808803c100001f08000971feff100a8078900007e08448eb00009c80b013130c01a45d7ce4002808001150800455018f9d0032080172317c07880ac080002f0ff7b080020803b110054d48010d659fc003608021b30026408038022ab0003c0808edb0007588054080427d0220d08010080241702d2d0807a0800e35030e5c800a0800c5b002da8806c08214d30004b0801402a008005208199cf00014480f0d16bec020408070c3000c3c81ec0272f4003e0801e6d005e5880700809ce9003b58806007e2e800201040380016057a14000e4d5400008203d584021608086c5004410827608089570001d4801280fac00014080062f00e7b8801801e628007873b0080004026190000608006fd0488348032,
  0x8024d9016148802802302800da06922c03c00801dc5001c1c818c0801eef00120483a27f1a280022080109116f86c802a080386f000c3080120807c810134dc800604e8a0002c084d7b3000038802e08000b508001a51a3cad004e080011908004c10212d1008aca254c0012197688005a0864987000144800c1bb91c000e03e05000240800397008548801e080083f0b1f94803c080018500c83c802a0801307004a20808a0804c8d00b414803c09e76970000148022080890b00f9f08012080095f0305c4803ccdc9ec002a080024100b8e080360888cc0018081bb9500116480061e1de80036d26f9c000625ed8000200800815238340805e1f6f74001845fec4002a01c20000300804d9b0091e08048080377f000690801265ecec0032080076d00d4788066080156700d534802833a5cc0012030678004228bb7c0014080032b02f3ec8018a32af400fa080044391ee58803c,
  0x8711eb0000a8801408001cd009b608024080811d005a58800401b93000920a73e4011808005e7275dfc80240801723006bac800e0800d010019b88024391f90007285f58c001023ce44005029245c001c0931ba300000c800609ad77900001880140801a17067f4080660565f400360800b57098df8806a080415901fbe4805a08006a355aa008048080298f003db0806608043f902882481ca081543f00031082fa08459bf00037480040808951001df480a20edd500072686844003c09f39c03440675ac004608010bb364020801808003f5005250801808001a300ed00801a2163ec0004070d04000e07b9b8004c562d1000325785cc00660800641002c6080de08018e518e614801c0800e5701a43c80860cfe6000100fdd40003e08069df0059fc8010061a4c004a081278b00013080240ad1f80010947f58000ed2f8b4000408003a102f754809e,
  0x795b280260081bd7900066882b60801d41008484801408370d500005c80b408116e700068c82d408020fb00162c805002b11400a630862800680813d1d0001488022100001f086d5480060447d8000627d89c006c0802d43001ca480ba0806b87002c7080140803d37000538800c0812275000230802ad3276c001e084af41000040801641b0ec004a08000711a1980801e0803023002ce4800408000b504b504800608009771120508054084aea5000048805a14e92c00aa5f9f8000760808261003e94859608002f95f9d08806c0804627001bb080400800059033ff080aa08039ef068ce480460801f99001ad0817408000f108001512b0339001a080018d08003a101366500049198540008080b3270004cc80460800a3da03e9080489420600014080006b080015b059189006a08002330219e4802c23ce640018080092b00eecc8070080009708000ef14d0fd00320800527006068844208008c30155f4800e3c76a801980803611068908806c080002b0c43108214,
  0x3cd7800100803383019ed880720807361000204804208037070010e0802c2d2638005e6cc5ac00c20800175615ce8801c0800623020df0803c1353a8007a3546dc0012080085f058c008018080018508006d9009af1003ca76e280042080a6df00017c800c051f34007608082330103b080cc0854b800062f637c0018080010d080011b0eaedd003009adf0500000c80f61e1650012c080bd61004c08803e01fe1401560806b0f0043708136b0a3b4040822a8d4003808064f700652c8018084a97d00005c80102ac18c000c080c401000f24809e0800cb308f020803c08033eb000c58803a0e07b4001808155030001748008080d3c9007814803472776400144026d4012408007cd02d804804a3ec91800422cb8bc0024567aac007608000bf075330801e08005030552cc8024b6526c0018080082901080c8002522268001832c81800420828f790000648106,
  0xf3a8800540800265d949e0800a0800515980034801a22c05800fa0727740002113e60001e079bbc0048080a88f006f9480a608155fb000978801a0803497001a5c80101e326400320800cc70e137080040e6238028ac9119c00420800b8d983c308004bb1448000611f18400de08024b500f7e08002699be4007608001cd2d1170803808011f51cd8c084ec080016f3e684880a22a196c00120323800034080036d06d998803c08007ed002b20807218db3c003209e014900000880100800503a42068800c2017e00020106820004008003d70523e08006080452b00360c80805e048c001e081cfb500029880760807a9f000924802c0804d3300040c800408000530800761046075001e080f1b70002708054036318000cc1c83000a8080824300048081b00807d39000c6080f6080259d0637a480200800313009514802e08005770032e8810a08380ad00010c82b80823f590002bc8216,
  0x47cdc8003cd895c0000a0801e3d09dd948030b4ce64002614ff00018a080202700345c836c08000c701a7fc814a0ab18000cc320808001208edc4001408075910004e4800a080062b002a18806e15475c004833c35c00880800d8719c29c80504f624400160851cc70000c08014080f679000908807e080116f00971c8054317d2c003ca3597c000a080152913843880024bdf240012081ed730002c08052410afc001a08007c9005cf8803c08ca5000220800f4d004194802cc74edc004844654c002208000d308001c902520100260801a4d004e2c80c02ac1cc017206bbb0017603f7c404b40800de5004bcc80ba080ca25003f78805c0800833002d5080be080042d0605f48008080359b00223c800c0800f293a477480e80dadb4004e0808da7001a40800207a8ac001c0813f6d0003848012080285b000a20802036a060003c0846980030,
  0x8000950800199076ead00480255bc00700850923000054802a08006bb0203d0800608000ad02e4dc804a0818c970001108030081cdcb001850800c043d38002e09e46c0008a5aacc002a080042d5fbe28800c31d9c0000609b204000c17abec001808055b10065fc807844798c019e149cc0003caccfa800f654ba1c0030195fbc00940e3ea4001808018df0011048042080166f065d60801808001a50c5d30809e088d56500004c84fe10c138015658497400820804115011478801e48767400060801de1002ac08006080660700a674804e0947a9d00001880084fbc58003609fb24005e0806ae7000ba081500ebd40001e01ad84005408017a513046480140802fcf00767c807c080044501911c80f0080da29000e64800802248400643cf4ec0012080006d08000c10c5be1002008000c708003470258a10040082d5d500012080c208008e10143cc80700805507001fa480c2,
  0x359c400260aaff000483bfda0007e032dbc01ce08089f5000cf880fc0801a890019108006080035508003f1008aed0004080c22f001d34810e087e6610000608006080062f3e3cac802a1de5c00072080023b00a47c804a08bb4750000888016497514006608011e70521d0801208001b102ad1480f8080134900bb24802a1e2008009a08013ed00858c80060342d800300383580048080149f185088805a08fe79b00003c800e02a668011808018b300bfe8812007ac2803a8373a580038080871d000e988076080100f465eac82a0081d12f000e0480360801af303a0e08002080158f00170c80300802911005b9c80400fbbec00088ada2c006608004b10102e080884cb2d0002c1e38f8003448b5b000e40800cfb080aa880120801d890dc17c802c080031d0f4b1c80240808ba30047a48096326ba8005a08001750229ac81fc0800d0115d0d483543af1c4000289c6800006,
  0xc2749f000004806603c910001c0800a67003fa8804201a5740014b468bc0100106a1c014c480fdc017e18b2c801be09a82af00001481365365b000fc080094f2b0c388096132d44002a080864100b6e88054096e70003238b1a400c01b27f40078082ab510003d4803a0800209028308800e0814bb100271480101a4bc4002c080013736beb4800c0800c7700bd7c80060801ad70c1930803c877be8001e08c669b000014804e0800ddb0dc60080f6087c5c02020803a310009308002080303b077fec80520801ee30015a88050080204700d568803a044034041a03246000140a61a8001c07f2c0000208073c900067c804003a4dc009608001cd0798f081020bc064002408070630193748038080124100250c801c080071f0048cc8014057d5400b40577e40372024bc800126c9c5c0010066f3c003e08001250194388016,
  0x8165f7000c4880564e1d740018080634100967c805208003d704c7e88360080164501c398800e31f2bc005a08285a70000b8800c08000c708edf0805ab49b140040081d7f700039c80144438b40082080002f080006d74a15100060800665405f2480660815c9500091880440ab7700028080103d0050a080b40801e13001068809e0bcdbc001008004090049ec80ae038d000060080830b00084080f0080ae590004e08030080010d011a008044850778002a33ca4c008a0822d7700023080480800a6f007480806029e240001809ba1001de08008ad03690c82d2080df5b002ef0804e080012583e6cc804618c018011a0808369003bf48182080e521000e308034084a549000078806604e2c40024080092f00507c800e0806c29002fc880a0081ad07000d38812808000e908006a3016fe9002acf0e54005a0801997057260803a08001b75a2f648018082126b00075c803808005ab005aec8036b8bce0001208005290a45c48030,
  0x8001c93e9c708020080220f0195d0802a084d1b500027480068afd9000580750c0000208070a50005b4800c0a5dcc0016080cbb900040880423f29c4004e080006536c0d8802c080022300f400801008007510199208018080018d127110804407dde80016019f44008a0a97b8002a080085101fbcc800808c80c000c05780c0012793498001c08053b9001650802008006473cedd08064080be150066a8808408000ef080015101e901003008003d10178e0800805b1b0004008011f5004f50808a837e94000220f458001c0cfe40005408394f7000048813408032770024d0817892b740001e080c70700066c806808767400ac080007f10b48c844c08ebc93000034803c825ecc002e08001cf02c790801e0ec70c005a06ea00001405ca58004e252634005a0f40a800340b8920006604e894001e031488000c24e1000054,
  0x8009ad0a8dc880720800de5014574819208007c9028410802c081642f00018880060802f4d00de1c8012080276d001e58801802f248000a080115f0021b4803c082eff1000414800875adb4003a080319f000a08800c080004360b850802c0802303045c288036a7bd9c00d60bcd000026080020908003b300b0a500363c2ac800ee036264008406de9c0086044b4800220d86840002082345f000470811408082310020088058036ca801d6080122932575481a802eb0c0426085567b000030802c080f1150036b880e80805b0100fbb880541c4d600014083823d0004a88024080e90f000cd0805a024a5400521f9b7800240801cf3005250800e08039eb001c3c800a29ade000080800161196bd080700802d1d00111080200806217017ab0804208021fb00698c801e2030f00004410b38007e0e6424000e0801db716e790810208000a70442ac84f845091c0432080049d087c288034,
  0x1fad0000c099138000e0804cfd000c14809603f7d0014e080016105537480501d057c00342a5a6c01580800a970164bc802e05f2800050103f6000c01800013494d2080be0800cb90012b4815c0800329006b1c806608001b708002c5008ee10024024948038a75d2fc00f608025b10dcde8803e0c02e40060080032b2f23dc8018030874001240a1c80040082c00900085880620756a4000c1954cc00460803d370035a0802c0c8db80028080015d00b77880060804cf30030b4801e8829f003020e89e400309d6fe4000608005db00d1c0803c11b2080024080001f08000c13524810096a4954c00580807ded001b3c806608024790328388018081e8bd00088880362c5adc006008009590027cc80667019d000180801e2b0100808026080206500737c807e0828ca900038880360802f57007fc4806408007eb04f2b480e4083cf0700003c83320807ba900056884c0,
  0x83c36d000288805c080399100d660805a01a89c000c08bda6100002c8010080025900a0d4803c479ae400200802e7907b034801c08042b500063c801a08006f70bc7d0809008002931871f080640e1198000c0800e3b0a07d0807808001b108002cf031ce1000e09ca24001c2308ec001208016db28dfe8803647e9a40036082356f000ab0807e13434c00380807039001a2c802202aae0008c58f11800580802f11013398801408006c5022570801c0803aeb00688880c60585e400540800107ab744c817ab67e70011a0806fa30092c483200812bad0000ec840e073dc00004046f68000e5fcaec003402010c001408025ab000a3c800455551c007e04bd98003635d24c001a0803fd30359f880524fb87c00060a00047000018801a080364d048584802208004fd00cfc0801a06c6d4005408010e7017564807208030d109b980805a03393400ac0ec5740072,
  0x800071020fec80fc0802ecd00ac6c8022083f431000138802408020ff01da6080300800acf0080408036056904006003534c004a08055ed0076008010097e60001e08041f30003cc800c2e4ba40030081556b00051c80180733a4003808012530a56ec80060801445018f80801e0d3a5c002208000ad372c0080960800a9f06ab0c800c08000df0800269010825000e080061f0069e0801e08004c17313b480b80326ac015654a03804921fc58400b4086f16300003c804e08006fd027d20800e20aafc008208162b3002a00807a080215b03937c806c11f5c4000c08018ad002a2c8040080589700333c8066372d50020a62da5c00201078640012922738000c03634000469f60e4000808058b50010948006a28c68001e0801c2d01cccc80180800d4f28dd94801016b99c00560801e6d02186081e6806bb4035a08022730785e0803408032b7025c38814405385000cc,
  0x8002090800337008c4d003c08a46f900002480de0b6508004a076ec40094080074f0081e4803208549650001a8805ac48e3c007e0801e89007cb880100800dab010488805a0801aff095ebc80540803ad500084c803e186aa0001c5aa248003c02a45000a4080022302124880660de1dc028601f1d002ca11f67c033c089c2d10000cc8014114b24007e7e06a000546c7558000c08009f706a7e08004080602f016ae88036b97ec400020609e8002815082800080856d31000298800a080024b0821c4803208023f3003130805a0b1ebc0042080cc190025188028179808002008009e30063888052080b5790003b480120806401002940800202a2e4001e08002f92261808016080028d1665548038080005308000c50d82fd009604f0d8007808005db0141b8804e0811f6f00019480e20800cf704d3b880fe080094d01362481a416e82c02700800a610065bc80e40665e4006c,
  0x12dc1c007c10fb54000c080b885009f9c8002057cd0001e0371bc003a080076100fd20818e080c42d00048482da2222d000060800b9900315c8024080046301458c809e02f2c00016080667d00b34c802a08002a50351c080a2080052fd700f4803818b1a4002a467168000c081ebe90005e0807e0802e9703889c8072085a8d100004080642662f8000608001330bf9dc80c2225e680004073020001e0818a430003b480206780040034081c9330013d480260806e29004f108052081f26700090c801e0800509425a30805a1ac06400de08066f50062a0806ebcb1cc001e0a0e02b000008801e0803cc7001d0c8136088a56f000060815008000c14ea980804424f2a80006356174009a439308002412a23003da20e70c01b65093b000060826a2300037480181a1e5c005483c4ec002a0806511001d688046ce6c94001208019930ae9d88006,
  0x1a1480000c08000c7080013d2ce7290186080065519413c8008080a5cb0034dc80827a28480014067d20000c6e7418008a080e95100284c80360801ff301c7a8804c0800b9b7459b081e208aafc00220800095080017f04bbe900080815ae1001138808a0245a4001608090410071b88006c07a7c00380800241010c24809009b27c003c08001af080025900e51d0016a18e4800ae08022850026f4834408012fd00178480ca080045d6f60608060081230d00012080e6080416b0034048042089150002204da840014380f74002208092f3006c6081ce08009a30069e4803808000354b24f482bc0808baf00065480a21201680002080429d03c2cc804208001390dcff0800c09ee18003a8a72e40012080150b0057608014b04e4800840808fe10075d080ee08031670010ec809267f850004e2e4b24003a03b6a0001208123cb00261c8014a3574c0334080018502ab1c815e0800d2b1059708006,
  0x80005933556880660800cb500854480060800b89004a40800e4fe43c0042084d7530002608006025f04001c0802c77006c3c80f2080065b017968803603b57c004208020890080188024080026522b8c0806c67599801a808005a7003fd8823c08025b1000da08108535db0000a09d554003e65f9000040991f80004e8e5b7c00320800773003080800c9b2e2801440814d0b000ca0818005516000e808008bd25be10809029ff100042304554000802a57400120fc3c8001e08013af0035fc807606651000067484c4000608004cf01ace880500949a801c208010b104789c848a080035f06d4408002080b38100b85480107a28e4003e08281350002e08016a5bc7c00420800f5901df108002067dec0064082d289000144808c922e0400a64cee400024080198100f198805408043f90008108014020848007810c89800dc,
  0x86ca000380444d0001e0a87b4002a0a4ea0004608009430c51cc80960800151058e18803e028c64001c14f124005003d024002a7d6740003c0827af9000ae8841408005ad0309e081b00f604002e80800277080051b00d971002e08001c1016ecc804408061b5004834800a02b488003c0803d85006c0080380cd210009014d970000608060e9008d74802e05a9d8004e51c3b4009208000c50263a8805435422000520801d9519adfc805a3c5e38002a462eac000c0803871028e84806e0801ab1032b00805e0806065000b1c806608579cd000078810808014bd001ae881ca0801345003d6480640bab3400200817e4f000e6c801e082324b000fb080600800e2100235080b4080014b01bd2881720802b330070bc80b40810769004fec839008b287100009c8156080d4e3000210801a08d105300001480120800c910d3e68803408004c1067a708014c352a800120363140016,
  0x21947c043808001b708003710082b5033c0800dbd0035a480f60800e9b00365080044a5fc8004209543f900000c80060802dc70868f8803c3940e0000e10000e90b6264802ebe2eb80008080013d0460d880400820467000918800c08b08000420c4374000c35a9b4001e091a4ed000018808c07c4f00078c283600006164014011204b390002a0801ec509eff4801208089cf010008806c0800043076f208012080ce510018fc802408000a712ea9c807208001cf013710800c080022305b33880128a020400360800053100788801e1d1504001e262a10006c24e0280020080015b080017b0319a9004218000350562e4800a08016af118b008042098e5c011c080e98300019c84080800cc704699c80ee0804fa502953881ee080007f080058f0355f5002e08049b50056a080420800623154164800604ddf000722b6dc400680435a4008e02ae4000480803ba502235080062d61140042,
  0x8030e500b8a0801801a830001e08002a509ced48012045470000408323230000488006311ba40008080e0d7000c8c805e08181b100075080da0c1214005808005950f6084800e0800a21003a30801c08077ad0151f880501ccca8009078a5f8000a0c156c009008024d9020d54800e080026b009bf880485c4ed80046387e0400500800b7b0040cc8024d316fc00465198e80014080139d0090b08036092e9c002e076bd80206080108501f49c8162054d88011a08025f900952c828eb7209801e4061b0000aa0bfd8c0010034854000297dc68001808002bd00af18807e080275302407c800408020b1009a2c815008007f72a52748008bdce84002e0800c8903196880260817ba30000f4804e7e9fa0001608003b33a7d3c805a06d08000240807d9f000468806608007c900558c800208037c9000b38801c080a0f1002fd0806e62d70c0168,
  0x89c8ad0000c4800c0801183000fc48022080b01b00c3c080ae080096b313ac4805c2df02c00721d1e480006083fbcf0003a48064080ed370002f4801e082739700091880260804d0500cafc802a13b158001c49cce00012081a6c9000294815c1c53e4003e08026c302802880a008051e3001e7880c2d419c40024080223900c634807c080001d094ca4835606bd98010808004d501955881fc08398cb0000f08018897ea0004a0800bb7002e6c805408022f7001924800603ef68000608007132d13b4807e080215b0007d0805206f21c00306f27b4003c1647fc003e0dfa6800340820e97000090802c038ea8009a177d8c003c080259d0009cc803e0813fbd000170800a021b7c002408006cd0025bc801256a030013a1e1a5c01000803d19014bbc8630996f3c0074081a3cb000af4800c79d7f4005418ea6400460801a2f01c8a8800e9cfb2c0096,
  0x47e89c0024a1bd94003e082f14f00005080185ebce000060ce20c003a022620002a397b3c002a080100301ca8881b06a9908016e08992e90000b4802a080078b007998801408001c9194000802a0231ec0054028f5401b4132fb4038c021604004c94572c005432bbfc00561d86580028080003508001f7043de9000209221c5000014803c5e1a140058083eda30000548050020d5c000a0803a5b002928802a0802d9d000744801401dca40072080006108005b304301900c6080d8f500079c80120859a8005201adfc000806979400aca9422c010e0802b6d04f95080202ac61000120800d552b547c803c027bfc004e08001df814f4880a20807d03009cd48016080a6d50061c88092081fcff00049c8076080f871001098812c02aea0045c08007570026b880e0080e0450001888060080098500c5d880462864c40068080ac63000e148018,
  0x812dcd0003c8802e080062b04da6c8018568e3c001a08005e7041ed88022080189d00d92c802c08107950003bc8070080014b02f364809608007e100f2d0801e080280d005ba4802c0820c4500078480220800805002b6880cc08001331497c0806c02e248004408221d100016080040800dfd0194b8806c08009ef22a100802ad5e6dc0024080045d5cb53c806e0802c2f0767d8809a021564004808003b344687480600832d130008ac805408024cb027234807e08000e5021660832a082d8fb0000b482700a16c4013a08060f5000b48802a0804ad5000bcc800c98c89c001cb127cc0026080015b012448801e046624002808001af016194825a133be800040828ac9000a80800623a564000808019a302af34800401d7b4005c080006d0800827024795003008021a1001834805a8de8f0003c188ea80498383918000c02cdd0002808023c9000780802002974000d2703ffc003a080069d0092b8802a,
  0x80015108001af11517d000e0e5eb0002808002dd01ba20809209ba34009a08002cf6c3558801a080096b076bbc800602645800180a65e25000008808a032bac001e035798001008002a1279b5880600826ee7000198807408000590e614080120801faf000cec802408003fd038e4c800a4e27c000621a0b640048080042d19caec8060076b4c01360f5dc001160801871002f248090026144042a08007eb1af820802a072e3400500800683008c3c80b4328a84001208066610094a0805a0b7b54007e0265900076099be8900000c813247e920000e080020901c834803c082c3cf00007c801c071c6400de747f18000c0800407771c00801802fe50000208003010201ac80220a73b800b0080a9fd001a1880b4080a0b5002440857008002a502fce080100798c00032086f5b700005c81440a8a64004806506c00100cf8dc002608024cd0018b88060,
  0x8045c70040a0806a080021d007a94802a08011ab0014b8805a09cf69300000c83a40342d4001c08009c700d55481fe0800a3d012d08801a087c685000034805408041110005448012049138008204248c00320856af7000320804808000fb08002b3016571001e086733300022c8024083673d000044802a0d2208025c080094303e2808068060a30002a1589fc005208010510010c88020080ce7d000548806a0800151015054801e098d78000206c2840076080076d00b928812256db140030047ac4001e0800377039688819c08002650583e080cc083f2750000a880c2052cb401960802821006918800e080510b0043c4803c081e4e500043c804208012c1003e00818a3210e4010e098070005616381c0018080c8ef00019c80041de9a4005c18808c005a080049d034780804208040a9005e24811208044db047208807e093954010e025bc00192080010d0c866480260c2fb00022,
  0xa4718001408002ab006130803a70bd140014080026ba091fc800c028ec4002a0a5998003a15237c018e4b3a28006a080049d4d3f948104a62a5400be08001f3069fc080681432900052188634016a0822807000b38804e087a0d70000648072064b28033c088f000006080f5b70000f48022080022301f890800661d934003609db3c3000018803c08024dd009e40800c5ba95800eac2391c0050a5c22c00100cc33c0078416ebc0006080efe90041288162080e52100309c80381417ac0438087136500017c801c08002a50529bc801a08000c70412d8804e7f450c002e080017b07d6d0802c08055b10007e880160801f9102d894800e082ed05000110801e08002091b2b9c80be0801c5500a008803608012b51c0b5480b408184df000414806005d0b401b2084c5cb0001c0803a270b64009e0805e31009b30806a022104003c0803085001a1c8032,
  0x5a6c5000b2080127103206480a2080008b21ead8803808045f50393e88034081a93f001d108014080048b003d18809005eb880270aed6a800e2080052f532e6c80ba0ae6f0001408006fd416068805408092ab000340813c08017b3005a78817a0800b3f5c3c04816401fa740064080006108004c70441b5001408004e103fb148060021c8c0076bf14b000200800295ce4410807c0800d1f008da88012a3b39c00262a2498003008020c3000f58802a3b4c64002a08001850275c080dc17a888002069eb88002886dd080024084b9850000f0805c0209f800700cfa38011608005cb1e4804801cd98744003217615000401ce5700014125a38004c0428100126080119b01d9dc81dc0808f590001cc81fc30306c028a28fe80001e174ebc000ab16bd000242e3de80024080015101ed2080780817abf0000f08120080166f2946f0800c,
  0x8016db00e99480300842a9300003c8048080023b06450c801e2c7be8001e0800c8900795c810e512c7003da0bc9fe5000004808208003fd00d60881080802755000b28802002a2a8005e082c807000a2c800208004e16c31a8806c095b300016080058f080061f006325005a080002b053250801208a944b00006c8042d8efb800e4207a800044080099b474938805a08cc7ff0000148040140ae4006e08001c903bbe8803ac18a8c015003315c001409cd1c0054081d479000934806c2cd1ac004871e4840016080096b56d1b0807e1df40c00d449a54c0370080013d01c6bc81860826767000120804e080016f013434802c18f7e400060801b7f0cc1a0802a08012d124dc9c801e0800527072530802e1542b401e608007eb2f99e8806008005d11fab08803e087ba31000034807e284e9000700249f00026080024b04988c80101451ac00740800b93001f54805a080071fbf5658800c,
  0x8005770330a0800a08435110004148038081fa6b00140c818a08018b3010db88260d143b8005408031c70021e0800a0809467000e7c8090080019901233c80d80dc944012804f8940082080004f0abc48825a45aae400700801faf03bd9c801a0803cc7012f20801808008db001b50803c0800f070216b8803a04bfe4004808002b300cf84800854e28400d0058ee400320806475000be0800c080152b00df188076081ddd7000dd480f00804b6d001194800822652c0004080944b00225c8020a4fd74003a052890011a153744002c080083300352480ae59fc780214394aa001d0082d22f0001c0804808353e7000050801808000e909d00080b8080089b039ff0806e41a274016e0892d7100003881da08009ef30e62480660265e8005e0fb6dc001a022538001248497c00340804c21028e24805408002410766a48008ce9b0c00dc08002bd14b434803001fcd4000c,
  0x8085cd0007988050080025f04cbc881380d67c801a28b5294001408133cd00010c80b20816fc900016880202db9a80084737b1001860fe38c0216080085f02f018800c3fd04000c0257540001608001cd2d7b54808a0d39800062081358900015480940800397013d34807a080074504cea0804002d720010a080baf1008a5c80340f327c001e08007bb003018802408058d50022e08018b42af00026a806ec000408175a3000114802408000a7018024803e0802275004d9880e21daedc0060080067909668481bc114e9400e60848ce5000350811e0800b8d04b89482a835099c00c4080055d07f65c801408008cb0f3a0c801e034418002808000670f4998802008004c70ce9f8801e0a17dc003a03d248002c0277000006080033d0072c4800408489f10000e480422efab8008c67d3b00066080184d1cacbc808a08000e30800133023691004608000efd0dd9c8002,
  0x80402100411880540802f830020008076080022d25d24481689680ac066201ee8000244d8348001e34b2b400761235d0002496af980006026e4400480814a3500018c803e0800083080028318661100041081080042080052907b54c804a0800d0107b0b08018091a3130000208060448e200072080012518c764807e0800d55007cc080a6c5d33c004a326420000a0800bdd00822c80e0140f2c006c0a16440016080179f0011b8803e311e34004610cb00032408009f52a43f8848053c118000c080010f035fa0806204a68c001ca0dff400900225cc00480800c5b13a79c80301be424010e08003cb005838807e0804603018f6c80320801cf90437688034080024b0192308030022410002408008ad005058801a08000d30800119054b3d001e08663a10000288016088c8690000fc8014080041b00a4bc802477c9cc000c159d0c000c02d9f4000a,
  0x38ab48003010da98002809b65801fe28fbfc006c15de0c000808076210086a480060a732d10000088082025764000801aa14006c172f3c0048415bbc004e08009d9015e50807203950c000651ec80000a082b4b9000b7c8026047da00016080040703645c803e080149f0057e880f60801fd301b3bc82a008046c9003f5c833415fc84000273df60005a847cc4005203bc58001808006cd0a483880360a77e4003208011c5000d2880526d58dc00180810a3300098480e60814aa9000128803c080003511a2f0804c08012710b44c8803c043860008c08003ad242a58801207a1440010080043f42d914804808047c3002274800e0800bcb8890d8800a1722cc00d808002dd007cec800c0800241015b7c800c15a5fc00d24ac340003202d124004e080089f006ac0800c1928980010d172e800fc080092f0623108074,
  0x8091f9001a14800a13fa40000c63c678003808008db019a78801267a95400840803103018c2c8030080215f04c124804808013d9143a5c801e0813f19000be0807209c8bc00ea32ffa801ec080015dc03eb0801629163c003208033250004c0816e08017d500479c8174080023b594674801c082ebb500024c800c08006790052bc811a08000474b87188012623e140030080060700a524801408052930014bc805ed242300020082a34700089080f6083763700006481bc042a3c004201b418000c099b30004c3ebc980024080008b05247080267e04e4005808219650001a4802a080004319bf60c042080e1cb0008f48024273dbc005a5f4360001208089b300d104809e08002b332adc080780390d000040800be900b778804408759d70001c0807008004639be3e08072230a8405e2433d28001808000ef080045500feb9003c08b530000e01e314001c0800b3f2f32bc804a,
  0x80010f2ffef8801808011c30a5d68801e0800355005bd480489d010400300b62a4006c0800de712f0fc806e080457d03d0b880480803367000cb8801e080116300209c801e01bfa002c20822ef50007d4801abdb81800060a271f500001480900aa71400180819f330001fc802a080aa3b000d48806624e4d4006608021dd05ab60806c0486c8001211ea2c001610b5280044080e4b5000cd08016024ce400421fda000018080145907e3308008248ec0002a08010a3043f7c8042605c18000408005033a5420807406abc802d406c210015608003f100866480b4080144d00231c82046aff2c01982f9b8c020a1547d00084435d0800020834a8100004c8012082c70d0002c08088080dc990001b08006081810d000aec80140800cb947fb348018087b36b000034803c0448fc004809a3da9000014803c063fc400900386240006122e600066,
  0x800b5700e1dc805e08001150935708012080032931caac801422f61c00240403cc0018733144000a081d8e50000d8808a0801525002d3c812c39b19c02703b0694005608005930e56008066026c54002e0473e800fc1a9be00030060480004a9ef594002e0645300020da1970001808029110312a080120ba8d4021408027770019bc81f4080016108b52c807c0800cc7013794800e0c9bc80046047544000c0800ef902cebc800e08030d1006a7880660cc39400666d6880012008596890001408028080085128a550827e080135d013bbc809608003fd012398809604a35400543033ac001e0eea38001c207d800002228874008e08099ad0075608036080037152df94800c117f9c000c080613900027c80020800f470ea7c080581dcb50001e081967b0006fc800808005db151c9c807074e0a40066058fc80450,
  0x80004708000bf5ebbe900120800e5d0066cc808008006df007e7c801667bcd800081d17580018295a08003c0801eef0027d0801e080510d00160c80182d41bc000408028bd0058a4801a07c8980084084bc97000280800a03e18400080882ec00160801087025e90806808966000be08000b3080020b019ddd00e621b7980190477678029a8f0034000866c92c001608001510800185070ff9001271595c0056080064704d7088004148d70002a30a23c0086350ad000540800b51866f6880400a1778007408000c54885408118080154316713080320a059400720577a80048080003504e30880880804f67000ac88216ad8d3400320ae40fb0000088018080059f01bc9880105022a80062c902ec00f006cae400280bee3c006c52bad400140240a4010835d46c009a3d4130001a08aaa7900004c838408006551508448024,
  0x1f1b801c8080019900a63882d6080161b000fb48008080366b002414802a08079ab00039880841ca51000ca080f5510022d4802c1b8e6c000429e89c001a08006490afdc880065518f40036080927d0001f0807e05cefc00240800985001c0c805208001a508002930484090042080052f00cfcc80740801e8f001bdc80101b3384000806ade40054081370f0000f480120803ae5000dc0801c09aed7700001880842e860001b01223a0047c08001919c5798824c2e2cd0000a0800419006ce480d408009710071fc8040a5584400140af88c0058080917b001f14803809188c0010080329f048ccc800801d924001e0807a69005a208042082bba30002d4801601b3f0000e0803299004e4c805e08000355733a8803c0889b5d000060800e080864d000c8c807014799c005a01d6100042b22834003623e08000a80362700588080080f00912082c008007bb03da608034,
  0x800a9f1b2bd48042037158003c08001c1008220800804cd500030080010d1535b080780bb30000283a82700138b727c0001a080173310a01480160800481003660804a59caac004e583930004e0848d6d0001f4806604f118000c086ff000420d7ce400c6083191f000760809c08075bb002db882a408301a90001e0802608007370756f480480801fb501d704833604dae8005808009ad01759880186f8508004e08099fb002dfc807e0790200014080010d0f28e881360851107000054806601ab80000e08123eb001114801808000e50af364802e0800ceb061d5880bc080289f035c60801c28084800a875cc7800060800d0f01ffd480a4082c64d00029c80ae0803d9100cbd8800a24af44000604ac28000cc5409000180d59c000361395b4001a02bbe00046c814ec013e03bf5800d80a0788011ccaeb90022c,
  0x243e94035a0801583041ca0802008082d50010608010028500003e080007f1369848006080017b3287a880bec0ecdc00a201f428003c082265d000b40800202c7d4003a080085d212898808c085bb4f000230801808002a5010780801e09005df00004c801e0802ee7004b0880c6087122700004c8010,
]

theorem S0 : RSFrame.seg 52999685000000 52999685997070 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414010510100104514414554144555014555554515555555555515555445514145544155505155545514541155551515155155515551555554555554514514155555555155554554545515555555515555555554555545554515155555545555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999684991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999685000000 52999686000000 52999685997070 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414010510100104514414554144555014555554515555555555515555445514145544155505155545514541155551515155155515551555554555554514514155555555155554554545515555555515555555554555545554515155555545555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999685 * 1000000 ≤ n → n < 52999686 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999685000000 52999684991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999685 <= b) (hhi : b < 52999686) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999685 52999686 RSData.cov b hb hlo hhi
