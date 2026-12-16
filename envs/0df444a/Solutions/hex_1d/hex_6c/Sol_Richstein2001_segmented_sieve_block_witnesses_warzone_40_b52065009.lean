-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065009
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:13.057638+00:00
-- url     : https://prove2.me/submissions/3e25a761-405c-49e8-9797-12b24f3b41de

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065009. Every even n in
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
  0x80ac1b0046188016081307f00015c809601f7a000d20cf35400a82004840002081370f002de8801e01a0e401c0037ca4007a0800709050588800a02f2d400602c80bc00300800371009684800c08540670001a480142753bc00b4080152b05290480460800c3178537080a4041e28052206130c0040080534703042c809e429d48001620214c00808fd16c0034080007118422480600c71c400900a8822f00000c80bc080116900fab4802a179bb800460802ce1009c3c803002d564002a08017e90113e8805c0260b0003c11b2f8003a080073707302c8012080029504f380804e060c6c00840a7184001808009ef03f90c802c080d5c70009d48024080022d3b479c80361294a0002e1b4d64001e029c2800fe0801e0b004594800a7819f8000e08000c7013fb4802a08e77ab0000388012092a0c300002c80060802a890147c89570,
  0x86af4b000030802c084075f000068801608001990924fc8024086987b0000b4800e080366d0006988024080254b114b8080ee2827d400ce06cd4805aa080061140643480140803701004b748012369dd8003a1bf864000e0b16ea7000008801c0800049080005304bc61003c08007510086b8803e08003f100d2a4804c081fe3b0008ac806860bc6c00220800199080085d00c901000e08218a70001b4802a11c5d00072080b3cb000224804008040b100054c8020380a340094080730d003fe48062b31500001c08002930058f8800208182b10009ec8046081421f0008e8809e097564004860cbec007208372800240800067080008935e6c140760802eb70440dc803e08fb7830000288070293ce8002408002b3017eb0806808062e90045e080c608123dd004114807c0805fa100438c802c08a95c02d43c252c0236083abbb0003d080360f5efc012c080545f0006ec80160805bc9015000802c0802da903a9888004080079d0c0de08014,
  0x345a800180ca6680012aba9d400800d3d240012080867d001fc080100800a3136cd20802c0802755003128802a096b9a9000014804e08017f3017f0880ac05a780012208001bb7d891c81ce080094d0333e080420800295080045500ade500460765300146080bf0b006f7480e2086c4002e43c2b480108080ce15000998800608001eb6d6564801608020c5002bb08012081d5b7000f3c80364d97600006080392901a3c4803e080010f010c78803c4996a0004617958c00420fa530002cb8a0a8000a9b7b04003808002f921805c800402336400020804d270003688072048df4001005c9c4000e30dd08002e48f114010e9cc450005a471144013e080005904dd60808c08004e14c5aa8810e08009a303521c8096526780017801f410002a1f098c000e0800295109ba0804c08018eb02c5388020080823f0010488042080582d011b4c800a,
  0x476d00012025e0c00380bef9c00b808026cb01500c80d40826eaf0007e480640800c958c427c82060a3f90037008044f9021d50800208004431e98bc80281ccf14004e08024d7002160803c08002f900c4f8800e080f763000844803408002e3080059900fe35003208dec000820995b8700000c802c0800a7f0169e4800c266b3c0030058334000408096a90027fc80260803acd000c58805408005ab0bb570810c0523f8002477a4b0002c080030551a9488010159198002a80cab400080205c40022080311904dbb08026841ad40030278924039a080490d000e1082640801af3115c08800c0819237001a10802401beb8000c080112d0630f0815203ce74000c03cbbc02880818b9f001e8c80220816249000cc0801a0801c0910d2f480300800be99079948078510c7400063b0a70001c0803df305bde880b40800a57001650800caa218800560881d6f00008c800a,
  0x828c9f00099c81ac99ce0c00700800883da1f9c80981a02c400345e121400444e5fe40010080a2bb001ddc801a0579280046080229100b67c800e03c9d000640813b290005e8800e066a0c011e08002f5005e50825a20038c02260804963003ed0802c0cc9680022080017508001f3080bbd004266a830001208a3fe5000084801a08059030228988028080a40f004f68805451264000060800f0d001e24806e0321c80006115c54004e08068170036d0817401f7a80060110a0800ee119b14014a0801003029b38801808028d904aef8801408000ad08001330199c100120216ec007865be2c003408669e300005480ba08008290255f080565e5a1c0012080011b018700801ca28028003c08008e9025530806c080eef10002b8802c0203e0008a02dd0c01540801ec500ede48062cb31e0012608008690ae644804608000c1083b38803c08006a301e3f08030,
  0x46320003208002090cd03c80342383ec000605d288008c0801ab10032308048080a4ef00046080b43c61a800a003fa980018c94ab80006080017b461874804e08000a70460e0803c079008000e24a5740010d694dc0024107964001204368000020808c5d002e1c815c64ea6c021c0819a89000f44802808043ed041b74801e020400006e0801645002524800a66b670006c0800a63001608851808001d30d49988006058cdc001c08001b19344f4802a080007f08000830537f1001e3186fc001e522588000c6aeea0002408020330030a88006080050902157c801a0801511000f2880820ab57c002a03db00000604bd8c0018080044f004824801a128fb0002817dfc000605b488000060800709013e0c8012080280d0c01b0804a0800a3900ca5480100957fc003208036610407c8806a0801087003234801808004cf004f448048,
  0x2de7d800301a7708003008018c70124f882d80684b800c410ddc000180850fad000030801887b160012008016c300cc6080140804bd900048882f2080a72900098480602914a4002c080a31f00223c802208043e1001de880200800e875ecb58801202117c001e4d1838001e082288300023c8006080138706a25080820208bc001a04085803461fc284009608022ed02502080200801945000fa0815601deb4002e2b420800064d6a24009ec2537000b40db1e80076a9a22c00080800dc965cb9480040800dd301a2ec800608005c90800617004ff9003c4ce4e0001a2597bc009401be4c003201fc6001ea080134f118efc80744bd43c0034080e56d00120c803608012df012690800e99f9740022ccdfb00024080099b00a4e8815e0574b403e480737c003c08008bf02393c806c080026b00c6bc8034651c0c0006,
  0x80310300a45c805a0356f8000c08003f501ffd080040eb0f8004a024094004e0801b47002828805a04a63c0016080006702cec88014080c685001cf0808e08022bd00117c80140800a49022bec804e027730002a08025ab00bee48046081f385000cf0806812760000160800aed0bb9a48030129b4c001a5962c0001c094e8d9000018801401a5a0008a08001250180748004049bcc0044422b34000c4f86bc0012371500007e08002a148043c802a1f44b0012608001a3009c44831e08015c500e3d88142080002b08006d9056b8d008c0db8ec01c602520000aa04d35c00063eafa0005a3c5714005860e88c0042055638002a080349d009d44802009311c500001c80760812c8f002b98800c12852000328bab1c0012afc738006c07c6400016240d74001822758c0062082c30b0009e0802e1206540006,
  0x800b11064f8c811c04f83400820800371008490807e15f66c00bc0805261006e2c80520864597000258800e63828400247b738400660815faf0000f88064080151f000de0814cbc17e8008208039e5018bf480fe1548f803fc08012790168b080220803d970323f4800608002dd579600809c0801727037e1880261d77b40156022210002832e08000380b3a10000a080478701988480480e00ac002074d874001242735800b2093a31b00003c803c029b44003005df9c00540813fc0008080027780c80c8048080153d00109c8048031604004208e2b0000a08007e102e89c8030080091d4ddc84805cceab440016080427d0005e8805608006410025cc80160801d21012fc0804e0a0734000e08001df014d68801603ca5c007e08003133cd3e080a2030e7c010207a5f8042c080018d9837c0820a0800cbb0a125c81862412600002,
  0x800e2f3529f88012080004f080013306095500a80800089a8ba24805406ce3400a410623402c2080392303897080260826fd100007c80de668f0800640806e17000300806008001fd01554080d411c918003a08000c10f3cb4806e3b247800be062994011a0800f5b39a2a8822207a25c00560d3a08002202c64c001a4f8770005a087d90500002c8054d5b44c009c03afb4007e08001af1216a080120914bc0028d4076c001e081ecb3001890801a08003d1004f84809a08558ad0000a880140828a390001a080b403d70802c8419178009008000610b6e088024080010d05be00802020824000483f3e3000300760f0001c058098004808a978008c0802b4f0058d0836601c67c00d2019e80000a5a093c004e0800f0b013290800c060678000608015bb0fb37c807e080118d0056108008080015b00cc20802a0822ce70001ac8010,
  0xa84194003804f3e400183ceb7c004008014d500b85c800c09027bd00003c806c080492b00212480500808c6f007f9c8070080a9fd004fec8018080081500513c80142dc95c0058080077901a22c804408005b350ed44834c249714039c3e7abc00780811d650042e4804a548db8000a0800ac106b57480080f5564000c06c6d400780805cd100077c80480604c4001c08045130010148062080c1e1003d40806c056fd800180a8180900000880160800313008a24804408033830012a4813608001e7340bd8800208005651788a4806451dd7c00384349b4003a08000fb08002e301e5e9001a0800bb903454c803a087fc0000808003fd01e370800a080970f00021c807208a5af1000018815e080094f4a06fc817a089ef0900005881d41617a000d0080064700aa40800205f0b4007601c830007808004a90052e08006080115f0e531480ba0802add000d208014080031d0096c880361c88a4000a,
  0x8003ad26670c804e062b80005a26577c025a03e1b8000608024af012dcc804e02423000be080bfb9002cac80b408002b308002ef009cfd001e080446500081084160bc68c00100804541001824803e08040f700288880160801b051b057c801a03806800160b6eec00f8080033700959c800c08007ed032a1c807e0801d750cb0c880700803cb50129a8801408007e1008cf0803008027c1001f7080461537ec00020800e9b174800801e0800ce547011c805e235ff80086d6339c000409a08c001208011ab000ff08072083701b0003cc8008bc0bfc002a27b51800b8080439301d3288002080033d028b7c800c082dcef00059c80a8030c1400820800c1143096882845455a003d2080285b000b74800a1eec58001208000b5084684805a08010fd0186f080120800a61001c8c80060800b9302df60802406a068004808001c9045ca8805608859401080db65c00420800b1b003148802e,
  0x8133c3001f0c802469dabc000a081ff190002e880306cab7800c808000d301ca38801608062950008c4801e01dcd0006004c59000a2080018d01529480bc08002330c8cbc82260272b801220800c9100332c805a23b81000ac080a87d000c4880980814107002c7880300806b41002de880ac058590005a2a630c00500800bb706c98c80101c67f4003201aab8009a093c9a300000c80c87fb40400e20801cb5003cf08018080015b02e6e08096088b435000024803c08039b300d10480ba051108007a1464940100da6f0400ae08004a91b1068803e0baed39000004804e0802d1d0066e0803c08019db04554880c009825803e4080057720bca0807005c100004e039c9c00080801ebb002c84802a38000027bff5cc01e080062b77fac4805408020ef098c2c806a08007f700205880bc096c1b10000108028143880000e0236e4001c0804df90004ec8026087f78f00002080e2,
  0x80028d080052f009681007e080003b2dbe3c81fe081f26d0001b880a00823e27000708800e0609d400ee86faf0022808002f520b80080c20c56ec016802ef9c008e08006d33a9350803c0801271025968807a079f94001c080006526b3bc802c0801db704704480be01ce1801040800cfb0059f0807c0f6318001e217dc400142069d400220800c95845b508002080a795004e8c80060d4620000414ef9800360800e2f0504fc803c0a9374003208007ed001d30809c352cd8005808004c10142c882f0081257d000278830008015430a62688006080429d002f5480fc0800dc939c664804608005957b72a8800809cb68000a0800be9001974802a8f82c0000803fa1000100803f3700039080240808dad001e7880320801a69040934801601b3d8002a23cb4400440802635006b0c8030beec0401ce373120002808035410124b08026080ebb700493480160800a1f007608801a,
  0x80cf6500014080703ee9e0002a080463d02184c804a08054eb006da880540800f290026b0829408006d30475d881a2080286705ab0480da494e30000a080bbf700579c806e0344c000700311a0001408028c10a8fe8802808010792ede988020081ab430004a880340801ebb022a40801e0809b510018e4801a080047f21c4108034081c145000198800c08000251d595080720800829003bac802c080327508498c81a2080003d0791d0812e0c373c004208030cb001e7080101a6d90004e080275f0145a4803c0801a1700bf1c80200ce9440058774d7405d0080017520862c80301da12c001a1014f8001808061e1007f18802a0800a31004574803017f74400880802e3300eebc8012081286b001980802a0d314c001408273f500087480129d0520000c0800239d6a78880042312400050080099b046ee0801804b170001c080035f36e1d880b608032350054048006141640005e081068b0008c48002,
  0xa46d08002808a2a4f00001880500802263002d3880584b3bb800622ae4140052080078bcd5990800203c3a4009c080485b03a3f4801e2f2448000c0800e1d0029c0800a08018fd020dfc80423406c80038085d55f0001d88012199bd40048d49ccc00360c083800b408000bf018110800c08006071e0cf88004154ad00054419b68008401c020022e080531500b06483905f65a402880800c8901113c807a0806cf5006fe080160800047049a4c804408075770017d4802a032a98006a0800f4700717c803c054d8c002008b13c0004b5671c001a08034450255d080661d3d7400301d162c000c080062b00401c803c761564001c08000293ab90c800e0800d4f0e4d00809616ecc400300806493004b4c80163d29d80030080585d018648806c08159e30000f080200800eb900193080b40804f87000658804206c43c004c08003f129eaf48146,
  0x80013d019a3c80184333dc003c0e344400121f5d00002a08007c30341548018380d2c006a0800f6b002ce880600800c0700bdd881980806ac900b028801a08008cb245774808a0802d07003a30801e080043f06571480282f72dc00020822409000220803608083690009bc807008001a30a35848048080a039001f14806c080230301ee4c8002089280700003880a008003771a0b98812e05deec00d8080048b54df94813808009591cc46c80420803d2d0035d882bc080214f0443108068051320001087e280002c1dcfa8000a080249b01293c803e08159670001a880b40807f330085f0804e08020c5003b5c810c03915c0002080155f011528803c080008b2ae50080e80800199022ef0804a5fb85c000c086ea6b00008c800a0870f0002a02e2b4003c0800107014874801e072198003c080bbf90024f080de03ac4404b008011a7021fb480420803c1f02e3b0826a05063400560ddc90003c,
  0x800095080032b062b99000e5ac3f4003015f8ec00280800281060d7480260955a00052084bf3b0000b4802a0811861000138804e0800fbb29007c80a2082a27100049880208441380334082b6000240bf298005408089570073b08108ca96e000a402f7b800127a9a7c00f43fc0cc02c40806c7700fb1c80800801b2f001a5480040836aff000084802c08af8c007c1b38f40012080002f65b4b88012178e24003802efac0018069c5c0070080170900120c80622cd8e0002a08020110085fc80845cff74011e04621801be0443bc01b40800e8f02547c80fc0b6dcc00389356cc00720d7278005a080015d05df44805830a7dc005a08000591728c080021eb53c004656dc300056256d84002a0845d5b000050807601d5a4011a03def0000c080130d002b08803806f598002a0800acf010acc80b4,
  0x802a2509fc8880122b3c0c00840bf498d000004809c0800617012f04803c08030790009d4802a081ce730002f880c00804d9b000638813608006fb0048848192092d9db00001883780445c8004408016e5002300806c02da18001808089b90027f880a808e3015000028802a082522f0007b4800c0806bbd00025480640801f0d077304801a1f8740003a0a6f12f00000c800c08023530695dc8014082f513000064804e0800301042df080163f053401800805ae50034ec804454d144002e3ef22000501439c000600800647068c8080880853e610002d08008088f17f00002080be576b34003c082ab5f0003e4807e08079a300eeb082a829a76000d83dd5100288097b27f000020802a08001a32432a4800a1f9fc80080080c757000e98800a08027a701dcc48002080383505b220801c080c5c30004088054080016fc39c00800808075f5006ef08046080521f037cbc815208014e30d57c0801e0801c73001c1c8010684ccc0036,
  0x8008db01e7f881d60c178c02ca36218800d0080009d02c0e880840df290003808000df09ae20803c08d338000a0551040012316170000c0805d13010d8880681f28a80018035a5800a208077f30131b480640800cf102009480269eed80001e08002e75d164c802e080e8ed006dc880260800e8f1755f4804608001a3080021d009ed10006aed1640042c28c800008080a8050042508010892a70003c080890900970880ec05630005500800d69041d60833030de000014267c58008e0800101044f7c80123c08e800140802a970005f0801808198590005c08012080118d001f34803027563c001608000a308000adcb6a310038028420003cb1fcf8002209d8f6d00000c801a922fd00040080619d002af080082b3720005808977b3000090802408020c500c888800e0b48a400340801b4703ea6c804a0801aad001bb0800a1421dc002c08075eb019bd48036,
  0x804c150051748018085dc7100007c803402d9240020080150b23e2ec807e0278f0000a01e714004a5232e80010939df800540802333015ba080780800d790051f0805a0802add0010d4807a0848ccb00018880a60870ac300003c803008014e707115480c0414f9c002608003f100ddf08022080016113988480480800035b829848030c7d91c005008031ff08e40c812403192c04ca059ba0012008028ed006be0800a0804289005afc800208003fd006ab8801c02e890006e0800e6b242a6480cc0c8e0c003a0a7d780048080223908f6e880068cfa54000e080715f00c3708016080ada5000d74809208005db007120801c0816cdf000108800e085297900020c800a08004c700acc880661db194006e080109301e9708046080bfdd00017480180800089043734802a03b100003c084ae8d000078806e08024050036c4801208678430000b88006081b52f0005bc8024084a7f7000064803c080c17900035c8262,
  0x14a94c00a8196a6c00d60800175141af880121eb7fc00081348ac014a033bf00004080452b0069d8805008000a3042898801cb288100018080485b01578080185b4d9000ba0aa6d5500000c801e0d10a000380802a89059c9081ae08000b505f0dc800c08019cf001c1481744347b400ce27945803900800bb703bdb880b20528b40002080085db6ecf0801c080fe8f00016880180263580006085948300003c80e645bd700022164f4c001a365df8003a2ce17c005408001f3016cd480600800a577d14bc800624dc50000e024d0c00060801d9f0c16b88024080013309c0e0804e080507100418480340cd8fc027604e75000f20b6674051c08022b70136b4803c080210d0056cc80164cf710001a0800c95017dc4804608c7a3900003080a40801edd0010788028080629b01174880084ab118001c08001e708002e7010111001e066bdc0038,
  0x8009ef0a0680802a080010701a2a480860800503190b20806408304af0003a88002083fbc3000154800a79194000660a3fbc018e0803631001d38806c0800abd01ac8080a0080940028208005db05330480020801db3008ba8801c08000df08001c91eff010102130e6c034233aa28000c080003b080008b05c2e1401e80ddd4001408002f5014e34807e080025f022100801808023270427908010080024b706c50802c082b7f9000568801008029d5000ac8803208004ff7fa33c805e786b2800088bffe8002408002e307f040802a4deb1c001e0800de50598d0809008068bd000df0804c080010db84a4880203d39a80030080004f0be2f880223e5fec001a083a03f0000a08016081485500114c8084080296500422480800804369003ea4802808009eb073b3c80b002b99c007205802800ca08003cb08005bf008d9d03b669e018002e08000e50800161358eb5009e08016c300100080343c19c800a40800a990459d0806c03ad780012,
  0x8065a1008070809608433f90001a48036210dc80008080402101dc48803c080a4d50098f08088364920001802de70000216917400880804c570004ec804a0800137068f4881bc081ddfb0005b083906be810037e0800c834ee744800483fba4000c084f987000384809e0800ed1001b6880602d73b80018081ad31000818802801d2f8005a080655700023480240800071020c94800688f1d000480800805002640802a74222400326a3748000a0808785013f8c80d80814011000fb480360800c11009e28806c1629000014080bd410005a880122c7d4c003408086c5012c0c809608000590598208056080e34d000bb481e608004a9004378816c08004cddb3c908182bd23d400d2b8598801da0800101080012522c31d00fc080257301ddbc80540208c4000a043740003083316000080800167030250800403e6b8004a0c678400400d128c0026019a780034,
  0x63e48803f0087f69900011882809afd580050093418000c10cf6000100800ab50057c0804a22f7d40010083b1fd00018c800649fb0000ae0800dbd0313a480022779a0005408001c9030988802e08738ef00003c800c02ae1c0048080010d35a39c8026080753b009d2880100804a450011b880b40800097097ce0800208013f90026d48082080f281001428804e37ea8c009c08015110a01ac803811de9c00120801bd11997508028087d2e5000060803808001af08005bf009c1101443edb98005e08003c70061748012039918000e023e04013c0806f8500191480c80a05dc03180802ccb0033348312080093503695080221c2da400c03238440014085e5430000948030026254002822d1540012080009508007ed0190510012080e4a9002b8c801a040d78002e082343700012c802a08003010cf5e8804208004ff009f84801808009c70137c480a808022f703b40c803209f2e00028,
  0x405b28000c08001611b84c080380a2d30001e0801a51069674806492ff940038d4806c001c095426500002480f8121aec0016080293f0cb92881640800a49018bc08006080721700037480108804dc003c18ea8400140800dcd072d6c80125ceff0001608001371f7c64801811649c009208001c901199085149e96e8008c051e500022058cbc001a0800fb33fbc18800a080033b04c98c800c080555b014d9c81041ec22c002e032e080006080071302cbec801aa82b1800f4080067f0f8b208026081d647000484803a08001cd033720800c21caf80020081c03d0000888028080051bda87b88008064f48001201dca4002a081eba70004908066372a2400e40801d21014e8480420801f670354c88024088f700006080298f017e1c80ac0808d2900a94480320801a3f000dd880600802f0b0038f88018081a0830000f8804c08013f30023408042082e7830000fc8062,
  0x4e240004e08023450007bc804ace22b0001e27d7a4003a0800c770ba8a081340804b650005788288083d62500008884380800065293a98800a1a586c000e0800097053cf88058083c60d000528802608cd9b700005c805e080244d027930801a093eec006a08012b915ab1880260800d3d00ced4803c08006490a51948096464a2800280202f8000c03a8300072080f779001584801e1407f0000e11e0940060080cd8100025c802e8d26e8003c08457d9000420802605d1f400109dc7c4007208020b1049290804e080170f0032dc80a408385cf0002a4801e3418d0001e080277f031d3c8058080057705475c800c080c10100903c8096080b5ab002dc0803c2a15d80096084c19f00009c80bc0833e710000d480ee080d8230001688158c1f3d803ca9a66bc00180b2bb4000e08003d7020d088102c682ac000a1d60a0002002716000880eadb000fc,
  0x8011ef001114807e0265a801f0054a68005a09e239f00000c82429bf1a0003409045390000188090080029511b87883b608056d50003c4802808151e5000bdc80320a1708001808334f90000e880125c119c0004082e8b90000fc803604b570002a2279dc004408008419d159c8016080144d2f42e880021ff4cc00ca08050530008d080080554c0006c08b8a1d000028801c095c77b000030802c08005bf003c38803408005cb0a521080800801d89000d308048080c01300286080e2100002b4c22648068080050b046dcc807e081a0b90005f0808e08001b103d41c81ec080101f03165c81bc08022e102e674828245d9e0002c0800a8101c82880c608000e32f0074801e08014b10848c0801c0802bcd044e08804a0800dc900c3c480460804ac30096d880504538f80024080046917318080120800017080035914ddfd005a0800e27711e38800a0ba7bc004203a3500008127900001ccec688006e080df5b0035d48016,
  0x5231400360800503003a688092080946300c6ac80d00de6e4001403afe400160817b870000f0802608010c92b1774801e0800ce32fac08801e0800529005d64803408001992fa954809808526fd00002c801601b018004a057f7400160800455020148800e8443e400300843ab90000bc802e08000a70800301089911012808032ed05fa4080dc039b28007e08021c1011814809008004d501bcfc801a0801d71007508807c080002909414080080800a8b063a90801202ec8400120894fdf000038800609098c01727c68a801ac100003b622ea081d40986ad3000028804e0801c990478cc80403800003d7853c804808537400540802db300066c817c2894ec002208000d3db5ec8809c1d07f0001e080071f163aac80380800a67017894802ebfae28003e646ba4003c5cc674006490579c00268b4de0001e080038f7f1854803a26f91000de0f945c001e0ce7480002,
  0x805e27001f58802e02754c003201e6b800340c5cd00012080acf7000b7c8048088044009608001671a1450801e0801b5500357c80020756d0002408088d300a168803a03621c0002080021d0478108054500a88003c08001cd052d908022082c3d100069c802c01db9c00060800ae7010df8806a08002ab13f65c8240080023b02edc48224174304000c1047bc0018a79fbc00180c53851000004802208011a700b550800c080013d080018501cf390012080257304aa0c801e03a038002609db52900001480701135ec003c06ccfc00200c9a84004e0800469061628803a080132d0b412c80981e1bc401000949db500000c81080395dc009e02433800460cf9540014081082300240480040800577018564802c7d7de4001808054e901ec4c800c08b97f70000ac8030082dcc00a201dac80060080528102627880580805897008a78800608000c105e2e4845c,
  0x1cc57000240817bbd0004e8800408064750011a0806008055fd027360803008001c1008400802606ccdc003a08012fd007140801e080006d035bd480322ee260002e06752400140801e0b002b24802408004c100a9c480d00802beb00104480d208022090027f0809061281001860814ab3001bcc82ba0bd9700094087b1e100013880ba08001cd009e7c80e0080b2490016dc80c008938c011808001f327cd74807a036df00030300250000c0800be90f35d8803c08040bd00070080760806be101d754800e0a1f0a100000880420802615009ed4806408001f700981c802601b2e000100800419015b4080080801cc900cd10801e080020b01ee1480101b78b4001e08000bf0b33b88096080243d02d20480680cb84af00000481fe0b48e00148080001f080036d186c31001809f12000063dfeb4005c0b849ad000004803c080063d006f1c806408034af000b4c843e0517e0000e05aa94002e2d9bb80038,
  0xb5fec002c311e640030ca8dac00340800287026b2c80b608008ad0049b880b80800a3910fc088002080151100125c801c080341303885c802408063eb000414801abb0120003a080150500392480b40802b8d005fac8066080055708ad68809850474800de6f463401003c3f8402d808009a3001714801e66016000de2986b4007208ca5e50000808004080073700556880600808995002928801a080285b003a0c8046080006b080021d0e332900f2082e45300065c8084081173b0003f48204041f3c005e07e588004e08005650d6e6c80302fbc8c002a0cb2f80024080163d002b508048080529d011ee08108d95390004408002ab071fa8800c01cf3000060930e41000014800438efd4004208d156d000078800c0800e9b4e12c08524082a673000a488088080ada10011e880bc081141f000950801e4b412c0084084b4870000ac8004080020b2614ec80740d00dc0010080009d2b84148116,
  0x585c4c009408001c101670481e6080026b0cf750805632061403460848adb0000a8816e08006d300471c80200803037005834801208030e50005f8800a08085cd00668480206c20b400b20800083080011b03fe41000c08012c107d2f88014275b0000ca0803b7b0006fc80200807fc9004f048006081825d0000a08094080028d00e5c88050c9b608005e08000a708001df0190bd0038037754001e07adb00022055a4c001a307468003408002390933f08014080142f003ae880300805b3d000778803606bc8c004e1385800028504150002c0aede80096047c5400546d322c00100801bbf0346ec815803c50c015a0373800062083304300090480fccc84ac00ea598eb00010080628d0014d08030b35a7003d4048038012a08406a90001a48048080801500e8d480f2080069d005c00804c0bcd18002c080194508beb0802ea449e4001e0511f80012,
  0x8097d3000408800e08006a3036e8c8004080179f0e70248020080094f3e255c800608024c50046788082134b740026035e28001809e57c5000008800a0801e71004e9c803883774c0022020f10002408000a70800101029149011a0542f40018090e12b000024801e0803707000648805a0800a9737395c800e080113915df18804224bc2c00101bee1400de0800493012e88806613964403202305f4004c08000e50116ac80440810e1d002b3c8040083d6af0002648006080038b00c36080061c45ec001a04d620001e08004270c153480280812e230004ec802602a0980066080026581a894801e0811a25003340806408011270bb1e88200065698001292f20c00120802263000950810603267c00c00800c6106b93480380801b730030ec8036080307d066298804608007cf0149dc81a002cce4003c034c840082080a04f00a800800e08000c1086fd48070083104b0000548012080017500e520803e,
  0x80080f2fb8e0800a91e894007808026d502da8c800c09fa58500000c80260412580070024ca8000cb03a000056023dac000a08003050e8bc080201cbd00000602a04c006a31ed2000c60806367000a44804408000c508001cf06859d07140b49a400a60801169003468801ea07e14001408dce4d00002c803c0c0a7c00180371ec001c080045500909c8012080058f187470809808000430af000806c2bdd98004c08000df439e308024080052f007b48802a0800d2108526c802a19c1a000ba833b1400263004a0001e17cd04007e085e645000088803001cbb800ca0809f430033e4805a080003551480080ba080037107f31480a402292401ae16c48800300807be90078a8807e083794500077480060801147142c80811c080044f9d6ac8803c16645000c0080039717ad9080220800aa94b63848032461f48007208005ab003d84800cd466240022,
  0x8000df4051c0808a246004001608a3000018080146f00bd9080180bc46000120800083080017b4a4085000e08000293984208036080004310dc44807c0d185c015006d374001e08000b513b2a080020284ec000a0817d0d000168803e08003ad0d39cc801c08016c302916c803e0a0dc800ac0800cfb440b80807408000710b67888016080260f01bedc8420028e3c02c608475ab0000e0802a0801f9d071084802a0800083080024112435900c408007cf0349508038080033d080065b00b60100100806ccb007da0800c0c7758000608000ad5e1874801408023830023a4807808148d500029c809620e08800241390d000220808fe100a7dc802a030e580072080309106786c8096080340f00049880120408fc0014080145901374480060804d8100a3f080ba081599500014c821008005bf01ca4481ce080ef63000100802e1746840014080070900224c804e41e5a000280805077008df080180800c5f006ba0806221a804001e,
  0xcda0580014080ba0d000130801808421090000408006080af7f000b5c807c080006b16fd7c8008403b5c002208336bb00010880540801f91007a4080500479e000227cc77c0132080391d01c668800c4fb960001401ede8003603b974009a559d88006e08001a514c48c80b408010a302921c80844ae8f4045aafc128007e081d72b001554802601db70002e0516540026080049d20c4c8c03c0800923bac6d0801c03a728001e0809b7700a884804a0803979001168810008000650a87c88014080017f080083300be01005e08076f1000204803694d508016219d7fc003e2f6198000608067e500076c8048080010f01b3348012080238f08b8f880160800871029a248098040964009066b3740432119b28005808000110800043b274d900140800b23313ee0807017e2c0006202d17c008452f3f40012081604b003070808e06ff6c00480800373004aac8032,
  0x827b990008b88038081076300063880288b74d802660800b2d001954807814f7340058be3df4006c109ca4022a0804ecd032b60801c065478006ea759cc009a080020b071da8800ed216b40028cdec3c00740953b4001e4e1318011408020b1000aa0808208006fd006234800e122a8000040a14a800140a63f0005e02823c00920394f0001608099950006cc80fe07e8f800c40800abd001a4080fc0812faf000498823c2f80d000a008013ff023670801e080366100501c815e07c47800ea08006c52e66cc8004080028d015dd4801a027a78001e080509f00043c80ca080236b008c288014089dbd3000050802208010af09123c803c062de4002c25103c005e02f040026a01b60c00680241c400121a91c8004808049ab000bf8802e080163d092c3484da47d9a8001414fdb000300800d3d002b70801c,
  0xac5d00009408082bd0015d8804208000b5027474801208093b300075080268942fc00580808e2500abb4810a081b937000520847808445000ec080c18d000428809606c2cc0042080098f5a79188012088ab7d0000ac80480803cd1003b7480660581f800580e2518001808014bd27b568802608089630001fc801603e250000e08019b502efc4802a539da0000a08001011a016c80366aa160001e076a0400240800557003354801e0ee7a00078080139114ded0800cc3a4b800840802f75002f70806c08000c1048ac88150080a5d3003e2881320804b31016dc482d0080c3ad000e3483f067c28400c0080737f000c0c800608009f50147a880020d048c000c01b6c40012081c9750000e8802a0802821008b0c8036080011508002a502c339003cc970f00018574480000c0df618000408003d10ef820800e08003054cfcdc80100800bb907ca64800c08181db0000b48062080155f10dac881a8,
  0xa3b114019e08003f14ea758842008003a108005d100895901020828697000084803e080293f041578801e080458f0117c48094024384004a0800095054500808208f33a7000054803e0804ea1000580806c0800fa32a4448800a3655d40002080007f0b47f0805e0800b2d17f0f48038a49234000408008513826d480421151880038226f78001e12cf8c0012080e2d9000f688066080cbff000154817a080092f002578826e32af3c00780800829246a4480f80810ca90003f48178026f1c001295fa48000c083247f00006080265ebe6c008a08002dd00a000807649f55400740801a51002e6c8120080a32b000284802a0800a3d027248802816c728003c01a0700078855c60005a0800a9f02124c80a808001bb51e694802a72b8c800261a5ae400c617e2100058641d0000780637b000c81dab8000521af964000e08004930c6f40804c083413b0004388014,
  0x7cf44000020aa7ac00460616b000180fc780002a06212401880804c2d000fec82c20802a6d00262880f691e6e4001222db6800fc050bb002b204358400ae08041cb0010b0802a080010703d5cc8020080321700d3b4801e133a00001c112c6800021d7c1c000a0809ded000c9080800800101184610801e56f64400120802f7d000c50801e0806a9300069480727d3ff0002a8ea6e400720806b39000b4880e80b1be8028a08000c519bcd4810e73aa2802980e1b2800721a3094000608018e50c18a880060801db3000a148044080bd6700681480dc1055ac004a6c3118008e086ecd70000cc80c21dc218000a40a1840068080139111ffec804608006d996238880240800371847c20801404551800280803ba501f968801808032a70491e88014080a30100b350806699211c003a41c97000260c12640028,
  0x4c884012605ff1000020382c400060801c330995c0802a3efd5c008a08008e90414388004080075500cdb08096097db4d000024801a08000df0800115015311000a05a384005a1a9d480026086644007008002a500c3b48078080033504f3bc8008080742d0022e4807008002ab023c9480f80f232c01c81db144003a0800151026298804e0800065031524c018084a5c03da08009ef016af881e00800a754cd038800a0801c8b04923c804ea262b8003ccae240000c0804c67014208802a188ff40012080307d01bb708012090e1c00421a0208006c08c2b0000208003b901a72c80120806d73002498808408005090117808012080024b041824804c155664005a08000df08000e903f8d100062feb2400562794a8005e08125cb000e34807208004fd079368801a0801093003ae480dc081210f00089480306747b4001402a67c005a0462b0001e0376dc000a,
  0x8024f502417480540816315000504801208001992a2808802c0801979008fb080120b2b5c002a1fccd8000a080821f00075c80320f1b40001e0800281080033b00914d002808035c3000b94801220c19000a803cb40000e1c227402400d5bec003c3255dc057603a040000a0800e71344a8480a419bc4c005a026f5000703dff50003c0888a170001088036098538d00000c800c2bd16c001238b2900006080b213000684802c1d555c002208009710f451880120825b850000b4806608001a508001b10bcb69003e080f42b0029b4801c0801b7300225c8020085ecdf0000bc8076080227501ba6880480823f090000d8801808178a3001848803c01c08000c008001015d1b00803014286001be031c9c00220812e05000660801e1f94340002080079d1f4aa080180809a570004f0801c08007cd00370880800378e800b80ce058001808f192500004882360361ac0388,
  0x8bc384007c0e1e34000c080035f035b7485346309cc000801d63c002a08039bf02ed78802a08057af01d9248058080758b0062648056080da0f00033880b808023ad02f748801ecd35e400120800b6f016008800c08029d5001710807e08002230c72fc807a7c09c000303dd6e000340b8038000e080020b01d85480788c1f34002215ae18000e080031308003fd00dcc50052081b5150015a88026080036d0103f4806c208ab400acd1ca6c000808006f105be148028080448302907c804e080055100837080020856e630001048012461b28002a080207d05d3048066080a28b001118807e01a21c00520808ed300e08880c2136e340040644514010a08305004d43fe0a801a277918400480800313009204802008024c5034444803408023f9002664809619ed200018080010701d4f0800e0801343000d54807e08000d301ca18802a23968c000c8de81c004c,
  0x7527b40026234d1000240b168e90000088060152d98000608150a700259480a20806c290032d8811a08719c001c0cc534000608223ed000120805608005cb002bdc8060080089b0252ec804608000c505179880720f9504001e08067310004c8800818a3e8001c08000133645c080720800d0f5d9dd4802408003590b8efc803208000354a4c50865808000a30892808030055020003808001370d98708022080018d050acc800c03d26c00ce08002411840e8803697beb400a0026e8c00121b100800500837b2b0000f8803c08001cd08001cf092dd10010080006db010f0802c0801b8301d9d88034464e50006208110930016348012080078d02cb288094701ee000240800d21021498800808012d11914f880280668b8003c0818bf30000c080420b0fdc00481610ac002c08044bf01b464801005dda4002a08c220009c329d1800ce081b29f0000ec801208c64c900006880a2,
  0x800883001cf880184377a800e6080089f001d3c800c080044f0163b480b20a2ae0010e08001c901b48c85a208014b7003ac080900805dfd02a860802408057b5000c0880840800779109810801c0800301026d1880083c8258000408059d100768080b408006fb46a0e8802402fe5000382666600010081d8430012c0803008002cf0101a080140800209014638803408013f3002490811c0800b2900ede88024070490001c08072550021d8800c08003df017e80804a0800dab001b34803c0800d3f0019cc800408006d904218c800201ba5800040d9e600024080004f08001c94405990002020c0c00c00567a40030ac19840046019c6801200800a2102410880cc08182cf0005d080620818e2900220c808216612800fc5e9470054e271d44000a0896c07000060802408019490069a88014c731f00018080033717c6c0800c08078850003b880180802af100c2688010080015d01285880300801f3900103880de,
  0x3beb0000801f720003c08008e10033b88028080110b1eead8800e30e8840004b6fdcc001a08000bf8a2a8080f00800a490f7460802808015c100f3308114027fd80020080b327001208803a0346d4008c08164a1000334800a080028164a2f8802c08052a5004ff0808a0302bc004608c7900002082d3850002a4806c08000df06e8b4803a08017ff003c0080360814687000f6c801a15f220003c6c82e8017a0801619000ea4868a08064090018a08010156cc0003608006a3042da48006032ef8007e08007c905117480120f2b68001208013ed0307148020b9a5bc001208001cf0b4e60801c027ac8000c0819e8b0000f0804e081351d000144804a080864d0121a080d01d8f8000120802b31000ef4804a080017f08001df00b139002410fe800034080038b0278588066080031d474c9c809c080083f04ef3c80020802a55000550803aa457ac00144493fc001e3e04380010,
  0x92082300002480301d95d4000808005cb06cae480281d8dac00500e1004002a08022ed006478804605f3ac004a0a3088009c0807f1300082080162d960c0122067f300078080031323bd80808819db50000e080a4ef00020c807608001bb00c558807208000675d8ae481c2080032901560080da080249b006de4803a072c18004e0802fab03e19c8020080ab5b00024480660805f4700dc108030a7b250000c03f3e8008a08116dd003df480b22f07c0017cc383f80054080132d0033a080ba0bd3df5000004804c05d2f40006c68bf8003c0801c45001950804e08000e301f26c80025c52100054655b8800d0982668009802bce8001e080078b001d6c801e08036350014808010106da00026080406d00465483e80800fb50040d481680801b470152c4802a08005150104a08078080016700d2f0803c080139319156880500805c29000cf880043c47100030,
  0x80327b0006e4801e08572f300027080080812413000140801808032990192708082094b11b00000c804a080b173001228810e0802ea30064ac800c14233c00662af6c8000a08283c9000d44804208020690346e080f0100000d71c70080928ca61c0028080090586f4548042082d599000348802a03300c003e02c378046e080260f028f04806613b7d000041e0d380044080020b042a0080160805ad3011bbc80ba08006d35998e0802c080a09d0018f88022080012508001991216a5000c0819945002454807803b13c00020843b5300005880520800dd302aeac81a04231dc00302b3f840004080a079000dec80601d604c000cd8c78c003c04b21c00a801f53c01c8080183b113a24807808007eb365d0c808c27f8fc008a088d56b000020804201c22c00160805b3d0197d0800cc677e80002092b0a5000034801c080051101c74c805c09c7b1900001c831e080266900153880600800c9128ac98823e,
  0x803d3f0040ec80121da990003c377208001e02576400021610980034063d50003c0800277010cf88026090d1c00520801d390a4bf88062080025f35195c80480803ca7003c7c824c08011a50031c4814427f5b400246bca74005808311330000548002023258000408025f90016b080060800be90569dc805407c26c001e0802bcd083940800694067400140dd2340058080b5bb000aa48042020fb800688f0a28009c080060701019080a60801df907a4cc802a08010bb001fb080440806745000898805808008f9d0cab880500379e800040aaa90005c08003c79f7ad8800408002a53d215080cc08010c1250338880c33f160003c08013f3021508800c080085104265080286ca6800050080159b002ea0800a19449c0042080017b66c948802608006b98cac7480044a9eec002608018c708dba8802211b8b400420803ee700df20802608000c70384f48004,
  0x3ba900060280f50008c0800b7b00e0d880125f177c01b408070ab00a6d48042110b980014085c89f0000a0800c0802cff0315c8810e0800b6f0e06fc81fc03b1b4019e1ee23800ec08077f9012f20801eb0f284000a2c6cd0002a01b0cc004408039bb00733c806408000e30800481010eb5002c0800ec30200b4805808021130aa82c801408042e300671c802a48fa18000686a52400160803847025f5080c80921cbb000020802a72181c00040804c7902183480140a1fd400ca063a38006c2a4d700320c5b6f001c208035710048ac814484b95c014a08015370494f0800a08012b3285fe480da080a97f00d4f88052080090702be0c80260800d03095128803a08e01a3000054800c1d52540020080107b00278c801008037ab06a71c80721255f8004e4cb7ec000c0800e9b003a8c801e08013d500fa088026080890b00049c80760800cbb00162080200801d53008a208046,
  0x809af300029480120a1a00001808011470039f0803c0807321007728801e031fbc00065348d0003e0801c4f00085c805408079ab002fa4806c0800f470872a480b21e4bf0004e2cdd74003e063a880054080c6410001d080fa68e02c000e0801fe7000ee08010066fc000560800053033e148022080002b2bd0d080420cb19c015e080df4b000190802a5cfaac000c078f4c001c06adac0038080b0cf00016480641e896406c241c45000342e81c800140801da70033e0805805a930001a08018e50013ac805e0800e6b3f00008056093a04000a26e1400030247aa000600801c8d008be0802c0860019000068806468e500003008002590a64a0805a3357840014059894000408032b703426c80540800061631a4c808c08007eb0039a4800c0810237000424801653ed58000c082656d000060800e080254f0026cc804608224f50010088024,
  0x81707b0002b480460855cc3000030801a0800c0734475c8070080158f00894c806cb729c4002033e50c001608019a90014b88032264bec000acb922000740800bf506ba58803649b944000a08025cd004fc8801e080055d01b4bc808c080051501846480a6abc5e8003c155220000e08003ad041e6c800a794bb0008a0801a93002acc801e08003a9014160809c05488805ac08007c9006630810235e1c40020075a9400a2080023b83568880280546d80012081b6710000b4802c080016101b41c80300f83d4009608baf00078bf7ec0004608000b508001af1c53e50020082d69d0000f4803aad05800020088bebf000040800a327144003c08001150144548024082fc6b0005dc807a82e298000638fc440036080170f001300805a021a24001c0802e7f0772a48014019f6400c608002e3239260860008071ad0009a080e401e7880016080675b00546c8024,
  0x8001af00912c8024175fec000e086e7b30001a0807e1a9f8400be0800119136c98803201dd4c0058307674001e08021590361f8805a0577140008081808b000334802808150b500012c80120800dab071e20802408006fd003bb8803c080094f004fe0808cae9c58013e1008bc01d8080035b113f1c80900801b3100bb5c80720809d270003a8809e085d3910000dc833608005a7a4e6308024082b11d000058800a08016e10011dc8024080051111568c806c0800503003c54805a0824df3000240807a081721b002d04800431e5f4000c0805d3d00396c805424cec400180800e2101ac0480ae0811f39000378804408017e9000af0804625164c000e8f5718003c0a45ffb0000108036081fe49000734801e080146f082958808e3bac5400440800de701cfc483c403d014012e08005b3004120831e08093190004fc809601aa880034080033750ecb080180879795000060800c08007b5005c5880620819e6700232c8024,
  0x80f0170002e0803a36c654001408bfa5500002c80284613f400843a6fbc008c8f8bac003a0805a290004e080dad581bc02b008055d900449480b60800065375aa084241e19c8000e08067910088ac801e080326f051c8080300802335000fe0802868fdf0001208200f500021c804a820678001270771c00a0080048b11910c80447cc00401240802737008b148008074cfc0004084c0ed00024c800e0801bef0097d0808e0801e2f00452480364c9ff800a808009a903d90880d40800305010f7080c407f698004a0801bc500446c8024081bf2300008c800a28bb58005c03c800001c031b7800020e9f74000a1ab830008a08010af028e9c802a08000ef4e3198803e5aa16c000a01b7f8002451dfb001c4034d0804d408007ed11104081ae4bbf34001804debc003e08051790082188028080060d0d0128803808020c30007a8803a,
  0x5b8228000e080074b30940c80ea20a928006a084e4c000ec3e468004e01bae4003a080002b0667f880980800fa30382e883e8358ab800321e87dc00220252c0000808136130021d0801608001b702ed048036b64ac8001e902304000e02a140001208000e5080010f03ac3d002208003771f5258804e080007f080014b0826bd0012054498002c031640002e080003d080077305060500a40801f91000964807e08019a31c3d6080e4080d7b3000958800408000c50454b080300809ac3000c30804e2127fc006608003df930dc88026141ca403a20742a802b87e22b800040800509005d008018080157d028fb0801e080f667003abc803c085565b000084803008044290013ec80320800ae51064188028082315f0000788020083cf3b000068811e08009ad83f5ec8006b824800096199c44005408056ff015ec4809608000bf051a80803c1cdcb80050081d9ab0008688018081adeb000698800c,
  0x38fc8001e0f2384003c03ecfc010205eed0009682953400f00890c0100001c81921ca06000962160ac004c08039cd00b16c8032080463d00935880220c5ff4000608000e90fcfa8807208ad41f000024806c05c034008a0800dff0ec0b880d40803f7d00079083d2080babf001324802852812c000e080dc510001a08064080024b0343688090084dc0300010880140808945005810801609a0ec0002080006d0cb96080520815355002e7480722bd9580126080064d003864823008089cf000944804208028c1038cc88034080085301860080024e8a4c00ba0805c2f005c988010cba168003c7aa81000900800f29003db0801e080543500a58480502f8cdc0052080b21f0002d0801403e8780078080d58b000d48800402e830006c08811970000d881d60800a6f014cfc81ba080313900f91880140802e7f0031d0805a08007ed003a7c802e02df000048061410000c,
  0x801e2506b1bc801e0801d890043a0801608010f3007b0c80bc2c42840078264fc4007c03f06c006e22bd78013c0672c001260802cef000c3c80960804be900463881563c5844024c08023e300072c802a02ca90003885d540002a45df64002a080a27d00ac18805a080451301c1b480720801231065480802a08081af016cc48066180001308000430bcce1009608004cf004c3c800c04a13400401f3d7c006626421002640b7348006e64c9fc00104414bc001a080132d030928805e08031c700078c801aaa9d88000608076b70039bc801812d63c001ea0b730000a0803edb015894803608c181100003080020dc6f40004084135900018c8072b6f700002410e468002c0800359080089f005da1001808001f3115510802a9c1564001208002a50056d880120800edb0093448048a9f354002a0800be1007cd0805e0800239009414801e08001df0090788038,
  0x809e3b0027ec801e080c15b002698800c25d9c0000ad666d4000872f22c008a0806b890010788028080004f064c68807e080008384438c818e034f60005a0801297000e5c80300974b690000148094074fdc014a442770005a02d714035498d47400080800883018e2480360812f2b0000e880a808019b5016288802808000e3080013704c1590012080052714354480020809a0f0023f08028cf5b20000808f8f5300001080100800d8505787080420800517535b24803e08002393c91d0802a0bc1d4001003c21c001403e6fc00cc0800a85027b448024080cf4d000424807608008f5002988814413d340013208001c110fcec80683c2f0c018c0800bb906932c8072080173302fbf08124080009d06fd988056080059f0058ac80160801949003e708272082a02500005c8060080078d914ddc80100800a13332a84802a090b63d00001880440cafd0004605006400c21427c000101478a00062,
  0x645e00005a142ebc001008003f5005844806008011a103ab24800c0805ffb0002dc8038bc39840016080665b001158803224340c008a080094d17bfc0803c0851ec500003880340807f330001e080ea08002ef1ce2dc80780800a6f0925d4806c08023510158ac80305752ec003c8b185c000c46508402d808010bb0149ec80160801319002778809c0800bb73b9dc080060810b8b00020480180808c8f007adc800e5518b8001e07e244000608057d10002e080543614f8004c081ea6f000ae0800c080397d015888806c08009d90080d0800e30fa4c00a2080f2bd00107080720a47ec021408021d706039c8050080a86d000d0c805e0801bef000f48801a47813c02440802bf300c5948036080006b0372008050080043f0db16080e20800e5700459c810eb41680008c08006d900a708803a080214f021b0480420392d0003c080c98f00094881ca08011630150c4803a6b715000620801ca5002504800c,
  0xc04f4c001033732c002a1c3a28000608000830a401c800e13d320003a080063d06ab6c8048093ec40080080850d007e2c801c080026b0ab69c801a08023c9000cb080180d5bc00024080004974a7d880940801c2b00321080b6207f7c01a20801445063d20805a0594cc03360800095326580800e0965a6100002c80600812cf70029ec802e080010108001190216d901387a2cf8019208007cd37dcac801411905c01260800101067dc0801608000a7019884801208080d700129080840800eef00430880141336c0000408018351010e8804a08014cb001eec800608000df08000ef05f3090024a79f90012008152e10010f0806408005cbb71d8880e00800b9b05b058812008001e71262688228b3039801960246cc002a0261d80068079448004008041930004c88054027900003007e720006602d26401e80d4e7c005aa56c70001208000a30922cc805a080430f001d08803c,
  0x24887c007008020770050c48008bc22ec000a080075701a958802a18c924000e080328d054568801698b6740012022788002c07618000340e7678005038ed78003017b468005a7338dc02b019896c00c60917b8028e080028103b4cc801e08001a312dce0802a0eb194000608000650585c08030080421f001320800266475c00a8080408700083c80360880fff000020801e09280c004e0804bf1007288804e0366f4000446d06400260800049080011505cc390036087d25500011c801c0805243003054802a0801181002be0801a04a54c0030088099500004c805e5a84f0001a0801c2700284c80240802f0b02017c80243e362c00520801ce109f5e8818c08010210178b083020355e402bc0800151d1b4dc80140800a31014ca48004080958f00561c807808000d305f994803e08009a90b2e28802204c9ec0024d01d3c00680800683008d5c8150,
  0x1fbc000780873c1f0001508038080026905a2e08036119aac001008013ff02582480361e814800d84de368082801fae8000608004ff0031d4800e9de5c000060808819000b84801808608f90000c48034026d6c006802dcd400280800119092db4803e080238304d80080760800265310224803806635c008208001fd00e5208024080adff0026e8800e90871c00041597ec001a250f00001208002a10141bc800c20d21400766e5908002601e4240058080114504d12480740390d40042080684d00037080ac0800c730050e88134db00b0018408001750147d8801408000b508000d34539810010080b8b7004c20800e0807f430035b4803c24a5ec0034083f6230001a482240803f7903df8483581ec03c005008050530007fc801e0800b1b001870805416214800900802635005d28800a029304000c080011b01004480680803cdd01b8bc800a0935ffd000018800e,
  0x80009d080017f23c1a10006083bdb500058c808e080636d0006a8800c0820fbd000120801804cdd000666bf01c00843e96c4002a0800107365238801e0807a0500456c8044080079f5e2ee48088080031d08006f7005d5500c808073c9000c7c80544cc684000603715000e802fee0005a50fb2c004408009d900274480c007d62c001807a4440040080061f1bed848038080024108c44481b6080172703456882ec08000ef080011921c001001808d0f00032090eedb00001c80880883a6500003c80e405ef8c000e7cabd800100854d61000048800c080005308003e508b7410080089175f0000408192080095500233c817e080207d001620800c08038cf00fdf880360e8d94000c0841d4000208008a5004780802408062d5027b388006310dd40022085f86900004880b608013c301c64c801c08000490d8984808406129c008001f3e40006080177713d77080180850000010020e20001a0835ecd00008c8076,
  0x80bb5b0097b482340d135c0076080002f500730804e01c38c00c0173b44002002d4e400b2d94e5000a40818e830006f8802408019310f55a0802a111704005a08000475d4b68803008012c1001798801c08008efced540804208001b11d010c801e080013301ae8080920803aa5002d14800a08004a9558b8880263bd794009a61cf08009e0805c5100080c80040802eb10ac824805a08f9cc500003084020804e3700056480ea077f5801b806acb8011e08058bd000a8c80d42fe8d4006008003972da1bc80400807dcb0051e480080c8104002212a1700038080a62500122080640800f6b060798802a0800119409d94802608002695eafd8803c08037df0391c080040800b9b00481880184ef7f800e0030c08002808023d5015318800204116400d80803d7500193c801c08002810095dc809c080db8f0002f480a89cd26c003e080120d1748d8809a08004a3012dd4810e0c03a802cc,
  0x800b3f00e434834805a6a401440690bc001c0820dc100009c800c081193f0000e48024080127300f8ac802a0800b03025d58803208032f307643c80942230bc002008009c702237c800a02bed80020192b08007c080486d000840805608001a315ba2c80cc08443f500007c80c4080085921bfac80060e38c800aa080060d6799f480b2080983b001fb080020201d4008408016b503d9ac810c08004fd0b65bc800c0800fa1094464850c08976a900001c800408062db006f6c80060800d8100409880320a180c006408010210823a4804a081dae3000b38800a43ea14007a0801085009100801c295f080018081ce650012a8800808030b900228880540803aeb055120802e0800053080044309d1ad00082641b4000c0800ed10012ac801e080548f0047e0805a0802cef005564800a080924700ab188054cda2b0004a1902dc00c408014bd000f548090080010f080017f0fd4ad00360802a8301039882784a7a78014e036b7c017c,
  0x4adec400060ca7880018050d18007e06219c0020080a855000844802e0800061101f1080f60296ac005008001c107e08c800a080a9df00423080180730800066065acc003e0801d87006d4880b217d39c005a19dca007a60828885000814805e03c4f8000c080607900030080720b577c0056a657300088058020001e080e431003e94801e080164f025f0880180801d3f01a628800808057af00222880161ada5c001a9f9688003a0800871008bd4800224649000281114800002080efc30008a4800c08005a70309ac8024a396fc00280845bcb00003c800c08679c0012055d70003253f6ec001c257d5400200801d710059ec805e0802581003a68806808001b100a538800c0800151080086900f411002a1662a4004e08009f711f9e080780801ce11ad5b08030080015d017510800608081df0156ec80180802f4d0009f480e208004090051f081fa,
  0x8005990094e0819a13576c0316039f00003608114f5002e44800e0818103000658801208321550001cc800a794dc0002a028614005608189010005c080366c3664004c082e3450000cc8032080215f06ffc880c4080026b088410801208004ff00e2ec80080812f9b0006a4802a4c8aa800c608027b907b03480ca231198006e1bdb34002811a1bc006c022a4c0066080352d000a98806045d8d8004a0801b4f18213480520809929000660804ab2092400063ead4006a004ec0000360800f2500699c801a0800a97226be0802208003c701d6c4805011ae5c00100819c370001a4800e3cfbc000dc086feed0001088026109534000a1384c8002a08068bd01685480080801a690cef44802a5b3130001008286510000f0805c083021b00009880824670dc0020080c4a50037e4801209243ed000010803a08cba400bc0830413000944800403a734000c,
  0x800a990542a080560913cc0016080025912de7880303830b800540800115028d4080c80806dc1000f10803408d328f00001880440801c730036408070bb69200212a8d114004c02565c0002080969d00c4a08012081880b0008848070081bae700009c806c08000b506cb4c8036093f780212159a9c003a152c4004a60207bc002405f33c00240f2ccc0036434f48004252408c001c0813e370038c48056080017f010070801008005d5011d3080260841ba50000c4800c02b9fc007c0815f2300017480a2036c90001e08075f500056480620803d6f0015b0807c02a0180050345cc80006a9708c0034307f8c006e08000c7080030502cc69003006791800161dd864002008008bf08bc3c80ee27894000480800641029490801213afc400120805003012fd8800e08000ef02497c807e08001a500ab1080ac0d0db8005a08023f30016448432,
  0x80010d019268801e0de854001e0800805069850805a085260300031c80180802dd300479c800a08020ed005aa880540801d1b0266d08044c4d948060401a9a0006808010b100c65080120895815000044800a0207a8002607c63c000c087516f00002c803004fed4008a1195000036086746500007c801006351c000e0806629008d8880a80800151080052f0142a900ca0811aaf00033c8006125058000e08840c700002c8058080089f5b836c80cca4b92c0042080006504218080120804613009774800e0800c77922640805808000351fa8b08050076ed0001808006a3b11640805e10032c004208001df22c38080360800e6b00ffe4800e03b558018c384c20018c0800ec33c17388064244e0005d00800425004620802608003a95c9b6c800a100001f772e00801208005151930ec8054080079d006ad480600377c4005ac351c00002075814003c0800935002bfc802a08021e90f4e108028,
  0x80032b007f6481b408031f70157d480364c848000600af8c000c603b7b4001a0ae2000018080152b004db0801827242000c00800bf5311f60800408000c103df08808475aad0026a08904f10000fc804808006df10bd8c80540800773057e4c815c080025981e52c81280fe444000c08008cb3424ac80a0080018d015504806846b5b4000614ce1800220825f7500006c802c0800fad05e61c8006080008b3b0fe080ea214a2c01080800eed00236c805a06a078008e053cf4010a080096b1fba58805808007274a9898803e05691400580836b290001ec82fc081381f0000c480d018e124000e3651080004080008b08000bf569c4100660ba0540066080122b083628813806c67800ba084709300003c804e0801271007998805c08018e5000d70804607902c006c2054dc002c08094690007dc8060080037708003cb008c85002e198be8000e969d3c000409509400b6,
  0x4fb7000360803f370047d4804209fe0000a0060e4004fead13fc00ba019d10016a1541a4003008029f301f64c801608025cd00825080bc0814ad30014a880180e41a8008a0834c3f00026c80300fd45c001e0800557002b58803c085360004808018df105310801e080d17d0006a4800c0803b1100175480100802bfd01d72480364043d0006008086ef0001b0802408077e900e3888054080014b080050b021f010002080118100125c809408388a500006c819a080247902a6e0802a08001cf06a144811808000ef080033701278d0156519e70006c04d8c8003008039cd0533e881260809a0f0056dc815208f3cfb00002880dc01b030003c01afb8005c0801ad7024b2080c4080043f0070388098080018d080024b01e3e9002201b8f400aa082df8b0000d080604a2f90002a08027b3001a6c8024174efc004c17d36c001e0805a5b0289e0805a76c98c0032a2e908019e6eda1c009c,
  0x524700068080015d017000802a0312a4004e0801c8b006890800a080291105d51c80541e0d44003e0800a4904a9d8808a08013c3095354817e5587f8000ec9f56c00245f45cc00220807dad0038a08006080344501254c80a8080d5c7000da48056206a28008e5a0c6c000e0803a150540e080ea047254018c0800ed1003af480060e22e800220aaf9f500000c80060800c11012e588002080033b02159c800a11f880004e0419c400020801c2d002ea0800c31f9a8006a080013d6cd194800c0743f4005c080118303d2dc814a0806283001430831652e714001e0807d39000588803608003051711bc80900805eaf00078c805a14851802d0021be8006e0804c93007414804c0802507004f44800c08082fd00434480bc0803f0d0003f48016080003b080023903ce8900b6021bfc000a08e5085000018803008001df09454880120b5f8c00200807ed3001d9c803c085291f00008c8036,
  0x8000a707f2b480200fce1400a60847b13000168800e0800eef3c3e2c803a05f808009208004810c2d5c8156080bdcd0025a882bc08044f9023dc0801e623d9c003608024b501c1e880360e7f6c001a0801df50eafc88022027084004808005a701f82481740804a39001fd4825a080142f009d4880183ff2f8001008049df013c98800e08002413588a4807ccbf5ec00d806936c001aacff4000100806e7b00672080020aa8040052080026b075318804a08007e100b60c804c0499140054080064900afec802c081698d0000c480423e178800a2081db6f00058c80bead5278001e08604c008a08037df000558875201e1fc00161af5f80014080146b001ac0802408004c12bde78804008002d7077058801adc1a04001801a90c006a0800049cf3b408002086f8c001608b49310000908054083f4310001c880420a5775f00000c803008000894b5d9c8030428cf400ea,
  0x1700c0002209ab99300000c80500801dc5000a04800a2413380038131848000c080510b000ac0800a168e64001a0800409005b88800603d8dc000a080047f25bc1880ea52bbf4017428ec54007a080082101530880c0086708001c62079000020800593002c2c801015fd740014081f85f0001f4801e081b27b000c0880462bacdc0116080042706eab0803608031910005fc8010080d259000ef4803e082de2f0006b8801813f7f8005a01f454000a84e5b000ba728f1c00c0034494003c080753b0010ec8006032dd804ee08002c5818c24818608002810077b080400800af102b590810437d0f8000a0829afd00006c8030aba254000c08019b1107cac80726d9878007409b590002408000d31ab508800a04581c002a07fd40003e08004c77188f4801e080401b00893880180e2808002208006df043bb480740886c750000448004,
  0x80040f0ce9dc815208039b30476c8806608018eb0067ac801c08137cf001a3480240800a853bb314804a0a7ab850000088168bd9878023e03ca440026080012501e460801209ae1c0034021ad400320284b0016008059f5000510804277162400020fb60800183f34480028080491f0004f88320036898011e08272750008ac80680821c0b001094802201ca88001e08014b70105b48068080016756ae9c80100800d8102a39c8006080010f047ee080120800fa702b0a48096080013305139080080e4980003c08001a5015f6880940868005000060806614a83400aa8bfc40006c283a18003623311401a208680800122f87340098080050303ec748016a71888003e05b9c400ae36f2600024a69b88013610000534bf1bc80ea080893900ec2884be08006a10c3dc4800a334f98000208362ff0000ac800602a008000408025270030908038,
  0x81558300303c8518080007117b4bc8016080279b013a8880120265ec00183fde9c002a08000ad0800209161e5100380801b4700a460802208001f300f02480260800409011230806408003e500ab48802609c0f4001e029e0000849fed98018432efb000de08001c9227f1c800608f8c65000018800e4055140034b2506c000e0b5d980006080130d004564808a07f9a8000608010af00bf24801e08022250009208006048154002208008e9002130807407734802a4080388f045f60805cbd7208008a1e0f6401de080bcd50005b8811c080026b039520803c08184e70018e88024080116f4229608006246d7c000415ab8400840806d4f000744804408002ef0198bc813608008834d6670802a080f74f00111c80c60800773302e50801e02c63400840800097019d34800e80a37000fa50c6040014080844101562c802e0809b17000708800c0833acd0000c0800c080138100169882d6,
  0x80285100171c80060800115113538806802279800460204b40038080074b00ddbc80100801eef0018248062080363101292880840800119075f8080300447e0005a0800a810026a4805a032518009c06758000b80802cb30334b08042681d8c00440836fc70000c4803c0cc5ebf0000048028080017b2f86bc80d20663a80080518df80252a427b401d4b38244021008005d53cd2dc800408010a500c2ac804e02be7800500aa7b8004608024a1008f9480840801e4908c22c8008082768300010c8016080029305680880ae12696c00780801b25003abc807a6f49880084026650007e0801597001484803408002ef0fa6a4800c08024bb00060c80060800ffd042198800c126150009e08273d30002fc80340803109010b6c804852d1fc00b009b78c00463211500104060878007e02536c0024080031d00634c805a9e4c10001e0653240040,
  0x80075508d600808008002c504f30080a60b2d340098092e9a5000014819e2cab08006404db80001a0806c2b00616c801c0b73b4000608429a9000318806c08006b902ea70802a6aba8c00080999bc500001c80581be1e402be080dfc7000ba080f608006cd00c53482d61419d800140212e00018685cd0005a919d3c00066a4630001008091c1000690810e086d41500012c81260800c6d00b268809c195c30000c0800d2b16b7688048080048b00d0688026080018d08002d70129c5001e0806c55000b00806001d14000660800c950efd1c8012049030012c0800851002888819e8818e400120800dcd0a3b88805208715550000248002413cb0002217f9dc00680472f4003a08000b59aec78800c17211000b60800ed5194494801e08002233b1ce880c40800d4f03552080300800edb0192c0829a083a3730002f481e002130c005408016390260f480e605b618000a,
  0x81683d00014c802e08009eb0069788012076c440072080378d04acd08038080004f080014b31edc1002806a4d000c8082b3250000e082da33c63c018208010730112a8826209a06a500000c8006080001d08000c519ec190002022904004602737800d80800dd3001e1881ec083040000c08001c100b688801e0800a7b10326c80120412f8003e0b12bc00280800355080059500e01d001a080824f0003c8801e080d951003e7480481177f4006608000e502461080d208062950027a480060800a6f019580800608000b508004fd0239b5005e08016f701a4a8802c0804be50003e0803c0815719001d9880ac08006ad02ba1081fa05f12c00460803e330392108002082c3950001dc802a8b8e78004c082f9cf0001e080a4052808007c08009f741d1e081ee083314500013c8120080074f003944817a69065000b4148568002a080beb500017c801e0800685026f9880040806f9d0006f0803608037c907269c805a05c070006615ff540072,
  0x8195e9000194801e0801a4d0024c88052605e8c003008015d7002964809c04acc4005004fa8c004c076854000c08020e3069c54811a0831a390001c881ee0207d4041ed5306000c604d10c007231a310000608012d1005ab480020805aef00dea080f058c040000c5f754800460e7294001a080c59b00309880160803d3f00176480021b3f58001209aff4003a21c5a0000e0801271002f8c80060804d270090388036026e84001c020784007a098bfad000020804c39163806a4863f800012c72fd400067d495000600f767000a8d7c2400006048a64000408000bf08000d30e2045007a08004490046288016081486300023480140801b59003454800a321570005a0807af5000714803c0aa2b9f00000c802a80fa30005608003550800665004a25000a413d90002a03aeb400507a926c00700802ea300087c8014,
  0x80901700a87c80f60800727016a988034080a9c10013b0801201d814006009b88c00c2074a980048080008b9f7dd882aa0807cf7007884807e080013305d0a881880801b411077288118024c48004e0800851003a8c80ba69c4c800320867b4900007c801c0803fe900384c800c080061f0045548206080834d00126880480806c770004b880220802e03042c6c805a08000b3080025902145100020803143007864802abaa8080006089e66300002c800402784c003e084d22d00005880280800b7b00d6c88024080f4550000f0805c40d398006a080035f0800647005c35020c0808321009e7482ec2c8a94001e173ce800542386500060225150008004a590005408009fd001d188066081e205001294801008014a10217148008080004f062e5480c00b71c4004e08019a321bb908084022da80096db1244000c081379900020c800a080078dd8b610801acb97bc003c04b1fc000a700d10006e,
  0xc3f44100000480040801b23013bfc807e080259d003720803e20a88c04f808072b30092b48024080044f06b86c8016080332f03174080140800469664928803a0801e2501bb4c80422a8160005408012b3024af88048c7db98002a08024b5003bdc80240801ce100123c800c080006702a3b4803e08000df034bc8800a08009434d322c802a080686b0126f080d80c44a0005a080312d01d9ac80c2c284c8005e080328d000bdc80140ada2c005ebb4a48001208138b3001c5c81f21512c00072080078bb42b8c8014032e940042080c0310002b0800c08000ef00ed5880820802bcd0013ec80180818c40062081abff0010a080a008024cb000c60806608005d16803dc807e08092030007f881ec066840024002a54000c273bcc400a6080006508000fb8b9711005001fb70000c080307d00075880ae08003e500578c8006080dfb50005508004033378004208219650000b480f812e34400ae040dc8005a,
  0x8059ff00043c82a0080092b00d744836a02df48003e08000831751ec80460800c2f146c70802c074e58001808002a10078f880220aa035300000c800808008830c4a2c801c080648d006e948002080051b1aad8880121361b4001831b38c002402863c00063c4db0000a14c9ac003805a7e4000408007e11c5fcc80120807f15009c00802408000e508001751405f9000c08027370032a0800c10bd98005a0804ac300162c80248fc4b401ec08005c93d6bfc813806a62c025808001fd0c018c8132080ec2100033080d2242de40308080044901522480180803aa90076e4804cb054c4001a084eb7d000280800a0800407188364800208004190bf998801208000c1889eec800c1b51ec003415cd140038080037308003d700eccd002208024430008d080240a8c7800de4fff1400324969a8002808080cb001488801a08011c5000fbc81a401991c01140800fa300241c804e08003e501ce2880ba,
  0xcc71980088a5fa38031208000a38c940c8020041b4c00d008520f100003c8078080c93d000384800208000df6a6340801202a92c006c89f2ac00a6044238001a08728a10001cc802a0802e3f0047b0802a0805dd701f27c80040803f4100aee48002080002b08005290b4af10070080169708ca9080d2080ed590001bc814a081d07b0005588318088a2800bcac6f30004c08044bf0285a8805051fd58002a086f93500017c80480804115000a9c80120872373000050804e080051702743c800c08006fd00d084801c2c9ae4002c08045bb001c24803a08001cd1b9f188050203578001e08006d91b808c8090100002548e3d4801215f86800241f0cf000424ebb24006c0823cb9000ae48084046da4000408007cf0597fc800e08019ed017918808202d0fc00a208001e70191a080180800b5d010cb0802a0800b7b2b91348008a19d1400060800bb9842200813e72269c0034035e7403c8,
  0x107340002a022bfc004e08020ed003b108026624254001048246c001208000a713d640808a0800059514b54806c035ed4001e2f209800ae0801efd090a8c801408005d502565482da08000671d78a0803e080032900e234804608000252a86e88054080a24300057080480800e5d3166e080502ff080003c080014b080051700d5e900280800c830025088068041978035a2d9784006c0800107072b8c80969c8fb00192080817d0014cc801c091f75300003c800c0c60b4001214818800780808131004f38801ea2b91c000c344604002004bd1c00dc025e3c007208010a30198d880ce05905400b2202ed8000801c3b800120804c61002aac801008006cd1212b48032080041903d240803c0241d800b20800bb90108cc828a0a2a4770000108120165cb0005273cf5c002008003a9346754800a080387d000af880440805eb7000350800a3e5f74001a,
  0x3e458001802aea8000612be3c007e0272e000a008000e311a4e08234080315d000d0885180509a8000c08008bd2e2c50800c0ba088001208021dd0108c4800c7472e40034c3fa4400141a1ba4007608000a3026ee0802608f038f000014805208029a700ea90805003a450002e0a31dc00420800445009c3080540562c8007e2e73940036054ea0002008462190000a08052167eec000c080107300cda480320466c0006a080052704dd3c802008a7ba5000044806c7041bc00ae312a48014a3c4e6401da080258d010d3083ae0800ad9007a44803a0322e00002080abc5003944803419abbc0042033d50000c50be78002a1522ec0030105f5400505f77c40108cdfb14000a2eff200050140440002410000c12226f88040080055d10be2880064efe9400722cede80024,
  0x80ac1b000e0080060a10c71000014800a08004198dbb20802a08014b10011f48186080013703288082880800101063c90823c0866d39000068801c08185ef0003c0800863e6300016ac79ac00263db658002a080f8630010f4800496aa7c000631605000187d98e0009e0409cc013ea76098003c0219d00012081d471000524801e080609d0053f08036080236b004814804cdb00b40060080008b08002410712a5003008079ff000cb4807e36ba90029a080ca9d004cbc801e0813679000d808038151210004e0fde1400101673040306080163d0cfc488234ab0de000620801e4f17a37c8018c72e240028080f38f0006fc8032080565f001e3880120fe2940024087a69900011c803c08003fb0317fc802a0c080000581d38b00078080f01f001da0801a3a25bc00221ca6280020080091d002558807008005990f7cc8802a080fa0d0009e4806808002a108003d700fc4d0006,
  0x814d3100322480788a48d4001008982f700008480123a267800d208184df00093c801208001a3024810835c08010af00804881e4080006d113df0803808001b708001f7010f410012d60d9c002219b07800260593bc0016235da000143bf2e8000c0803db5014ea080241c1fd8002a08020ed0060ac804c0800281290a9c82ca08005e70069d8806e0801d9f000cc480ba02e8580028025f38002a08002dd01dcf48018cabc84001813659c0002080010f03db80804e30e6a40018080772d0122e4800a3253e0007417a808001e08054370041d480060804faf007c9080300800af1004e10816602358c009e9f8d3802d01eed88012c08080ab007f10807808000f108001eb00f56100180802b97014030802802dc60007a9dc474005a0830f790001288112085a5ef00006c80060a3e7800724ddb1c00de1e6d38002a03e03400c00812ed100077480aa,
  0x800419013908803e0662b4007808049e1005374801c08082f1002d9c802a7d91c0003c08eb7a70000188080a88d9800660816411001d3c808808003a963df4480180829a0100006c800803f6a4006c0800dd55954fc803617a298000a080040f006564813e0800c2f01f488806c2ac60001d60800949024784800415243c03ec093f21900001c802e0915d35000018801e025bb4001808020ef000d2c8086087873900002080f008003770a5ac0804c745728012207151c000608000d3020528804c20000056909c0800c0815be1000228804e0802b31003e9480020948980012080131900ea4c80762820780032ba35440174d2e3e40106028860003e5aa60c0018080263f0f275c80520800dc70089d080b4080baf1008b3882120809c670002448030083ee3700020c811a500ff0000c6cb278002e080110500a92c800c080366d0189fc808008015410088dc801608005291008d88026,
  0x800ed13035f08046080115902949c801e31afe80024d74ba00030126780002c25655800708cb1e8000601a3c400140823b7b00017c8022080009714d2d0800609bfdc000207f540007008014bd00e0a080560804ed7039f948244081700b00012c80025381c80030081f51f0000c8806c08026c903f010809605426c006a08049e5000330803608005f3775a7c803208089cf010e208052080076d01944c80c667afd0000c080123100e0888020080017502b0d8800602bc3400c00272cc026a0ba4a8002a08057010017d48022080006508001371697a100aa080189d06de8c804c2f1ad4005c080068500410c803a0801051031d58801e6b646c0012086e10d000138811008004cd023fc88300080059f783028800670fff4002e08004e1019e608026081288900070c80348ad464002a198558003c1850a00044a603d800520800b3f31c05c800609de05d0000188018,
  0x80be930008e481da1fdf18033a43505400380802e33001214803a08005cb0455a0802aca9ddc004e0800bcb23655080060ce664000e08054110082d8801002d67800380200180088080011500ecb88020100001f843d188076537474005c0804fb700197c8082518580001a13af2c002e6f17d00008080152b000b6080060800a7b0015ac800a0a95c00138080029503a890800e03f1b403e8080281b007e84808c08027a7016b648010080394d00ac44800c04b0e40102080994700249080841d200800f808008e12f2a38808a0801fe7024de48054083a8e300007c81140801093000de4800a0804b3b003ae08006905a0c0026080247f0348f880845f8c40001c0b647800140800089039b60803a86255400480875faf0000fc8066080035b0047108056540c04001c061efc0066080cc8900186080200da96000b4080038b1a31388454080224b05c49081d0,
  0x8005fb080089b00295900660801b41163974800ec161b0013e354b8c017299aa1001d6080063d063634803a024bd0001e0802b4f02b50c808608028db041d68801e083732700052480ae0802ec3012470800c9b97b8002808080ff00025880484fcc38004e1000c070390e48036154650002408006790076988030080602f002988807e085a6410000cc837804b75c028252d808000608001fd00ae9c801408029f3006af480361d2b28010e080296f0005cc803a06c798004829143800180800f0b00c438802c080dae70003b0802418b81800a2081c415001874801e01a4c8000408011a51cd700808c08936c700006880b8becdb8002c12c9e0000a0800ae56ce8a4804e08002f9005730802cbec4f80162080f46300022480405bdf7c001e080003b07e648809e0803eef0005b4804e88f4c0002a080051762143480181fcab4000a072d98001408000a707870080ea,
  0x81ca4700065480440838e9d00047c809a08002b3010530806c08003fd010ab8803201b56c0112080243d00423080fe081be1100013483100800d1f3c6b7c81fed61c2800a8d1e81800201611e800420823ccf0001fc8028080743f00e7b480380811c3f001034801e080723b00780880121a34c4002a092f4f7000010819e081f9b500079c806a08000432559c08008c387d0006a0fe70c0018276144006208029a70244788040080481d00ce28802c42fd7000be07bb94000c0802ea500ab54808a3176e8000e08001eb0090ac84c2484ce801621bb77c001008c424008c41b16c000a0800f250d77a880ae08005b305304c809c0803d1900632480780803497000834805a08034c9000780803008019b1048ba080140800dc979a758800608003fb003a2480be5d41d000620801c81003a3c80ca080c27b008d7880060838b730006cc800c0e5e9c00380802a010193b480427fae000004,
  0x30f60007ece466c009c081893d000e34806209db2b9000008808e08002770b12ac806c0803e3303656480420800e59013a708060084ca71000390800808000c10800259069521002404d6f800420800f950331dc8004193bb400200fc56c001e081e64900019080540800607003d48803c0198b000a60800e570642e4818008032cf0012cc8012037ec000328e0ebc0060080035901ccfc801e3b1fe00022085c1fb000084835a08003d7166ae88168019938002c091b3f300004080240805723002788804008237f70001f8802608010f3000e0c80126a286800120357ac001e083456d000338802408019990debe0801e2e7fa4001e05a368000a083d5d9000054808c01ef94000a055f98011c07db30006608077e100b7d480300800133013bbc80400801b31000cfc800241e1c000284871100080080017500b5f0803c0801ba700378880120827ae10003d4805a08688010000a0800a,
  0x9234000320800ce50080ec802208a000d000048805c080029586bfa0804e2470dc03e808057d100045c8066080181302947880329589f4001c08a72d5000024802c4d36740006080164f005c38808e080033d0474b480260839c00064073098001801dfb8005008003ad0f2b2880247a7fa000165041140008081f3630001648042c9da200040080f599000120808408000f108008ef0126d90050688288025c0802b7b00054080540197880056087eefb0000d4809408016330179dc8344081b4e70005bc80360c6a900034080321703d908807e080539f00954c8020614294006c1c4a440180182b0c0030291e8c002e080020b00f5e8807408f3e3900001080909b8ab000160ee85400360a6878002408005650d22d0800240ac3c003002911c003a03b328006655ac9400680356cc023415d97c01f65869980084,
  0xf729001a002fff0005e0800bb9815b44801a08001e702f06080a83c56f0002801a340000208001b702f0a4800604a6f0017a08000b309002c8040037164000c01af34003808062830003348066080a9370004a881ae0fa0ec00262bf8400022024c3c003801e76c00a0080b40d009024805aa10b08001205fa6c01820668300030604d5000280801e3d003e40800c185958007832afd8003c080003508000ef0a8541017c0800eb702b748813e0801f6702e00c81b408002332a767480743e0554017a080098f08d3b88132080109d001e2c802a0800115092950803477da98004808000e503a1e880d808079250192a8803008405950001988048080025f0172c8806e03230c005a630f38001c0802303008e50800280ca140082080181d1263a880c00800f4700565882ba08016af00134c800c56e5f400122b09a8004602f3640036,
  0x2aad14002a080b4f700296080a201b5740006083d1000160803c35016cd4800c0800115080015d03042d008cb08afc00100803a2b0008ac804e080154100ab48804209803f700000c800608065390017e880c60800f59001224806e089840000c0806cc70005788072024e5c001c033a1400380807b7700652480720eae68004e08013d906098c805208000a3017928810e080001f13f1f4803c0fb10c035408051f5003f3c83e406156c0026b46db8000a080064116c5fc8092152b900018a52240000c08019b1013d0880a808002d74cdde880242d01700042264544003002aeec000c28e1640036080050b2f83888040087464700010880180800a61077d48800c7d0ca000e0033da00016080215b0006cc800e10403800060ad9440016080141b001920801e19743c00140801d4b00ce1480840823fc5000764804658be2803aa3b8f6400e2,
  0x802b9702d484800a08008bf003ab0805a080007f2257ec80200802a5500256c801e08000250bbe408030686b600024029f08000a0800239188c9480140800d2b2525548024153934003ab93b2000ec0800e1719634880460223a400260800959003cb08082baa29c01160e95c0009a08005a7020244815008003df0ab05481a6dbe6e0011e08182830001d482c64c57b8003c0386600006082bd89000c74803a453960004808d1b330000308024080058f0027d8804a0ba344003a03588000480ea7b00030090ff0005008003df96b3f080661df12c0024080de5b00024480220800b9314bf3880d829551800fc081c0fd0007b082120802ba904d39c80700800fef13e42c80e0113e7c0004a9e56400563e85e8001808397690005a88010a334e8024e0800043080006b0fe83d0138020774018a080110b2677c8800ebbb1540064107ff40098,
  0x44d278000611fda4001e0801bd9020f5080be08448af00048c80ec0d6a6c004c0804577001194802c6d11c4000617b7e00066033eec00fa080b1310008a0801e02d18c019a6c779002b8080a9eb000700805a0e73a4004206b278013607a664005a048408005608a5fc002a0810133000808802a084183700007c802e082c77100007880541372b00042084c2d700003c801e0802dc7031a108018174a20004e080dcdf004e9c800805eccc004608002f9026778804451232000ea0842ff70004cc80580800907001b6c803c0800013715d0480b6080036d017f08800c0801d7d014f60803c08003d708c018807e1a3ccc003401f22400b40805d95000d2c824c083df5b0000b481f20831aa50008a081d60c9fbc002808034bb008694804a021a90006c0772b800300800ce50021f8807c92406000740809c7f003b188010088eaa50000d8804a,
  0x42d674003c080077909a32c802c08227b100037c807e1edf40007008000bf08001a52a4fe10168080040f054ab084dc0a70c41000008800408005db4d34f08098080003b08002a10704e1001e080038b009cf48126080007f01f7c880b8080b269001de8803c0899d6f0000308020064e10000408024cb108048805041f3f8004619b00c0074346304002a375100004242b104001602d69000141b668800303c6f5800400f3a6800e4080008314b680804a08035bd014eb48064141ad40044af379c016608001850192308134030f68024a02a5c400080800119756ab480460803e230024d880780803029014088811a979854004208000e3020850802a137814006610000b50db450801a08193fd0019dc80461f1df00044085977d000178801e03984400720800c77166fb8801c08000973ddb50803e030f1c00c408000a701ddfc800e518e900012080031d009754802a,
  0x801b73004f0c8048080002b08b75480180800dcd0011d48030b75e3c00580986ac00ae0809e8f000ab0853c080cde7001c2882940801f4b003950806c08007790640b8802e0804d2f010a1c8002080035b7d1fb8800c080680001c0801c550a57f88030077868003c0322b000aa11e7ec0016024db0002a08045af001854802a0800f5900d308809e3a4dac001c54cd74001208000fb3fd35080140802ce3000998800c0802be7014230805e7ef27c00ce08001b7016738842483577000a804008000500800a93002f2082f80784500006080399b0068f480300809557010f8c8080045d1c001219cf6000160800d2b08091c8002081c1b70015d0801c025e180020a07768001271eb34001c08002815b8bac801e08724630001208050080006108000b306f08100062d668c003a0b6400003c089f67900001880201a2c18000608eea1d00001480220800f955860c88036,
  0x808477000e44801248ac60001e08d98c004e2b10980022083addd000144802608025cd04bf28805401b0b000720801da703b494800a158658004a089795700004c800c081a77100075480420803fad000398803a08001f3a17e4c805c2552ec001220bfb8002a01d63c0012133820000601cb14003007b35c0084bc5c94008a08072d7005b4880644dd1b000c64df01c000e083a97f0000e8801213da7c007602e42800022baa8c00d008097b1000dd48368034a5c003411d2640114080013908003cb00bbbd01ac21925400e80800b29006aa480680800259017114805e08397ff000660805c2753a8008405cfe000100800c770060c0801482a7680088080017b010758801807d7d8002a0802e8501b0e4800208000df109600804c0800251045b8880321cc31c000a07fb900018279e40007a4d82040018,
  0x3ea864003e0824ab100012880281ad9180042021d140072080068513635080800800eb70291d0801e08006a3b71ed4808208011e70636f080083a996000a6080f821005cc48012039510000c240ca800a8091d5b300001880de0800281080035b0080c500da0800419003bf8808e03cc0c03560800371028f9080f60caa54b000004801266f200009408008bf0252d8800c1a7cc002ba08022e100094c80225b1958000808003d788ab1880060830c7700004c80220816325001e18803801d728000c2937e000340a3f6800080800907016e68801c080001708001cd1c26f10002c1ee2c0004080bdef001104805408009ad0cd86c80660802501015810814a080036d08004490159b5007a080087102cf788142080009508000e3b29e8502e808021b306495c801e080283f000a388060080092b01bfd8806c13d7c0000608012cd2bead4800e074ae8001e033a9401000800a990d170c80026f2e58001c020820000e,
  0x80edf70005b0804c03130800500a6f180040080057747de5880380bb6e800ac06675000300badb000140efee800400800115010e18803c023d30003c474318003808055d9000578801e080025901159480b4080003d18919cc0ac0807f4b00a05c801e02bd10017008092c30016d080e4b003a8000a0e69dc002a26bb000018099ff000300812dc10003908030518790002c080169328eb988036024214000a08004bd00ea48800c080017b068e208020ac736000c608005f306935c80400c942c004e080028d01e828804e081b97300083480840b256c0042436bf0032a310d0401ec0809c9700a53c800e080a033000ec8807e074324003c1268e40012080146f0ec9308018080013707180080161192ec0038080253d02d26c8192080102500fc4081f26784b4001e691d6000282b101000260801ec1000f348070,
  0x5dc878003c080bae3008a5080480803c11001f6082c208169b100056480540801505001ac481b60800161080023303ab490272d6358c007c0728640014055964000a08000fb080024b017f1100060f67a4000208002cf0074e080180802669034eb0804008025ab0060f0808c082e357000248801808021c70e18388042a129840004080a85f00186c804e0804be300b7c0800e0a25540012027e8000424c1024003c35d77c009608438801366bec2c027606420000740f1bc800303084e800165767a4007e055230003e08001cd2f824c81e008004cf08614481ec118e7c007e207380000c0800b5d38d1a8804e42d8940064113a3c003648d308003c08009a31252e08012309414000608002090253b0802a31ce3c003c08086ef001554803c0806ca900021c80140800593007c9c802a02eaf000427534b4034e04e01000f0,
  0x80dc93003a7c801c080009501c5848206a2ca700372080021d00814c801825defc002208029d501525880780803d3700e6b880360a70b2100000c80020800119246188800a0b7bf400a40818221000a6c8028c1c494001808004cd007d948078080018d0fb67c8030080011508001e70731f50020743a2c0016081caff000ba080080804483000df082dcb377a800e408001f70800259039f510012d60664000408000b50361ec801a32a370001611affc00063565c8003c080abfd000180802a08000d3020904803c0397ec020a0803ee1001f2080840800d3f005448804a6c7aec019008008210d239c80540800f5b047d6c81be01d840000608000711373fc800a0800eed30ace0800e06a1d40048815254010608056330064088020807d880040080044f0ad1788042249c5400140800cbb0302a48010080003d26d7d4804408031430005bc80be082d1ff0002888024080005308000890632d100ea08004e1003c54804a,
  0xbab6c400124472580176080bef300097c801c35af540014043acc006008212f9000df4806aa9e43800c6081ec73000804805c080e2af00013c802208039010296108002080180707171481da0808293004b5881fc08002b300972080240801f39004d8880240205b0000802330000288562300050080c3d1001a308034080568901ea68806208418cd0000f4803c085d5c003c9ddd2c0010023ae400ae08de6050000188056080188503bad4828c08007e1c2757c808012c8cc009a419e80002408000ad08003c7018e89004a087ed7300001c802a080097100c55080120803805014f2480b40800bfb05f24c8120d76234001c080384b003b7c8002d8975800043579c0004a086b63b0001e48042032e58003a7f06a400240273cc01088b5dd401d608001df011e1080945f3a4800480845e290000a880660805fd5005754806824f5e4002e080001308000adc780014026,
  0x149df800580800f4d002f288018080157d000a688032081efe50000ec801008023bf0042e4801a080050302cb1080d602b014001a081112b000c50801e08014330ca13c805a08042550003a080900800c8323ddc0806a4a117400ae277410002008000c7c316d080300802605020a108036080030100518c80166563e80054080065304e5d0804a0806c77001b14817466ad44014a0c66200094042e880006059a6c001a517be8005e08029c30020ac80060812e9f000ed08008080c62300592080ca08004eb00968480785fce4401a46410c40008aecba40012494120002a080098f347654807e08006850126d080f6080362300714482c40800a39d193bc801602c4f000260802f0b00c7cc801c080846100102c80362ab28000420800a1316a72480b6080b281000470808208003d100a464801208010bb0df818802c08001510378b0815c04e788001e0868e7300022480160760b0008a,
  0x801fa5008068803c08005b3115c40801008001fda648208044082d5930001a8804208001b7027dfc809a0800089043c2080ea02ee54003843022c0262118c3800245aeeb0001e08030b900636c803009aaea700000c800c08002cf0aae14801808a6aed00005483208dbe1c01c204c71800f67ffacc001e1c8dc0002e080059f02484c801e22e408003208044d7014adc80700cae24000205eae00010a6cd40001e0b9064001408008c30028dc80289cb10c004808065ad004a3480028d2d38005408051b9001ab08066080c27b0008d480ca08000e5541e9081c808f6ab100006080cc101bf804a408016bd1923008012586fa400560806209002150801c0800dfd113cb8801e4092e40050084a90b000134803008072fd00c65c800c0b09a4000608013f303b25880724da9d400a694ef480014080025927e140803c0812b69002a68806a3a053c0056,
  0x9762c003e080028308007e10077d900220865a91000084803c2f93ac008a08f898009c5b32c0004a0c612d3000004808a080010d42eca88048080392500bf78807639cdbc0020080010f0146ec80de7bb020014407c8980006027b0c000408004bd0ca46480660f30480036080a283006bdc80741df86c000a080002f05ca30805408011c304c278800602252400360800fa731cbf0802457da28008401e8a000483b44b000fe08225b90006c48498b693d40012794300002e0818095000e1c8060a5bdfc00060800a633233b88078249bb8001e08002dd484be4802c0198c4000a084d8750000c080365ace1c000e03ae88004c06102000200803d79000be080700800a8100300080080b63f0001e08084f1011c74814e08005f3022d2880420802ccf000a148012628650002008bb22500005080e8081dd5f000420806243ccf40072,
  0x84273f000414815c0803c170006cc820608004b1058e108010055ad000382bdae0000408022750eeb78801208032e900b0dc801a080022d0089c080040828bc5000c18807409cb69d0000108046080481d0094bc8018033d5c009e0800b1b010b08827028760801980807835013928808e080222b011244803808236470000dc81ce6826a0007e8f70bc001804564400d008023c9000c6c808c0800815003aac80de080057702a980802e0802e070286bc80540a6f440026081da7d001090804008000f102b2908030063bd0000604ef6c00180420fc002402829c002a0800d5502e7e8811c0800241227b40805808186b3000150802a08013d91b53f4809005e4c4007803252c002a1227a8003c080013d045060800c499308006e081d47900087481740808621006a94802401a14402ac081b833000c8c81f8080b7cb002104802a08003fd010ea080780392b000709310b00006,
  0x9fb58009204ba6c00780ad0e4002e0800223080044300a759035605de0c008208026ef000cd88350260d080024a304c00006080b69b004afc801e02b768003a36db3c001a861e90000a11c9040038081dcb70003bc8088083922d000294802a08001b70929e8813e17d41400441012cc007c49259400080807f33006d9c800408298b70002648008d6a444001e0224a8000a08172bb0000e48074115bbc04e46c1c2c0012088f873000060803201e2fc00181e622c004601fb0000b004f5a000661a5cac00180508540064081053d0023048042234d08011602206c00420801021004438815425500000aa0861a450000ac802208000c1022ff880920802aeb00752c801808016a9006bd4802408014e70e4884801e080040f039c50804008013270191d0802008010870d1dd0803007217002140c5c88002a,
  0x9af2c0002c081070f000128802a080022301994c80342d705c00800808ba3001fcc803a645948002c080486d004720807008012290190808036080178d008f4c802c083ff5f00005c805a025588008206b784001a0802ccf02f630802206ba3c00060613800072081f8c7001164814612c8b00064064f98000e024afc00340801c3d0019748038842d1c00640800397067a3480440b9134003c081544f000194804607c8000098080025100c670827408009e3025908816208001fd098a9c801208006df087f00800208085a50002248084b1ad6c00faa7c4000182092658f00001480643f7b54004a02abe000cc08004810206788168359248009a04230c00da13105000340801a170308888048080d4e1001fc8800e080160f00b6ec80400806b9f0020dc802a0800509003618800808000e5080028d025b8900100805b0f0082388032080468d0009ac80220800a3d0d96508024,
  0x800c9524243080de9293f40026086cd4b0001188018716cc8009a080abc5009d14805603146801fc080b23f000ea0807a49a2fc0022080015d15fd6880385c35d800305e5658003c080d265000ee0801c046578000e080063d004814805a019e280060087f28002808033470080e8801245966c007a0381d000f00853125000050813002b3b0047a0800ed100279c803045ea540006080529d0004508030080025934d9d080021acaec001c0800f312849c48062081c267000b908018035600000604ab64001c4cedec004a07c65800120813a990003d4801e08011c50024688012080214f04e26c80a2080007105d3e0803a252b040212390b18001e0805c6f00138480820803167000b58800608035bf00219c8056080195b021c50800408079cd001368800e0d24cc00363b1bc0010002d240002408009f71c17d882ba3cd4cc0322,
  0x80bc1d0002b8811c080017504360080ba506d2c01ea0801f910007c8802a325bcc001e080010f080014b0ff8e90026080b4b500025480e808001c101ae14802608029bf002ec081720416c400cc08037a30019d4800c3f3dd4001a04edb80018211828005a08002a55b9a74802412041c003608149db000220806a080048b0bde34815608050770003608114021b5800b618e58400b209a30db00001880d2080035b71354483022c87c000044b616800300806601003048803c080015d24fae080ea080146b1afe748008080004f08f7bc8012080685d0011a88030080094913964880240807e61004f7080d82bde0000120fa3c4004c08002f9014cc4806e0800da3080f3880cc0800e1d003d30817408cab9100002880280800427004f38802655aef4009a080110b0560e8802408018eb006cf0806001f8f000120800be9007b2480200a80440088177dd400cc413eec00ba8511f002d0,
  0x80f499003384805608081a7000848800a080078d1f046480320803c1f00050080340250c8000c0800d1f07ab8080260535f4004e08027b90084f882a608fc2c01e69e6c800096085065100002c800431872c04d008005ab531a24800c07397c0048080309104f6ac80400800347194994804212060000080802807057eb08028080025fb8dfa0800c0800277080035b016d890012082939f0000cc801e0893e8004e0800089150a2c801e0801eef00753080020808a5f00e924801e0a4e30001640d43c00b408000df08002810543fd006e0800be10156e0804c2f8cf8004e25755c00060802b6d000ae080120996a1b00000c804208f118003209f104000402109c006c080004f08002330c90cd00a20cd8f0009c0800527030a68801a082504f000c4c80360b996800280931f80006081b227000084801211c23800080808a850002f880280800c9d2857f8801e494274000265d8c80100,
  0x80e1cb007068807275107403a80812f9b0001d4846a080006d08002c50676a1006008059f30027a0803008016a9000d008046080385701e9fc80560829dcd00054880ba06902c00060800bcf028d48802808007cf0186788026080050300ce6c80160800da3005280800204a2ac006a080c4eb000f1880020800e7101a7ac8004934ddc00620801f4b0e7db88006050d7c002837bfe4002a469f38003008000ad0800241103159007a561b5c041e09b3421000018851e5f775400041186740002026390000c080156b000f88804c080098f0064e08014358168005aadaff40022080062f7882808020325fc00004081cb9b000408801a080885100022c8082036000001849bff0000c08016090c44288002097f3c001206fd10000c1c1698001c1b42c00072080049d003fe480ce0c5e40003a7d1264007e08035ef028a708042072bdc0044061cac0010,
  0x7dcac006e66f3e0001008b9800042080229f128694809008bcd790000248026080009508002bd01af51001208006d9015ff4801e31c81000220801af3010bcc80d2168f180008081e3470004b880341807b0005408000c708001f70994690036080442300d374800808e44ed000014805808e2b400aa08fc080162089a37300004c808205f22000785fa210003808000b52ff98080ac0828a3900007880180851d2d0000a8800601da9c008a02d88803020802da102575c8174080143b0849f4801e06e9b0000a0920c7f00003c809608006c51b45908018c26340001e0b775c00b05b1d64001602c658000c08018f5035e208068080138100cfb08042081c0ab001534805e0807a23001290802408006530aafb8808602791c0006198550002e080b5ed0001a4800c49c19400e60805d6d009850804204ce5c002a080901700e498800408002f52cf4308018080026b00cf60803c,
  0x81495d0009c480ae317288009a08001cf02201480a208135a900168080140800b23003f98801e08093b500042481a41377d402920804fdb0154b0817c08005d500c6688136080af2b00033c80aa0800773002bb8804c0800cb90013e080140805d6701406880642f6e50002c0809ba100756880400800d03005358801408107d10028d080301cd3b000280800209058d40802008010fd073480801e080132d076d74805808016d900cbac80360801e6d01a0e8801e4fcd1c0054409e2400200660bc0058080e81b003eac8006080842500112880420850ac700012c804e2e34880078090f2590000188098080821f0013888066027ee4020a08008ad0026688414082f30300040082760803af300236c801029c604000608002ab08003b30071e9000264e184000a022a7000120800edb148a34807a406d38001c0afc80003c080041908005ab004b79000208001f7015fc4802e0800295157008800c080094f0a4970804e040e3c003c,
  0x802969011eb48136080041926ad2081b8081183d0002b080dc0800c410355c8805605bef4000a098e98001401f43000060808ce30001e480b22f592001100ddd400058080259d002190802a2a705c005608000df02035080ea080033d919bc4814485cf6c00340801d1b0151bc818065b974005008001254c5a848054080251300119c80420668800018080059300eff080340e6c58007802e068001208005f3122dcc800c08c2440014080085d0206d4801c01fc8c00360233d001ac08010f10a4b2880c00801543000aa88562080033d113424800cd3b324002a080079d142a28802412fa200068080107b4193908024080006d080021d03b8590016080a2c50005f4802402ff0400920800f0b0034708126081c8df00020c809a0889b0000208018c1000bec801c08000970800137025cbd002a080247906e160800603d7ac000eaeed9800820805bb100033c8008085878d00003480a8,
  0x816c4500111080200800617005f50800c0804e9b0014d880247224d0001003a710003c280000308000615ab9b9001a080010f6300ec803a021c3000e00807d1d0010d08016080378d01e36c80620641c0003c32312800304c385800ac0800a990156f08006266bd4002008108c10009ec805a2d7b70000c080218501ab488016d54c2c001a086408100002880c00800a3d050408801607ca64008c08004e107108c8090081047b00281c80d80800af30094cc800a02f25001346d9c580028c8e66800e408016c302625081e20811a950012148030067d5400a0080019908002bd008f35001e08010f309c9f0808437c7b8010a08011d7000d6c83162e270800540897331000060801a0807e0100070c800a0800ae7002088800602546400445fc96c001220c9200034080b2c3000d68802a0800da373d76c804e25a89800aa749f7400061bd80800240882f03000020808a,
  0x804243007afc800c59518c001e08000951922608064084468000e080073715c6148030086659f000044803c6803d400342e1f6400420802e0703ee68801e0804ac500a974802608003fd40d2d0802a084c3130002bc803418a80c001e08003fb01513880062733e4001457008c00a00be8b40038080026b008954806a08002650369c080ae07785c01da0b9f700372080008b08253c82f60814765001660804601c64400200ef704001282e25000180805aa301e1c0804e08563b100008c802a4bf83000b234c0ec001427fe84001602ec08001405f8d0001c08004d509f858804408447bb000070801805b780001608001a501d45480320805bf10084708078a693000058021ab0008007fa3000520807a590002dc8096b0d480023c081a73b00017881c60803c1f00a56c83901e693c002a081abcf000138802a7f09ec0072,
  0xbd79c8002617165c00160805707008d90804808023ef002040806e080062b08006a300405500100800e2100642c800eadb778001c24d47000a208064f7018d2c80140276ec003a08000291d9bb08012080cd150013d480360800fad072c00802a2b76dc00320275180088080005309e59880f202f654000603bff800484f8d28006c080556f0084208106080001708000e31407e5044c2eb47c01de080bc7700018080780810f0d003870801a08b90400a608001df18d1708062082b3930001ac8022044cb8001e212b1400020801b9104bbd8800608080a500364c80484cfc9c001e0548b000ba01b5ec000a5ec9f80032079fdc0048080d01f00382c8016028968001a1273c4000a080003d08002810f81010014080010d080013d072f990034507990000e0272b400640812a2d000aa480540d84a400a4080049d9d982c83b8080588d024da4819a1d43580342,
  0x400c58007c08000a3057720803e0801c130249748094080c0b30008dc802a15b47800189273a8001e1085f40002080004f096758802269fd8c00300aa964001204c1d000503fc050008208002c5090dbc82169ec22001ca07cd1402921a5d88002c0801039000fd0801c0804e95026508815c08000e51a67608014051bf800b2080078d03bae4802aba9780003c065ce8004e08001990f02ac801408020470a9ba4805a0801e6d0008308028080015b08003b301f5c10002901ab400123723680054a3ded0000c30f938001cd039e00020088ba7b000020807208023830048a480be0800e4b00b280806e0b786c02441beab4001a04d098003c08000c108002bd0b0c5100ee0d4cac04e8086b7710000bc80240c679c002e0803bd1000d20801e02e194003c1ef30c00680caa3c001e080045502ab6080300801163008300801c,
  0x20ea80046080139f005124809001aa8400b00c0f51d000004805a08028bb0c8af8800a08010390bd354800e08010c905d428801c0800d03547860802008099af0024a080d204e31c012a080878500601885286787980002080010d0e878c80580801d9900d0d4800e084d0e1000088801e0801993000d9480b2964c98004408001d301ac20804608006bb00378c80140800b1b98bdcc802a03dca800c40800209a460d0800208008a5af80d48036080041b112520801e0709c4001c080097102a1148042a928b80002080033d04f72c80540409e400100802e57019e2480080803d7900293c80d658bc6000142c6dc80010027108000249ac1400d60800dc900fa388054075b40003605bc8c012e68261800d208b556700002c821608005810187a881ce0289c4024c1f196c003608020a1015d78804e06205c0046080037300c8a0802601fb2c000a080801d0046808014,
  0x22ed800020d6c7c0040565d040108080038b01d3c482ea03965001000803607000e10805a0803a51039e0480540806c770005f48162080314300165080200800a3d00bf908076738fcc0018080095f1ef2ac819208002b3022ad0801808001b1009720803c080006d0800083969349000ea8150400240417d4000608082bd008858804e04125400301e823c00468465700008080446500676080463b3d84000608039fb01246880120809b1d0002c480080ac18400c608001a3be17388066356dbc0360080007f03b80c829ac4d998003a03beec0032080064104967080a60800de50183b4804e08037f7007728807808015250049f8802a08013ed003894805a0801a171d1d50801408008bdc792b8801c1bdd1000263e67dc004608000ef0144d8803608061c90003cc80121d40d8003c083139d00021080206c979000ee0803833001e2480244492bc00140818f9d00074c801e,
  0x651d70005a02785c000a0596b8002a080041900615c802403bd6c002a0800c5f00265880e402b4d0020076c1f0012c7944280012080380b002e7c80460801f9d00dbd8804808003f508006f700505904ee0801fb502448480b40ade4c005e08034e1000648801e0848bf3000054800c2c6064000e3551680010080008308000b50d64e9000e0878ee900016c80640eff7c001a3c9bf00058059f40002a0802ba9000dd4801e06e730005008047b10005f080040856b27000288821c55c770013408002c50243e88028089767f000018800804aa38006620571402800c5d9c009e080092f69280081a4888218019808091db0115e880ae9ff7e4000c08006230cc1e4800a2dc000004e081b4f7000264803808003fb05767c80040800b51001a34804e25161000480c0b40000840e6100058080016775bd00807e1e32940018080116f03ba84801e,
  0x80006b109c808018086b117000210801e08002f5014e8c80442d866c00a808007cd002bfc82080800853001fa480860806c73000520807808177df002a70803c0800d550025788054080327b0089b0805408006f108008290024e904d80801459019d8880600471180024080101f33cbd0806e7c1e04003a08022b70062a0800208073c100b314802e0800b473cd20080182cb29000620811bf10004048024081720300013480460a1b980020950b2800280800d8724a0688036653afc007205d498000c59b8c0004a0800371025d84803608069bb0007c08052351bdc014c08003130bf8f48082080305903330081c40807321019fa883c0036a480010080121f017958801e96b964002c045f640130090f8400560806943001a388094080096b002d30802ab179a400544d8e3c0038070f640012080004f08df808012823a5c00b80807f79000dbc803808189c10008d4802a5cc758003c,
  0x2a4098005620704c0022099be80090082ccd5000378800608216b300060c809c02c394005008079af01203485200800107099d14800606f618000e080098508995c806a0805147000558807808020690009a8800201c12400300801813091b94808e08055970003488096081198900030c8002080c77500014880d811fcf8008426011000540800eef00284880540800d3d02416080840805ebb0022888064444030000e08060f500d42480460fa5d8007e08262c000c08004ff030774803c080e65300041480380805e07000be48082d73f28018c0800f0d080df086260cb646300000480f408013692a228c805a07ea9800060a209c000e0800ceb001c40801e04114400460800bb90a4a7880aa08000478d7e7c803026427400b40989245000014800c08b9a3500007c802a08007130d919080280800097b4e3a0801a08002e388ad4c8004080007f080009d0e8b55000808039a1000ee480fc71d574002e,
  0x3cbbf8007a085aabd00002c8094d3da9c018ed0738000340809e47003b88806e3b18fc01d8080582700578484d4865c44000e2344d800307fdac8000a080062f003da4801e0c1cc8000c096900001408030e5054ba8801608003d100609c800608026cb01c3e080f008038c90012c08050072e20003c08a4381000028804608041f30008ac800c124f2c00304ec5640008084da0700003480720800355237910806018f2b00054022d78003008027350011a88090080055d11085880a843ec38021a0805a9d015dec8014080871700080c806407533c002a051600021e5b1ad403660800b110056088036081136500014c8034415884006208010c12c4c20807c0a95480024080004f080008302f2e10020081792d0000a0800a116fac001e080103d03ec10800225450c008e27cc90008a08000610800101074f65001a0aeb6801561bddd40022,
  0x8000c109d72880560800bcf00823c8022b7e3b800ba08027c504671c836812a63c000c0285ac00e2077da8004e089cb83000024803e050230003a08008e9001fbc803802246c0058055efc005608005950028308040490470001a08002dd0c680c800c71cadc004008031db006b7c802408078790078b480aa08251dd0001b880160800d870027b48066080247d00c57080180800355018f008018082088d000450809c080a98b0004f88038083dbd700006880a608000fb01476c81e008038e1031bb4800202d698022c080026900e94080e00800035056000839019486000d007e24000120800bc302862c8012469c38002a594084002002b88c00583246b4005a051900000805a430000c03e1e8003a08017b9026fc4801e664ae80002080083f001bbc806c08000830221e4802e08000d3080030101d6110014bb6b58001e08740530000948022268a580048,
  0x14e478002808044510026b88050080043f02f0c8800408024d907785080060b9d6c0024080f5d1005a3c80a4080f3c100122c801c080009d215f4c802acac5a800d2080050b00399c803c080016f07ee1c801a0800a7f001bf88004062fd0001a01ae64004608031f7005550803008003ad009210801a02467c004c053e44007266dd40007460c3b8004808071f5000718801608082b100b10c8054062424023608079f7017288811e080753b00021c801e08017e900a9b0809e01b0ac0024028e34000a08008e17e79c88074046870013642014402002976d401740801da7193a4480b81835c400aa08003c707f1f8800a7089b4002cafbf440012083058100020880120800e35002c0c8004b2af94006c080059500279c80500801c7301025c801c34a844004ab4ecf80276085fb19000044802e0806521001110802a0863f770001a4805a0f25f80018,
  0x8ff19000240804787016ae880140a8820002e0801ad500180c8018b18f040038516d340042080035508caa083fc080e60900011882e2082882b00005c802208000d3080010d0433e1000c0800755015b28808a9b9dcc001e067518003c081d9ab000240800208004d50061648004081f99f0008c4803c0971f400600801a23002f64801a043af8005408070ff004ca0802e10b864002a080033d9dc2f0803001b21000a80803f3d001440800c1a4708001e082960b0003fc801808003df1750bc801e08003f544058080260296ec0076080214f0c5aa88008080015124167880100800e3b0154f88054085a30100009080a40800b57164b28803a23724c008a08832000680803229000dd0807e0a192400480c650c0070434cf40038a2c694007e08130190004a883940a5c30001e15cbc400669446880326080042503e45c802a083c4d90002f88084047060000c,
  0x80340f00052c804c081a0a1000714802c035b04001005eaf400ae0801a3f003780800c0c6be8002c1c451001180806c8f0016e081680930900024206838000808004d5004d788034080048b02ae70801a09671c00660807a6900053080700806f7d00a8308032104eac01aa50615801980280a8019e08039e500776c803a080203300a0c880aa8f410c002a0801afb00f83080160488ac003c12abcc0018080028718bde48024080240b0c0edc802c080044906ebe4804699267000742629a8002e080005959bdac8066081097500036082e20800517035d5480c603609000722b07f4009ca1baf4006808673c90001fc80480800577004cac80580ba744003e05ae18001806ecd800be0809445000ad4805689515001982fb5a0013e08005f300eefc80280800e5904ef0c800c082fa5500069c8014080238f002e4c802e1d00e80054,
  0x524f64006e206d20000c4c2ae80028080007f362298808619deb4002808011d1374e14804e080098f01bb4080140804df900be58803a08f23e700003c803208036d1000dc0841e1756a4039e080204d017f48800a0803d03002f948026080aaab000218806a20b11c0008080aceb000194802e0802bf300085880240883ebb000060800e0a8344003c6de8d40022080f13d001ff8800808095b100c5f8802a280694001e08003a100ff88801e08001c15356548046080031d10dd6080244d3748002cce5d00006008018c70368c0800c185c180004080052f20bda0802c0800ceb00a748809a08043270043d48038080039707e6ec80789a8f74007e0800ffd001628833a114e640012080378d0103e0808c080070958bf28802a0d924c00822f87d0018e080051700848c81c8043e1401e408015cd03114c80020367b8000467c53000360803eb9001854802408011e7026ed48008,
  0x800463029090804608009ad00639c800e0ae95fb0000088046231ffc000e080028d006280802208005ab1394f48002080068303f11880100250f8000e08e144005e08dfc0000c0ad1d8019e8dbed4002c080064d554b34802803b6c4027808082b5002774802212fb7000320800fd90438a480a80802ccb01825c8088080162500150c801e08003e500fb1083f61d409c0012083400002c25d518007e81095c000a0801acf078e88800214645c0006081f127000928800a081032b000114801a03c7c00046080013d025974801a080361104b280800c079c58001208006bb00f35c800c084064008208004eb4fd478819808be4803e008009e308e3188064080258d00b970805c080122b07a978800608346d500053c801608044c9000d80800604f80c008601dff8023214a90c004a080116902ca50801608000531d6fdc808608072ef0023088040081019f000738801e,
  0x57708004e2a5ae4002a080772d003bb8801260633c005a082c3950001e0803c1415b8000e0800d811374d4804c08002570247d4801408004c107ed9c808201dcb8002c03df300010080006508001a302cf1100a402bd38002e1ee844027608000fb02d00082000800449182c00800c08129d300021880ba355c3c000c08036cd0011d4805811b674006c19950c000e0802405003758801e02da2400ac080038f028b8480a80805a40060098e59700000c807a08004433b7d6080040e5db8005a037134001808019150018e4806002f91c003808002ab018394806c14780c00040800883004014805c0800511080061f003845001e080008304703080640800175038e6882844285a000c008003b905c4e080b42148c8014a2e8a9c033442fb94001208000a3080031d0a8439001a05c5540012870e00000611aefc00f62182280046081233700027c8056,
  0x3c96c003e69e998004e08026c9007a84801808371650000f4823a080501d0002c8800a0800fd30498b48008147cec003c4d8dfc00720800125a17c68802e0802e01080c64800c08001bb11baf4807a0a07000004080083f3fe6588018081d66b000138801220b764001215228000420800ce5011694802c0800257008414801e08010af008ee8800a83a5640020086d5ef000064808e080f2ff000a088066080017f0f252c80300c17ac00c0085db3500009c80ba01fd88015e08c8d4f000014810608068ff002430816a1198f401f8080011b083b0481c237088800460371c4002c0a5d54000a92271000660d7ae400060802659094908803e0800e7d00505c802e08000f1013b60801a08a081f00001c80600212b4002208020e3165a68806ed7ca2c003a082dbcb000378808008082d50003988016080648500f51c8140026884022e085bde9000050802208000c7080041901cb3d0012,
  0x805117003d2080120803b3902a98480de5c16000006080c01300021c808c0817407000a3c805a080bafd003778801c02ff10007203addc00384e242c00064d6950005412f4b800160800067049f5c801409f4e9f000014809608001bb04ddc8800408064c101032080427b1434001430be34001c3141b40006080116f014f10810a08002590a632483c40801ca5000b34810a093440018a0804c4b0003e4801eab249000721b32f400a208150f10002588048080018d009e88801e0802527001a94809e01fcc0003408981a90000a88042080098901c0ec801e0a7268004a080026b08002a500911d0012080128f00bea080401c79a00122094cf5100002c801802468c002404193c0006045b780018ce37e8001e0338bc005e85e690001858b0c00020695080003a02ff64001a55eaa8004605befc00980800a3d02b03485bc,
  0x25175000040800b570bc5f8802c0800f25003a1080780a5d400046903834001a08001b121b8008024080032b02366880b808e090f00001880ce085d93100017c80964c0180002808036e3020490806675b0c40030080015109b67c800c5a1014001e083b8c7000630802008027a7041e30816802002000d00805209006f00827e080683f004ccc80400e1abc004e080b6e10022c880e40808e0008a080101f23745c808c01b6a4000c080006d17e81480040e64b4002c39e0e400a0080035b0d1b7480140809f4300050c8036080206900bd5880b4080011505bfc080dc0230e80168080085d00a0688254135c7000521892dc0048080010d08001af00d98d002aca9d580068084aacb000098803c080010102d04080064d702c001209848bb000010804208005fb00eaac8220528edc00e60ec38001ce080033b0319b48024065e3c00180bac7c002e080000d1f25708018,
  0x80763d0119a8804e0800a8b00b324800a08000e30532c8800808013d5004018807cc705c0000c02446800240800b9904a6a0809808078bf0036d081b60252c401fcc6476401140ed2640252080045d3c0d808024024cd800cc080156b01d0a0801a0859acb000044803053ff6c00a00b750400f00800463704844801208002e70124f88008499478002a08000ef010d24803c0804c210062fc807205d29800280800c310160688026081f5d9000074802a0206d8030ad9584c00ec089ad810000f4807e08004c11029b0802ec79854005c0800e87004ab480a808004a30489048046080f2b9001a40801408000c708005f3018bc900d608021e500081c80f008001bb020b448036207ae00072080026b127a1c801208004690405d8802c0804e0500074080240801dc508bb2880580800f4300aba88056080013700eb2480761ed7d002f008e4bd500001082fe03d89c005c9cc56c00b21f92a80014,
  0x32060016c0800ed50011888296080f04300089c802e08127a9003840807808588850000f08176cd856c000a27069000ce0e234c00a2080b2bd0005b08012080036d03ada481180800445324114800c380ebc006e07cc880012091e187000014804842270400820800eb701cb90805a08089f50004a4801e080f859000600802608041e7010a5480ac059b2c000c0f04d4001e08005b31fc9c8806e69bb3400dc080075500c03c80d80800cfb030bc4811008045ef000f4c8196080474d012d0883f80a9884d000008802808000c501a4d8800e2566e400520316c8008c0800419019fa0801c0802173002d4880420800f4f0264cc80628934e000060ba994002e08014bd004de880440800199026e10800a080042d44d0b480380800a570059cc805a3e4758005e080e0f3000174807404ce7401860800f0b003f2880240822ccf0010c08054080e53f000748802818ae78003c01ad30002c,
  0xa802a700000c8026156c100058023d00002c89d548001608f5ec00ea080223101eaf88014247880006008018e5025840801c080055766ab788044223d00001208047fb00a91c80fa03d668001408015cd03ea40809a1f0f8c00b6b1b8a0001208776400162461500024085f25100016880c20d7dec02563361c801560694d40012081ac33000af880b4765720006c08005cf002b9880500800097108cb880be0800f592db34c8030080033b3aaab480ea083f3b90004f88008066e68001608049370007d480d408006fd0139b480062d4628001e080271900238c80ae04069000367a583401920eae20004634f7c4000206bcf00078080c499000fe080340cc138005a6d6a0400b4020a3c004e080008b385440806208de707000014805e02afc0013a12c37c0004165f2400741c7efc001e,
  0x83749500042c8024080035f01a78480b40804e53009d4482d008028bd00191480503bb7bc0040aed98c003608000a3080017f0654610060080020b08003d100b0a1002635583400600812be30001ac801003a20c001a025e400022100a940036080043f28e090801e080026b073dc4800e01d888000c080475d00dba0807208013f90013648048aac83c00de15e17001320815661000b0c816c498984007a1ada40004208000e986167c8052074b68000208002ef1dc624807c19d544004208006079bdb58802603c8a4003c1a1c04004808016d30088b4803a08004c100fdb080440ecd880054080295d08096080600805c33000460821a0800f6b0037a4805a08cbc8003801bc68004c080085d006db0800c0818613000228800c1062c000188799f0014c956f7801060573cc001208011ab00ee98802a08000bf017a6c832c08163f900122c801c0802f8301ef9c80b4,
  0x80080501c95c80180800623004c5c8002080019101b008802a0804f3f004424806408179bf00026480500bec34007e6164e00268080ced7003bd082581041600144137808000e080628300407c801008001fd4a32d4800c94b18c00140803c5b01d074800a080008b08001f7029389003c0818f49000a50803e0254b400420801a210020f08018091c60005808036590112b081400801ec50070d08180080041b178970804008034c9016050801a080164f0011b480360c485002a0080005908001995e46b1000408000e9057c788042080232f00189c800208047a5021040802eb4ba24003208001eb010a008108085484b0001d08012026d2c03060802be70061c080281698f0000608000d302001c805a95d99000020800095080026b025155000608009f70357e08054080081500b3c8802e080dde700063c8018174d5c000608035dd065be080c20779bc00ee08000177ff800803c08002ab0056b8806c7845f000680864a00052,
  0x8043f900071c800c0802209000cd4804e080026b012fe880cc0800e590198a081960356c4011c2ae164003a0801b65001578805c08262c100031080900815d73001910801008053470005d08026080335b006aac8012080006b08002b30cec21000c0801d390e0528800c35ea50002808008690128a08018080025f00e8b0808408004bd0471a88020080075705952880120802fcf01967c802a0279500046097fecf0000248014080025701aa14803a5fe8a80096080075103a8cc80200800c61018f9480a6093ed0029408006a100e95880fc080329f000ff0841a044d5400e60b29300048027860001e14ef7c001c0800119080011b0aa51500361bed00001203782400b03dca6c002e034aa0002c178648000a881c7c005c080015d230cbc80182364d400120813559000cc88070084cb65000108800e08000530f298c808415ea1401f2089a19300004080f40801d950024d8803e085dd570001848028,
  0x2a8efc0040084c8400a459c7f4003a019c800134458d38002401df50002e08029ed030174802c0817f4b0006dc803a65a228004e08071d100df5c80480830abd000054803c08004bd09e5bc801a0808785001e7080602e2bf000280887f8f0000c080380819021000cd081ea08433c70000b4815802698401c008001fd0afcec80a2036828003c08506690000308210bd3870006e080021d080022300731d00e208439e1000150806e080977f0040f4808430a87c0028083cc4d0000b4800230d9e800a80801af3007328802a14c21c001c08000b5939e64803e08003050070c0805a08021c7002d5c801608002090296a0807408022db051b088124080392f00b070811a0802aeb001fd4803803442c001c1000025101994803e08001a3033658808208153af000ce4801803998400500804ee90010c4803c02638c0076376e6003ae3a0f8c00cc0800925073644800204b4d8001e,
  0x8001c111d1c8807a041a7c0018081ab9f0000bc8046081f1ab001818802c0800097d452a080300802f75046dc080c6081b93700016480660800709003868805408011474075c080a60803a13043fbc802038722400100806a2b0004d480240800cfb01b56480900801069068c9480540800d85006d1480480800d81134f9480bc08ac5c500003480b4080fccd000f4480ba080121f0abe2082f43e4958033a05f0dc0180c18fb4001202b5600024080ad65000198800c08007b51f284080623d208c004808013490032b4801608001e7008c4080300800b891022a0800c37e0180020281768000608081bb0012ac802876a8a4006242dd38003416350000f85173f000165024f400864d45f800540800fd9344f5080880802a130080a08026081649b0019fc807e08078530121a8819c080277f00456080fe042ae4029e02a048008008071db000e4880d227d0b4004608005170041e8803e,
  0x86f7a30000b480080ae91c004c08164ed000114807e0801e25033cc0804a08130d900253c8010080346300792c800e080438b02fe308006080a2d700251c8048c3273400ba0375200006086b5eb0000448072313e1000848f93c80298080b8cd0041888158049dd8009622de9c03180824c830003d4800401a03400148a75040004080025f00771c8054dae824001a125a08003c0997cd100002080180983e8f00001080120801ec1001004805208021e5001ae8800640fbe4001808439570002ac8020086764002e080022d00ba9080542641f8003808007e10084f8801c0805ddd000300811a08d116500003c821c0aee340450237cfc008a15cea0007408006f100b5d88004081de19001710802408000c706f138806e0370340024049d74004e0800337004888802a383cbc000602be580004080052731ea8080067841dc005004accc0016,
  0x80509f0003d8801208073f300128480260477f800286a59d800a408065ad002000803008002410474a080702402400042a65924011ad6bac800de09c0a5f00000c8074044524057a5b92300044946058003608060bf00c6f480460e9df0002a02e92c001874d1ec004a02be6800a81611380064080b4c10012c08008118c100006080020b05c3e480540809f2f00b17c801e5372c0000a08011ef1185cc802c0e809c0016110898004e08036350009fc80aa0802ba5002a98800c08011a50607a0805e0800b9929733c805a03fc30002408004cd069dc8807e0824dcd0001a4802008011150202048042080015d01a198800c118a500070cc0e100138467f40022e0d451404202b9254000e0800b6f03a1488012080003b078f1480b80800ce3007f2c80060821265000168803e05c00c000a01a59800b40800061080012505f07100c6,
  0x1ac5e800b408003ad00857080460802c9f08e0448054391f8c00c690d29001d684accc00340801795049a7c819a0802b6d00053881c0080021d06ffd88110080085958d7888018081b22700072880640804723015e70802008076630037f080222ccb74005408032ed02601c8006080267b004fc8800812e978001c032af0004808007276d55408060080268f018c0080143592b8000c1769c000520806aa3000fcc808a327198003c0800503007cb08020080e339000110800c024f2800720800329291bb480220804b4900105081c40801bef003f38826808002bd0351d88266182344003a080070900d158801411f110002a0264c4006a0801dd7116b38800e08003f515e284801e0a0ac91000010808a2a938c004c85863c00506eaf7c0054080c2ff000f7c8082743568008c313c400024080017501cce8804801e2f80046d55bec000c0803aa903e13c801e,
  0x31148800b408211a500145080780ae1a003ca080a8290001a4803002a20400180e3fdc001a06f2a8007008008db2f7d0881863aff5c0108083972b00048c809217ba380070082961d0001c8807e080229f0180b48020069e74000c082009500133c80ee349ab800a8080f35f004ea8801a0539a400360802e5b0317388004082f9030000608044080166d1c6808803c0cf9e0001ca37f58004273721400080b66bc0048080b32d000f4480760804f63008f588320a8663804800801d090068088004080e72f004050804808038d7000780800c5f3718003c08011630017d08024095393700001880c2020d5c00120800061208a00803c0800b9b0024b8801e080263b0129bc8022080b0e9009558805a08fb3ad000024803013bc5400260809e6f002dc8800a03771c0054084dd4000e023ed0000a14e47c007408079730111748012156110006c,
  0x8040b7000e4480240655840076230ad802b8080035902b308810a5fd134000a0891900006af0bcc002a08000a77a6df080241d7378012e08026590a184c8022081ecc700037880684ae9780024054df0001808a2e0000a08007518119a481d03057c400e8080107b013974801a083f48d0001b880dc08018df026070803e1048f4003a01a40000120804d33000a5c805008644b1000214802a2640580234080137b002980840e0801da5001b7c80ba060f500046080279d01d1cc801e077688002c0cd1b00012057d3c001c0802383081f6c800c08028f7006504803608018b3003870806c538cf80042080004f080016f089125004a08001df7e5f00806a083aabf0001bc80140801f0d05ff548010021c0c001e080d55f0011b8807204827c005401b2640020080210d04975480240800b898bb85c800408000e9a1ace48030b520cc00bc08009e304d0bc801e,
  0x7dcbd4001e08033070277e0800c080c317001308818e751da40370080018503c03c8266686e0000cc0b139801740800fef2efb80801c08016c3007db8800c083561b0000f080261be3b40028080b91500069c8020481f0c000c0803661056854802808009f586e4ac80060202200048080070911da5080300519300018080107912894080420bd714004a08007c303e0988076080089f0040ec8008190a6c0054080a10b000ca4806a12ccf0007e080143b008c1c811661f0180378080017b04ac68809a04c1c4009c74acfc0012bb0ed8007e0800da31b558c806801b9440018080ca9d004fac800c06d924003c01f7e4005a0800607002d88802e53109c003e080393d004190818c0800a490170788006080b0050091c481125689c8003808f668002206987c000c0801a3f02fd3c80a808016e50a3bfc801857caa401f415a67c009c,
  0x8007e118e52080500802f27076ac0803c080006b0795b8805a63775c003008041ef00043c800c082a0a700008c803a0802e7f029958803808027af0c0bf8806c44f720003c0850b6f000058806608016cf05ccbc803c08d3a0300005c804c08000ad01fdc4800801b7e4000407716c002006298c000a08063ef00372080685a82d0004008033350094508014135118009602c944003c15aec402a6c2e778000408000950215d080780789c00024080bfb900061880cc08001b70cd860803c0804cfd00dc6881e80800da302468882fa0812f970019ac808808a84e700003c800e3d1908001c063e40004408048550005788058081c86100019880320856cc900003480160803071017598800c0850bfd000120801a08006c5029a8c80346607ec002a0afe900024080759d0005b880ae0800dbd050b448020085f2d9000184807e0804f090072b08012080dcb700052c806012dab40028080004f080005908f5154060,
  0x80003b080004906391d00b80f534c0066291be8000808002694784f880d208100b50007ac801605e4e8002008616490000f8801e080cd3d00629c800c954454033c058f54004e413a7000941098a80006c1d5ec001e08011e70643e0804408058b5000e78800c080064d01f5808058080ab4d0091b0806620067c001444e394001c08007ed03f99c804e022f3800bc0a21ca100001080ae08006a10028ac82e01156bc009003d0d400d408e244015408003a122c14c80bc080d69d000a0480284cf95c00f20803e8100d70880640825429000090802ca16798008e0801f4905b6bc80b4084d6c300003c803e09cef25000008802408002dd006f50802aa5eb64001e08018d7029720806610d29c003408015cd003c6c801222645800560800191074f44802804fecc007208283630002b88074d751c000fa08031db004bcc840808b50a500003c819235c748015c,
  0x9def04009a08010930cdbc08068080059900287081f00f34b00024080061107f3c8813e93444c002003b95c001c08000e90481bc800e072668003c08220af000740802408031ff00063880180dc138000a14fcac00480808acb002e14837401e8cc010009a1f400300803cf70088bc80b602b8b0001802b94000400800a9700d7408026483c4400540800c410019cc80f00bbbbc036c0810f690004c4808a04d600000a1037c400140805fe30024ec80160800647529ba8800c080042d03af808008571b100034080c773000138805008001eb0096e8803a08042970391d48012034dd00024080df690011e881169afbbc026e0800287240780805408008bd00460880180804a8701318880740627400004080033d00e4188024198c3000420635ac00540802c5701569c805008003e501be44800c080008308002e30528dd00180800593004edc80dc1afe2c02a8,
  0x1d34400220801933000b8880386f515800cc0405400040080033502cdc08086080ad5d00a544829406442c0010144da4005c08007cf24acac802808b1e5300003c8020088ea590000c48034080748d00c11481c208180ef0003a8801a1eeccc0064127f8c001e22a880001408095210003e880280a2dc8008cccfa10006c034d08003646fd9c00be08f648500003080da080021d0f1d24800a0801d350036d882a60a469cb00000c80320294f801d205111401344907cc001e0800f4307c450803a0802bfd0021fc800208004cf004048803029a74800160a00f0b00000c8006085cfab000060800e0803d1b001774802a10a890002e0c105c000e04191800d6080095508b8fc803839f67c023a60363800f013b8d80076080082100dd9480bc0b9564000a081e0cb0000f080786bbf2000260806ffd00c7f480fa2e85a000b6,
  0x8013ff02a4a88010b2c0680018072258005a08002bd0405e4800608004e10192788020bafd88003408001f308002cf060ab1003218e1340006024c40000608005cb0e8aa48006889e88000a2c130c000e0800acf00194880be32268c00140800be10d196c80124013f0003c09032dd000038803041b10800840dea10031c0805c4b019d2881f808007b5004458807e0800137a6668c804a0f4238001c080013d8e116080aa0800869070a44803a03a4b800500800bb903524880520c2c7c00320afeb0001812e0c00024080c457000cf88018176db800120802e7f000854801002be3c002a0802e85012cf081629dd13c00429b0c58004a1955ec001e08002e70121b880b267d90400020800fad0f7af0807c080026b8b7f2880140801a7d0023b081e408006a101216880561d8fb4025e08092a10004a0818408000ad12619880240879bdd0000908002,
  0xba38b8005a0747b4003608027c50743e880440800371078dc0810e01c46c008e182cb802a80802975001f488010697638000e0890b09000044802e91a6a0000c080011b0250f8804808002870800425010cf900122d0e4c002a0f360000083531d00022a8efac002c06adbc00824575f001be0900a402f844484c001e0804c0f002a48800e08010a302503c802241d798012e08037df00436480460bc460004e8e3d040080080560b01069480b4080170f00b0a4805e08132e90008a080420801a2d000a8c80960f663000c0080080f54f1b0803e454d240010080042d004fec80440246ec001e081fe850002b08028071c40007a06fcd4005a0806d3f007288805408002a117d91080b249e7140204a41c24018c0197f4001a1193d8002a06a51400b2080acaf001e0081b80800335a43f308298080012508d1e080bc,
  0x8078e50001e0803019a580038008035e7000880822c080006506c7c8802a0800175013a04801a8d48a0000c14bce800040803109036780801a05cecc00300805c4d00925c800c652c64002a08007f70036808024080786d00aa18805e0800e6b06789c800608000591daed080060a104c700000c801808129d3003abc8096085bca3000048800e080d6bd0005bc802e025fb00002080359b07c81c8064493734015208167ef0003a0802a08001070800139020ef503727bcf98004608010b13c3ccc802408088510012b4800e080374f0136d88028030be8000c08008bd21c93080069e6cf400964d2d58001e080074500d3a480c208008e1016ad883ba080df3d000b44803415624c00020e934800061915c4001008017c900caec80b4080416500126c8054080ffef0007d48018080011b080093500df75003008002ab96684c8018087e1a9000024801a0801e3d02078880180800b6f0143d8803a08000c5080014b01ce8500060866580078,
  0x8014cb015524804608003c7006858803eacdbf400220804255001788801e080035fc9b94c802c03bd0400e8022fec00123b616000680806251000650805808003fd08e62080800222a001240f3f48001e5a918c004408008050040b480ca080005908000654c8d810624387978003c1c7ac0003221683c00a608004451e3d5080200809299000190801c06bc58006009749fd0000188008080033d0d01f8801c25bb10003e08009eb0180a4802a081fff30010c0803a0800f0d00710480320800fef0f5498800a12e22c01040800517010ec4807e080138b24a910802833af8000021684c4001e08000bf17a3408078080089b01603080307a8210002827efa0001a08023f9072bbc804608001371b306080b41537c8001408006fb006a708030080cc230017b080a20802c09002dc480220806943000408801408005d50352c080060802717000d6480300588d403d66016080024,
  0x1c78480012,
]

theorem S0 : RSFrame.seg 52065009000000 52065009997904 0x410410410110504514004555144504415450515410515555554145551055555555515554504555545505555554455454510511514555554550550555515545551555545455554515555515551555555555555555555455555554455455555455555555555511555555555555555554555515515555545555455455555555515555555555455555555555555555555555555555555555555555555555545555455555555555515555555555554555555555555555554555551555555555555555555555555555555555555555555555555555455555555555555415555554555555555555555555555455555555555555555555554555555455555555555555555555551555555515555555555555515555555555555555555555555551455555555555555455455554555555555555455551555555555551555555555551555555555555555555555555555555555515555455555555555555555555554555555555555555555555515555555555555555555555555555455555555555555555551555551555555555555555555555555555555555555555455555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065008991808 0x0 D0 7989 = true := by decide +kernel

theorem F : RSFrame.finOK 52065009000000 52065010000000 52065009997904 0x410410410110504514004555144504415450515410515555554145551055555555515554504555545505555554455454510511514555554550550555515545551555545455554515555515551555555555555555555455555554455455555455555555555511555555555555555554555515515555545555455455555555515555555555455555555555555555555555555555555555555555555555545555455555555555515555555555554555555555555555554555551555555555555555555555555555555555555555555555555555455555555555555415555554555555555555555555555455555555555555555555554555555455555555555555555555551555555515555555555555515555555555555555555555555551455555555555555455455554555555555555455551555555555551555555555551555555555555555555555555555555555515555455555555555555555555554555555555555555555555515555555555555555555555555555455555555555555555551555551555555555555555555555555555555555555555455555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065009 * 1000000 ≤ n → n < 52065010 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065009000000 52065008991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065009 <= b) (hhi : b < 52065010) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065009 52065010 RSData.cov b hb hlo hhi
