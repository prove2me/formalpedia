-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999869
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:20.008257+00:00
-- url     : https://prove2.me/submissions/fbc30a8c-c58c-48a9-85f2-901985561884

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999869. Every even n in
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
  0x526c9400104267740008c0d48c000c079d240016080068502e6b08074080010f080018d20312900102829d8003c0914d000360801b6b003a14802a7f053000900decf00014082f879000a5880300806785011e488016080070902780480545e749c0050795efc0034980724002c08ba5a70000448036080040701a63880480adbd8005e0800a853fc3e4802c080276d00235c800a01f650002c0806695008b5882e207399c03060800151010aa880c48887e0026a09c995500000c806e143ff0002206078c0026d7fe60005e0808bd500c2348036036a680006080014b012ef48026080860001c08533330001688084080016fc6f12080620c5b34001c07c7340024088023f000084803208006230034d880a8070b08002e080040f0a2b64800e0801d9f0ceff080120802cad0083cc8034a06434004e08003476339188044080013906c4c09624,
  0x8028bd0096a88020077348006405d4e000aa3448ac006a080c8ed0011588002080059f1527ec800a0801b9d03e5e080080800a49237710803a080083301f83c8018080097116e90c806c083252b000924804406a30c00b80802b6f0ad78480f60800af100cff0800e1bb6cc0012452630007695648401405ff23c000a03915006ce08004a305e9ac80161f378800140803ec5003b0080161533cc00b0083354700017c801c3c867c008408000c55a468c801805abdc0026024b18001608001df080025104512d00120801fff020da8808c2829b00028080004f08000df9f1e01000c0801e3d00118880080800209008ab8802408295670008f0805a293ec401300b23bc00600613ec00021eae38000a0b276400120e6580000c0810dd1001608803e08021c1004a6c802a66855801780801c190080e880a408ae81500002086d00e424001b2081ad5900064c800c,
  0x37cddc00c605ecb0016808103490002a081260802441022644806205d610001e01aa7c00de082395f0006c8800c3843400022080011501095c804812e3640032080986b000c088012080071f002efc8016081698d00151880781f55b8005c08033eb00341080fa08027d10d3614801a08003fd45cbc8803446668000c0080006509930080ec9dc1d8011403530000a008001f700d1408042080b4b50033cc818608024c509303082841efce80076087c71b000084809602b470019a08081af00025c8066069e3000a008b3a8500003080242857f80018175668001e08009eb006dbc80560812f130005f0802288bb1c001a080076d01c0e880820800035116994809e0b34c8015a562794008c0811a1300430c801810bac40034b7db6c0014080416501511c82520869d803d0080029309ba78804808024b5004848801a027fbc000c0803afd000e9c8052,
  0x8e7aeb00003c80780804a41006fcc804e080147101438880201119580078047978015c042fb004200800581047150803a159ffc03c004c9bc000201a828002808060cd009c78804a0808329000734801e08015f710bb78804c0467a0003c059f28001a0807211005d5c8022d892700026080020b08738c80b2021fc0002a0808d9100b244813e081de670000f08096083f68500003c805c0808c27000b9c8006045980002408003290dbce8800408039a7047f1081640328880300080011b16a9d8803a08223f90000b481ca05b060004605379c005c08007272b474c80400800c9502e1dc801e8d1920003c50b7b800bc080bab5005a70826807bc60003808006f1040370804e02f3440070080016f013494804a0230e0007e08b29e70000c4807601abc8000801cc7800220800a61019b6c801a062cf00028510360003c3d8df80096,
  0x80040913fec080c60881917000024802c0800e5700589c808a944fa8000c0805bfd0140b0803c0801d3502f638809c08007bb0ace808316b2de5c001e70aec80164d1fcb00060c4d6f0007822696000660bf67400280801ac901cbb4800c56f42400080801f3900151480ca08014e7002388801208002330800397009b7d0050081077d00022480780800481199d2c81a20800c11004fb0803002d450000608076f1000eac800e08003350a1008800a0921019000024804a0802fed00e960803a080007f08003ad01fd4d000e1052b000300804adb0284f0801c0b4528012640f37401c8a8edb403365e5750002004ba3000307454b00006082bc9d000644800a0800c5b2ae37080b404c188019201ca34006e038e78001e0251d4002a080792b000a588042080015d42f994805e0809af300b11880060805fe7000d2c801a4b6d5800ba08006a109d5bc80661988a8003a,
  0x80101f0121dc8016082d0fb00016880084d850800ba14647400d008002930064bc8026080089b220ee881360883cf900003c806e863f30000a080170f0010a4803e01c300018c01c14800247125e000581d2ad0001e10122c00087fa47c009a0804a8900057081a0073550009408000e30282788006080110b001f1480080265b4001c0801a6b15f9b480a40800bf5002cb48090080220906a7bc810608000ad0201c08206080230302572c81305402dc000c08000a30daed4803009b7240006080071f042c308024080046911cc888008083e88004853219800880800923163848805008000f101e89881f208367402e008005030f7e0c806c080139d0296c4809c080434f01a28c800e100007f11bd48806608c54c00044222bc00183b5ecc0020080052700661480060801e95000b688004425af000080800c07008a80804805803001d201a7840186,
  0x2bf9d00334081f3eb000168803c080175d03aa708002087034002821e2a40038bd652c002a08002830827f8801204216400a60968880024080051b953940801408003b905ab18800c0800647020980800a081246d002964803e08051a701e110808a0800e350aa38c801c08003a9164f048026269e280048066698001e023b7c00340b1c6c00480800c91072834801a05b36000640800377063c18800e022e140036080775d0001f0809a08124cf00129c80780800fad20040c809c083911f00008481580686ec0012110260002818e250001e080025944a35480440800c3104e22c80460800287107c40803c038fe8007ec1aeec00ea080024b01f638814c0800dcd01d920816c322218004a0800a610262ac80240257cc002e08003e501c4d0801e06228c01b636a908007e080006702ffac80186ed8c4007408e28c005417ccd4003c,
  0x1b70ec000c0807cf70055bc801e082740001a080044901bbb4803c095660100001c8052d804500246080045d00f1748024080032906d734800608029bf002730807e080119b00c24c80620807edf00779080040804c6701a628805601c61c009c081050500104c8436da67d8032a0ff84c001408002f900d61c8006040d9000101d4030001a080494500c3648030080adc002a0872913000028801e080aa1500017c80480800283033404800619fb1000166e544c00680e9f9c00100821d150004ec800e0800b514e9a288018030f3800840803aa503dae080b80800527096cf08032093b14001074a1bc005008004e107185480840389540016081a96b0021d8800e0800f0706086c804808013370014b4803a0f32e8000e08000b301c24c800608015410112d080068d6cd400124ee560001c2779c801680800b1b011e6884560800f950065f4804e4544700110,
  0x4a2e7800f008023ef042888802683e7a4004608000c508001912c69d1000e498ea4003a08006830065408108ccee50018208006a3002bfc80960cbc00000c027148001608011fb018e94803057a914001a1812c800160cc3e400200eefdc000a17ccb8001208005270b0e14801212d920000c059da80168081f07f000078802c0817d11000ee0801e49ef4c00100807faf0013748104080179b12b68c8190264c24002608012af001150808802bbc001be40f024000408000ef02cd9c85120808b93000698800a068e7400380805b97027e9c80160801f49090948801204e204005a2aafb0002a080283101fb6c8026080006508001a323083100700800101607110806202e5ec002801e4140002100008b4173c880041d8110000664e54c0026080018d0265788066082c23f0002e4801e08375ef000050801e02272c00220acb90007e,
  0x80ecad005be081b002ebc000f0080008b080017550322102ea041ee4001804399c012c4d8774001c080002b08a354800c5afc8400a2495db000d202106c028a1620080130080136d05f478800c0803fbf057e40800841cd700016080002f04fe0c80180806e8100138c800e0836d33000098801e080158300344c8016080004908001d3034ad10032080009702a7c480960816411000140807008093a7004fe080020800df3023e3c807c19f1dc005c08635ef000064809608002c5cdc300828008000676324008174467e08007a09a259500001c80880800e8f060fcc80da080b1790030e0808e537ce4008a08005fb080063d0060f1001808000b303330080380ec390004c0821d850002e88090080022300d39881826a99dc0028080006708003e50360b5004408014e3000bb4801215c1d8004e0bce3bf0000048016aed710000c08000970d2918801a080280d0eb2a480c00800481013bdc81da021af003e2087c8f70000cc80a2,
  0x8002c50068a8809608016db0163cc80060800d1f01264080045b756800063a45a400360812af9000fc0801e0800d2115e09480420800f470027008024080137b000df880420985bc004808010fd0018548014081479d000b6c802e333d20000202f954004612e67001984a44200018080009d023070801e26f76c00260802f11001478802808010f31312f88110080006b0bbe88840604058402b4080191500848c8010080157f0a3ee480a21cab200002090bb6500001c801203ed580006547d0c00040800f67147fb4808008004d520d49c80480803c4f002c5c80640801acf085f2c80060800d4f0018c0805a0802405013f1480fe0368f00024024bc80004080026b03d8c0803e081bd5d0000ac802e02ef68004ab8df84000602bef8008e045edc001e080042d4e8790800c080e071000558800e4e757c004c063a8c000e2667f80022040c5c0012,
  0x154da00042080006702793c80363928500048080003b08006df041be1005c0e28c800d8080009d04e658803c08027e300098080240e8018004009dba8001827dea80042080f8770002ac80240303e4012250cf68003a0803c43004fd4806c0813bd1000b04800201d5a8004c0801d711888b080c808018b900ad00828608376c300027c817c0fd7bc010c08016b50b42c483aa01b17000a2032ee400420803085003d28801603c30c003e432220000a2972c400120591780020030928002e0801d8703b9dc800608074a70009c080600800029080003d0f7081001e0cd08c00321342a00012080fd6f00298c80460802719006390802c0803ad5004c48805a0805fb300e7ac80520801cb5000d80809c08000bf0b94d8802010e03800c60fb39c0036166310021c08062950086a886fc8cb1200042081a2450008e4802e080016702640080380804b1f001e50800c,
  0x368408000a080279b009bac807e8c131800540802c57007680800608000e521d8e4811408001b101e63c802c0c4c9401fe0d6b580006041e3400121d1e48002a61c9e400280800049080008323d36d001814af0c004a299b6000c402ecc80096178bcc00660809e0b00f96080362474f4003001c614002a08004451c8240836cb6bae80120243018003808003f5003cb88006864f34001e01e37000fc0803ebf0452a8800c1dcf20002809ab9000800803841007bb080280405c000023557fc00100848cd90001a4800e080008b442400801c01a5f80026661214052008020c306108c801408fcfd900005c802a01dfc000580400500012080577d01bbac80ea08000f102d5e881220800c6d015b8c8180348afc00060ea9580004a60d40001810f23000420831e4900014480920802d610010e88004,
  0x2120fc0052083e551000528800e08d31270000348004096c98100000c800610da780008486e98004e0800c07001e14801c0806949011a8480360803bb9002718801a08c3e40018186464001c08020c50048e4804408000f1080010110d0b50034081c8370004ec811c54a67c00427e8ab000d208074fb00071c805e08003e5861b7082842a7fe8021408003551fc20081268b34c400620802d07015fb0801e0fc6c4001c08005fb00a71c801401be2c00160800d81001128800804ea48003c907720003a080077301434c803ec1147000cc0801025001268805408560930001d0811e080ba7d000dbc801808016690437348014081fcd5000094800c0802fd1049214801608de475000018800608015b501748480e0080bc3b00886c80520800c3161d6288140d93c28003a08a1b5500002482240b629c02ca0b61580114023f50002206f24c006816771c0028081252100240c804a,
  0x150e240028080005903e31c80440301e400582a4374001e0800a8102d16880320513ec00762d9138004a08026dd01c3ac80ca081494b00033081200b2ef001b60535d4002a0e3790042008000b5080035f02bfb1022804c860000215b884000c080066500f964803a080c17900165080020802513000acc80640800da30866c48024080ca9f00425480021d8138006608964af000074802208123710003a8800208be697000014801268b040001e08030d70015348054080033d5229048034080dac9003b6480060822c61000078800c095c8410000308080080035b685e708066082844010cbe0f8c0002080125301d1b8802a0800e2101464480720801f4b04b2f0812605daf400b40811213000524802a085e8f1000038826a083ca2500007c856e080047f0188e8803c08000b5127b0080420884f40032080016114766880340805125016350803c08001d308001eb03a729006c5a4020002008010e71086a08012,
  0x409d00006619b6400040927e40024080263f0006b4801e082646d0008288020523bb800340575100012046bcc001216549800d8080300d00b8f887f408003b9102a7080280800f0701ef008020080e7dd0001c0800c08004a3090c88801202f54c001c2617a40072082268b000eb88042080580d0004ec801204af40001412d468008402a530001808009852a6ee080220829011000174802408637510001ec8012080a4ad005310804e08001251746fc804e086dc5d000198807a08002a170fef4803c092f3f1000014801c2ec26c00360f85c800240233a00032b97ba400068e7db0011e080079f004ca483ec0800b8d00ee64810208874b700008883480812649002638804e02d3d40028080c115000474800e080474b044900800a0a37040078081a2f300024c8012080030508004c100a5490042080046900f3248002162dd0001c081cc310001088020080d9390005c88036,
  0x3a8b40044763cac000a08058a90004b08014135d58005209061ef00002480260800f0b002d2880040801a5104cd708008791900001008066950028e0800208001a5011abc8028080010d024f54804e0800355067170800e080004f080009d0de2e5002a08104ed000880802e0800115058764800208031390005208030080138702e040802a080178d067ef4808a8b9958009408000970cfe1080d80800ed53e1180800e080061f8f7f7c8004461fc4001a083de67000058808405ef600262080424300047480b605da10008a0800b2d31ce14825c8ba154028a168310006a0800935762bf4801e08005db3b0100802005284000ac180000708000b37cda1900620800df3020aec80820807973000ba0800808004430086b0803c8a419800460800acf5a31748002080063d016dd8801c47a450000c08178d5000a388002081cd9b00013c80280d20cc001208000c101a4c080142056d800ac080046965ea4080f81a381000f0,
  0x8c4393000024807e338d60002408093e50004c8803205441c005a8d0c8000ae9fad8400cc0855e2300002c801e080107b001d5087f80808f1d004b208006080c997000694802e080064d1990088024080055d00a41080120804d1b00048c802a0800eef0bea288048c93a9800a208008ad049074803c04a1cc00360800971052c8080240809e51001b78802404f8300030854d30004a08302bf00032c800604c3700016080115903951c8014053d04003cdb20a4001e05a6b800040800c250101a080084886f0001008009e348c270802c3a87b80088080254f003708800e0800ac10ddd048006080236b00ce6080520803acd00189c802a080059f440058804283790c00020822a530000a080300813e8b0002c0801e0803a1300208c8016063df800c0967e4800069bf1b4016e08008db0a6ad0808a080015b0159e4858e08026b3023340842208001eb01505c810c08009d900a884800c,
  0x806a2b000a2c80540800b9b0e4b94813e08062ff00070881ee899cec009a080444b001998810a0a393c01fe0800fef3c6b1882f808012cd22e4988006113424000801e6bc00160a2300000808000471025b08066091d57500001480120809007010c008046083c1ff0000e4805005dcec0088082595b00027c800e080058f05c858807e03a7bc004e080835301193080280800a3d006240802a0800853009264801e08006df052230801808006231a0d00800c01dbc800c805d6880298d84ae8017001d8b800a008000a70dab0881d40f23a002e80815ae700165080064f3314004a0802d1d002e7080040800493150498801ad761ec002208039950012f0803208046d301576c804808000bf080026503e1ad00280800565002bd4803c67686c000c08044530093548002080043f006998803a07535400320800c830e1740801203d32400120801f49003488807808008330b928880c00806c830162888016,
  0xd057100010080ce8f00021080060807a7d0004bc802c7e5764007e080010d050e90801808025d9092920816003c1e000980800d792e47b0800674ca8c00181c4824002e0800647030348804814746800f8080040701ded8809a0574d40014080f667001184805209abaef000018802c024580000444eea800142ad130004e080028d017494807001e86400660800e2722513885d806c2c801e0080bf390002a8801c0883c95000120801e5ebc3c002c0802c410913f480300803bff021d7c80280800133060b94803c01b95400120806d5d017b8080480609f000662cd564002a080748d008a9080383bfce0002a03cfac00240817249000cdc802208007131e0480801408011c30100788016080072700531c8074046fdc0028669cfc00907d29740032678b50004e080098f02e09480c40801e0b000b4c808408003770739ec80900803929003a148054,
  0x80051501875c80420800209080072700e701000e77fddc000c4f486c00900804061002e6c801608011c544c2808002080085dda46bc801e0804133051440800c0e3258001e7721240046082aaa90002a0801a06502c004e08000df03a4f0805a08068d700079c80040747e4007e648af8002c08010871cda80815a080220f0a4154809220b718015c080004908000950dfcd1033a46be940182024ea8006001b058001e8cbf04008a3e75c8002208009c7002c1c8008061d14002a1c5dc0003401b948002408019931cfe3080c213cd140004080003b080004f06909d002a371130001e08048f703eb5c807a06dd00009c0800685113b58805e35de0400d80899f3d00009c803e080df13000be0802a2523ac003a07492802b208000497775048162432750027208008a53c89bc803c08005ab22289c802801af04006208030e5044c80815a17f844009e,
  0x8005770039f0804e080233503f7a480260802813006568805203d764005a08007db002250804404ab28006c7b757000a08ef770015e082149700034481ce080123100921880160805921004bcc801422425400527a6760005a5f673c004e1e1650003008016d9000ff080480232e001560806f8f00abe4801a0808bd9002800800c519d78005a0814b85001fac8096061358038408001c1037d00804608000d301af94812e95c648001008008db02bbd88012027954007a39dbe000cc26dc580004080006b059940808408025ab0502088018039f78002c24ab10001e08014d5029a8c803c0a08dc0022080434f0034988138100002b175ff88290340d78023e5fc6dc029a080006d08000e9202e49000208012b3024d6c802835ec2c003808045f500183480060279c800960802519072584801c0573840012080028700672080de080d1d500017480f0,
  0x623f4000ec5913800280aaec800540800595b60f108006084dfb300008480080804fd90119bc80d008028f7017cdc815202cd7000ae0806ee90131bc82e228217001d4080116300216880100819d8f0000a8803808279dd0007a880182109e8003a0800035080006b1376dd009e995188002801c8180054055a4001260804c3302649c803c0800d010194f480d410acfc0052635bb0002408011a50012d8809208035dd01a67480a6080022d075a0880369d66bc000e07d890000c080064903d5b8803a08000c5249a44800c080009d292aac80a8202dac00202a0f94000a0802a2500061880140800f5b00398080b8066270004a2f0b1c0070080010f080015b025225010e080164f309a8083c8030fd0016e095abc0088080013326307c801402d9ec0054a1d0dc004c08018b303dfa4804430871c0048362cd4001603af68006207eff40022,
  0x3068800049c60900092160f6c00222a84a8006808001f342a138809a08b19af00008480fc5b60ec0014080042d016d44802e08020b90093a8800e08cb92f00001c8006080c1cd0001408084080036d00c778803c0804f630176c0805805ea1003145035180478057858003e06d3fc0006080017b1639108016080b1790004a480aa3b29d0001c080011902f5f880140801c190197308036080118101a954801e08049e500369881002c8008000e7291f4005817ac24004202b608002a080033d06705c804e444fd80024087152b00012080320b7c00f000004801208077b30010a8807803fc68003a3210cc003c08000530cc7a4805c0223840024049c040016aa37f0005a085da2d00012c80121fc1b8008c241a60001008083d50002408038027790001e5a2cec005a080189b003b60802a7f465c008e0804a81001b908006,
  0x8018430032bc80460322c801320294fc00a208000670ccd8084bc0816a230008b8802a080b21300348c800e065f9800ac080044f04c2c0800207a69c004c0800083123b34805604cbb8001808004a303f9b8805e0a9de5d00000c805608008210068208042207f7c007608004814818f08002777d94001805050c029408051f50041fc800c080007125c204800408014cb06324c800e0249380010080722500031880121b9da4009e08f9f800348c3e5000a83a3fe00008081abe1000170800c0824cb30000c8803c057080003c0615f8006408066610003c0803e440d7405a0080157f03ee34804e080016701731880ca08008bf164f1c8012081b9790000f080080800f0b1260e0801051a800003608003ad019fbc802008045ef0122b4801c3a2bc4001807215c0044037d5c007c080003d5a2e448086080264b0022a0800a08015491fbffc800c08006d300ddf4806e,
  0x8006b9080075500327d00bc080017b01018c81660802e01000f00802a01adfc033208004c102dc088130080008308000f10277f9003608003a10117b4804a0c7c4800823ddab4003e0800b93003928818a08635630000548006442368001281a08c003ec33a28003a4e7254000cda7f0c00440800aa90a4abc800a0803599080280803208010f309154c80d80804fb700056c80880802159000dec80500800da35170b4803c5cc224002e0802077058bd8803e0837a9500009480600800ab503083c809a0800fad638ad88026136f3c03f4080112704cd7c8048080040700afec8038080043f02a9048078080330700cc4c82e20803dbb04abd0806a080006d080015b42816d0012557208004493adf0001c13039800f00800c6d06e868808c080006176762080480800581a4abf0805e26487c00241747ec001846e5ac006e080010d0569c08024080187d194fd8804808017e1089168801e9aedb4001608001c903bd008026,
  0x6bcac037e08008c3733f3881c203a7ac00a408002ef005764801c08000a304dd3c800e16c88800120801d23001444800670c2f800340694b000500c4c70002a250334002467579c000a0804b77012720800e0e822c003c038ffc002a08001b75ff6c880300e3b1800120666d4003408025b10056ac80d202ae880138084c6090001c8815e07fdd4028e623f60029e0a2714001a080047f04403080fa080074b4f9a7c80a401dce400840821b5f000cbc8048094f9c002828c644002a76b1980086041cec00365800002a5f364c00608d5e2f00002c801608048ef00052880b460126000180f79b0001e2c3fdc009604cd580006080014b10dc0480021f5ed8001e02707c001c0937ec003c080044508c7e4806208045a30169a880040804b25001500800c5fad08006057b0e80072,
  0x80903b0008c480661aa540002625cabc006404595400f2087878700002880cc026810021c080033d0220a880044a2c5000180800755006b40802408002390b42e8803c08012cd2647808024080045d11ac1880080b70c800a60804fcf001044802a024108003208007c300986c800482473c002608004eb0c4c10806a08022ed020b74802009f9d40046032910009e08121cd00349c846e0802669025568801c08000831d7ae0807201fa1c0146066850004608a3baf0000b4828a0803ba70021708022d924ec000e9d1dd00052a99854000804730c003408a5ac00c20837bf100053080420800259af0fdc80481227c4001c080011503447c801201a8e0000e0b64d4002e01a3e8003c5af510001e02d45c000c4552a4003e0485200042080015d080064900c73d01420dc66800e00800359008c9881b408002cf42ecd08126,
  0x7d2a80030081c339000778803408004194077c08026081d30b001604801e11e9a8007c0800a1f3c69c0810a5dca6c04260800a61022420802229388c004a0829297000278802208002a5007a04804808005775e23cc805601e93802a0026948004ece83e4001608000290fa98080140b76e8004201ffe40028098d30d00002480060800a313e79a880122d84b4004208009ad01893080180b6fa000125f355c002a4810f80134020bc00190287ee0003e08285ad000c14803408001a502b79480180800bb7001ca480321758880090080ede50003b88010081e6b90006d880fc080f74f0000f080a8080079f014ca082301d04400108082190b000070819c080585b0015d8805408026f500075080060233940014080dff300551c80b20822409000738803008051c1030c78808408007570338d0801a08058ab0089148078081ec470000ac814a07bff8002209b27a300000c8024,
  0x8150a70000d0804c0741a801bc08001fd54a0808068080d867001e1080240817cb3002498800680ed14003606e6f000e291bedc02640800d81025c1480140d20ec002a022f480108062c3800dc10001b7042c60825ac38174002801f89c000e03eb00007c08343b7000048800e081479100088c80420802135158048805401ce4000a208012fd007a2c80181674440048080009d0800137016e2d00a00800a210272f48002080480700144880160bdb7c00300801c3300f53482d6080028d007ec080ea062e8c0114023964025e0800c41002028804a0804a8102a8bc802a0872d3d0000a080300801885047840804224b0a400ba02195800180801a6b051b68800a2123640038081649300035c803c07f9f4005e087de1b000060800803f910001608b62c001a02b930001e08007dbabe4c4802a08020e702d5e08024080152b066578804008118ed0000d88008,
  0x8024fb0628dc801007b89407560c56b80084080022350cac08024080014b1c6f38801e08045e3001734800e2b55e000124dfe2400660800d85003cd0802e080023b02781c8002183c50009452c30800120808261001254801a0c8470001e75a72c008a100005353c30080ac01ab98000835c3180060910828001608012530035ac803e01ee500066023d2c0010084338b00003c80c60a4e08001808000d3130a58805c0837c690001108018080817d0003e0802a0a08c27000014824c08038c500c9c4804c080215f0026c4834212eb68037a089594700001c808203e8e0000203279400120f4c58006a0466bc0018daaa740036080062b0800745003e290002083607700032c801c01acdc002a08000610477d8801a080033500841c80123cac60005408074a700087880d00651a800266b35f400100801ef7002d8480060292200068,
  0x820a9500011481b09ad4cc00da080044502c6e08088080090703ad10820c029458000a08023e30011f480380803d330147148012080035508004250070f1006c1194280004080013d0134d0807e080035f0a4394803cc5ec5c0018025e9c0050541804002e100004740e930801815ada0015832c5f001185a6fc0002c4bcad8002e08010e7279c24804807d85c00300801dd700ad4c80663286b001ee0800a931ec59c814e0804133008748823c08005cf16e220800c08007eb42aad8809c18b95000821824cc000e080011504c39080340800e090119888012081ce400380802ee702f324802ad3fea0002820cd3000260815d2500302c80be0800d3f0ffee880780802e9d01741880ce0600dc00640801fd3001dac8014081b26b001de4807c080c6cb00033c80240802e2d007d4c802c0856fa700002c80100801885170ff4800608015410594488036080013913fb5480143b93ec0090,
  0x36450001408028970023f880460800fa35f45f48002b190b8003a157bfc00382af994001801bafc000a0d9830002c08dcd7d000038802e08013571c995c801408003b908005cf00808d004c0802ccb04d34c80360810ba90026108074091bc800303b45a80046100c8c005c0800b2d0015148018085a5890000c480048020a400063abb40010e080121d0069fc801e11a5b8037a08055e7000304843808007cf2c5534802a070210000408036bb029da8804e08004c100a1648032080a4c5001ad8804c02415000060801c27005c4c805608d86f50000288040688668007207e1a4005601e268003603775c0028438bc40054bfddec0002ad9f600006240be4009408010bb001d34805608000c708001eb164781004008015110e220081a00858fd30000408028080022d0b3c708042033fcc00c002b2fc0024084ffc0002dd2ca00076,
  0x80384700b2b8805e0836b950001d4807e08000df8c8b30803808009a96c7b408082080141b001554809608951e30000f0805c01cc88016e0805a9d00034c851602bd9000520345fc0030102f0c000eb9065000580803d7b01ed80800608097cd0034a480360934ced00001880600800f594fabf8800c022dd00018080430700090080564dd15400160800ed1001b48800808322790001188046080075705f76c80120800623003df880360ec0dc0002385fe800249434f00022255a7400aa0800529006ad880a0080275f00e05881b2080204d00949480060804f9101118880280802a6d0007c8807408be865000050808208004c7128f0486ba080024b63817880620844d85000154801602245800060a1181300000c80780800e9b001f8c8002080552b0102e880180800f25001028800408420cb00009080060ecb14004e08005b3d1eb78800805ead8008a281aac006608000e92a23088036080089f00548c805e,
  0x80186719354880180d7778006e2c2e94048608000fb080028300f01100340269b800603cac0800027bcddc007808489bb0001dc804632ad68001e096656700000c80383baf2c001860086c00060812947000b20804008d9663000060801e02991c008c0801499001bac808808014cb06a854800e08008511a9720801e081af690000d480640829d41000444806c08b3cb900003c8030084a8d300009c80d202ef800032080082104380480700801c1307830c801e08001914eb1008044330d480066080268f0bcd7c80ac07d78400c6080020b1c95a885704dbb480006096dbc00b0a03aa4000608190f7001450801c44f898001444d8900034080040700e808809e04037c0018080a9870004cc802a021ab80054080016f080085300d94100702a2e20001208016e5001f4480ba12061800bc15065000de08023f3002e3c800a08000351b318080740802f510006688018,
  0x8019ed003a8480483a5b8c00660802273002c188022080c3ef00072c800608002f98671388060080035f1bdc088050023168000c08003c781400080a80800ed106db50807008030e50008108170080092b0250d0800c0802d49014428804c066240000c080563900052880540801a05000d80840e08002d7080038b00cec5029a08000c70800443015991001a080191b006e6c800608013af391570800cbbd5d8000c080036d00844080240587c8001c23f1c0004a080160f02509c803c1ca074001e080025700a018823808012790560b88012080448f04f4dc80b6025648001c08005930044408108082e499000450803c08001a5046638807408007eb4d0b30802837e000015e0b1a0c0034080094f001be48020497b24004c08b7c4002a774cf000020aee2c001e01bdd0004808009d9132b608060080230b05ee2083d20820f6b000854808203e3b800782821f80006203bec00380801f39000b2c8082,
  0x52b0000060800c9d15a4dc803e081237300356880480801c190ada5880880f5988005a084ae8b00012c80de080004703a4888014080038b080049d010dc10316080074b29d12c80ec082038100012480061314d000120814395000644800a90eaa800ce8718bc002a7c62f801a4080142f153c4082ec031ed80024080236300eca08014082aea50000e8803a08cc7c002a0806421007b308014080637f00722880600910ea500002880760800e8708a8ac801eb88de0000608056d50003cc80e4831b94005008017b3034f34804208082090007b880a65dce640054080055100417c800e784dc800280804d6500373880560aaa340018062dac008e080092300a530802c83750801ae080a7e30002f4800e0800b57003b8081502f2be005ce08000f150d63c802c080122b00d90c80603cbe240058080006b053d3c800c09bd2d700000c80e00979ac0034ac4c34002a08060370021788062,
  0x1e2f7c0056022a780030568778009c07c58000160800623c33ffc8026080c18d002fc88024aba3400010311460000e0800b290985b4800408004c704779c8042989a78002cac82200070080005308000970da3410026080026500e7dc802a01d06000401b65a0000e081db1f00072480460de528000c081dacb0005a080aa04854400c0098b0ad00001c80765029e001b2053924000a023538004208002ef0dacdc800204a8a000c0080e7fb0001608006080094d00779c80180800a990015dc8126080e8ed003bf880de6dadbc0138085869f000134822e0820947000cd080cc0b2e88005808bac83000018800607332c003608002f902a150801e59687400500a5dcc004e080107911b4f880ac020a0000da13013c00347ca67c001a081348d0002b0808e0bcfac001e080015d40f4e8822e4d9ba40038080454100716c8046,
  0x16eb7800b40800e17008f90800c08005fb08006a3004e89002e0be794000c080152916a46c804e08015830ff618803c08004c70719d0805408027a70276a8802c496750001e0800dbd181abc804694729800d4080b1dd001220803408000610fd7e8808a080015b00bcac804405932c00fa08239710001c8805c23e3300016041bd4002a10c8f0004a08013bb000c7c81060800b9300b4f0811c13011802ee080bf5d000404819e080c953000340809a08001eb0eac24809805f6740204030c64000c080077919be5480160800a3900a65080420289ec005c080015d08001e701bca5001008496c001e08017b30011b8802a1809fc00c22712e00036080187704db64802e08002ef00b8688054a1ff10003c08078d300274880020801445009efc800a4327e00054173058001a639e6c00040338ac00bc08004d502a8fc800a8f1a5000840826e690004c883484afb6804aa,
  0x81edf90016c8803c3aa790002a08003b300f804803037e05400620801df500200880840826c7b0004908028bd15c0003208157a5000904802e093000002c1acbe8004608007270afdc480b602b6f000364a26cc004c14db04004e08014d5010530807498aec800340803ca700ec408210025b60052e25f62c0006080052700b9288002080163d01a8b4802808190090002c4801a08009eb64259080043cc85800664f634400bc0c528090000048010086cd0700020480140800a8102026c8042080316d094bc880060802a2500376480a2080004f08000612d52b9002e080065bd292c4800608001d30124e0809e18ae44004806f0c400041afe44003e13c9f0000c9cc268003a080087102e11c803230000052d9f2080360800185080028d09529d006cb29ebc00a8058d5400820800119b571d8826408011d1075240857802227000120800355039ea4800c81e48c001e,
  0x804ab1000780802c0803d21040198803a081d527000eac805a86d900003045a1a00026bc880400040800209080047f015a7500420800cb90e638880380908afd00003881080816123001fe8804008001b10601688032080021d0475c480d8063ab407c008008f5001e6c80208b866400a0080005303fdec8038056f2c0012dd31e0000c1754f80018080015d019dd880100805071009c18807808003a1097e788030080057712e1a8808408009070925e080180d55d0005a0967419000024803ca25d0c00140800e5d3afd0c803c2e7cd4007c03fa74000204940800160afe54002039e7940030035adc00a008057af001f8c836209a0a801b4039db000aa029ec4004008009ad004b0c80320810f510045f8802408006ad0abbf080280844d5b0004e080244d4108000c228c0000b67fe3ac01f208591770000d081480800bcb53dae0800808003f12044108004,
  0x4aba400060807f1900094880060805efd0050ac802c10e4dc016e437258013022687800243f8820006824feb001ae087baa300009c8456080ea19000588802c08004c10033d08042080b81300b7dc80060b3120008a31313c0028080023300ff54806e08025b1017060801c08053fb02dbb880440f9760001e080063d031054801808016e101765c805802dd5c0044094a223000034801e08022ed01e68080102240a0000e08071d100f344800408007d30043d4801a08007cf0167a8804608002e7005184802c080082926455c80960800b5d1ba70880be028cec001437caa40042080048ba06d30801008a63000ba4f5f9c0188035cec059e080013d1567b0808c021f98008e4c461c004e3fd0e0000e08008ef0b0074801202426000ac0800167045cd88056080026500797c800c535424003a080406701b21080ea064efc004a138ad80034,
  0x8006d33694588036041054001e27e99000c60310fc00760800d3d005e3881f40801aad154e10819e08001a5107ecc806a0803a6706a680803601dc3401040b834af000004809608202390004a082c402af880172080015d08001bb012c250042080396b00369080020828ca90000dc804049d13c001408007c3018d848046080030105a6d8801e080439300870c803808000590ee7b48030085f18300007c801e080044f017d10802202e7040024083c1e100063c8036256e48003c9da400001aa787cc005e4be190002608000e308001af0264bd003099554c01240fd1c4024e080c9cb004d80814409ef68002e08002ab48dbcc80b6319f9000163f83f400083f6424002408010b1002894802e080e1830036f0801e025c44004208000670800241067a7100180805f9502796080600822c2d0001e0801e0800cf113c5cc80b60272f8008e9e636400ae0800b8d0e8680801a08003cb08005f300868d001c,
  0x81aa6700175881040252400022081fe40326307b10004207547c00d608e20000420800e2138f16c803208391c10001188034083bbbb00009080060800cc700444c800c080036d0ad3048002080064d3dc988803408016d9001560807461f9b801a40800c73928d30802a30cf7c00ac0fadc400360813af5001038802c08072ef0054808058124ad000960279fc00cc79a754003803ae44007008009e302d57c828808017f3004b3c825207b468000625821c008a0801b410015a880020c4a5400580802a6d000f9c8014080664d00023c8006087f1b700010080362e6024002a08b4c0005808005cb00567080c008038530004b08270080571300639080ae8aa0a4002c08000c5080076d01d84d00061488b0009095dbf000d847c560000c060338001c08044090005d080242a2ef800060800d13034b0c80140807bd300026c8004182c1c001a,
  0x801369001068802008227650000e8802808000ef4887788078097a5800240731a000180841699000150800c45dea8005408075d1000450803c43dc880054087fd39000030802a0806929000b6480120802bf9001cf88006cfab3c006808013df0ab0d480760802f45002850819a08417790003d4801ea268e0009008026830027408012124ba40064085709500015c800637ace800ec54aeb000102492d00030080245f00135081ec08000650f4998801e080c9b50001a481020803c85012af88006082501b0000e4800e08240f70000b0801e08006df01089480280800335727e0c80b6080202d005c08802abcac7401365721480060080782500028881fa02b9b401fcd3f77c00080810dc5000154803c07600c00b208006cd78f360c0240665b8000608140090002948008080176300545c805408074b901987c805a1472e0001201fb1c00120800821152498802a080033d006dc4805e,
  0x801223006c608030080157d3324c080500390a00114080af3300464881800800259007b0880c60800923045a4c80fa0805e2700c918802a080724300af2c801a0e4590002a08003c700ba7c811a99d3b8021c03e8d0005804b780000e081836d000134803a22f8f000c02d8a30014a12b3c40032080067f00416880f40814ecf003450803c08156950030d8803808002cf00f3b880040fdce0005ad4ef8c000c0800101080035b00f30d0054049bb4001801a30400c802d37c000c03785c01b001b98c011a08058a90074c0809c08000ad080014b10f1a901da0801855004714801c0829f1b00009c8044135d6c0064080a4590021fc83509c362c00484d79ac002a080588d002398801606015c006008035d5005e748050080050b093b0c809a5158c80044022180001008000a31213e0805a08002ab00ba248018080090560b66480248cf07c0018080189b254e44804e,
  0x8e300f0000308068026ea000ac08001f300b718803c08b797300003080da0806c910096948136081577b000150825808000130c1a408044cd5f28003c08000fb13ed40801c08007f7160db880020948beb00001480905dfa640018453c44014e0805705002808810a080028d0c0c4480843625cc005a08079b1000988801608003a1b06124814a080ed3d001c3880420904ec013aae86b0003a080553d017a84804e080006703060080021c0214003c097f7c00a0c5aabc002601e7b8005208504530000b480b604fd3800421a662c00d80800ed52914e480e40880387000074812008001fd03bca481c2080059f00bc4880ee544074006e080010d00e410814202c1b4006c0800ae560f65480560802e9d0036f880460b238c00781516740068080023b0e4e2480b401f77400de08023d50023c88022139ac400300801c4f019e0c8006082b80b000a68800c075b700108,
  0x457d4033208618d900002882760800c5f0f57bc80c008005f30eecf480340811da10020dc802408005153e2074802c03663400400802c350bd0848068350414003a51a5900030027570007e080051100b39480140843d7b00004c801e0807ced002fb0800a0800aa9008a54801e1ee700005608003a90054c480460809e270003488012080065508ebcc80860e32b8018c53a5800010080a0e5000c6080960800b3f014094803008000650e1f0c80420b34f0010423fd5800ca080d4e300792c80c002f73c021c0bcacc025a080317300a0e8806a0800059165594802c0800a9700694c80540d947400280397bc000e080d2fd00233880820801337083334800248000028f5a00c024080089f0067e8801e090f7f9000014801802183c013c0800b1b028e2481803fe6f4001e080824f00073880680802acd000b0880cc0801db30323b0801c08003475b17d880120815f4300165c805c2c266c0076,
  0x8005d100689480845a5cac07405c0f6c002a02ec00005aa52a0400466564c0002494e0d8003208bf29f00001c80361f2c9800100800b57249d38804a01edf400705a0d44013e0287b800140b6c30005a0800f433d117c806608025f9000ad080360800161081ee4802a080258d09cd10803a022e3c000c08003ad01f11c801e08095e300ebc88008077728001608381a70003fc805402850c00861f0cd800600cf2f8003c0800a61001dc0808a2bbf7c003008010870052e481ae08011d730efd082847b34e8009008000d35eeec881783158e800320800851043b1c8054080366d0016c48016080095f0023a0804e04fe2400b6100002fc2ae9880040802d61000570804e08001611264bc8084080006b908604802608080db00dae080240833bb1000068801608002c52c71bc8002081411f0002788106a8407400c608020e3007a1080b6099b93100001c81fc,
  0x80002950e220800a06f09c002409d832500000c801873e57c002008004ff009a4c8036337aa800280861d29000048801808010870679388014364b4000184fb9d0005808001255eaa6080140800061054ad8804e0fe32c0016042bd0000899b86000340801ca3084378804407325000ac020c88000c080c00500018080f63a83540014293b24002ecd37d000da0801ba7034c7c82760416f004ba083b39f00009c8044080172700e18c80ae08003df0045988010034c380008223e88011249116c001208005fb042ea0801e859e54002608016bd000e0880720801a3503c40c8010080c1bd00015c801a0305e000360842c710000ac80520c7bf0000c1387c80008a83ab8007604092c002408039af0155dc80ba7c0b0000089d1d50000a08090fd00270c8092151da8003c08005f30a7240800408087c70001f880ae,
  0x481b0002c0805f77000568801270777c002208c97ab000030801e080152b0012b4801208007d305a990800807ce20000c120bf8000a096f01500000c806008bd383000024806e5fb8c800280802197000b28801a0808927000644804c0605f4000c0800ce50045fc801a08001b104ccf0802e02d27c003208420f70000d0806a080102506749481043facb4007608e35d900001882a80805c4700d4d88172080763d0007ec810408355a300016c825008002cf004f74817608001eb008960801e0800a21007da4800408003ad0263c480a4080457f00439c80100800c0b01d7b4801808009250de09c800c08017f50025a480740805aa90009c4803a0f9f9000322a2144002ac8b47800400837657000318801208001fd0cd56c805c08039950662b4805e08000e901e30080420350f40024030a5c00481bfc6c00740be42c004208034370044a8842c080d78300016083f408020ab005dd8801e080fc970036e4800e,
  0x1fbd9c00060803bb90203d880040800397004ad0801a1a8c94000608002cf5250508088081385f000d2081da08a0f150000cc800808044db00732486100803be100042c801a0fedf8001208010850183ac800a08037f30531f080960800f59309eac802c08005e71f35f48006080136702a140803c6e984800048475c0001a080043f01706c803c12025c001608003130317b8809008008517b451880061d94e4006202a608003c080009d30c20081685f19d000220800283177684802008001371f7e84801c082d99500011480080259cc00580800419005e2c80722121f0004e08002a508002ef005425005c08001a5a8f484808808007131f2e4c80060844f2d00006081c8ac71f0002c05cb78003a9c852c016a08121b70004f0857408002e30082c881b208002f504b6948024493d74000409ac740050208454001208008bd4136f0804c61c938002055458800461b042c004e,
  0x635f800a09bffb80032029764001208098dd000280824caa55f8001605d1740050080017f08003050386e500b80976d4017c08038410007f4801c08cebc003212dca80060080e831000388808e080354104932c800802d98c00160802b1305550080300826867000120800c337ae800960800a81082bcc808c4247e40256080089f1a74c8811408000b508002dd0d1f7101a408065a5006c1881c80209b800021ebb9c007809fe8c00060801525009458803408067c10002d0802c0bca88001205e1440042082e5000600800989037630800401bb28001a1b9d3c022001c8fc018c080020bd4639480500804121020adc80400805c0f0094bc80320800923044978802a277784006cca451c0016082473d000f00800e0808c890005448078080d1400bebfa7f8014608005cf008df480d2b37748004608006410ace5480184508640044,
  0x1000011d8fb94807a080221b0009a0809c0810c1f0037e8819e080ba79000544821408015c101eedc80d2080a4210037e080a836a7100008080004f1bff8080160801069053064800608084e3005418803ec6df04006608004930077008114080de41000238800a08003e5009ad4800c163f8c014a08001e7080028103fb8902d099e148000e0755240018080035f02845480900800b2915d5048064d92ffc00200800265030ff4800a0803d6f0010508068082358b0003e08046083b7fb00015c84bc0800e17001a048018069aec003832c0e400f0080011b22919c800a5a3228006e0800ed1704e3c803636dac0000408017631d4c48806825da5800240bf5a00006080089f01544c80460c0c48001a53974c00180805ea5000364805a080535d0018d080060800101442564801e080036d012868804808001df009778803a0800c2f00477c8030080be2500537c82404d420400c2074140006a15cb040152,
  0x808015001f948022080031d008268800208000c708002950b3ffd001c08033fd000aa4806e08b57000241460780054080082700c98080d0019e6002480a99f00274080206902e09880500798e803cc080293f01be30800a0800259019be4800e0800647012b00803c0803f7d0028d88060083f4f9000068803a0808df70096cc802408bcddf0000548006080349d0009008038080090700bef080580806467001560805a080110b0589ec8090080025f03ca748006080afa30006008098042a900030080254b0fd13080b408008c313664880340800db7023be0800e080b8af00052c81a8034074033050d12c001a080035f06e6e080046284e8002407aa30005a0be62c00320868c2d000118803a0802f6f00087c807201e2a0001a08006ad00397c80f0083178f0001c4802aa0a48800d005dee80020100ec800768b599c002a0829299000078828408003fd00403080c6080b9e700907c800c08006df009c94804c,
  0x8001afacd55c80e404a4fc00da08015d7000ad880fc08006f101a27081a23cdb3c03f8af61b40054923ffc00160eda08007827c018006602d45c003ecbec9000f61af46400163771780030228eb8002c08001e70076a080640f7728002608008050340dc803c080a10f0063a480b225f35000120800b8d003d5c802a66fcd8002a0800e9500fcfc806e0a90e8009c08027c5002a7080286c3a8000380ffe5000be0802333008eec805a023d6000560800d2b0185ec81de01b948025a08001374a4e44801c082c0d50001d4803c080132d072a1480320b77300130086dc4900009080061bd05c017431b4740110080ed9500019c801c08030550339b4801208b197100006080183e32b00038080ca750012408028080003d07491080d23926c400020802b9705f3488064080025f011580804808009e3001890808a080024b080031300738d0008,
  0xa1ca50004c9bb5a800360800dc9014b14808408018c717fc64801211ca00002006f04000220cbf64004a639c98007824f3f8007208e844004601b6d802902a0e98003408000894b0f008012123f6c00560e25d0002e07f47c0020aafe640034b93e8c001e8f6cd000440800259008008806a08000a7017454836c080005308003710eef7501d609cb4c900001080ba08019a90067348058080080f00414c8018114bac003e0802d07028340801edab6240006354ff800127a5edc009c9374a4001c372bc4001e0803bc3063f78801a0ada64000455a69400f28087c80022058254005608001332a3ab8807c5b0da000a2152034002c156f2c00360800f53058af8804008000c768b608813e08004cf0032dc800e0800101027d00803608021f5005eac801e080357b0008f880480804135000a288052,
  0x8001e786f2b4800a065cd000aa53abbc004e080161500854080e20806253001314816a5253c80168091a85d00002881da062a94014a114bb001260800b6f00177481da080031d00b6b0806405d5880008087046b00002880707d0868012008007c90272b8803e0724e40052080025900dc988032088a9a700007480040939aef00000c801e080004907e870800603b64c000602b188000c0c312000621dd74c0004b45004006c08015c5039474800620d03000661e4254005a0803f5f04e3908018080044f014340809e08010930026e4801608005ab0b09e8801e08003a9080065b006dd50024089e36f0000b4805a0808f8d0010e0800808004e100bd5080520af8fc0036080079d0ee800801e5b0c440042080001708000ad09bdc100545be498004a3541f403186bfe7c02460800949003ab8808808013af0b4a68802a080094f8f86bc803608000f11261f8801e08031d5021c248086,
  0x1c5ec001e1b9b600090131840000c240e180036080228504ba048010080316d0027fc80cc01da54007408003fd01d714827a0c085801080800fa3007cc880081af0680040286848001a08000ad23830480660d6b9800760a93bc003608025bd00b010802674d5bc00420801d710328a0800c080035565d9e880280802f0b030a98803e08038dd003ac48078ad4034005a2346e80052080e29d00147c808a257fa000920d3e9402f28cd4980114051c9001800bca90000c1c6ff8001a038fcc001e05a7a80022085f8a30000cc8054db387c00383634e40072580eb80286a9e3fc00d20800bf50621188012081127f00057c80921358b000420803029000f04802e08051970109508008080864d0004408036256a54000c0803373009d64800403faa4000e0802b270034e8802810e7c80002,
  0x198d44004e08000d30a3c20800612b334007808000c1079d3480a28aab6000b408000fb0e9598808c08486dd0000a081980800fb5009b908004080a907001188804208002ef08439c811c0835bf300022480106bc994022208064030114d88012087ef4000c05e8fc00501102dc0072080078b10c0a88024080120d011200809a0801ebb000f2480241d4f3c00301df4b400081835bc002208ef50003c0abd9804ac04420000be081753d00012c801e0800071031308802c08026c30501708028033420003208004eb00e56480123929c8001208133010002bc803a23e0800036026154001e0801583002bc880380800511003028809acc1944002a0800e9500dce0805008008bd60a640802e0805ba3000564803c12fcb4018e029ed00316d049c400780800925004374802c0809df1002bdc803008038ff00256c800a0800ec3063a38800ec5794c0018,
  0x34a67c001e24b55000183039c000360800dab42108c80480807dfb0048b48060080472300290480806d418c01a40810127000484807208006fd01d578817412cef0003a080098900b814801e08005fb0e6f4080960805b1900060c80300475a4000c14c7cc001a0800fd101cce880ae0851b400520800a7501f2a880180803c0d06472880140806b270005308174080e545000118803a080362303addc80540801b73000fe4804836c30c001e0837e250000c080301316a00200253520039c10239801d20803e2f05a144802c08001332457bc80700802c170106bc804a080dbad0026f8801c080021d080024b007681001a274b1c008808000b508000fb01a6ad0030081e515000144801a08005db1ad8788004080b417004e6080260802353000a648004080040900ffcc801808fb2c00020c573800184641e8010c416cd00014179a98002a05b82c01206fe48c007e01f6e8002e,
  0x8036e3023b2c80200803c29002164806a080a5d30003f08018080031335526080781227f00080080017f08001b70596f1002a084d951000034807e080184900b020802e08093ef01005c80260808c0b0001a881180804eb5001e4880748f65a0003c237d58001e9e551c000a080f4af00037881b0ab0018012e080055d128abc80280810237000c5481701ec4cc000a08090df00ccd880cc2ca18000120af284006208016af204748800c0801d7b000880813203bc84000408000ef035ea480660800871006a98818e08001fd68321c81383817f4007e105f4000300802d1d0014e08016083d3bd0001a4805403d764009c90fc54000808035410008b48042080006756f9c08022278f7c00d2471d38004808003fd003e58813408041bd004fa0800a0801733003fb48020080260f005b54807008011a708b98c800c0803899032a0c81dc08005d5002b0c805a039aa802280392c8000a0806c190060fc800c,
  0x221a8002a0800251151904800c08001750f5b0c801c0806df7000834809602bcc8005408014b109792081b2105e24013008001850272dc83500806a67014104801c0824c370002f48074350fec013002dabc00181148f4003031ebc4003608000c5054fc0801a080c7750015a48012080025f00c848805e2114dc001e086ebe1000150804237b7140146080368f001b2080ba02d424004e2ecdf0000c066d78000a05f9c400080800ce3012884800c080083f00337c80a807a72c007e0801345008b7080584aec8000740285b8001608005c900f7bc802a08191ad0014588038085046d00003881e0080610f0005f8833408004250cf4808006097e13f00000c8030218b8c003c04314c0030080033d00bd24803ca1f61c002c0804b59042794807e08018fd03269080e8080008b08000e5029761006e08005f301ce64801c08001750310ec80480d20e4006201b0f8000a,
  0x526c0001e0801d9f003a84801c16b024015e0801bd10e4e50805406dc5800b4024c80005808010fd00717081bc08018b30be368849208026b308b5e48042080122b08b830801e4d31cc005c078f94003c08076c300ce3c80120800de504286080820808f59001b6c802a057258000208002e70133b48024080e67500044c805408018df02bf9480040d236c005c43d62c00b2081eab100015080380293c0006c080a3a9004f18803c1e2890001208001cd02402c800c0801d87003d1c806a08004fd517fe0803e080009d034d8c802860750c003e0801e710010a8800c593680000652f6ac005a080065b01aa40805412d13800120891e590000bc801c080042d426d8c800808000bf08001b7018f1d00600814467001a3c803009055e90000348048080d5c700457c811e08003d1061bc080cc270e5800500800d8555c3a880120c35e93000004802a4f735000820800f25019a1c80860cc80000b4,
  0x3320f400325c5bf800161de89c00360801051053a308036080059f4966bc80501246540076080115f275bc880120801639000c3c801a095260004c089fb8d000078803e0823edb0000bc80820800259c41c588120080f3190010688176082ec5b000094801803dab400220803865002388800608000bf3ee044806e071c80004808055a90018b080721668dc002401c78c00c0080025f08004ff0085b500ee48979800480800f5b01d8c8854e34f10c001e080009701810080040804a0f0004f8804e1002540002090e8cb00003880303af508001208001b7080028300adfd0022082475500033080500800d8d12a3f0803a0800377009c84808c0255f4003465a72c009c14535c008498b3740008689a5c00120815c8001802fed8002408006fb0910d08034080016f57217880260bfd241000004804c080184911e58480260801567006f5881020801a7d047284805208025cd0041708008,
  0xd0569c0116049b6800cc9d83d000be4a00dc003214b61000a0080a231000390802a64f98c005008009eb6ecec4801208009350442a880160801183013f44805a0802c5900b988804204635c00c83c445c028c0802203000a2c82b408039dd0005a480220802c4100750080540800653002ce880123f40bc005007c18c00040804c7301572c809008122d50032f480360800089080012501c801001a0862dcd0000f480420800e21142b5880225dd794009808066610096dc809a080c6410037e081b20c0cbc01061104900002044c6c001007b324005c097a9eb0000148022084488700051081040800d3f0127e8820e0ebcbc000c8295fc003c57b4cc0006080068301bbd0802c296638002808059b10099a8800808025bd02af0880120cab0400422d3010004e0801c2d012ff4801e08005ab2a9548802a0801a2d12c784817a0800ddb0145d082d6025a8c025c,
  0xa4828700001080840804a6b00c1e88040080264b0015788206084b8c015002f32c018601c45000a2139b4c00220800b4700259880420800c5b11961c80902a0b4c001208002651fbcc0800c0800517010cc8812602e10400026fb2880046080085315471c80680802a97006614813c3c5604004e34ed98000e6f63ec0034080373f0050f480b008001bb00a94c80520801cb5011520807808080ff0003908020ba2870007c080103f0011288188080832d000f28822062eb78000802b168006a23979c000eacdb78004608007610e9c7c804e080001359e5c0800808003a9094730856a080009d05bec480041439ac002c137974000a0800841310bd880020801591023084803a148a100026944d8c00ee082b20100085880242ede80000e100003d8d2c9c801e34c79800606f98d8000a08045f5003e4c800608de46f00007881080801087157f388042,
  0x802d4300450c8002cabdb800b202b29c0002cf30a0001e44e0e40048052f3400e4080046319f21c800408000890320ac803208040f9030da0800a0c2f7c001203be3800620cf0440028180000b1ecfe480720237900056082a8a1000064837208006a3057a60809608001eb1a4f4480349324cc001e08000a70b3130800608008ad24f3248078080064d015a2c808404f014005c71d04c0400080074f0af434800e068818001e0ac5a4000a30000037ef308c07408000a303da008046516f54001a080857b000340808808000534aa8d0802c0262880058080867d00166880240cfd2000ae0802c2f00ba24801a0806dc1001b10803cb1dfd8017808027ef01a7d880427cb4ec002008011e700362c800a080040faf0cb08030080050b91b270805a74690401200801381001a648236184d3000c62914840058080011904428c800e080023b080059500dfd90054,
  0x8002f501580080460801367082fa4804e080041b08005bf0062b90020192838003008007555f4a488028034d58001a080048b00958c80240291ec000428364407760800ce5001958802a08066eb000974805a08010871454b0803a085d4970000fc805601b9b000100800745002c1080080802e9d000520803c06794800280800d3d0a5d38800c0800511016bc0805a1fd6dc001e080003b157a70805421c5b8001287858c000808041ef00042480180904fe700001c80282d10d40024085f60f00003c802a0800c1100d4e880061e58ec001e080009d080015b14595101a03e527000462992a401ca12e6f002fa08382f900054483ee08002b3015ae0801208006b9047d6c8006081aff500009080320f79e4004608000490c87c08006528564000c08034010008c480080801c3d000d34803a080387d00328880020801b830c920c8052916530001a12bd8c001010a40c00ce08006494c0b80803a,
  0x63efe4001c0800053080026b06de8500862f227000220804fff0181ec802c8523c400a802141c02b089b10402960801ba700093882f8080035500c288801413024000b2021594000e0805d4f0002c0801c0833bed000078802003a9880034080085f00fa2080240801b4107d02880a408043bd00a930800a87ba9c001e080266f07ab80807e080010113d904801808007cd00bd6c8014084a441000044803c0801a51002af48088038d240062080151713b5e08048080033b0800373009dd100481f5ac000660e41fc003a05628000300800577005fa0806e080107b00418c8082080002f05f640821008001cd08003b3007fe103020800065080085d02cce5005e080229f0f1da080140807c7300d558806c08005994894a08034560268005c0800aa9120bc082620547bc00740802b3300e4ac81ea021fc00020080265900568080120801475060824802a14352800346d3f20000e080397900757c80280aed14001a,
  0x8004cd00ff9c80380706ac005808016e10b081480140800ad9443584804c08054a900033c80249a79dc01b80b750c0288403f34002208002813e2f6880200801021003518809011d1e800960cdfd89000004806601e730002803c3c0003008000830faf20806808011a505051080120801f4903d7fc8076128e80000608030fb00a9d4803012b2d4014aaaa48000bc113ca8005408007c377a760803095a400039ab9fe8c0060080079f00783c800208004ff00a7c8802a080026b005d14807c0801feb004d4c801a082c3a5000748800605c134005208038530549d881020ea45c02640259bc010a02e358007008583610001688090039888006c019f2000f2ba077c0024074b9400520800c910409508014a75868002808003fb01ec1880020368840022ca96b0004a0808e1f00c95c801e3f4fc000461ec0540050,
  0x8097c30001a482f00808077003d9c8064030dbc008c17d46c002e0845b110000608042a67064003c05d2940086080469d0005a8805e080184d00114c800c0953dc0042080001f120c008096087316f00003c80120801ea10035d08036080083f00291c801e08377a100049881dcc22010003c3d8e08004c063cc000380800089023a50809a0eeaf40008080013d034474801c0801db70038f4800e0800e4b002048806001f97800d022cb48008c08000ef0127c080700800bb92459a080843f9ee800f808007570028288064401be003385bdd700004c2ff28003822f978006c4bf26000f0440f8001188dcf9000de080833300162c8012367530000c032718003803f68800181dd308001c080254f000a80803821edb0006602d0dc0028120f8400e4080159b002b74831a0800829661ac8800c66c9e00046,
  0x8006cd009f5c81c008003fb005a3c800e080010d080021d01c269003a070104003808001a50800371010c6d00280800c257fbaa4801e08012cd041ce8803208061e10007348010080038b10cddc803c08023350007a4801a1f4bb8021a0808a49007c8c801869a29c00380878ca700002c80280800139b81994803e09cdd800160474e401460adab0001e080408700a304800a069cc00020045380003c082c7290000c8803008251650000f88052080028759de7c80ea0813bc100021080f008000ad6875d080ba08118510016bc81980f422401bc08000ad13d7b480140800eb703421c80600800d1300846480c008006a35add5480ae5edc90024a0800137080022d072d45017c3f217c0012066ac0002ed2a9a400060800445010c9880080800c83073d0880543eebe0001e037f940100080e90b00026480a2080006b4a98e0802c20efe8005808a37c5000018800c080010d0e580080140800c910b13b88010135a38001e,
  0x39ef400bc034d54005401a4ec00243e0b5400d2080201d05bd9080421d8984004208020ff03383880040800f530168c080560803aa90485e4805a0800883571ca0807619ae14002c01d50400060800e7d74a1708042058814001035514c0002053ba8001e0232cc004e03b330001e2fb62402740803a79033bdc82120bce4800fa4387d400660800167080020b061d2900140d3220000a0282e4008c026b2400367269f8002811fda8001e060924001401c06c00b40811c17001594806408005d50054cc801a080187f0e051080b47bb4e8009401cfe000140b173d5000008801e080774b000cdc8052080588d000ca8807808004c735de2881d60800dff0038a4816808000ef0ff49c81600801945179cac8020096e14002408067df010c848012048640000cb52098009a01a46c011417460c00d4,
  0x800b990305a8801201e754008219f53000e60890cdf00011c821a08003cb00b6d080c8080153d0461e0806608003df16e1ac8030080092f02146c803c08020510050b480040e7f3c002602b028004616ad6c00241f72ec00480a5fb4004408062ff0004fc802e08075e50002a08014d7b2f8001c080062b05a480807a0800067037f34801c08013eb036a2c8116080006b0553e880b88cfad8006c08004ff2277608372169bfc002c080151116f57c800c175da400642dfb7c0012080013908001851a68e1022201e4bc02a60deab00008080002b080015b0abe01007808007b501e9b080040821fbf0007988018271ff8001e0e8be4007e0803a4b0085e0800e08001fd01627c804208118ed000100803c080340f004328801808021c10152c8801e2236e4001e080033500b6e080460901bc00967af2c80020080007f08001f70369e9001c180270001a0b95e910000048006066df0000a,
  0x800511041508801e08001d303ede4800c2d396c0014920414001808007cd00448c800608014a10020308078084f3b10003208028061cb0002ab7783c01fa080899500029880f408028d509e8208008082ff000040800a8100b448806c0801b4f032df080125bad9c005c0801835204014801c080055d0074f4801e080db110014a0800e084aff300007c81c60941fcd0000188056828ed400b421d6cc00420801c4f10b26082d401f3c8007e066f6c000e080010f08001cf08c361001c6f92b80002080011b0230d4806a8a0930010408004bd00ed588220b1922800c83759e8001c251580002a08000e908002b301032d001a38853800280800a9f00160880120801549004a3480240801fe701c4c480e00800acf05fbdc808808002f90d0a1c8132080089b0156a8800cc1b27000320800e3500356c802408d941100005c808e0e81e80314036d0000a208000d3030e448028302514004a,
  0x8006418cc38081540800133015dc88026081ead300049c8058080063d136b6c802a0bf56800e60800b476eeaec81fc08043f1053d6c8014065bb400280c49bc00d8086798b0002048012080594d0005b880080800f25002d28801e08001b70521fc800a08000352ca1c8807ad05a7c0058ab507c00029064300070ac07d000262f7c440328080568d00adac80120800443061b3081b00800af357ae9080300801dc51a2590805008016690088f080060800ad900298c8040086a67f0000fc800c7d6e1400684b0d6c004c0801b230052bc80f22001800142080062301d97c833e08042d3013b808006097ed9f0000148040080a0c90003cc800e0800905007c18803476683000120803ec300987c804208188a70000a88012044184007e085dbef0001988002080554f000d34800cca306c002a0dfe2800542c48b0007c08378830000488038080cff10003f880fa48afa4004a2a2de0004c,
  0x2e12b0004eb474dc005a0811a55000120806e01a81c0070cb2884058455df9c01140800d0f67894c8250080002f080006711c8bd003c0d410c000c1b29c4001e08043a900cf78802408186e50000c0802a197c4c000209b0680010080139105fbf8803c0caef0003e08000b505bc0c8094080064900c624801a08015d700b90880a8021ce80042201cbc002a080041b541730800c3ec8d80028081d843000d6880261be93c008229614801ce08102bf00081c810a025d98006608007ed0105f4805a094ad6f000028818408002694cc860807e09f2ecf00000c80da0800e3b0022f0802e0611040074088aa3f00005c801c08029f301248c815c14b02c01160806d3f001570802208011692c8b24802415f3cc001a09e8603000010801c5da0680006080075100264c80320862477000058810e082ae8f00005c80700801e0b02216480027b1dd80396080d0330012d480de,
  0x80b5e70045c880341e50a0003c0803173003138808c07571001560809f05000764834e08935b10000688004080028300c840800c01f4b80014084625f000100808a07f9e4004c710dfc00906fc03c00661851a800440800869100be0804e0959df30000148022080046352920080266412c4006408001b700bdfc83860814a0002408003a9b9f3488012d241d40010077d24006204f490001626bee40012a6c7400030071160001879a790004e03bdcc000c08082c7000954804a0b0a1b70000088018080c91f0006e881ce0803d6f000d4c824ab89278011a08008270c16bc80b60812211000f9882d60801ec5000e74811221e868001e0827f1d000eac806c0841e37000174801a05c2d00052056acc0002333968007e080044505effc800c15384400cc86bf34002202704800020800337012494802203d1700060,
  0x40445c01b4080a2910045cc804220000058c2e60c1761db18c00181e162400040848be1000084803208000df019918802a1f880c0046080037708005bf008449002c0be3a0007e080055700cc448006081fd2d000fc88058029ad800cc086671900003080265f026c0082043f800008080067f00593080de319e94003a08000890216c080d4080064141e58881420946a7f00000c81ca0801d9503ef80822e08000c110c7ec802e096eb801b86560680064080017b62e650806808027c1019cc0802a080161906127480520836a610000488024042a800006080357704c65c8044100006b5184dc801c080890b0001a4801e08001a54dfd788026087bd990000948084ac952c000c08001150106b480880800b8904a8ec807e45c000001a08000e508e01c8414080269b0020cc80a8080172306193c80a00817b930004d48024020334000674a3c00024140e38000857597800ca0a710c0026,
  0x80064d00e130801415af48002808f478003c08002d7093d20803808051a30041308244080026b02ee48842c022c5001d40807b35009ee8803c14a690000e08006d30073c480062afb98001608000651927bc8074081c27700068c804878a42400160803835000be8814c080410b0260e080720802a83035894800a0808eeb0018488020094554d000028802a74e204007608042890008e880080800665421a68800a080f635005c348038080195b00afc4806c06a2c400a80800af3469eac801608006530330c0803e08006a103ccec802208168dd0001808020080009505a6408012084dde50001ac809008c73db00001c81ea01dfb80038085fc570002688082080737f0003e48086aac048002a0901ac0064081c3930014ac80d2080003d05e4b881e02b0fc8025208004c11f66ec801406f0bc00cc0801d7100091c800a368cd0001a07e05c0006080085905545080420c9694008208004fd0d3608818e,
  0x8005d5022ba08070cc9b400150063ea0028e080e9b90006b4823a080cce50014d08318080067f128ca0801202099400080800e5d1549c4803c080312100231480040366e4007e1817d0001408006ad067598801e0801c73016ef4802a0800d130063f8804c080100f000f60800e143a14002e179f880014080003b76fdc080549eeb880024083064d0007f0801e46f544002437a60c00420c44780058080025702614880b008004fd02b14880c62cfb9c002801b6b4013208000650347b880b6053da401660240c00228080008b060bd08320080043f5f18b0800a0d956c002009dad0900001c802e080af43007200801a080025900736c80421623f8003608024d9000fac809c1fbd3c003626b388004e0827a870001c480fa0800a7b01f81880627dd584002a080092f001a50800c081e72d000428800a0801a210011c480124800c000500800da30093a08088,
  0x1e9a80018208000a708007b501cf3503a6080007108000c7bbccb103120800f433cf5dc800e131930000608057a100431c803004b2b40016043968001e080876b00030c80300808be1000bc4804a0804fb7008288803c409db000301a08100048055340003c08053b900cf88803a1d3b5c002656a178003c080023908003c701483100b40362d8004c035850000608008bf120804802a0802fc30181b0808a080bdd10004ec806208030df00b7f880421fc7cc018408028d900bb8c80140801db303cbd4827c0a824405dc05a6d40018c9fbb4001008017c9001434801a4804f000241508d8001608005db15aa94803008001cf08002e300ee5d008408005a7003c24803808010b124f44c80160803581017598800e0587cc00226139f8000c03b100008c0800a8197a018802ac18cbc002a0802e7f000c408004117618002a08002dd005eec806c08050ef0002f4802019fb7c0096,
  0x11003400320801393013d18809c2199e0009408001c9020838800c0801697220560802608081530023fc800a08007552685c080c00800119229d40803208006d3060c34807008006f70182348006080b22d00a4d0800e08006df00226480460801f75003798802a177054000e080059f0a3658805a0804223003394807208002c500a9c080d008009e30500a0804410e1780336d0779401720801597014e3884a050f9c800120de31c001e080166f04d6a8801601ad6c005408006fb995484800e21348800280800119010ed8801a08001fd080023b007d0d000c0811a3d000dac8034083771500018c8024080156b2b3254800c1c7a3c00540ca7ac0086140620002eb4eb2c000601dad800260809e810004cc8016400740007830075000e01997b00036047eac002408007c9010dcc80060800a670126b080040800cfb017ce8801801bc18001e08089fb00dbe4809c0826c5300090c80d2,
  0x18ceb4026e081a4dd00082880320aa40401d808005db0e4a1480060804fcf003d68800e65410c022e080007f06b380802e080458f01620c800608191110003188014089e3a50000d0800608031ed0011bc8016092028008a0800e3b0012848014081b7af0007e4801e087ca93000140805a3a14ac001c08006fd00225c801e09b50801260806d0f00036c817c5e8e8c0294080161509d70c81203fbbdc005e0800dd50c45f0803808018ad000dc0801664a01c001208004c705a870806c080199900d2a88038d1c28800887f02d801220801e6d000bcc809a18c2a001ac0800905009098808a0825063000f8c80ae0800eef003b08801e03bda4000a08079d50002b8801228043400067d5a580048080006d217de88014080038b5f82a080160d692c000602f538004a0801813000f4c802e08037df0222a88068a10708002a44b21c048608111d3000d8881f60801a030fca2c80f0,
  0x8010b102bbb08066086b2402582c3e1c00ca080189b0055e0804a5a70ac0046d887c00002096f1400580a54b3900000c80240d4f0400240802ce303c744802a080e61d0001388050080611301f058808408420d900008080ba02e70c005a557558048005d8980046080410b00638480660cea00003c08003010da148802c080e789006830800a089549b0000e4800e080025700c700801604566c009608029c3019e48803608003ad213bf481402b3a5c00280932340084aa76840066080006d032ad88066051ef4000e0805147000d1080f408d738012250deec003c2268c4000a080137b001128803c03198000262721440012080143b0049d0800c0800bb70a0b68803c0802e0d031d8080780800059080014b06257101f8080039709e9e0812cd6c67800240800061544c00807837ef10000406f3a8002408013ff0012c0801402118800d2,
  0x871d5b0000f4803007d524006a15f9a80002080a993001aa4803602855800240802581000e608028081b6190000f0802c022dd8009c08000290800059211601009a08015411b0e64835608000832b85608048080acaf00019080129c743c001803d0c4006a08025f7004608800e0802bcd09fdcc801c17ddec007208ac5250000308008508c6000280c01b0004e6488f40134080393d004e7480160800d4f00ae60800c6f847800441f1300001259ae44007c717bac008c35f14400ee08002f5125f7082a608011a70229148122082ed530001a082142aaf0800b6080296f05f8648016080041b0c46208026080089f117314801608039a7001b1880b0080489b01989880160803ba500066c80140800fb300fc7c808a0801d5d025c60808e08000a7758c7c80aa0801327001ff0803c2637f8003a0396fc00ea080008909bfd08104080116f0a2e9880220801c7307efb480380800aab05069c8042,
  0x1a5554015e080232f02c29080d0247bf000f20835ff500035c815c080259d00938c800c0802d61020cec80ee080006503d1a0815e0810c8700019c80f6080ee4f003238805e16596c000c0bdccc00bc080001d07b554800a08008690043c8809c081d9c300042080720802b8d0009fc80746fe9a400645d9dbc006e08139d50008f08094080034701bb28810208001c901692c80ae0801d8900b35880c80ca498000a0ff354008a08006d3039ff080623a36e400d6080435702c2808014082fc990001588004080010f073bf0801e02aeac001a08001c92fa2e080420800137486994807203f5380358080008308001af0be1b9021615af44002608002dd005dd080067df51c001e0cec18000ac2d75c005c08002570d9bac808e48612000a808020510026708020050dd000160802fcf00432c802c08b87710000448022291b8803183a615800d20801a4d02241c80080802c09000634800c,
  0x8003c70d888880307f62d8004a0808bd500139480a0020844023a034b3000ec0852019000188814402a6b002a008e46e5000010800a08013bb006f84803c14c58c00320800ad905e1c080100838ba50005a0801e08000bf08001390a94ad00620800b1101952080100804fff000900800808004a31eeb30803a13761c00680200d4002808038d7000684803208012af0015988088080254f0023288012096a2c009074c874006201a86000ca097f41900000c80740998fc0010265224017c17734404aa080073702a12880480801f7b00e7b8800a080276d05d624802a08000958e0200807a0815bef0006c480640824dc3000a2c807208000d308002b307c62101740800029080017b068bc9000208085ff0004cc80060803ae10015588028b82a0800363c4e9c001a0351c80028080004919e798806801de88005808009c70c2cb8819e08f726100005480bc5fb31c00340255cc00320824a730000f8802e,
  0x801c810007d08036081169f001d2c801008087770017ac80300800dc9004fa480683347240058c9e1cc00120830e830002408032111614002408456f7000044800608003df00ea8880540882f57000020802409053800b408004550800851003a71001601f9d400060802593001f088042080e7e90001d480501112ec003cbcf84c0370300e7c0572080146f004ca880f6080696500848c8058080d09f00186c80127a8578001408014590d01b080040208980024ad84a0000e084be8f00014c807817bd14001e08021af04fcd8803c0805b790005608010ba9000002008dba1b000040801208000ad09833c8072026198001c08000b37cc08080620316dc000a08000a7100ba8804e08a10ad0000e480ae0393300062d9b99401f80206b400d84d955400de080125f0088d080280800251012b4080840802ea5011cb8800608000fb1132bc800c0a9f93300000c80320c9050001c,
  0x5bea4c001208047a500d7508064080016f08002c5045679000c7d62b0007408037c9007d088084243e2000160806553006e7c802a06e8e0006c022638009c080203300c930809608003e5010044804a08356e900029080a609970f9000024823a02d7b001322b21ec047c22f814000a080013301ce608026083af4001e04e278000c1271c000460a981bf00000c8012080074b0dbc908026188f24004008069c1022b9c80320800125080060701ab6100c649276c003005a34c00160800241038748804a16b044003a080d5c1000240800cda50c8000e355d3c009a0b8968001e080165502184c80c6080003515d0b0806608001990a491c805a08001a3080021d0b18d1002610f70c003495a8ac001a01a6d8000a0e8c14005c0801c2700088480a2d773980550080079d04117882e201a964000808007e129e60c8010080493d000684800e0800125013888800c,
  0x80811d003044805a082952b0001d8800a080202706db6c800c043a3400188535b4000619a16000380806f530108108082080446505337c80c009bf4c00620800c5f72d828800cccce30003409a818006e02683c00d00800c3100b3dc807402bb0400ba080992900c4d081c80afb4004260800b7b1c43a4804e2800005be5b08800a0222540096528708002c08107cb0050c0802408009ad0018888004080032908004e1006151009c080050910321880c8dbc8d800521d48ac00840fa0bc006c11979c001a0328f0002e080244d0015b4800e0c4e9800be0950dc0038080003d080004724a365020e0806a93022bf0816a0afb1c004e0800095080079f023501014a08003b9184e4480c00800b2d09ae7c808a19f8e8000c06d940004ccb27b8001808003dfa18c3880660801273003564807e0577b000d402ac68000603544c004c02166c0008,
  0x80346d0006dc800a05b5600042080228705ee6c80780a0cb1300000c80602fda74016e0800025080002908241101f2080089b00dc2c803c08a951300002480d4081bcad0003ac80a802370400041de08c0014068bfc000c22033c0090080037715e8e480180804c150118fc809c0800a99025e5c8036080007108000c1056bc1003008002e7104d20800a0803cbf009dbc8012080030502b3c8817608010730029fc80281351d4000626b26002fa0b1684000e080249b0765b0802808000951429808008080aa71003dd0801c0803925000438800808002815fc57882d0508a3801f8080e56d000d288010429c18000e02fd44001c0b2674000c02b9d400840800eb907446c808cd3279c0136080095505088080fe2473fc003608030fd003898806664b88c001212ef9800dc0800fb30036f0828208020110646d48042214e1800c8080271904dff880ae6a9624012a080263b0d5a3881d6,
  0x1e62c003c08039eb0036ec80224b8a1800080801b59002a68801c0800e2101bb7080980813a2d001280816634d154001208010c9009ed0801a01a21c00244ce7e4000a03c000000c080048b003a688002cd2d3400360805a77021f2880d608001df08001e700789d00a80800a1f002cc481220800709002648818a08002590a6dac808c264d34016e080246b00aa5080fa1b28bc006e1d696000b20800035071454803808059c007819be24039403447c0018080f2b900351c80180803103001f14800c0862b190001a4800c080108504773c8032080ff8b004e8080307f4860000c0812701002ed8804603ad1c00200803be301b794800417f34c009208001cd139f308022080122b00348c8050083fe090000a4802403cbbc0078080012508a56c822663fcd803620800161054fc480e80807b5f0005c480080817cad00015480180c9ae400100fe6dc001208007b500ff30800e,
  0x269f5c0040081257d00027c801a08203150004908036080050b00406c8018174c2c0006056908002808000670a4c28802c950800001008021dd022320823c1fa8d802260d61dc004e080003d070380801e2cb7c401080801549064c14820602e6a80012b9b5ac000c0801db7009efc80180826189000274804001df0401220800a1f0c621880960287cc005a0800071080034702b2b900244160b001a29d3cd4003c08069290017f480141b3934005a10000532f9d2880280801951003eb880302f70d800e4080179f04b54081a40804963001a58827c08000a36e448081f808268190000908038080010701dae0803c0801337001c888012cf8b64001208048010019a08012bb4b7c000a08020ff00163880020800a810051a480284d529c003208034a501c57081480800377097da081a00801fd3000da0801808015670838708054080122900e7f8803a0807f8d00ae9c8032086ab55000190801e,
  0x802a9d029c28801408027af016bb0801e43e22c002a024e000028060450002c3dd28800960803c6b001a0c81360801da700ef4083984edab0001808009e3026360802a0817a8b000244805e080175d00315080ea0d15a400180803f0d00701480800e2a5400360801f0d00242081c6171a2c00920564d0000a08001e70321248008080042575cc8c8114173764000408010910c9fb4806c029f7c00501c9184000a08000670cc15080364f959c000608000356c7b18800c080016f031a408032081fb9100099480300806817000d84808e9165600008219710004808fc211000040801008006830107a0804806dbf006900802903002a30825a962bf4002a092278009a0392f4004a7b06200006080015d08001af148f5500049cf18c001a059528003408012c1006f90800c0af3c8000c080065b0cf84080ce08051d30049848084161fb4000c,
  0x66d9ec0026083d6970000b8800c08acebf0000a08046a2ddac000808059030005a480d607e828021e01e63404b67558f00124aa3bc8000208020ff013064801c0802b4b0472ec801a08006b935f5b8802216ac6400240e240400060803d750548a0802c12f92800360b0c2c00840ba3dc01680571dc003608012b303e3088052082c9410000b48054080235100225c8062062cf8001cd54ad000543ba4680012080065b43d34c800870691c001c08001cd08002e70319bd000c0802ecd000bf4801440737400949032f4021606a30802be0804603010134801801f53c039c08017a52459ac8014081097f001ffc80c0170d8c000a0814bf30000d881bc2b8ed00032080c133000b44801e419ed0000408007ed0da89880200835333000238801c08001e7080045d025411002627491c0004080041904010480085b05dc004e08024f70014f0801c,
  0x37b878009a08003770041f4803cbfbe3c023c080a1fb00026c805808034c9026ff4806e0e249801e4917e80026c8876180024080eb6100016080540800761002528801208002bd00f58c801c080493700063c800c02d744000c08004630152c48024080098534a0dc807201a1000146ce0744002e09eda8010a08011d700143c803008006bb0053b4810e5f41b8001608008f901d484805a42c9a800029fe044003a07c470002a081403300039c808a08030df00502880c62d2b740138080e5210005dc80fc080894d00702c80260800b6500fed8807604c47c04520800125526348806cc835a0001c0801f91003f48800e2f9b34004608001150c21c0806e39070c0010082bf270002948018081177f0002ac801e080157f2c2008804a0c4ee61000004802401ba0400220801fe7015fa8805aaf449c012e0800d69021a488030080899b000ec880880bb72800ba,
  0x801069035bc08064080139f02ea2880020cdef91000004801c0810c4f00020480b002405c0402080003b08000ef153ec900f41b81f00014350f3800100800b930e6778808c080188503b8708006080017f00feec803408000efcaedd48060080375d0019ec800c65aa2c001e08127f70016f880122a28a40036080040702446880620783d4003c77f3e402ee1a7020016208d7e5500002c801c5f16fc001a136510000408019c7004c38800cd9a5b0006c01d148009c0812c6b00018080c002d00000140832b030006b8802208003b904a30480423f4e9003920bce3400dc2b95b4000608000b502d43880300239e800140cd520001e0803dbb0006348084080c61300026c803a02146800180816541000228800208004a300329c8042080cd51003f708034085c6bf000048810a4aa07c008e0834471000078812c03b4c00044be0ec8002a080900d007c9c8036,
  0x3ddc18000a04662c0032a2800002520e56e4002408018c103a8f484260800f535de52880100800d010029e880060abfa0900000c8014045f3400ee0803383039e88801e08006a102e59c800c080035901403480080939d4005244c01000240833be7000168802a083f6400f608000e9080025905074900b4080154900252080aa080098914336c8070080724301e294804e080067f07e1b0803c0828093000978804a263d2c0030241e7c00783f889c000c080046908006df00416d007608009494cbd50802608007d308e664802a41f9b0001c08101110001f8803608005090fb06480a2080166d000c1880bc04327002145b0e480180063fa800480800427060d38800c080477d01eba0800604fe3c0074ae2e1c006008035dd000bcc8012080a56100cec88066080076d002774801608002d700a95080840807f6d00058880a808079f7006fd882c608007ed07c30c800a0806e75001c0880840367500008,
  0x8bc05000020801a2101f49c80049feea40018080438b04c7948006080b6e30085c8803e04feac005a08072d90075588030080ee21001678802a2000005316c848016234fa800aa08019fd0bc734808a0805363003610800a0800821016a9483fe06ecc0026a093fbc00e408000a309abbc8022081afcf000720803c0a36f80140080004f08001c107184900281a28a8004e082c78f00021c804addb29800180c18580060082baf3000178801008001d31bf37880541451d0003004e6f0000c0800277401148803c08001012b40408050080356f0008e0804e0800fb5018c64804e0800dbd001748820a674c4401c046f3d400a2022110004e1a6d3c02baa4cb00002e0800c8300129c804e558a68007e08055e700a854814068dca4001e0800727002ed0802203fdbc00120800d1f0027d880e00802a6d021848801208028070e80f4807e0802f11000a488004080006d0225008044,
  0x803a87011ad4804e073af80034080172300b790801457a498001c0b6b50008a087554b00003c80ae87af2002f46029580036165ec400260810b890020008574080019901174880240801f9704e8108074080022d01b788809a080464301b92480300da2d4003e08b198003c14806000540800ac1a69388800408073f3000210800218000133a3d44800629ca20001c0800be1008dd88036042f3c001a0800907026b48805a16b5bc000c080102508e77480160800c6d124a70800603873c000238a7c000ac080055d0a2348805608013f3000b8480cc6e6404041808002a50099fc834a0947e00088080036d5abaf0801e08032f3063f0c8006086020b00010880a82a0ee800bc0800971001f4080040800ae700ca9880861a026c000c080079d013114801615d8780006080346d001f5c801408005f300901c808817c31c001808026dd00840c803c43d40c0036,
  0x834baf0000f08090050490006003b790000e08085db000214818a0801d9f0cb4c0839808139870015d081d20728ac0348ca0b2400726168a8001a185ef4003a08001250e46908008080bb4b000140800c485bb80016080150b0182c4800e05f660000601b96400062000005ac2b78800a107ebc004408187af0015ac802a08b3a9d000028801c0818ffd000120801e07db74002a0bd510004801f80000d45d9cf8001e083ef2d00004c80be0801a170296a080c67a20bc00560803d190021b881da3134d400d008000e308001250753b501d008bd22300001c84cccc34bc000208021f1000da8807208000b5080014b0b743d00040804ed100071480060809c67003ea0801e080748d00b21480660864afb000168803208025cd010e1480185caebc00240c8ce4003c080016708004430337fd0046086cb8002a08040df01ce24807a0816c7b001030801808046d303d2808004080296f029f588002,
  0x301e80001e0227bc00660807bf10028288072080ed2f0001fc813c02d12c002c08d18a900001c832a0800065214b10802e080042507a10c80184b1e84003008015250014348032080143b002d2080820a335fd00000c82f60804f7b016c10804e0d4b5400220803b9f0048f0800605ac3c00329d1ba000a60800679006204806060e7e40002576830002856e980000608068d70004a480ce08010a5007588806008013eb11df28802a08015050107ec801e332b4800d04b5a7800f2026f1404de0802417026328801e054d1400061c4400008c2d47d80006080094d034ef481a2080b6870012a880aa0851ce90000bc8006080c8290017a8803a05235c0074080da5f00185c8018080c4f1001814801617a180000e05584c000a0802231108f30802401d3880024024cc0000244c524001608004490536d0800e050b9c001e0d3d980034,
  0x8132f10010c080d6d3e8f4008608000ef012788804602841c003e061c0000220800089020b8c8032080a0b7000338806008043f902f31880600800e2105a848814e01bbf4001a0806c7d000488800408000c10ad1008008072ad00058080006d08001d33fad41000c0816543000198801414fe00001608070c300230480060642a800500800e1d0039f880ac02d210017c77eb58028c0842e33000540806010000f102fd00805408000a3d5aa8880320379ac007843a9d4008209780002ee564dbc00566bb2280034080048b0126f08020080163904f99080300950d370000108006252c44006008001f70648f4801008007d301be04801e08023b100c198808008a167d000098809006f818000a0985d4700002480740800d8700697c80420803c29020ed8806a3f6bdc009623b51800da0802593002c8480ac2410bc017408058a3027d14800210ffd00006082c1c0012,
  0x800265033c70813009ee50004a08016e500248c8052080002514a3488036080058f01635c80060800133159b4080083d0a30007c094a13700001880200803f7900be488004589fb0001a0f9584006a01d718008c23537000461e5c1c00b408019b501476c80a207b8880050cb3e5800280801e17012498805c08347cb0000b08172041cdc02840806dcd00034c80b801c1dc00301333140032080010f0e9ed0805408022db06782880463fef3400680807a69002e84826e0802479005af0800c080016f087af8803c1f2420002a06a35c001e080bc5d006e1080542159e8006618bd8400140277f400ac1fa334001a0801e6d00693880540800a8ba6240080ac08017b306a4b88014a2e3800024080002f8b3648800a080009d08000c10ded1540aa0917fb9000050801208006859c079480dc01a12400b60800be9049e08864008006cdb6fc888078080145907ce48802c,
  0x801b25002764802208108c10008108084080017f0e7fd8802405b4a0005a0380f4000e0802b69000fd0809c080055102861881600c220803660dc98c009e0c8ff0001c080335b03e658803c0864a81000060807801d310014c11f2d8007c0806ccb000420802c08018f5001a7880289748080054080a9c1005bb0803201e1dc003008012290298c48016080082106ab6080300801073003c00803c2efd88001e0d4ae4003e08bcd0011a08011a1009cec8072080173305aa18805a0323ec018c080ba550024d4825c2d6a14000c080778100102c80da0802287097e988144080357d01dda0803c0256a8001608028070007d4806008043bd01a96480360800d8d0042f08072080836f00036c80200247fc00300805ca700230c8010080083f01d8d480602e458c00cc082580b000a5c802425d7e400122d79080006117fb4001e08021130013e080da0801085015fac822e,
  0x4ce6c004e021270005c08436df0000b8803a0800a3100bf4c803e08299ad000218804e081ea390001dc802e0818f25002190801e32438400660800035107688819206186c00660835b270000488078ab8d480054081ad490000c08086080f8f9000c7c8048172c9c0298042a8c01620459f0017408052270004c880140808821002ea080900b2b800004080275f0012a88044080ab9d00389080820800607011634803e080010f06dc7080300812565001a9080b8083a51f000060801408000a708000ef06839900404faf28004a08013373983cc804c1aa924000e08000c503bed08028081013b0002a0802605c38c01207550fc012cad3dd4011201f3980416083fe510000c481260a4fe0015c80c168005a0232e4005e0b1f78002c080047f02ba6080040807dad008ad880060dc7c4001e080011908007ed015151000c08010a3089b9880444fc7500010961b90000e,
  0x80e681000418806a13a76c00060819b7d00025880300800f25012f7880a2080035927135c8036087e91d0000488030071c580012080068302ec5c803208002517cd30080de08060ad012e2480ac0800dc900237c812208005d121834883dc042a50005c08079cd003f38802e07eb1c00960800b993ddb508098054e80002a080023304997c80064e25a0002a081314d00011c803408104bd005454801208001b10093c0804e0800e9b09801c80c608013df1024688282080035b00fa148012080189b000db0802c080b501000da8800c1da280001e10528c00060800cb3025468803c0dc64000820a7c4c00360803071020c7080ea1ab05c0372080013d0442c882d202239c002461b664000c0800fad000eec805a0812c2f00032080c60c8dec003401be7c0072022518006808098cf003bf880420801003022cfc80120e39b0004c08029ab0012d8806e0608440066080089f017b108022,
  0x8017cb054cd8800e104e7c00a20801885007238803c0a1bd000180807dfb0011608094081ebed000558807a08006bb00aabc804608004690f6df8801a0800bcf00481c802a080271902bc90803002adf0012c62bee805d6081348d0000ec80ae4ab9d0007008002d797ca7080141402a80030080ef710061b8802e08003010112a4803608036bb0072c0809008031670704a0806c0800dd300cbe880da0856273000034804c08004258c480480249e0c64006c0801e490f5d9c800e080b39b00034080580801d4b135330801408060bf00a3e88036082ee71000874800a671d7800a8086d969000048808a0d3374015e0808243010388800a08369650001a480c008006650035648006303c78009842038800580801039006738808c08011fb0d9f9080c4034a2802c60800b3f00576480e4085c68700005c8120080c2b300026c814408060d900ead481629aaca8000a0809ce30006e4800c11cc7c002008891c0042,
  0x31a2500372080a09900227481620806dc3015e58808a080254303138c803804bbb40036080064700600880060824f2f0003f480043e5b54002606132800340a3dd0000808000b508000c1017de1004ed2d6fc0010020154000808021b30216148012080081505e97080ca080179f00d7c4801403e83400420ebb100004b6647800200372e800b4080004f1799c0801c080ea11000a98805c080118d008b30801e08049e5001da4801c08002f900695480020b91c800b40830f0001c08005d1013278806e02dd3c0198080448f0047a4800a2f9ec8003e62fe5404cc74ebcc005408009590029dc80540575f4003e080048100e678824401c2f00012081b08b0009848018081890d0004a4809c080248504bda480d4080221b0024a4802208005514b1b488038081c145001f188036246efc00186bf5dc002859c94c00660800fa31de6b0800208008db0b15548052,
  0x9cd9c005e0800b2953b5a8844034de18004cd41c60002408019cf008a1881c8080128f0a9998802c08007ed02cbd0801c077fb800560852c930001648060081bc1300034480100daf34000c0802f4b00096c80264e5b88001205ba740070080120d3dbe048026790178002e080071f0028ec800e338bc00018026cb000c6082aca3000c94808408221630005e4806a0788b801464dabe4028e080042d116080819208c7a5d00001480300802bfd001bf4802a080026507a1e88028080004908005bf06a0690036080157d000cb4807e9a4f70008617caac0210064364004e027f88004608011d7166d7c80c64b987000020800a4901237c805e0800fd30c54f0804203b4fc002a08068570006a8801ad864ac00a608009f509bc88801a08004e14a7acc805e659ec8027e02a8e400280414cc00240841d490000cc808c082f4cd00007480340800ddb06d59c81f2,
  0x800071952e78835408006c501d400810a81d054000c08000710bccb4804808df1c004e9aedb80148ac081801fe0801b3b16a6dc80aa0800c6100a64880040803b030006c08020080413b000380804208009efa3e22480e409c43400184a6bfc005808000bf0c876c800e132668003a0801df5007f5c80120808c810001e08014080bfd50002f8802205961c001e080a2bb006fa8801a0800a6f005bcc800c080064101013c80c60811a95000820813e02179c00b408005e79d9444839a0801ba70082c8802a134904003026a44400b408000250b3f4c80b6080010f0800449013e81037608075250016d48024055074001404dfd40010080683901f194800e0d17c8004c12b3d0002a109d64001e080009d0800151019ec100560824ac3000184802a0800bb70134c0807808008db08c870801c8507e800020802ed30013c48004080d9250025d4801a616a98008a080790100a8dc801008002392376e48038,
  0x934c0005e0a113c00240801367006f3c803c1e776400181445f40036d67778002470ede0000602a00c005608012b32edb28804608033b907f404800e080153d2e2100810c0805363006828801a08021e5002894802224aa100060969db000422b818c00c61329600008030610000a082119d0006cc80260a2819100001080100414f00060080015b08002f5077b51001821afe001080b1a50008608005db1c666c80dc080310901250481d40800397009eac832a0800515003390805c376f28000cd77c80002e0806d7f00189c806623cc58003e091e1c007e0a802001540800e2705e218810e920cac000e08441ef000100800a04854c001a080285102fcd8801608000e50bd96c80243824dc007208fb43b000060801a080a4b90057d48048037e4c001e09baa00018080364d07a950802e05e0ec003e2b5c880058,
  0x8004cf859f748092b5cc4800c40800043a29900802008002873592c0801ec2de14000c28000072069d4807e2743900030080800b0083308130039a50003c080048b003a388096080201b0614ac80741ab49c00420810327001120802808002955a621080920dc514006608040a90462e082940ac268017e0805f3300513c847c080078b1c3b5c800c0801147011e3c8022080005903d2a8801a0810f5b003b8480060808c9f0042688040080042500fb28801e0800b7b0052a480060d4b20005c648508001208eb5c000a08001cd080062b00ba91000c09dd88006c080002908001af06f90100140804e79002b4880040c4530000608082f1009ccc803c08382d5000294802a02df18003008003fb0254b8801e0800737172adc80141fc354022e0802a8b0374188022080006505abac80a208000434689f0801a0802e7f004394855e02c620024c08039e5001c88802402de80000c2463c8000a080081500ec04804a,
  0x901ce1000030801a080181d0719bc80340800851005f34807408009ad002524805208005ab29425886240573c0005a3d6fd400020346280004080b8f700060080f208041150253b480cc081d827000674800a08008e1cd99b0807e08000efcd57bc80140800779016db4805408005d1608c0c8010080130d004efc804e08003a149939880560800199100c04806406feac000e02475800781e4c58007e51bcd4000608016ed00eba0802a081e12100022c800c08ac66f00001c8018080085f0665cc8010c434c4003c08003470056dc806208fc380136528dec00021697780046c61a1c04b80803f3d02d874802e0800059241560802a0800251010194802008045d904245480c6080006519bb80807008018670a1760800c16ebb8027008001f702e1e880ba080062fa1706c801e2fd468001a2861bc001808000ef0800373015b1500580b46b4001a01ae10002208032b7002004801a4159e80046,
  0x800581005a6080300800b6573d4c0805c02aa1800220965a7f000024801803855c008401e90c002414247c001408018d7001fcc80280801795001b6c80723484680042080044576956c801e04a8080044080a585002b6080a608046cf01077c80120801c8d020d9080321da3f4002e367a10001808017f30b1b40800c080368b001878805a08016eb04dd84801a08000ad426940800c0a9947d0000088124080107b01b1e0819e0801b0500abe480a26a9e6000540800d8b236358806008057a1011418809e225b9c02f8080108529a17480ec37f934000413e33c00360830a6300030080240590280014118bb0002a036a9c0040080128f18f144809c16f314000e080c77f0063f880ea080acbd0003a480ac080023359d4a480209d1b040094080006d07f044806640e70800c80808d23001f78800a717abc00020552e00042081b4e70002bc802a080009711888880ac,
  0x129940013608001a3086d6c800c0800d030362c480140867d4100009480520800d01022e9080a408010e700689880404dbc08003208062a50056bc806002645c00f4085349500015c80380a6da4000a02da68001e549abc008c13dfb4029a070570002202292c0002186c08005e02a984006e080363700d0d08012873964003408003a9135954816408000650800133059f7502ee08000b509c400833c393518000608000670f7cfc80400441b4001a177ab8001c0801079124770800642326400600b3db4001201d160001a09e8b400166a82400078047e500012080f07700411c805008157e500124c8004081f1bf00071480302d882c00120812e1b000300802408180cb0000a880aa0808ddf00088c80780804ab100e5b483061713c801568b39cc044457305c007e080c10300425880280801615009a0880025e3cc40022,
  0x800be1002f448016081de79000108809c0248d000de08001df050eec8002083c0590002b080a6088452f00002480ea0800f175108708282237aa401e608016e10619e080440a74f8000423859000080800337080040f00488100120af2f40028231ad4002008000952f2204805811ce140038088860700002c805a0db7d80040080009504840880ec0800a9345a16080c408060f5002f5882b4080017b08005810105b100160801e0b001fbc806eaac7e8002e04c3ec004e0800e7d02ed70805008009d96d1810806402a3a80002080042d0283ac8012080094d002ea0801e2526d40124616aac028a2f9158000a0809829005ab4806208000476a60f08124080a55300025880260730e4000408053e900107480440800853008cb480129512c8004c08014d501c290807808000bf08002590c3de10008d23bf000125e50ec005408105830007f482d40800e75002a5482be20ce20000e0800185080028305ed550042,
  0x8002f504ff8c80e6184420018c021358005208002230081248084080f265003564801e0811b130028e0806221d8c40012086278000419455000a80547e000020dc43c001e0802a6d000560801602181c00a808161e7000aa4800208023830216a0806070d5a0001c1cd028003c08001f708006170108f1000208db769000014811a080bc0300054880d20800269da536c8132099cb0000c0802a2f0066f88672080013d02d8fc808e0c7ae8000c08001330309008056c7c9dc00340801a69003c54807819794c00301d7414005a0ee36800180801357028518806c0801b3b111ea080a202820c00b0080005308000a72bd19500640807fed00189c800208003f500b69080660804751001de480220853200014080107b0060c8800c0800419194ce0802a0805d5b0008548046080109d21b7c08062080279b0b7ee48028080016f0800199011545002c0800259008dbc801c10cbcc010a504fe8002a,
  0x45994800c00271f8001801ea680066b9ea4c00320800043080023b07f149000a080075104e96c8008028364004208007e15a3b90805408001cd041338800a088adc007408540c00ba0800923006ec883ea085e1d5000034816e080013300c7b8800459832000b09ba1c0000608001e700b614804c080016700f03c803c0b322c005a01f59000260bdbe890000048268b3733c002c699ddc00100844437000174801403a60401ea08000e90146a08008083269300049080246a710800100801d21001e18802c0be13000100800469004710804e0801ad500525c803c1b1f14003036f2f4002a080010d03a608803e30d2940036080139f0055c080a049f68000b6080083f40e494805a080030500dca0819008005770828c082300803ec503fca0825608051b9001d1c807e080480700a008802c02c2600018a66ed000420965e4000a08001850098b88036,
  0x8007451dd18480e8080024b014c348062080062300665880180a0545f00000880040800a930d6a7080060804c2d0048fc801e080008908000df5297b900740802f11001220806401e708007ac3b0bc002e0800527002ef88032082ba8300055c80d208067270081808034027ee802d84178080004080151725bea082b432b49800360627a402e009cd9d100000c803618ada0000e19f10c000601d36800fa1884b4003c418cbc00186d52c4001eb167e0001a25afa400280f669c000e8addc0002408011832d4ef8805408182930004f0805a080f7bb000c2c801c0800551002e2c800803647c00181257f4003c0808cab0008b480ca01b01801aa07416c00aab6a4900172080044f046e9c80f2080042701b9c8800c080687100803080a80406c0017250252400e610127000a80346c0005253e9bc00c608000a7053d90800c,
  0x802d61011f9480540801da500243c804a88572800340800191080073700a141004a08572c003c082ab350004dc80880f1284023c08012532e864c81d4080014b05f0b48022080015b2c79c08272080d26500175c802208018071438f880960d3c8c00420800287c42d68800e08098510002b4804008086e90155ac800ccea39c008001f654000608068ef00d6a880ee03510c00420e1498010e08b5501000084803202d0f8000acd3c5c0074085319d00002c80283cbf6400380800577028474803608005c9c766a080762fc64c001208001af476c1080501e37f000040800e1d044508808c08003d72568108078435aa000b29896f40122a6b21801380812739000ff880040800151065340800c0800e35009b288090080096b006ca8806208003e50084f4800a0290d0004e08009c70051cc80a208b384f000030800c080c59b0004f8801e0828ac50003cc801e0800d810a83c0807e2fe5540014,
  0x802cff03e75c800a0802b3f005430804e08007090148d480960800be11f7e08808c0800ae501f4f0800c080a03f0008d8803a080142f008b748054080680900bea480b43e08d4007208178250009308006080009d080013d07ae5d000612df68005c072b6002c209ee74000208000d30800161351809000c8c3b4000601a75000040080006108006d904c98100f608f5b39000024801e080048b00a8a880f0094e78001a08047dd01150c8018080086926033c801608064c900151882280801d4b059658825408000fb08005bf029411001e080150501bacc80400d764c002a0802635018c60801408007d3043f188024080018d2de51080346af698010e08012bf001ddc806e8fc65000120801607008624808208048130008e880200cf03800ba04a1bc00180bc3bbd00000481f20806221006c20819092f400000e036f340004306e7c004a01fc780046080bdbb0001d480240800251023de4802008001bb077164800a08001cd035520801e,
  0x1eef04001a09470000309a06600064067f6801b0080db67000ac88590080f0670002788042080c347002b848094308b5c000213d968005208043a50196bc80080af8ac004609274800543f3e400008080016f080044500f8510016080119b06384c806008016330fd23c808a559b9000fc080028108002bd0152e9004408005030031708018245f00001204fbdc001c08000c50148748056080ba2b0008c8805e0805b67000324805c08013910063c48082066a80000e1af0b4005a0294b0005475eac800900876f8000c08011ef0415d080c4080127d26d1f8804408008f501e7408220080038f0352808066080a2b300117c802c33ce5c0090082d79f00056c806a080362305d768807a080cff1008c8c8162080305b00281081e60586c40052080006d08001332e854100120801a230142bc800c080035f00786c808a0805eaf0022b08120322bf0001408136c9001d9880220813369000abc8050,
  0x8011c503bb8c808a0810b5f0002b880c20801ce1081e6c824c141a04044208008a50351d88066081c50d0003e4805a080ceed00046880782f1bb800020bac939000004802214b6b0002008001c9165170803632aca4001008001b733c8f4800208001610fade0803a30f264001808029a100948c80d208004e1080058f005389000e68ec840024085782900011c804e08010850075c8806c080086906b300808a0801f4b000a7c804c080279b003b34807265391001b2080064d0244fc80060f610000460842a3f0000e48020080290500b05481080cb3d4041a0800bcb0051d080363884b4000c080bce1003ebc8076080007108002cf0d6c810018163770001208001cd00d94480361b8040003c1377a800fe0664c400781339c4007217265800f63ca7fc009a08000c108000c501285900060804bdd040cd4800208055790010b8804002bcf8008a0823dfd00048c804e08634bd000078801e08176b90005648054,
  0x801639000d5c806670f4580114084f63d00009083742155280012485abc003a0813e7d0035108014080de80022080166f285dbc8066083d0b50003188050080010d0800115015d7901300806a69000408801e04c3a4002c081d71f000b3c810c05ab7c00e608002bd058fc081180800e59001d10807808143c90023a080020801d63003dc4800cad71640018187db4001009dd16700000c803c08010910231fc806e080393d0008e0805a08030fd01b46c810c0802ae30b0de480480801c2d0d503c82121552a0013229edfc004e364720004c081618001e42d284004a082d77500009880be0800107aaa7d4818c08004d52ee084805a080819d0022508038080004906a040804e0800827069de4804808001331d1dac80720800a9f0829708076196d34005666365800160ff8340044068cb40136025068011008017ff000a7880040803daf003f3080180800067a49220805608b098900001c804c,
  0x337b4007c357684001a0806a2b008648810008000df073de880d40804d810052f081f20804bbb004de480be063e7000721460ac0030080d39700291c8056080246b017bc080041480c80006d1bca4001485f4cc005e080041900fcd88008a607480040080263b000dc880d25706b400680c65e400a208004a326020080a0080046308034080f808037df00b0f083e40597c8004c0cc3300048080161501cfe080063df77c000e387988000a05a4bc000c084a45f00006c80780800f53001f4480080802a1304058c8046080058100fc0080846f29e803060807c93001e2480320801d5d06b0d880ae01a81c00a00800d2d019a1c8062969b78002a13c06c004208211070006108054080fa25000b4880300803c1f003ef8802202211c003008130af00018c80600801e17078da4800e08002930062a8807e2f8814002a6cd7480004080024b23b2308006,
  0x3b96400140802e8500b1ac8010082c5ff00024c8020080232f045b3c805e080049d01a5f880ce0801f1b009d6c802208154430028f88056164054005e080011b00fab080120807b8b00a494804e100002907d5508012809fc40036ccb04001fa080904f0001b487960800f6b1366e0800208004cd04b10c801e76e3e00034080044f05c748800608039bf0012fc804e1bb4f0000e080b813003974803c08027d10220e48010b68c2c000250e44800960e46ec001254818800240800a4900c4008088085106b0000f080020379e400069812600040080155f001020818c0800139022a28801e11a3e40128c7355c00243648a4000a08035a10010e080e008000ad08003710321a1003a020a9c010465e6c4004e0802d1f000c08803a071e7400667f285800620801ab90008548100386934018e093c680046080028701b7bc80626313e800be08187ab000654811c,
  0x8002931639b080660d4b740002080198116906080361b95bc0006718378002208085ff00041480a4077c8c00a80a2cec004ed7233000a0146d3004f8080067915ea00809e0d1f3c00040803d0d00216c8002195cc800040e85f00002080f91d000154801e080274d0b1df080220803b5f01ac4c803208000f12149d8802e0800f0b0040748044073a0c001007725c004e080963d004668801415e200004212bb54007e080139300268080280569d0000e0fbec4000408001e7043eb480800809de7000f6480b416b2b4022e080025f007f88810868b6a8022e08012bf0085ac8324483a4c001006aa7c0036d330f80038081c7030000c880160802795009c9c803e08008db0084108036080015108005f300d60d00220917400042091d04000c080004308000ef3e637d002a0800095087450800c08006830088f8803008024f5018dc88002032804001c,
  0xbc62800d20bf5bc022e08003ad135b28801208068ef00090c80ea1b96f0001a08040b7001a3c80420813ddd001aa880d20614740100080e0d500012c83360801025003b28807e085486900032480200807883002fbc802201e9a800120812565002a0c80142a2804003c080046939a85c80100812ec9002994800210f360003cd7ff7800124837c400640801ddb030fcc80c00801a9301f6bc80b60851e170000d080161c9bcc002608025b100215880dc08000c5023520807408000e340bd78814493e2900042080058f0800737002c8500820800347008f2880021c9e2c002a084054f00017080d2084a3ff0003dc85b6080534100030080680800bc300a6f08036080891b006ca4801008b362700002480067386a800120718d4001a08425e1000040801608527ed00021c800c0808e63000354803806c1f4000a0801bbf000c78803c080ce65004e008060080076d016ec0818642a6d400420800e8f02823081e0,
  0x8010a306983c801678a410009608000890a14b4802608069f7007838809008146a10002d8803ab221a40012080005908000b5046801003c08002cf00a5a8800e01d33c00420ede4802d608c9e8f00007c800608016450aa050803a08007db00eba48054080010d1f1d6c8024080094f002b2c80240d394400d8080067f1719fc800832cbb4000a057ed000200801093002990801c08000f101c428805615475c006405a3540044092a03100002c80f0080009508002330fe53503e40807e01007a8480046e208c00e418000074b003c801e080059507a32880320800d01077d1c807608000a7080032901cb4900428772b400aa0800907008960806047da600016080bef3000d44804408048cd00bfcc814a080189d010c48817208016e50ccb6480020804919004270800608015cd228dfc80a0222ffc001e082487b0001c8802a0801139001914806e10000137352a88052465cb400ba0858cc7000060807a08029ab0006f4801808083d70129ec803a,
  0x801e0b00b814802654ac40009001cee002801226a0003c08004a30a387880a808730ed0000a880600803f8b0009a8803c080001f0bda20802a2ef644006615de00004e6db5dc000c0e84dc001e08001b1128370800226b37c00640e25fc0054552d2c000e0803c29000e80804c08000950404888054086eaa90000c08078a08090004e089866500003c8048117aa400a8c0653402822e93b0009c1495080002953954003a08005030161a0800620e4c4001408050ef0051bc80181168fc0006080280d0148d0801e3372f40004080321d000e94803e7ab07000960eea0c0030035efc00cc0330bc00c608000c1030ac080a804ad700048b88760003608ae28d00001c80fa145e00007202ef14000ca2bd5402de0800b89003208824a030bc40098080490300032c803403944400e0,
  0x3b7ac400060800727dbafa0803c23f228000c02e630001c0805df10034388024115770004a080326f021724800a3bf6e80060080152912463880e608e30110000348198080a7d700b8ac810c0800529006aa480b408062a500d14c806e08002e7cb3d10801c0ca90801ce0801af3009b64802c1cbe2c0012adc5c000102f3520000208001070800241035d0500041ff62c00120800d03001650801a6bcfa400a0083508d00014480c008009d9006dec81020802e3700112880f6081012d0019ec805a0800827003df88030031b48001412e1d000069bfd8c0100080164f0226448108080598900051c8014d25d74009c2a76f40360080944f00b794802a08011c5001cc0810808004cf00b4b0804208006b900463c80760ab3c0002c8ce168001e0342bc002e31fcb00006058a64004208000c708a0c0809808002416d2970806c02d028000a0800fad17640c800c,
  0x8010f111dae0803e09263c013c0ec4b400e40835bf70000e485340804643019a64819e0805d65000840803613ca1c000c0f5ba40050085fac004e08001d3007c00808445189800300802cff001fd8807e2e72cc004201b8c800ae0d4414000608000fb080046302585100040351180036080037101578c8014080ef2f00011c80180ff9d4004e080122b00188880a20c663a300000480ee08001e7025e18830208010790c1da4805a1968b000847eb1f8001c0690f00012080034703122480180b2cbc001a080b11d0059788084082975f0000a0801807d8f0000a08029c30029648024083eda70003fc803c08002bd00e04c817427e2bc03c80801c3d0218cc803c963aac00041e0edc000e0800773114b4880a008029110045a88014092439f00002080360801c2b000dc4807008000c513377c818e03636800e4080035f05b090826e4e26640002068f900012,
  0x151bd4002808002a10800355009f9d003608004fd484c3880ba080034700666c804e020e980048080022d6e1d388084080ab73003180802604301c000a08003d703f660804808008330153f0803ec9417401f2080166f0646f0800608060bb00030480180800a3d0189bc800a0eaa20001a0804a0300052c802208001eb0281e880121cf32c0012038820002a080001f1043ac8026297380005e0804a7d029ab480420827b75000840802a0801fa500d23c800c0bf4840012098fd000182ff88005b4109af802b00882cf1000108801a027814000aabbbb0008c0800bcf0259e8800a26f874007426b0dc012a080051511f7a8801a0607dc0010962acc00441b8f24005a0807a1500038880780c9418003008005650035488028636ac8001208007ed005a0c80200828ec700006480ac080003d08001c93980ad00b60249d0004c080049302c088805c08006410023e080a0,
  0x1a799000745b5e98000602038c000c0800905060b5c8012033680001c01c6c8003e0f5a8c006c02315c008802b0a4001e0856ae90000a8806208010c100b29c8034080009d0fb1848018084301300009c80140801d23000d1c8138080010fc98f24809a0831b31000180813208045ad00882c81f408875c020208016e502241081a40836bab00004880e416aca000320804b85001f1c802a0442580126031d24001e08006fd00232080cc0817dfb0016888010115ed800420809f7d00b64c800e0802ea30154b880042b968000200800fd301b4c0801c08003a10064f8803008002813b6c58800e080125f095bc48060075db4004808018ad020f8c840c08028c10008f480140be0789000004801e06014000340fecb8004a08000b508000e305132d001c3774b4005a083f49d0001c8807408034f1001c108312062edc000608006fb0026c082b20faa3c002209048ab000018801a,
  0x3abf4006c080038b0d1d448030080c6b30076cc80520974a00008c14810006004d290007e020a9400be080016fad0a48821e186d4c00ee0804045056f40826a080008909defc8218080031d0ed9ac80222ce5a8000e0816b1d000bbc800cc74044002408004cd257ca4805e0804e67000fc08026080467b00dde481541c3074000c08000e3064e6c8012023490001a2c46a4003408000c702b76480120800af3342ff08018080178d04ce608084086121900013880267de15c00c418150c00ba080129701d25081b60800035043254c0128bbb40008c080dbb9000f2880481d75780030080300d067e58804e0800f0d005074804661a070005c0818b9f001dd8815c080146f006e60811e0804c57032d9c8252102b4001380800ae7644790803020c850004808007cd005be0806880f51000603b1b90006c79ecc8000c03b92000120838d490006ec8046,
  0x8002f504aac08002081039f005adc801e08015f7067e80800a08010f13afb248072ba9648018c08002ddc26550802a080019917289c802a08248b9000858802c0fcfb00070080010f03f7508270080017f028cb0812c4b2e080320080358f000e7880300235b800305599e8005a14468c00940800161d149cc801a52a0c8005401b860000c08027370021e880b407efe000120802d4303c65c8036080484700f110803408011ef0012d8801827bcb800500905c0500005880040800f0d0014d0801208001330388ec80801fd78c006a13fb180044081c441000e308042421fdc003611bb20003a0811ccf000834800e080008b080014b02a4d10072080018d00d7e481a8080529d026b8c83860605f000d0080be8b001050802608edf9b00006481c003d7f400060844b550001c8807808091f9009a688042089370900003c803211a440001c27559800480800067080007f75a5a900023e9d04003c,
  0x8ff233000018807232eb0c0024042264056462e164019e0802a73000738800208010a3003124802a0802b33005e3080600802c1700b050803c08524b90000e8811403911000047d9ef8003652140c0042080e567004d28808408005296c3f9080440807c37000ef8802a0801fe7042b6c801808010911bfcac801c080033501ef6c80020800f5903bde8803c0a3b32b00001080360848f070000f4800a0362d0001e08005d1069d74809c08015c507926c8036033990000206f7fc008a080062308007c300248900420b93cc003a0800185080044901224100140809b9f007f2880780843b530000b880d20806f8500fbd4803a08002e308e530803e086a8d700013c80d2080025f027a3084360886d6d00003c80f202aa60011a0800c0705629c80120800bb900d0d8802808356050001f880d263873c004408016550752ec80d00801b9d01a5bc80aa08006a3051b1880481d201800b408003b91f3e2080160b65140032089ad6f0000708088,
  0x15eb6c000c7ffdfc000a0803e09001f208032081458b000214800404f26c05061b6b48000a18b2d400620a51e9100001080a2065bac001c03bdb400fc288954013e0802527018660801e52ead4006e0800463009e08800cb53030000408001190800223098a49000e09284cb00002c808401f3fc00460800abd00181880380800ed50030e8808220655c003008008c3d4a6b480f2357a0003b4041ae8002e08003ad099f24802630dd5001aa08009f5015b3c81560818b3f00131081ce080321d0069a4800a17f940009201ba7c00040800083080023b20cfdd002072c9ac000a08012b9038ac08024080134908716880b408001190219308026427364001608019ab001ba880688e0ad8001004099800960800f075434a480121f4d780066080b3a500021c802a0810c8d0001088078062c5800380800035046a98802e080258d00216c803c080232f01a8d48096,
  0x8876b500003c8026080033b05e93083520d47fc01b225eb38001e080f02b00186480340ab97db00000c803006cec400380ccbb1700000480fa08002331fe6608146a690fc001c080398303f5dc802a0288d800920802e5700673480468482f800020800be1245b8480280800745033aec80ba0862cdb000150802a080042d0049d480022207f80010080220f002c28803eb0ee4c0016cf75f00026080051100580c805e615f78017a02ba7c0038080903b000ddc8006082957b000448807209f92c00a208006530136f0800402d1f802fc0805d5b024d90820a080585d003dcc80640aa604001e0800269017868802c08008f501ae6080060881440004084ac5300009c80a40814d730007ac804008022f700608480060ce808000c0800665002b2080260bae79f000004802ece1a380042065cac01c417e53400ca317c5800120492fc00080800355a1d484800c,
  0x1848bc00162b9ab8000808b6b8000c080009d08001cf1165a10046080df3300105c80121ab9500062052f940012624ea800903856d8002e08003fd00fffc815e0586d0004c84ecb800a42f5610002208006a33e463c801a05fc480078080032b02c7088006080023b008dd480060803f8b0028f0801e6d408405da08006bb03540081ec08025b1000708801416d000001208114df001ec480340807d770023dc800808085a5001a6c802e10b4f80050080332f0763e88004037020001eb4903c00560800f3101940880640801f7b15357080600800167112650801e24bd3c008a08121b70002a080f01d0dc0002010888001560801de1006cc480100802ccf039b0480380800b2302458c8180080008b0342d4810625ce48000e080187700bbf480240800f4d43caec800a080002b08002933438c1006e082b8d90005b4801608260630004c880201d8a98000a03c66c0024,
  0x39bdec001c08008bfcba96c8050081bad30001cc806608008cb02e67080e4080134500e588805e0819aef0000fc803008038c900be5c802a081066d00094880300800b650c0798803857e49800820808ad100138c80ce0800a93692348813c881670015608000fb48ae3c801a080a3e50037d081260d5d9c02a60800827001bf881da029c9c00a80801b9d001a24800c03dabc0004026bbc002a150360004e76aff4002064be14000408000593da4fc8018080074b0206c480f288aab8000a080019116173c804ab846800088080003d04209080e408ad92700001881441cabe0003e19f22c002408c4f51000014809408000ad08000d30c11f542a00809301000b7c802608002e70055d8843001d718004e08149a5001764803205a218001608002ab087dd48020080037307846c800c052c04004613e858000e080011508001610d8675000c08001b1049cb4801804366400122993f0001e,
  0x80750700090c809608000df0800125076561003c08005150193c880c80816741000b3880640800a7b047430805407d5f8002a0817821000654800e0800e1d0044f88022696b0400360804f87000408800208005fb07958c8040080107943cd048078daa24c0006083a5310002288090028ab800367cb2f401861a0fd0005a08013d917d084801408009e3013214803004f4fc001c0800dab2c7c6c800e0801253004660820808004ff002eb0806e02cbac009408052ab01926c808453d8ac0032171fa0003c42d0480012033cac00226738c00054099869d00001880480834993000078801408001070762a0816628bbac009c08005ab91ec0c80a80802e370a6b54806202bd1800ae08011f508fe8481720872cb90000488146081ea0100044c8142021348000c0801b3700ba608044080ddcb000608808e084aa4001472745400300812037004154803a0808e8d001a4080900800b1102b0e08026,
  0x8003a9006e2c80ee0800107080030100fa51003e08001e7008384800c036b84007c0fb91c00ea080247f002c70806210465404fe0800f4d154c9080060800b8900d51c802e08002dd0415c880141604e0001601edec001208005d5b6e770800c17b9f8005c02d940001c08008514609f8810a08011c50131a480041504bc00241e665400148ff74c007208001f700936881d26674c4037e7ee658002004c0d800360803f4103b6e480161aa7200020048e60003407b678016e08002f50095c4804e080045546a880803608013af24dd64827c04e81c00680cd624002a080986f003c08802e08273ef00012c805a0801c3d1225c88002081e0b3000524801213d440001808000f1032d50805a0cdc24b0000048006080582d0041f080a808016250b9f8080a202e16c00160801c2b0686d0810a04f9e4050408010fd092884800a08961bb00006080260804f6702fa448004,
  0x9a369900002080109810c0002c48371800420a1edc00ae08005770eeb68805e060bc4008c08011d100297480ac080067f05a29481f80a464c026a02f718006641a60c010204a688001a08101ff00254c8018590b34001e080098900185880fc0c6bf0002808008cb028ce0801e06e2d400120800133080029500be810074028568015431ff50018808186a3000320802208033d300a16480500801ca3043294802e08000b5049b6080500800959078a00808208001a54253c48012022818001a05ff6c01020881851000160813808c7897000070802e11349c023021c94c01bc08038c001e080361100044080640800ce30122e8803826bda8008e08008f52ebdd4803e080239500071080100800577048990801e04554c002a024b40004208014bd00c174804a080044f012ed882680ec178011c4d0ea00028bae2500024c24b58000e,
  0x14335400a899685c003c5d2c740004023f34002a08045f504884080a808045f70003f080440800853402748843c080009d044cd080060239c4000214b460003a4ab4c40072081228f0000d880ba57c54c004a0800f6700e30080187c3c30000a085897300009c804a1543a80006045a3c001008153b900063c802c082be790000ec8010080017f01a2a48018080085100251480420802cef001cb0804eb0c3c4001a033800007e01da1c007e0803b2d000488800c080010f17df7080c4086fe5d0000a880140280c00538032e50001a08fcfc5000014813607b1b00032080114708323480046288cc00240804b3b0043bc80320800f25004448803c01d0600052080012500c5dc80fcd9269c003c080036d081e7c801a0843def0000c880120800ad9004e8c804008015d701062c803e083af800360818fdf00010c807075141c007a0800ec3004ef8800c,
  0xbf7ef700000480161bb2c80012c72c24001a080e61500010080120800d85051b848006a053b0000cc0a5f8003c0800013080002535c3c100040800fd3011898808008634d3000058800a1077cc0008080008b01c28c801ed18058003a7c103400d25e8fc0014408a2ad900004884bc6663c0000e0b887c00160b9a78002c02a2e00024d24da800280800409125fe8803e033c2c00600801d690073e4803614a26000122d86ec0214692bbc00f007f3740032024e3000760b7ffc001208019b50057c0802c08111e5000b78804e243d1c00460800cf74761c0803c02b548000805a50800180813561003ec880b208002ef09e91c800e27794800300c3dd8003c08008ad002c90800a0801e4f000f9c8038088d13900003480960800355080050300ca0100ac0adc28002015f2a801142f20c000040367f803aa,
  0x800b7b2a2ca080b4083f1f700004880444c211001660bd48c001808010250016a4806646d5c8009c06ced001ee080b8f9000374814803588c002408009fd2c3994802c08016e10031ac80940805d1900099c80260802d1f01a0b080cc0dda0800780808acd000f68806412bfa0006208072070014b4801208008834d6cf8806a0577d400320c4d0000a011e4400054080035996f2e881920801c3312ecc4800e080020b3377188030080085f0a722880520800641737f7c80807b2414002e080078d18f9a8832008033fd000998821408007bb089a308036080217d0101c48008287e9c00160928ca100001880b402f10000127deaac002a08002e3012d388068a2f18800a602016c01c8181f140068dad92c000a08011630ab528802c08081c7010de0802a0a0064002a08002410507b8801211851400040869640026080115f002480806c7147880012,
  0x8004c701d878811808045ef014da88012081bd5d000294803008002a1011964801a36008000960800d6973810c80a60800aa9020148804e3132fc001e0252900252080129700a734805c081851b00127c801208014cb142cd080840a6d98004c302eb0048c080e8930001088042080000d9b715c801408003a1064a14800c080ef630001b4800609dbb89000008802e0415bc001808000df080024b061885003c0800fd914b974801e0801fb501e5b8807ea1ff94006ec1d15000a0080016774d030806e082b1890002ec800608003290060b88004080185513ec60801404812800420817ec30001f4801e080044f150ba8804608152f3000384808a2742d80344030d30007e08006f70297ac80121c4870007c09c64800060d5a8c00c2d82758001e080be7f006cf480960920c0016e371e1c00728245000016080009d788934803cd61844002cd9b87400e8080fb75001f2c802a,
  0x80179f009e3c801e086b8f7000038801e090cec500002c8058080125338f664802a0801ddb0b03b881143e8aa0000e080052705557c8012076960004e080076d009e0c8030080244100343480782617fc000c0800e090010cc80120a28997000008800c080017508001af147da1000a0801f0d0015cc803e069790000c081826f001df88046080010f21e154803001ac6400ec0f022c05dc01afbc0060105fd400100800a3115291c806c06f3840072080fd6f00066080c60800f4f006144800c082f0450000e48008183a6c0066329960004e080269b0140b48066031c78006c080040704baa080541fb27800040800907006cf0801814ea40006c0848023000078804e08001a50c081c8092086e48b00015881d2080025708002590109150356113c1802260800c2f228aa4801a0808ddf000a28803602ef3c006c08203db00009480340803e290008c4801809399c00060aa9d0000e0800f25017b548036,
  0x8830e3000050808e0865ec70000fc817c085bce700005c805808be0c018e08123230000d081f608011d10295a48018080ad050079d4800e8559c80004080de290002108020080067f012050801e080139300abbc8040080e983001044818c080015d0603e480380800305bc2ec480e40828f030006c482f2077f4000420804021009b048014080d5b90003148006080011508002570fe6f900587993f80030745338003c08001a51923008002080072702189c804843c334011e080015b20d0f0805008116c3000370801e08949bd000064801e05f528000a0800815014e7480261a7b7800cc08018b901322081540827ed7000138804e0800a7b1487dc81bc089f94900005485403e10240006080004f42e718804408025f70169f0803408007f703a5d880ba0800b1baae59c801e08005ad109398800e44b7740012080e071005138803408006fd002eb0803208030670095148064080130d0296ac8012139140001a02a59c000608638a5000100801e,
  0x8011c307f2c8805208015910219e4800c080038f7c956c808a08000e34801988020084eec90000f8800a3fec34002a6f0de00072084d95d00039c80560bf870034608135c500039c80f0080dabd005fc4800c0802a5501ebdc800ec9fad00046080003b0810e48038080508302ec3c801803fe2c0006080325d00134880360804fcf0004b4800c0801e0700b6bc8040081b7af000234804a08007b5011e60806408023630e89c8802c08011a50254c0817a08024fb0e1014829e080037101257080b4080018506b058801408004eb14ac8080520f8c7c001a08069df008348804604263c00061a913000061cdacc000208001cf080061100a601001008076b70002a0805008001992a20c080400800a6f64cec080440801ea1002468801808003474387e8819e9dc48c014e08130910001b081ca08f50c000cc08f24004c080285d00a674800608000e501a0a0800801ba900010212790006008007570032d080323805dc007e,
  0x84f9d30000d880a205b77c000e12f1b8002a08000fb011044800c089867b00004c801c080178d01c5fc80fe080087100215880061b7934006c41317c0022816150003802a7a000600800e870021a08064384eb8002c0802773023e00808e08233b700102c80a80801df9003c6c800208000a7080011903e031040008064f900033080ec5a0c08005e01de1400140844c2f000254800674e7a8006602b3fc00821675980110080cf6d00170880460800101080011b0181bd002423e3bc0050080468100049c80720807a27001a808054,
]

theorem S0 : RSFrame.seg 52999869000000 52999869998272 0x410400000110500114000114100000414410014410514104004415115505154555555155555555555544515545545515555551555504145155515545545555555155115115555555555155545454555545555555545145151555555555555555555555555555555554555155155555155555555555155555555555145555555555555555555555554555555555555555555555515545555555555555555555555555555555555555555555555555555555555555555155555515555555555555155555555555555555545555555555555555545555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999868991808 0x0 D0 7576 = true := by decide +kernel

theorem F : RSFrame.finOK 52999869000000 52999870000000 52999869998272 0x410400000110500114000114100000414410014410514104004415115505154555555155555555555544515545545515555551555504145155515545545555555155115115555555555155545454555545555555545145151555555555555555555555555555555554555155155555155555555555155555555555145555555555555555555555554555555555555555555555515545555555555555555555555555555555555555555555555555555555555555555155555515555555555555155555555555555555545555555555555555545555555555555155555555555545555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999869 * 1000000 ≤ n → n < 52999870 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999869000000 52999868991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999869 <= b) (hhi : b < 52999870) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999869 52999870 RSData.cov b hb hlo hhi
