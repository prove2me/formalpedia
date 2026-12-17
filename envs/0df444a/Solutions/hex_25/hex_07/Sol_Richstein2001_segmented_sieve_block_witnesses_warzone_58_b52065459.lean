-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065459
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:52.860834+00:00
-- url     : https://prove2.me/submissions/9cda7945-96a9-49f3-991b-783d22b95144

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065459. Every even n in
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
  0x8008bf65ccf880220812aff002484800e0834c310004e8802a082641f0004cc801e37d33800120802aeb00c58c805208124b50002a0800e08038d7000914818cbdc674003a0810a03000f48806e08002ab1277fc8046033570000c02944800322a51a40078080f4850028048064080335f00458480cc080183527051c80205537b4004808004cf04e47c808202fbb000564bb38c00ac08015b500486c809808006a302d0ac82c208000b503721881bc0818a49000cc083c02c6c40001eaeab9c00020802fe700b980800a087e20b000024800622d760000e0801ebb00877c800a062970005a081f25f0018b48008083cffd00043c8078672944007e08020b90033808004080018d080061700f469002617260400460800137050820805a080319f0244148032080683f002968803c0830ef500037080122b33e400184a35b4001c2575ec000e059008001e06c8ec00240afb2c1636,
  0x80d48300025c801c1a74bc0014080006d02c68c800c034b1c0024076e14003402880c00680800a975e367c800a080366100504080d208001df02147480960700500068353f2000180828b7f00007080460803fdd001944807448b684005a2fc27800240800d1f00e180806a4aeb24000e0801505173650801e0800d69724ef48076080103f01f3c8805a476f04009808069e300c7848582080260f0d5680801202f674001c01e834002a3cf5d000d408007515c7b08804c058e300048080010708003d101d701000c14a288002c832a50004c06ffd8001e080a27d004494807208017bf040758805c0802ce30209e0805808001b703ad10802c47cf78002866bf2800420f3a2c00500832e87000454802408075d100055c800446ff5c00c002ea7c00963a17180188086edaf00005880700800a7500982884c80800bcf00187880b408000b30752408074,
  0x3aa74000a12a12800600b72280050080144d072e48800408002f90152a08038c4c3900048092aa000126583e400b2144a6800201a15080016bed784001a38a278005a080428300278c82ee0801ecb00095883f604241c005a180ef8018c08433070004d0801008068e1014070803658671c00720809cc100e940800808004254afab0800a0801fbb0086c4800c080215b00123c805a3a1af000b008061c701b9d080b42067080036080684501fd5c801010aea4000c01f7ac01080800e870236c480920800cf707b250804e01cbac002e080cc91001398801e080406d005dcc801408058a3003904802228eed00018ae8a60009c080002508000613712390054774600001206cf84001808005c90092ac8068080018506b144800a01e46800480806ac100a668826a080349d083c7c817408000b308000fb02952d0390080e8190003cc801ad43ff800ae,
  0x42f5400200486dc001c08ebfc002c080420700631c804028137c022208000534e0108803008efcff00001880069b112c002016f51c0036d400c000120d589c000c4d5c0c00a8027f94003c239954005a0804f850028188082080031d3e26a4801a0801b4f000a1084da081d1070001cc81ce080073700fb00801223f7bc001c0668f4000c08010e7027b6480783c3624004e080003d08000a30ddd0100d8097cb0000e0806dc1000934803c080050b0475b480160800a85014910802a0800ed5127fbc802608074390036b08052080096b1a62a480020800d3f006a8880360816d1700248c802208003770079c8818808227d5000088836a080028117a54c82f410000139487ec817a2fb518003e25828c006002768c001808003a102c174801008001b1026d54803c233b7400263091d80010080236b003bb8806e08013bb00149c8030214acc001e15d2d0002a,
  0x805ba300089485f0029bfc004e81e5f00030630970004e1b16b4003c87a094002a0800101092e28800a080888500f12c802a08008ef00444080020800c5f833bfc802e080037300f1e080620288dc014e08032150031808042080041b15cfb4801e02bec00056080160f03b04482400820851000cbc80520e22f0006c08001f70072d880263e253400340801b9d008124803672fd3800060800b470cf33c80260803afd0039a080540801e3d000ba880120802dc704847c804e080fee900099880600800925068368809408217bb00057080bc08301800ee09b03a900000c8128080303b04d11480104a06640096081359b001c20812608000f108004930316a5020408084830004ec833c0c9aec00860802b3f0089c8800669dd8c002a0f6f68001e091ec400402ac7ec000e4d1170004673ef0c001e0809b350004988038080a3e1000268810c01c80000321815740058,
  0x3986100054081942100094880600803275002e08803c0835b21000150803c3000003812128800835ec280012080085f013b648082080013901f0e080900513c000080801ee3083ab0803408275d10001f88054080010f013da0809c08013f30071b8819408005cb20f840805408000c701d5a8800c2ebe00000603a53400d20e2bd0007c088d42b000048800e080c14900539c802808008c309e0dc81da65b51802040800c110206108372080388f007ddc800208007b500399880120373ac004002c7e400bc97bba4000a04eac800385e296800520801c13085df48030080036d35f064801e0800cc709d248801e0802737019aac80066aae20003c0836857000048800e081c94f0010348090080d103000c3480ba0dbc28000677b10c0018080cde700046c8036083dea9000290803c0811f7d004a9880060819817000634801808438130001c4803c026d1c00a2a21720005408070ed013ac880a6,
  0x804ecd00a9a4804208003b3091ec0800e08087a9003cbc8006053128000408001d34398f0802a101a6c003c080554f01f20c80e0052ec400120803841000620801c061008000e08068d7000674801c07eb7c004481793c003c080011b01d894800c7cb8a402400bce44900000484aa03b1880192080540d01342c8004082f9e9000234800608000df01203080140eb8b8003a080011900f2dcc0120800de7069ff0800e08007131850b480040805539000ccc80500ebe9400460800cf7067c2080900e7000001203708c0050023dac008a538918012408001a50800679015ea100da0c0a0400c0081d24300008c803a0800e3b30ba18801e3286bc0006080050b003810806c08002f5034188800c08005b3068700806008000b33681c082fc01a488020e05f85c001e080187d002fd080360802063003e4c803227cce0007e2fbe9400220800f310060608032092439f00002c8046,
  0x229eb800581c1f8800869ec48c00723ce2a8014214e4ac020c08003050ca5c480c608010f30616d0812c080f1fd0006e8810209912402162eebc8003a080029300620480448ac35c005e08bad000240800305027d08801e0809f890017ac802a05104800ba0801a93000d2c801e0800bc3011f288054100e60000808000c50282d080280809a57001e00806c08000c70800199147c1900020d35f4005e0348d800120801eef0324fc8048071dfc005618f358006608002f5330dac80100dbedc00381ba9c4012001f79c001c081f5d30005dc805406f294001809ee1a100000c8002061738005e0800ce56a8ffc809208000e301cc2880d00803aeb0009788192039864006208009f5001f10802a080312107efa48076080075700ee50806802302002ce0800a49013074808a086588700015080aea5522c00260800db709e04880c608004690079dc80dc,
  0x80006508009f502428900060a4a4dd00000c80240ba96c00aa0800d2d729650802201c68c001a082522f000f688054081a77100035080186d19e0035808000890677108068056a20000a08076db000534804e08000a701ee10803c08002690b9988800e161c44007608047dd010110805a24b42400b60800445004db08004091f680036039cfc00120839bd7000078814408db51700003084520816505000a3c801c4a1e04001407ac6c001e0830b170004d0800607b9dc004e08001cf084bd8804c080006508001079c2df10042080279500066c801a394c48006408218e3000a508008080040f0086e0801608f20c500003c800c2bd9f4001208002ef08003fb01c909008601c75400421ff47800220560940044359ffc0010080006b0347dc80720803941000558809208114350005548016080009d01b648809608005652740d48096080041933b0d0803002dd50000c8a8478006274513c00ae,
  0xbfe87c0016080038f0052688248793b980006501e7400d003a46400bc124d3c002a0817959000f108010024f300024083f9dd00004880320800c2f4cc18c8004080028301824c800c08010850224ac802a0800a9f001dd080240800ac1001bd8802c0801a93042370801c08157b7001248803c08002410baea08008058f90000608031db006274800408002a52f2fa4803e448f4000d6080062b118d7c80869cb9c801063cdfd4023c03379402b0080078b02072480f24a26c0003008204e90000a080460a295402700836595000174801803c3cc003608034810004f88060084f76f000288801e0804369023afc801a6108f8003631c994007e60ed40001c0801079185c58808008000a70155688052019b24009e08010b1003548804008107650001c880120e0db40008080141b00e81c81f208003f103b6308208140700021e08290330000dc8012080be9f0012e08004,
  0x13691000480250400094080037101add8800205ae6c0012115d5000960801d7b0017d4806c0808a4f001f1c8016080006d080033510464100086bbab0009a1498a400d4080377501327480fa06ace0015c0813ccd00040881020801c8b008304823a0a9650013e0800ed515f72c800e08060730010e8803c0803235022d60803c044488000c08c470009a3ce21400329346b80144081212b000110815c080ba61000398819085d1a80014080107303c230801e09fc2c001c0801afb1aad8c804a0802a6d00894880a84c96b800400800071025ae8807808003010a2f7880300b54e8003e0800455005804800408057e5000ffc801a23d1f0006c1688a80012080682d00cf94800c06f2e40052128aa800c62b638c01220bbee804e40800067080024b0363c1006e080692f0004e480400a3cf6900000c803c080089f01620c803c08007379e6634805a08090e9004140800e,
  0x848b69000480804a0807a57013bac800cd26004003424cc2400f258875800425b8e8400280819e7d00102c80620801c8103cc508066028a8c00400802c3901bce4802601d9c800060800bdd0247948004375d440012080872f0001e0800c7706e8004208012470062c480200800f4d001004800a08006f101761080542882b8000e0802ab9016b0480280800c2f05f694800203f3b8003c080136901bb2080960800125080033b0117750084c2d5240016355740007e16a10c00f0087a14004a080a5a9000f1081ae080069d02f00481f20846d2300009081aa677a540248080046900805481b4058f14000205ec40001608077cf017934802006bdd4001e0a3971700000880420811bc70002e48012080395b038dd080640744a8005c080016f08001af00a691005a080642700049c8064c64cec003c08049e10258b480c008011391128fc80d211aa98001208003010800551004a4d0032,
  0x8007db11284481300800061080008b02b95d009c081235b00012c800c2eacf40056393b980018080008b01ba88801e0802a1d0141bc8064a8e57400060ca4e800320866fc0022164640004e0802a9700efc480a409d61e300001c803a082466d0001c8814c13cb7001ea0802507001d1c804e0b226000440800c2f001748818a5fe98c013e466db8009ed2c0440030087840700007c807c0800a6f0924fc8008ae6e24019e31fbe8002e08004cd1bbb74816a43d738000a0742bc002673dcc8005e115764000e0840465000100803c08079d50003c880b40bc720002a080e8ed000e24801e18f830000c08250870009f8803008043af042dd8803a0800a9f00b6dc80600527340078080553d032ed480aa084f2c50002e080400b7ea001f4080aa170005d880400800f5b0051d8814c080092b2d87e0843205f4ac002e02c22000ae080160f0039248042,
  0xa01464004808009fd005984802e080cc190002e88014080187d0011c080160800e27031b3c803e080006708002f910e0e9004608000f18a88d4807e2a0870009c4c7bc805d61822ec021608033eb00588080240444780032080071f32fdbc80160800b65040218800286ea8c00100806f1700336c800217c780000a0809c5f0001a4805008044650043e4806c0800139029524801835461c007e08161b300036880241f9d800006203834003608006df051a288042080085d0506a4803acd86f00002081fc40012057898001608005a70800853002e2d0002019da8003401bc9000920804a2300114480d6080eab9000180800e080134304fb1c80700800dfd03a85480320800067a11260801c080b3ed000dc8802c0801d7500e5d0804e0887ba50000648102c50bf0007008014711f1670809808003f5043fa082880e2090001e59d54400460967f8012c02841000361df9c401a0,
  0x594b400420800e8f04716080187504b0002c023fd800600d83c800040800c7746bd50802a467c64000e48a0a00078061f900022080011500daf4800c09e6eed00000c807e0803325000618800c759f000060080c9410039c0801a080037101535c80102000007234bdc808a0802831006f788048404778002a537bc4005604862800280808b57003d08801e081ee890009e480200a9fc400281918ec000e0371f0001008001b701c6b080660d6fd4002a165c30007e0801229008c6480200800a85002c148150080c613001a24864ea9c0280052080cdd300114c803608014e70334f8803e0800a8b83e85c809008017cb0015d4804008000590ec3948014ac963c004c0da514008601b920001001b0c0007e08002ab01bb34809002915400420800aab059e2080200801b3b001120803a0800a3d025134803206006800160e23bc0044,
  0x8000c513432880cc2d73b000781b384000320950bb300001c802a01a97800a09eae580090083e1050003a88150080da5d00025880bc3c6e30003408000290785288048046038001e041acc0060d3ebdc00de0803d0d002b20835a32fc64002c2dc19c00100a5714003e0ad8b8001605700c0020082e8b9000614803c08007c99f7b2c80540997cc01601c0df4010808000fb080033b03a045000e103fc0007c08052150017b8805c0b285000540800295005d28806608e8103000014803c2c79640070283c2c00b417c28c007e08003591c58a08014420818000a0804f75005ae4801a0800fa700f250801008007ed3f1650801216b1d4001a735e680018021938004c080037700b1f0817c092558018c024d6002760803bf502f594840ea1cc080064080002f08005f3062311002a0809b6f0029048020125bac004c,
  0x4beaf800606875c8000a8f493c002601ac7800100807aa50199f88048080085d001e78800cd7e2f0000c08007cd1aeff8806e080006b0415848076081b253000db08020074ff0007208007130589cc808208002ef08003a10123a9003208e0bf100004c801616627801ca082838700086c80fca01dec005e080f01d000270803008006a1006750804e0805b010066e480b6083e95d000248813c08016d3125910823c08000430bb41882f8031998001802aee8002c080048b0098008052037cbc000c08000ad495b94801208002cf0f14a0800c0cf1f8000202a59c00360314c8000c080a7fb0011808144081dff50001e88028db2f5801620605c400c213fea00060afe9a0018c081dfed00009881180809355000d68813a3111ec002a0802a13022d30800434738800bc0c6910008a492604003008018eb0052c4800a06e9280050ce4e680010,
  0x100000da339408066044e3c00280364140062287960000a047ebc00060803bb7050f4080a408006c5004dd8802808000df0800209022e79001a0803aa90015448046080009707eb8880201a9528002a02677c0052c68fd00126080166913a91c8144504cfc00c60800137017bb0804e2cf82c0038080027718809c8022047a00002a08023b10596648044080585d000b6c80240819d8f00203c80640808f830002648522080295d0119d0811c08187370003b880b2080ab0b00279c80140801bef0026fc8012051db8002ece264400384f7144005a08001330800305015159002a43e3a4001e66b1e802386514680048088f38001a1ff10c0006080218505565880ee0800d214f99d4802a086dd80032038ce4004e0a0adb100000880e87842a80006dc0e9c004a0804067005288809417301000ec5c3308014e4ab6140026083dda5000050833c,
  0x5fd860001e0807e9d0037c4806a080043f6d3d70803608002230118748006080082902a4f88024080099b1b1cb080600bd6f0001830a62000323cc44c00766d437000380800a13265ae08052080e38300012c801408069710027c481e44041b401440801c99003894813a08007db4c9cf0816608002a500d67482e257054000b61b0ecc008a0801537001340803c08008e125ad8880f008005110630c8800408006f19d0fe0801e0806df70007a48012080076d10c2008066094743d000024802608291550000c8804e083dfb700007c802a080356505a028800408000596a6b908014602df8002208019791655f4803215e7a000cc4353f80048080b8d500035880120800f5b451b1c8024222364012c1ccff4023e080183500298883bc080014b15ae408034612948000c0808119002c40800c136c38003608002f91144d4800e2fd3e000420800dc702e67c801608066cd001d1080362312640062,
  0x801b55001478801214ed9c000a080095503d230802404cf08003c08000130cac5080300802add00e7308020081cf010001d080d025671000601211d000d4080b993001568801c08065ff000750881603162c0056080148d079ee8802213d0f4000608340bd00004880120815d9300018c802a08009fd624690801201b5dc000808005fb21ec7480343e23d4001e095fbd7000018809e14a44c00b23b6418000e12982400161ff7d0003009023cb000030800203718c0028481e84000e0c1760000c023578001c0817879000bd0800e08021950a58bc8030adbbdc00a81103e4000408dc033000024803c08007f700318c80c009ecf400fe067328035e08025cd011724800e0807f630020f0800a53133c006c381414017c08016f91377748264080307d067ea48078080017500a91c809608000bf1767c880a66e96640020472984001e,
  0x8001d3080024b05ad5100360506ac003804cb7c003c082c23900075480460800815007770806008016f901e690800e080128f0df5bc804c080021d0800377021175001e026e8000120b56740456cfe9d0000c084738009808001a30512c88012080295d000dac806c0c350d1000004803c1a2d14002a4a1e6000123d60cc00960a115000ba4dacd40252046c8800c008008ad0099e88004080079d34e4b080720815ba10003cc80a20807d33000ca8802a23403c00320804cf30004d0802e40401c0018aab74c0048156d5c002408002ab03413480020275f80058080e833000168804408008dd11257080040801d69000af880140801b0500110080a00800f2900414081ce080602f00672c808a0804d9502775080029c170c00963623e004fe080031300aad4803c0803dcf004e748076624a800008080288101d3f0800c080319f0005c8800c0875983000040803a021a5c0032,
  0x800ae5a43a588096080028103974c80644b6dec001208000970800509043a41001a094ae6300003480100805fc5021da4822a08023a7002b1883820d617c032c03a784002e080052f009f60800e0810519003f94803c0805689001b7c800a1bcf78002608018e501100c801e3bf890004c08014bd01c8a8806808015170bde08808e08046b10046748024080c317000bf48062080019983afa0800c3f9c380094243d20001e08016af2358cc800608005cb6e0358801a2bd2840082080011920c2e080a48cb6e800400800503004758802a0800aed54ed5480ae58bf48003c2c481000360801945000f5480240800be100230480920826db5000d488048041e2801d80800199018018821817c8e8000a0800e2f00fd5c8012132390005aab396c003e082863d000140800c0804c2d0006288262056b1400aa080143300167082e00801f9d0042f080020801f51008ffc800c092f74000608008cb005648804c,
  0x8009a36a94a0800e7e24d4006608032090025b8802e09d314000e1a2240001e087134000a09fa5000060800b8d001824803608031c70020b8801202a7d400a8083acfd00003c80f208012b5056560806a0661a4001a0802a25007a68804008001af28a4488020080417700f1b8800407065000320804f8102ee2c801e0801ca50918d080721b6c4c00460800c9d07fec080ce46ca54002408000c108000f1127ec5002808011810035348122080091d015658807010f3c800200800fef00128880100bb878004a0dd18c07667ec438000c080051b026bb08020080823f0155f0801c7954c8002004bf38003c0807d750042208042179fa400161b81900030dbcf30003e0b3eac001c0a7281b00000c802c080ab0d001a5c8034d1ac9c006874279c002e080f3fb00099080088de3e0001c080006b0a7f58801408009eb1ddbc0801c0201a80098,
  0x8049d300036c80320847f030001888064d0275000383cf0800040026a00004e62f37c0072105780009e0800e7d00298c82a408002930c5a2480ba357678006cc1c0b0000c6cf3a8002c0800251013cc0800c1ac27800520823125000084803e08260990000b880120800c950018f48024036ae4002a08005b337d408806408002ab007f80804808010930016b0805a4262040084074334015e0871003000058830a0802d3b01e96c801283c3400014080038b08004a90068390022c6081c0068080007f08007bb02509d00061b669800580c6a38000c0801a03003e108062081e34f000374802e030b70000e080390100220c802e80d9a8003e32369c004e08074a70059808088102b7000621d88a4001208001af071c788054065f60007608019a900ec3480084c930c00cc080012501a294801e08002d7033af080460800f5b0041ac80a413cdb4074e,
  0x96c951000018804e114bac004408018f5034c4c8012080065303b1e0800615076400460857f5f00013880122b1fdc00b60832ef70000b880ae0803c1f000bbc82a404c434004a08001cf087f8081380c2470001c0305b800180800ad90104e880c008005ad9e182880a803a66801a029e28801da08006b90037ac80840802cb309bfbc8006080002b3c34d0800c0a1d279000008801e086fcfd00002c802e0806e770052e080b40803b2d000f1880a4080127d008a10806608083b1009ba4803a0801979207e10801203087c008408000b5049b548012025260004a088778b00002c804052c9ec00682592ec0084344434039c080421900271c8010080201103450c80600800dd30015cc803c2ccf04004a0813139003f1080cc8bc2f800520d6164023008098c300f7e480f0080019108008bf00b1bd009a073020001808292090003908018027cc0006049ad000018080044f007f50805a,
  0x80161b00fac8803208003374a04d480760729d8002a0804f6d0144248066919cf80066084bf950002c4806208016e501c838804808002e70a4108803c658180013005c9a000a47d14b801b45763f0068cbe6618001c0ebc20000c0805deb000b5880740801297004f60800a7fff440008180a7c00040801091002c6480560492e8000c080e6290001908046080107b3fdd4c8014080017b0db59c803a1625280048080b107000168800808091d90078f8802ac665ec002a2574400048992750003a08015410033fc804e0801e4f001fe0803608041590012e48074080026b08002bd022485005204888800e6249bec01560dd0300342d82f8c013c082d5a70002dc810e0800cf7001b1880420fdf5c0002080029308004b1013fd1005208010fd0edb1c801208000ad09be98805008069df0014a8806a080793900080481740c73bc00c2083ca250004e880400800a9f00d9688060,
  0x2fd3b8022c08015cd0488108164080f4800b40800e2f0035c0803a08003d70296dc80420800035080003b046ea9001809c02d9000018803820d598004e08414c00c408162df00084c802a0810b950004b0802c0801655006c58836c53318000fc0801a2f02ce28801c080002b074e508012080217302136c8078294c3c000c2f37e400260325480004080158f001530804e6e61e4003003543c0002025490001c061728000608007570187d4802608004eb008a40806008002dd05b88086e40801f0d0066c8801208003d701bd3c804008011f50039fc80380801d091b533c8016080011900e9b8805a0749ac007e080946300f3d880480800a3d0d7c58801e080ec6f001be48014080568d02586480ac46d97c0006350670000c0802f8100e8f8803e080840500050c802a1440c80028020fb80006080e1ad00099c8012080013d014f58801e18ee2c0018082112500009c804e08000110800095124801003c,
  0x7077400280fab54001e4cd358002008045f7009a288052081afcf00158481ca0800239015a1082f80800c6d0871808024928c98002408010c1001a10800e1c84fc009006af8400ac07eccc003c08072cb001314801a0e7ef0006404d7d80032080a4b900044c801e080060d036358808e0936fdf00000c80da16983800a20202f400300b390c00a208004e104cf7080642ecd88011609e00c0018cacd24005808015290023f4815c0800059079f2c8302075d0000348550a80002080ac610017bc8054030a6c002e1c5210006e080587b0273d48004276bc400f6080051711a840800e08010bb0491fc802897ba2c001e0f0a3801b8045ec80034080009d08000b52b1c41005437d2f8023008001a50153e8808208000350cc8c4803808000a7080033b0562350016080ca090013088050273c08000636283c001008010a50240fc80c2,
  0x2ece9400125e1e78001808082d5006a8880123568e400300aa324001e084f157000088802a080193301a11c803c080009d782e0480546cf2ec0060028c6c01423df2f00152080aa3500c01c801808020c5000cf4801072abb40050080260f040dbc808e0801e3d031980801208005e714eac480b6091bd99000010800a029ae40074183b2400280801aff01a844835c06691c0004080d1bd0073748012735b40009e0b34740034086b3f90001a480840801b91000c84807e091a4c9000048802a03d5540084acffec001ab6ad8800540207a0001e080d48d005b248024019bdc00462bec90000cc46878006e0805c2f00a1cc801e0e9f2000be173acc00ae08597530000d882c63077d400880800cf70011948080943dd4003607cb40000a02e2cc00260262a0009497a4a8013a47c4f400a8,
  0x8042e304995880040800cb9006d8080781bab90005a08164a1001bfc803c0c8484004a08002bd05ab3080340800f070043f880020803f3701b9ac803008001eb01e26c802a7b067000842cac28001e08090430034f4803608004551a9600800a828dec000c080269f0e3f9480f00805aef0076d4807a02c900019210ff840010081fe530004ec873e080028300bac08030510ba000020453a4001c080a63d002d9c801211c880002a760ecc00140800a8100174480060800779010a98802a4845a40052080046338d90080062540ac000c0800cb300486c801823c30400300800bb740d73c804e080108500cb70807a0c3485d000004801208002414509e8803a0802527001d7c802008013af004a9c802a08000e90740f080880804283008280814408bdaf3000048822e0804b07012534840e086580007e0801aa702411480240347c4007808007eb034bfc824c3f864c004a256ae00012,
  0x801741006b0081e6674bac007032f034000c0976a7f00000c801e08039bf006c00800e01c18c003c083131b00066481d2080103d0087d88042058aac000808010af02639c807e0802f4d01638881840806811000e70815201c4bc001c829b6c006e0802e070103a880c008003d7003b3880be0326f402120fc7d80064080014ba401f080446ab3b8007e0804bcb0003c4808201bb28000e080529d001d0c807c082521d00114c801e08005ab005598815c5b3b00000e0807d3900967c803a0800eb11c69b080240805fe70005e8805608028db000a0c8004080089f623484805c080102558d914801219ac1800967039dc008e0800ceb003750823c0601280010080010701abc8800c7afee0004813b4500048080007108000b3031f8100325c3fbc003c080259700a66480e2cd9ce0037e12891c020424d4ac00020577b8007810b0e8002a0f80ec0006,
  0x8000b508000e56e791900300edd680068080047f4be31880d2080df2b0002d484620829de3000070818c0805ea501c9a88142080547100117c806c081f607000b7c802a0800d2d03268880600801b411456c8807e083cba10001d481200807c6901257c8038372514000a1f6578004208273f50001748038080bc1d0001cc80220807fb5000b10801a1f4b7c00160800d81015570801e08003cb098f34808a0801ca507ad0080720821109000324802c8423d4012608003a111c0f8803c03d300004208000491f05d48042080083f03b888800a080110b00aefc800608002694189f8800e0311d400a67ca3d00090080041900c8d080720800e6b00287480181f50fc003c069fcc017a08014bd00843080e4645558001a035f9c0028080b50d002acc8504047fac002003956c003406b034001404c714008a080050b5363f8804e1b726400062419d00010080019901473080442f1dd80024,
  0x8001a300ad18808208006d951b5748038081ac69000104807050a3b4034a080a87d000b0080540620d8000610707400a002303400420606a800980496b80096092bf9300001c802a08017a524aac88012080775f00cfdc80340b93f40056080521f002620807c082bae90000a880060a8b4c0018023ea400380c1c64004816819c0016080007f08003a9072cc1009e0800c6d03173c801e0899db10000688034080002508000493ac92100382d0eb000d6060f3c00ae0807835002628804a142fdc04c01e53640086088ff0f0000f88058100005357226880260565e4000608016132b1e40801c080006b0564d880480804e9b027168802c0ad9e00040080a6cf004aa08024069eb800b007e1b8001c07b540000607a4fc015809230c00123994a0009a0801163001584809c0802fd1040254805a0803fad040740800e1a1a040010213edc001e,
  0x4c2ca800b02e8bf8002e08dbdc0026034e2001382bb0500022954dec00180a52ac004e02ec20002a0d967400203d2874004c08024f7000a14811008020e70007f482da0825d2f000a20804208411bb000054800608004e10054f08006083d92100012c80447d401400420800fb3133d4880ba85cec4006c04b19c002e1112d0003018a41000443f1df800700801459002fe8800c086d3db00009080ba080027700b0f480cc08035dd000684817602bbf8021c31460001240ce0b8002c0800f4303c5208028795330001e05241c008c130f1c003a0870d801fa022f6c00700cc9fc013e080273501e648802c0601a0004e81ce8c00221634400072a8a524003e0800d8b300b60801808005096958f080b4085fe990001e8800a080018d01d0f4805a036300003812d1300054,
  0x15f31000d23c328c0486374020003c08036b9071de8804209517c00120802581001600804606d6bc002a080368f000f60803008ab4450000c0801215a194004e0800313078c00806636c41400e03da77c012c410d2c0004d44bac004208001c10252f08024080184d0087788018407d4800420800c6112708c80260b32d80024080009708000c5aaa701002e0800eb72b148480ae054288001808001f700ba78803cd24da000ba02523c0044080102b194cfc811e27b8380018080085f3af3c88030156918005406ad7001200801d350d94d080420821cfd000204808607c5a0029e08062dd01e264812e084e68b00009880120800191014d44801208000a3080047f053981003a1115f40024080017f08002ab01115500ec1035c403160806c9b0003c080a41434c8001c08001c91ed2c0803e3d3d54007ec2efe8003029ce480036080028d009f64800a,
  0x8003770fdc00800a01cc8c0018023634004e08004a30031e080060800abd07050c8032080dde700031080040801241010c0880841cda60000e087ee75000044800a645ab0007a08e05e5000014803a24988800140972e3b000020804008012b30217e08014b58c38002e08084cd0075248084080616f0041dc803c0f713400480934d4009c080042515342c808ccf464c0100263a6c001406145c000a7d6dc0001a29471c02100802fc30015c480c014100404e4080e77f000dec802a1577d0001e0932a5d0000248038984d9c00220809409005b2080180805a17014f70803808003d1cdae4080060a2e2c003a080033503c0c08036080431f008574802a080058f0454808030080023b0272a0c06e029674002803a0ec0026080006b08001fd026c7900f40d08c0026c0b2d2b30000088022311e5c002c07667c0060db95b4007013cd4c006e,
  0x6e79ac00063736100018081eba7000100801c0803dc9003a088014babfe001500804bbf016a008036bf1bcc002a080c317003f40801009a92000022fb4140046080007f30d4d0813808000f197d160806c080653f006d68804e08196970001a482e808308710003e4811c082326d0000ac823a080130702971080dc2e36f8000e01e364008e080040f02a54080180857f91000030806827adc000c001b340006a0800139865d1c80500806a2b00058c80160ba12000140b42b5300000880787200c8003c02ebb0000a041ff40038802da4001e579ad000ba0ba0465000004810c0827e59000144800609754a10000188006080041901a5448024338934005c080092f02167c801e2966500028080048b04d1608008080224f010090805a05d64c01ae21d68001760804a1d0065ec81fe0318e804ce083017f0000c48054080f9710004b48010080142f01581c801a,
  0x80013708001a51508350044080205101760c801261bc5000040800b5707051880240800209834d20802a0803c710282cc803c143cac0030080771b006e64804e0811d3100064880d208053ef0064d480de0800035193908841c0254000340080f5b7000d808026083b21900011c801208008f900efb080460801b3b0c60fc804e084e28f0002b8802a039954000e1130380036051fdc003c3567d4006a07fa40001a08005ad01014480480800abd06da44802e01b2a0005c084e28d0000c8803690c77c00720d2b38000416455000480800397008a00816e08047b10035ac806c08019b500cd5c80180808d71001df4808c5f26c404ea080f06700663081b25f6f9c0018b68f7c002208276df0000d880a205358c004e0800047669fa8800c080061f050ee0801e08035b7004e6c800e08007eb1012e880489e13f800183364e8007c661dd0001408002cf00af88802e08000710800493034d3500c8,
  0x80014b088200800208050fb00082c81aa0806a7b004358821c08021c70025d0846808019fd063b20811ea9145400544289c4003e08023a7002e40800c09bc680016537dec00064314300078080009d45ab00803008003c700a9e0803c0afff8002a080026b07af1c806649ff68001e0cc174005c080b5af0089ec80100800ae702a3b4802aa7dae0009859645000104b4dd0002c147d88004c080038f8a9c60805a0801b6509d6d48002082169d001138806c061c10013648086401b208006fb0020008414080101f012448828e0805213004d84800a0801f511427e8800c0353d000266ea9d4001c080007f08006b90225250032080138b0089a8803471cc400042cf990c0006547bf0000802e12000160800d1f3962c480868dd348012c9d3010004272e734000a072dc800300800407022f988044080055d0050f08004080307d002b688096,
  0x81b9050008748262040488019a0d6cac02fab13aa000347cd8f8000808000430cf05880160458dc00b0bd5e9400460800905058b908032082b375000274802a080023b00f48880280819c1b000618804813d86800f808054a9028d488028038658000e08013f900ca3c8046568ef0003608004c70140f4803677f2c800d41029100006099b9c00160804b0d022878803c080115900e8e0805007e28000160800a5700cec48092080321700c17080760807b3500249c805c4202d4014e02f6d0015e080bb4b00022c8388081d075000f248236080971500056880580802d1d0005e8801a08039e5002794805a08018e526cae0800608083ed003adc801c064efc00062486d0000c068cb8000e080b6c008a052e3800469d322400a8080013713052480080932fc00660801183006950801208011d1009afc8072052b88003a08000e917889c802a,
  0x77f8000240800d4f05a2a8811a04561c000c08040f90022e4800a0800ef945f0a8801202205c00149dabf40052d14d98003608011a5001bcc803208017330059f8806a5ecb0c00920f73a000640800239036948800c081437b000cc080020238cc001e0807a57003800803a1a7ce4001a08004fd003ec880e22225dc026c06989c000608007e109191086e4081095b0002988010080004f3f61c88026404b5400160cf5d0001e0800065024504800c08131570028ec800c080184d054e7c80fe08008530107c8800c0d1830001c08003b300df08808c08005ab003c80802a082b8070001048046572a600018080b1f5001230801a1ea3340034026964001a081c28f0002208022085d707000264804202db58003c080392f0058e080c8055810001e0235f4004208116510011b0802e0800aa901101c80320835d05000370803a08009a901ba8c80780821e930001148050,
  0x802e2d03c820800c08046cf03b79880240800083080008b01c30100100ff720001e0856c3300009c8054025d7c00420800d0f2795b88044087baf10000b0807601e4ec0066a413d800300800e95027588806e08cf5450000148004080ed650000fc8018080aa47001ca4809601e828039c0804c1b000a208576080683f0010a48002608e10002e080281f002acc80140801855007174806a0471d8002c0398c0002a08000c741495c8030080082301ff848028080061f19e5348024080002908001a342f96d004201ce3000140457b8002a0311540012327a30001806b5600036080cfb50066ac801008161b300015c80380804285000d8480820800335006360800222cec4000c0801d71010f34804e0800a6f5aa408804616233c013e0800b7b371220800808032c90027d0800c031fd8001e08f1c400f00827df90001cc85141d7fcc004801b09c006e080003b080025f2ab3990042080486b0053b48042,
  0x7ca72c003a0800745077aa8800c037230002c0801639008b7880067e58c4007608026ef001ec08018b94b10002008ed1e5000010800ab282f4007208000898b89788108100008b6068e88308080bab5001c1880a60800329021f54808c04474401200808e73001fac813c080b105002bbc81dcb3c7ec015a0800b0301a6d0800e087ea21000034800a0823b7b000900805424f828002c0c5c00000c08008bf00dda880220537fc004208003e501eae08026080033d02225c802e361248000e02737c000c0818b3f0014cc8054ba956c00a2046a7800040256b0000608021dd00e3948002cfdcc0000c0827d800b409f940005e08036cd043eb48072080016100f66084b8080059307d05083841a8858004e08035dd0070fc8018080df0100109c802a036868000408003290b5c80800c080082907cb788014067840007806fc70005236186c0026,
  0x1973e0006414cc280006082016d000654800c080f6530001bc801e08000d3020e98803c0800db7088ec0802a0801c2d011d0c801802eaac002a08006d3065ce880320803ab7023b7c80760561d8004a081c2790000a480a809f11af000014845a08002ab15c9008008181450002e2327ac00b4081430b000444820a075be8001e089230f0000b4806e05e60000180808c810008508064072618000e08166db0003448004080093500687c800621b1d8001409c110001e37cbec0006080044f005018804c170d900030080215f00bcd080eaa8dac401b808029c302ccd4818608046250153a08118080062b005df08026b3225c004e0802fb30028e8801008002bd007cf880e008001e701bf6882dc0801127147ad0813e08287510004cc800a03a0e0003e0800eed0011e480b2080052915a800801a17a064002407d62c000408057b50006b480120801e0b002fe880482576b80056,
  0x800ffb004ed880de0800df30d09bc80c80855a0b0000dc80c0080c95f0028ac80480800a1300674c853206c8e80024080006b33a680810e66e2d4007a08000ad0321b080480800737019a6080060904ae5000014802a0810f57002c808042074d5c00d6091be65000030800602445c0056abcb78002827a33800240804cf3002d00800c080015d08002b3015169000cd78530006c03412800327e1754000608007db02a5c8833a0803c4f0015b480920804bdf006130802a08058a3003634803403d61400ec080055d006eb483063079d0025e080012501bb5c801808040a900085480400805b3d00c2f4807808000612fe6ec80540f795c00300801f7500542480500804a0f0006f4802a0bb958000a080cea50012cc800c0803c5300059480140d42dc00040856efd0000e4801e08142810008a0801a080040708004cf00cd950004a71dec0180080028d526134800c0806475001d64803608010c9007aa0800e0802cad0007dc8192,
  0x1163e80042082c309000084800201b440002209b724004e0fa3e00024081d51b0003a880360396b4062a10002bd09c4c88026080074501057480400821b3900066c82540801b6b01a4748034037e240072080155f0d81988018080388f02e5a8800ed0d7f4001008031670099e4802a0802ce901cea8803e080015b0c9bec80520365e800242400900020080058101b610801e01dffc004808092a10023848028726fe40014169b14003c08be07900001c80060bb288005a08080cb0057bc80660804735036838800a08000df0168cc839e0804025003058803c08002511b2320804808005d5356830801c08007510dedf8826c08008830a3b8081e408011fb009f4881b00734e80042052a94002c08004d52e4e64806003b434000c0800e27384e2c800a080006b08000b5888271004e080078b096a14800208f63000100800d03090390800611898c010a0805ad3001310801e080029308003fd00bd750076,
  0x3408800d813aae800c40800821006180807a0281fc062a0817fa5000938801c7e0f000038310ff000c42f24e80140038f18006408183a100294080260800a67002284804603127800060433a4001a081afdd0000c8807c0800611a6e0908030127e90005a4f11fc00300e5254004e081f373000c60801e4542e4000c13c644002001a3540028080860f007bb480300806cb3000384800e621bc000460afd9400ec0800dab00141482643ad1c40066080095f0587a8839603e9d4009c0802f050025f4803601f688007008037a3001a8880ba0877c4d00003c80d403559c002808005c901313480740bd35d70000048084b47c9c0072367988000408044d7016bf08002080f82700017c800a0a67e8001220625c0020080159128846c80044b4a64003025dea40038037a240052080051500f8e88048,
  0x801e710017e08042089227b00007c806a529ba8017624db7c006c0c106050000048070b95d64006e0800c77598228800a08358b10002f4826c18c95c013c08a3540044037994004c08004cf00bc948038027ac400d60c5ce8004208012b9009d448018080049303d9a48032090fd0001c04336800a202dcb40014086dc1f00019480780800959018854800a8c3bf800060802543000a8c801e730aa000086087d000a208005fb15d574800c03b98c002a0801d5d001de0807c08010e71d5638801e02a534083008019a3013fb4803608006831f42a0801008011f5001f8080069ed5f4011c0a09cc004608308a7000090803808101bd000dc080700800b8d008be080bc08084af002a588004080017b095fa0803808001f3075df0801608481bd00024c800618c8e80024081565b001e308014080175d208d688030316328008a080183b0160948034080cac3008694801a,
  0xd76b80162080063d18672c81c20802eeb050c70803c081b91100028880082a9488001c3c0ff0000e0800907013c34801c51495c00140835cbf0008448030080050b04504c8084080127930b3a480705d831c000679d6a0003c0800eed06d4e8801408031b106d2408054080663b000f08803008a539b0000588006080760f0007ac80ae3650f0006608105730001dc80ae15aee8055c080fcc50000f080cc96658800060800e09026e44800e0800935003e50803008211d5000130808208082fd002f4c800c0800b6500680480383f50d40046412008008c0803b59003020805aa4d38c00900800b6fa19c0c8042216038001808007131579e880186654980054080244d02674081540800049080026b03ba49006008085e1000b2880360588fc002a8f6d18000e01e39403c417c97c001e03c288007419efd0002808000c5198d808006080438b03d8548032080359b0121308018,
  0x83be2b000504818c08061790003fc802c0800529011204802208020690334e0800e1a5e440006081683b001358800a021d5c00320800fa120360080fca8e9680082cb0994012e0404f8060c081b9d70009b080126fde04000435843400b48a389400080800089025184802878d05c0030219aa4008c0801079005044806608009c7006388800402ff7000360614c4000c0afa64007a23193800c4080205f037a10803c080364f0015a8800208596c001e08004b100b1588040090ce3b000018801e0800a2104146c80180800b7b004fd480180800c9d00123c805a0801aab0e35388008026f4800220805a67001074801e0801dc500a9f880146175f0001c08017b30239288014080029304ea30801299c58c00460447000096075864000208063c10005b080ee080336702c9ac803008006c5002c7c820a080046900528080fc24b2f8001208002930e45ac8096,
  0x803085001f0480ac080006708001af057b6500620800ce322b14080640804307000bb882be09dbb4d00000c80560808dcb00a63080664b2ecc006c080100f002d4c8036521bc0004608009430032c4800c080476f00233480600800af17673ac802c087315f00004c804219d20000461eae9c00082a986c003c8cd8b40004029e5c005a083676f000090806c043f0800020815aab0000bc806408000c501580480382a2c5c00280801bbf01e2c482d25e521805fe0800283080039700bcf500e00803cf7005ee4801808041cb00c71c800c08007eb62e2f4800a080074b00b1f0800818fa0000a0039fc0009208013d9003bb4803608007ed264f70800c126068003a0800137037644803808016ed01981480100801e3d00c2dc801e08011a74bba78801e04065c00082f1c04001c080094f04dd3c800203523000124ec8fc00460806ee900fd2080180819fc9000d50804408036e30041d880c41c35600006,
  0x5b3c400160801b730b523080140822b970001d8802a0803b5f00c82c801008002abacdfdc807a100002526ca4081060a01c40036682b4800de080006d024a2c808a08001c9c4057881b2083146300040c80a808001b701c8a48030b3cf24000a054ff0011473c548002c08008270123d0825e66fd84011208006cd004230802a08001a3080026900ae9d000c08016130f323480fcd6377c00320433180054082604b000100800c3314680016080044502cae4807a0a02b80012080e017003d3c803a03b1f0008cc9024802b6080120d025614803612b64000384a9e10004c08003c740f0388014080186702d190803c08e7251000028808252a2ec00c605ba2802d00532980266080ad5300028c802a080da710079288024080348b01e5008018080446f0462b08004c9bfe800181b99a8003e08003c700f0ec80040806f8f0085bc80180800cb508481c800203d4e00042,
  0x80017f08003fd00e8090078080d6bd00034880720802a8b004944802408005950362f480300802c87026574806e0803b11004750804c0800ce300364880261c6d3c009428b2ac03c20800ed100e320802e0814ec005a6bc55000240800de70084d8802c02fb1000ba080e1250010fc8018081c0e100093480060800859ab7000801c080015b083ef8801e0803517002c0480060fa3800024080090557f6a8807e080031d9f7374800831318c0018080329f0015ec8030080064d0f247c80ac0468540032080050b002e6081d408027c102bef880ca02ccdc010208001670800241013ce101fe080058f0c90cc80b602d5d800e40804c4b0025308198080008b1e5d40803608074b900047c80521d1930006201fa5c001c15552c004808030cb0086dc801e08ad38000808016e1006f68803004638800100808357000a9882220800ae50138e4820c2ee13c016e08000590353e080820f297c001802bc2c0038,
  0x8028f700c770806008000350800115af697100840813e910001b881bc07339000580546c00026080a6ab00d82c80180809d5b000e44801008039a701b2c480660801d8903fbb8800808000a3025198800402e8c000261fd474003a08012d112de008054080217d002568805604685c008e5e161001100800a390044f080f0080158f00b7d080300801c4b0373308030080178d0088908082237594032a081273900061880301c8c78019e04fdf4022408002b3020c74810e080009708000b505340900340800745010290802008020b1004810802808007eb447a8080740802225032b188004080422f005310804a0800599005374803c08198670007cc802808017a500abb4801859196c001a01b410008409b5280070033048000c080007108000b50f3631006808a500001831fc1000480199c0001c06ab1800987ea0d80058033e8801160594d4028208000e97cef888042126cc40016,
  0x835413000064809466314401280803e770029d482ec24b3ac002608000f11413888054080006b08001370798410006082126500017c80180800581003e2483d02be6fc000e0aa738003608006c511c17c802e08005ab005400802c08006b90930b88054182300009c18000113983f880540801faf0fb020801608020e70017948090080283f000954802a0802f830007808018082c7a10000908146080187d0528dc80820801e4d03ad408018080039700b790807e080010d090bdc80b408000251214348054080836900063c801e0804625000c188008082227d000a18802a0c93e9500000480120800c9d0016c0800608024d700439c804c17175c008a32f7780030a9b528014a0812235002db480d40800a4905d93480101d0c4c001a462ab80178080244d08662882e8282df8008608071330058c4809615226000240ae95800760804cf10010ec80a20925c800502c570800240800493dbcf40800c0a0738003c,
  0x8000ad080010701c981033205b79c003608054f7001010804c0817c750000d8803886d27800940800049080022d0724810038429e500090608ad002e20800b2302c1dc8004080f821001d348012080025100f600800206758c00ee08010690370e0803c08042f1026538803e04681c0028073b9c004468555c0076aad3180168080006708000b504c15902602cb1d8004201d67401120865cfb0000908006080055d4d15648024080055713194c802c37da04002217544000360200c4005c02089c00407b692400566e7e300018306f4000707229a0034809015000de3f6fe4003808009350067cc801e08006d912bbd8802a080e7df00062c80180800a3101ff948006bf72c8001c6c2520002c0801d4100bd288024080739f00ea80807c0800ef9010908801e080007f08001e70872ad00ba402d98000c080003508001b73564c1006c080962f00a2d8809208025b10032e48060,
  0x47bfe400660f1ac0005208a65400121eb088005a080351d00c57c80de08006d301819881222e9cf4004208064db001f40801608037f100408c80083ff0d40052080370700642080420800101434b5c8048b2a46c00300800a31001e0c80361bb2800008080187f011f308046080619d00a35c80140532dc00a20b23a55000008800c245c60000a08004a3035f0480cc7613dc01da0805e3102bb00806219139c00580ce9f400380f473c02f208000d30140e883cc08dae00014080060d392e48804ea7393c000a01cfc800427ecabc001e671c580036095ecfb00000c803e08002691bf7608028067e3000085e4b40004808302ef0007308036080146f0252f48046080854b003cd8806208027ef001d14803005bc84001208385250000d080880800281008ee0801a0800d81073a1480960802b6f0269808046031c2c013a08010f30294808100,
  0xfae78004e08025f702283c80600804dcf004a348278019ab4010604cf5001ac0806b9f000fc880540a6723300001080420825a6500008c800a063588001e1a6d3c003e0804b4901dcc080105b72e000ba07e21c002c08074dd01262c817e08006a3008c28800c08072190039c0803c0803d03001a88805c080529701e490801e081977700032c806c0c217e10000048058080103d43911c80a44815ec010203488002740237a8008c44f9800028085b9510000f0808a03639c027c08004450165cc800808013eb1cacd480b208000e9784fb080440803bf5000518809c019b7000b20836e99000084806208361e70006b881422d7e3c0044667d6c007024170400028946b80028080008b203718803608006b9007494803808003b908edbc805a08068c501b9e8808808087cb0137b881160800f530168f483ba1f1ab8018c0fa3d0006a0800a6f00474c803608001750800329012ab100f2,
  0x802a830291e080e808004076a5db08032053d0400526c886800500c85d8000a0b9afc00380b34bc0010bdd62c0060039e7c009008000e908001c901b7a500300801d4b147c54801407c62400d008006c501359c8048080128f00237c80260da7a0001c08018e5053a18800e0803bb9001c54801c08004a36e3c6480300803d0d004f8c80900e205c049a4a5e20046e0bc993100000480362af5480004503df000380801d8917b5e0803608002b302020c8010070284000c09216c00780744b40018080bf930029dc801e949b60001e08e342f000024804e3b4288007a0807a7d00442c805e080041b37c7b8801a080316108362c8018030bbc009609c9e800220c843c00420800d8d0045c0801e163bfc00e008022b700190c802e0569e8001808012c11b4f08800c60936000d20800a6700171c804e33e6a0001a767eb400e2,
  0x268bbc00d0080029305fb1480ae027b7000320801223005e1c844a0811713000b688046726ce4005c08005b3006404801605bf080038080c641001bf880040809b9f0021f0803208001e7080059f00af85001c259d940012080017b80f7f08014080135d3c8368802802f238000e080254f0032ec8010164004005a082578001208ea3400b008037c900248c80c40800ed502178c8368080139f09c12480820d2948002a0802cb3011244804401a0b400ac4f0794001a2015c0000c085a06100015880340b85c000aa080184d017eb4801201af08002408000a7144580808208019a900519c803c499eb4006e0802fdb00b918810608003d7011544807208079ab000318806e77a65c003a0808fe10100088048080bbc900490882cc06a540023408122530008088240081c30d00020880d2cffa6c004842481c00100bdc3c000c0211ec00180802983000e7c800e,
  0x800359008478802a01ceb4001e020fe80024080060d109c80805a04e87c00620431380046080048b0095dc800607b51000541f4b080098080015101dfd8803008020510022b882c80309a8022e082f92f000a4480ba0800683002928809c08000590578a080e0117be0000a14b6d4001a08010f10eec28805a01e8d4000c08002a501171480101f134c0036080134f0014408026080280305698c80304a9a2c001e0805afd000728802408001fdceb790801c08008270235088044080004f04b91080cc0822283000b48816c08419d500042081f80c3ab00038083215f0000808078058e50002e6abc84000e080cf5f0001d8812c057040016e9ce854009a0e1cf00002080269f00060480280809b45003534804e027e4000de0808ba3001a04806c0800313136824800c080259d07aae480200808bd9001c4c80100801e491a4c54801a0e158000940217380026,
  0x80002b0800053d11c81001208615a7000044800c43196c0090285734001c08484c0032163828000a35bf1400060805ea5000288800208c5f39000014801c300f54002438ebe4003c3522cc001811f48400d859ef7400180801e4d000a2c800272b348006c08005f300ae8080240800b03026b188004080004704071080200802dd30081108136a4d06c003c08005d52b122c8014109ba400c6080017b09b4c8800c052e400016089b1400260f264802ac080122b00491082d603f994016215cd00007807f090003c0eba980076080042512fc6c803c0802f05007854801e3612d8001a0809ac700059c80100802737007944800608003d100403880180800013868758800e080040f080089b003ced0022080016f1d7468807808010af047688803c08008cb0e8020801a02db84007c1242cc001e0874e7b00019880b408011470800d0800c080033502afd88030,
  0x1308b4003208002c58935e880400e5a58000602ee840024080008901e54c80146cdf6400043aacac009c0800125066dbc805a02c118001a1a3b3c000c0fa9cc0012080099b3918b8800a38dd4400120f17100042249d8c006e17a6d000a008009ebd7205081bc08003778c6b68836808077b300dc78822e0832b1b00069480f0118ebc0064083bb490005f4807e08022a3005cb8804208029ed000a8c800208020b903fc20801006f840008c61f92800540821229001300804eb45d34007208000655ee280801c2ce1b8003c02181000120f6234003c080012501e3fc8020080442300118c800c2243bc0018080010d84be9c808411b53400945daecc00662a34b0002a0800b5700546c85160806209009e1080127351d4050c08001c908005c900cf75001eb0ef18007e0800e8f006fa48012035de8000a08002c52d0a448002,
  0x800c6101037480a4080041b0c11bc809c0800b1b0a3d5480400802b4b004adc80620b4038007e080f3770003ec8016080068300d02081100ebc000058081a7050013b080ea08005db00ab6c84b69567300020031a50007e03abac007208013430125b0801008000bf0404d0804a8b730c001205dfe8001c082bbc70002a08020080569b0019a080700800eb9076bc082044ba36800c0971f5800360803bc3054474801408001d3398134813c75f4a4002c37579c004ca093bc000c05de4c00261e1838003a08000d31d64e4806802f5c40006658d38002a080148d0051a48030473cfc0054adf134000a0359b804d02c708800060825a870003ac802a0802b4f0b1308811e0811eff0031d4800c9d47840002081c3690014c080780800ceb03d69080d208017c902cc5c8102080067f041d98804618eb7400300801cb50f01d4802c08039bf003334804c,
  0x5d9e7c002a0800d13001c68802a0541bc005a51b070003808053ab010cc08022a74ccc0024080050b003ad48110860d7c01a2083a873000690801e052cec00a80801ae30049a4810408005fb00928c82da38224801640800449017e40801e3e78140036080e9630000f8803408001e700b130809e0801b7f03145480405041ec000c64ce3c001408006fd0aba6c800a080015101f9e080ae0807cf70003e480560801445000e18800a0a2263b00000c80246de00c00081cc0540010080370300818480bc6dff0400d20912500052023ff402341bce0401280801a8706cf2c80a802cb5401240800071270a5c81fa08140330001b880040802c3901bc0080da0800a13047014800609cd40006015488000060801a6b0de6ac8046086dd57000078802a08004fd01853480c608770b100007880840efa00004e5b24bc0036080fe410003d880745273300082,
  0x807ef100027881785a28c80026080009d0a9ebc8004081557d002334812c080c3ef0001d482780800a3906770c80ae0e8bb004000b19f00050c06770000c08044c9010aa880220853e1f00015c800c0800089a803cc803208019a3016c8880480800107013eb880a80810d890001188028080357d00fac8802a8efc8c0024080160900b304802053203c00160801c8d04f2c0800c080543b013e78802408000e31bd320802a08068c50140348012080078d0044e8805430dec00026209444016e080ea350007e882280800527006f688228100005925fbf881e008003b901aeb881d40801cb5027a10800a08027d103b0c48002080bf890019a880b40c90d00058080822500e2e0809e0801b0500355480186c22ac001608027c1003d08803008098b90002b88024111d20002c0803865001958802a14230c0010080013308001cf054025000208105000be0801dd701380c802a2abd00000e3b966c00840800cc760f02c8028,
  0x27be400041929b4002c083ea950003f48058080004f25e57c808a7914a8008c0223c000843a3fb800b22c2f14000c080e440444418b540102080031300735080c0080127300bf10809824d180000a0805cd7004eb48042180001122dc88808c058f7000700800407006f3080e60802203009a6480520800175049080800e08000173116fc800a0800f95063e1080380bcce00006080415900314c8036080020980ce4880403372a8007209f03c001a080959b0015508052081039100012c81920804f81002c5880800800e59012638800c08024fb0204d0806008018710bf690809008072d700a5d0834608662cf00003c826a0800a21008f1081aa178a64001a080031d053ae8803008056ff0004a8803cc41ab0000c0ba068000cac07e0003a0806f17000474800e080045d0066b080280812b810000c08054080023933aa5880f003ebf8000c08114890032a0801e0806d4f0071ac8086,
  0xc2cbf8001e0800a7502a24c805401ff8c001e08004cd0a72c8805008006d901bab88004080041b08004a90057c1003c0805df1004ab880420804b6d000b1c801e52a1d8006e03187400d008001670cbe8c83a208005db18cee881ca080b4770039bc80ee583848004a020be400d8081b61900092c8004080138700d47c803c0816a5100054c80062623c8003855053800a00355f8008cab1dc00042078f64000402d354001844391c005408006fb0034d480d409dafc001202b370010602015401500804cfd015e6480d403bcd400160808bbb001ad0801e081c98d0000fc80560805c290223a880460800bf53e24ac81da08010c10015a882c60800679002df4803c080017f0800ec800a47d1b000e4ae2a48003808011f5006f58807e02d65c004216e74800401cc428005a2ebf3c0122b331e000400800dab3a0c20800e081c4390005248084,
  0x8005ad002f1c8030131fc400f601ae6800a803a158001408006a102ff00801656cdfc00080373f4004c2ca3b400060801cb702dea080324bbb54001c0802ce3065364801208001a5050be0802a0800071114264803c076e3c00322a2a70000649934c00780801087019a0c8022080b52d00027080145f7d580138084e0770000f884a4080266902f1d0833609231e700004480040800061026544801e08006fd08f0a0805c7241d8003c0803fbf0036b0800c0800f172a4288802ea6f77c002007f01c003c080007f02d62c8082654f00000c0800ddb001a888030029ec8000c080c8390010b08012080044903b22c808c08002cf0a9cf48058855b34000e08371410007e880122ae39c0064089be2500003c804e0800565007aa080ba083412100024c801808016ed004b0c803c3b1ad4002008e83f3000014801806af6400067f7d5800042379c0009c,
  0x801499018b7c80120800a81142b48800804aac80048c7d5580078080c03b001b58800a172b54006608023830015a8803c08004fd160860802695ceb40058d01d3c002a0366f000540803eb9022ab8806c10641003ae0800bb905d7bc855e0800aab001a2880060800407010bcc80080801e8f0014cc800608001b1080035b012cb100660375dc000a08023dd000c30802c080245f0017d880120806be1002ffc800c1097a4004017ca9c004206ab480038080129701c4f8800a080a061001d4c801208008cb00207080060b22240024080ea850003fc804e080002f080069d04fbc100ce01e2840012080242910ed00802a08000fb010514805408012af019b948108ce781400f64c7578001661eb1c00d40800eb900298480de08001c12016b8802e285a14000e51380000240387e8015c0ac100009c080071f218038865a08028d500aa14801c049d9400060800223011c708006,
  0x715240016080103f0b6a308090080001f0800047120ab100961c902c0302a87ac0036a080a3af00a94481ce0e2590000e08001b10248e48012081112b00529080600805eaf000590800c291c3800180812c7100051880600800251c6ab38809058ce0800040803cd10358208054080312d001b78804808131b30001088054050c40005a0804f7b002b14800c01cb24001e0805c89000ac8805c10cd00003c314ee8005a08010fd04c24c80881844c4002c080059f04903c8034083b99900006c80da08001394d6810838a080135701d32483e40378a400b40770fc001007f56c002607d7a0001608008bd005244804a9e6a2000040800cfb025db880541c19d0006208008e900f8d4805a080b3ed000c58800a02754c008a0be65000421f1eec0006080009505af00804e080a5610033e4806608003f5cea108803c180000508000895bf4a1006c0800425007038808408012b9003fc0802a,
  0x80562f0012848066025a280050a7c8e80132087545d0001348220053ba400de081a7970007988306080072777be6c805608097370004a080fa86c0c4000e029dd000180803ec90494e080420816ba10002ec80180802965004f1c80c00811f3900069480820813627000858804a3be88c00160800209bf87b8804404e3a0000408002930129d8804e080143b002e2c803c134bec00121b8520008408006fd252c18803c08000170f546080026959d4002a080275500daa8807203b4040016028a28008c0800313080040900622100a00800b51003de0827e081830700023c81320822b1f000080839605b3e400a007ded400803e9be400a2083af210002f0802e2f2a7c00ba357c00002c08043e700dfd88048693d180040164ef800120d2f0c00420800c07009870806e11ee7c003420a8dc0050080026b041d5c805e0774f0003216544c0018,
  0x8013bb021cb88166080103d029d5481f2319458004e0802969018804802005053c003c0a08a9f00001480460800107108678800e63629c00240807bc700a6cc80181f0ce403960ac1029000008811408013f90402d080fc080006b0284388070080018508001f3095569006008007c30188b8802008061b5009128804008032ed0005588090055068011c0801877006b60800609c9f400060805e1b01dd98800408008ef0186c0800c03955800720810ff70000e4800608001a5bef84880a2081217300060c8044080101f280ce481e408368090000cc804e080008301d0e8801a032b9c00cc08242bd0000ac81c2080213500114881d4994490022808074e70005c0802e081dc5d00033c8060080052700708c800e5218d80028081c8af0010c8801e08034c90825e4802a03fc78001e04250400189d5384000e0807a5f00e72080100800065150a80800602e824004a0a4d20002e08006bb01faf480c0090fb40030,
  0x303658001208016db00250c80460801b91001de8803208000830415f48022020400001a5a56fc00100800935008dfc8006080000b17eda0805417971800240810fb50004b0808a1dd7d40158080157d0467ec80e40803d2d003674808e080115f005da8808a50364c00f009a614018604b618000c0801bd904b390801e1acf7c001a01df80003601ecec00ba01dc2000660762dc003405a3b40002081295b000958816c083da03000270808c080015b080033b0116f9000c080069d00b860808e78c1bc004e935b9800840800727009d20800608024170057548438906bdc015eab0d1800400ae0a8001a0801b231366ac8036030178003474bc2000320aa644004e4742e0001e080051b01ed1c80280801f9d000a2c8042080050b1b8f708018071760001a08033cb06937c806a10f0c800740587f0003a05e914001a,
  0x8002090f8e74800c08027b90bef14800808458930003748006080b2c70004b8805a01c51400be08041650139388078080006508b3c88158075898000656d3dc007c37e7bc00ce080067909d528806001e3e803343a39500026069e6c002a12c23000721b7694008a03ffc8000c0800ffd00a3a0805e081aa29000c3c810a162c10016c0f3f78000608000ef080025901d76d004205d9a8003208020290008fc805893ff3c001e0ff0d8002414b71000060804eb5001dc4800cc6f50400c6081ed73001860808608000a70800119738f7d004e08005a7d7442880fa08008ad1b5124810408005d5005dc480a20800065047a08800609ab117000014805a0856d3b0000c882141332f000ec8ec6e800840800097511c108040729990001808003a900c480802403c558001808025430045788068448988004e0df3f4010208457b100014882643ad1d0003c,
  0x81e59500009c813a080e6c5000110801608009d923982c801201eea0005c08031f70037488054029bc000c408174d3000c188018099528002408013df01d3408050080030503e3e0802e08006851155e4803608101ab00058880800854de500003882324cda54003808ceef1000064800c0898f4002e0800aed006ff080720ac824002448324c00c08c8764001408020ef13eb74801e0ae380001e0800581005dac80040d58940012080007f01e3a88026083cec50001548084042ab40048041ecc000606d5380396081fea900023c819e0e66c0001608001cd0b8ecc80a85e4244001a081c9af0008b0807e01ff0c004e0c24b8006a0c42b400068d23e800060800fbb1df9ac800e712f10004c080fe630026e8829c080c731004820805e084ffc00a20800b2d0e9e2080da081c631000d9c800a081077d002028802a1982ac003c0803761052fa48018,
  0xafa14001c31c05c00060801607007218801208014331469ac80d20809413000210801a080ab19008dbc800c02155c00183d712c00c63f00380006080d8110019fc8046080793f00d5308122029e8400ba01dac80012b7bcbc031822ecec0022149ca000240484980018080227f036978805a092783b00000c80b402ce14005a1284d8000e08001a501beb480760803139000e10801e08097b700030c8078080062315dbb48054080006d040df480b008001bb0081c4800acd7f5800b408013bb0fa320800c8a6d3800c604bfb4002a080612d00145880501d0e1800101de8a8001a2bb9f4000401a99400184fcd1c00b03fbbe4004c042dd4003204f1e0000a0803d2100656480a808b1fbb00005480560800c410a849080d20210f401ce08004d50075d0800ac6744c0048080080f0110ac809e1126f00166,
  0x8040f7001430800625c4bc00308a0134001208011390af960801207179400160bf310001eb267f4009608abac100007880500823575000a288022404f1c003208057b500ad608010179580003e084b6250002cc800a38c3d0001a06a1d40330106ce401e60801de1138670800c6db778009c0716c0001e167764000a05c5b000540ade38004e08010bb019e2480120801f39016338805a08047a50305948072c8be3000a83638a0005c1ba388000c0802cb3001690800a7d2e0c0024375a140012099ab0005a169224004808062fb001734810e080011b09dad082100810111004b30800c045df80002080bce100334481200800511031e5c80302a6b5c000465f73c00b00391e404a20800fa704ab68804408009050021e080160331d400862cd9580034082b7ab000b408012080035500e5148020,
  0x80e16100120c803e957508002a01bcbc000416afc40042080556f00bd488018082171b000108803628ec0c0062454b880034536cd0003c0d4808003008455800ae080052905e9bc801e0801d7b001f808038080018d040ab0801e028514003c16a1ac038e08376070003c0824c080066500253880142bd780002e080084108c82c8042080010f1ac5208030081e1af0000c0800228bbbc001208000530a2ba8802408029e3006050805e044844001a080cbff003260801e0802f4b03b50c81020365e0003c0800f47014db8810008a9f2b0000a8824062014800c25248dc000403e6c400080800de716114c807c19c88400240804d650012fc801e4780b0003e080044300614c800c1b17e4002208017e1000c4880568a453400600800a93004f2480181c493c009c08000c108000d321d70d00b8083f06d0005c4804a0243a0005e04a87401fa,
  0x81a2db0005a0800808016690f053080600959cf1000010803c019a48009a01d67c000c082a9350001a4801e080014b01167080120ccf8400e608755870001a0803608039250067c4804209b1d0000603fe24001e080011b0113d88012094544004e0811cbd0005c8812a6a64c400c8080016f08001cd0e353d06725434600018174c70001c08000430800241129289004a0800a611f189c801e0f2db800400801b8300184880743065c000420801981007d3c800a0804111002328803c08000bf08004c1027c910018080092f002b80800608016ed000bf480c082182c008a080016701b4e08062080222100241480d2202298002201f8e40008225c2c001e081dbfd0000c8803ac4a73c0090084b9ad0003b480080a6e14004008027170038dc80306999cc0084080026903c18c8134220aa402d0083044f00014c814208000c7caca7081d608321c00420800557065fe0800c08002c5320dc8803a,
  0x20055800941153e0002a08015bb027894807808004cd1a877c803e0802dc7014860800a0553a4079e089138b00003080d201c3440026024860005801aaf0000e049ed400060374a8002a0acbac00660c80d8000a17d9fc001a0807dcb00062080100800043128280808608044bf01a3cc807e2473280024632090000a2a5ae4003c9f002400320800053998cc08070217860004e083f04000808086e90001dc8048080008b0339dc80823cb220000c0410e8000c1beeb00026080109d010cc480060800c95026438807008000f1056478807a51e2b400ee08002230f8598818608017090693fc83068a2070017617a7cc011208004a3009fc081500db8a0000e37decc00ba0845d43000250805e1121f400420803599039cf080b608008832f31a4800408293bd000144801a08d291300002880221055640042,
  0x228cb000960770ec000a08003590226508008089cc00036080009729392480b2080137b014eb082300807c1b0002308372080ce2100047c800a0800f0d008058801409dacbb000010805808059bd0003c0803006bbe00020080123700d16080160850b430003548006080836500640880ce6625dc00780a5754000a0231480024080031304fb0080a4080068346cc588196063024001832bd04006008001250387fc80aa080027700bb58805402a7a0000408007bb051ca880b0080017b050288801e08004eb0079e4803a080018d09b238801a08156bb00038c803c065a94004008168d90000fc823c134fbc0244087c3c01280e7ff401c02e52dc00060316800134332878000c0815151002900804212a82c00220c0e28002c29866000601f80a0003a628e84003e08054550018708058744180002408057a90009a8808c08b29af000020800c,
  0x6e0f00030080684b0002b0802a080184d00305c80184e295c0058080305b024ccc80200809287003724810e0802ab9005da080f01828c0002e01babc002608000c704f778808208029750287dc803208003ad0c6d1081d208006f701bcb480cc1665240020251b4c008a49d4e0003c7febc8000c0801a7b003c50800c08007d3003758804c080ad45002460802408051a100088880061d4f840026272b4000280800c9d07fb9080b60ffe74001c08f5cb1000054800c08000e9018f9c8030080024b00c27c840808001330dc5b48126158d18002c080019909c4608052062f34002a77d7080038095db8002808001c1007e78800c24dbf000665c5efc003c088f531000024800c083f2e300054c803808001b1040f4c80c00803d030085048024a17a04000c055fb400360801181267458805e9409a4013a0197c8015c08018550432b081d80803191058da08008,
  0x697770007e5955fc0038622f2400f0080a6f700037c8024205d3c00b20800c897371d8801a0254e40010080172302ab348012080dac30008a0801e077a6c002a08005c9034ad0804808013c30b3d00803c0694f8000c08008a5003f308018080014b0b3040800663f0cc00065e9db8000e033244001c02ddec009e89e928000a18b0dc00120a6320001e5bf2cc0002953120007608005db049794809014f72400c0155904010e080671f00073883a208020a1000da480360a780800180816ee30000a88002087130b00003480180692d40048022e5c001e08046b10005c8801e080011ba570948072080c775002d9881841d31f0019201b81c0144080019101c13480ea84051000380ace80007203feec00160914d00012080002f067bcc8014187bdc00480800f950019e48030028c7c0012,
  0x801319000ccc801a080e1bf0002088064080006b08001a52225410036087804009c080015d0738fc801e080aa810001e08008080018d03b930802272015c004e080fa5b005190819a06daec03be080004f08001010a4f41003e0674e4005a0bdf1000a008202af0000f0801e02c5740066080d98b000d088012067e6c001810000b326697c805005d9ec004e081bae70000b88066076f7c002208b8fc300001880f2096f73f000014813e01ab8800c40267c0000e01eacc0024080cb350001e48078a4b4a4000a0800407080045500c589002605dbe4001c083235300021c801808739cd000084800601b0a8004e1149e4001a08003712cb478801c0870b010001b0803050d570003c01baf8000e08015830fec14807208773e30000588040080006d13e0d880b608076b50007cc80be7e8910001a44b4d400485f29ac05641b886c008a01a81001f235c8b4005e,
  0x800fa30121c4801608019c7183ed0801e7f55dc001e9a7328002a08002ef00629480260802063003ec8802e8ccde4001e621a20006002dba0007e09171c025208056830076808222080018d0bd02485040800f0d0166ec80380800641004b6480300ec45c000618c368001c0829f8d000360801a083f4f900020c800a081767d001e18801408009e3002ab080220805bfd0002ac8026080070908dc2080120801e95006e44804c033b7c009c08001330800175020d3d0086080010d080029500f561001204d7a4000a08003e5022a5880480800f29008bc8801409e8d00076044f0401dc53118402fad6986800c0080033d7625088006047f0c0172080703300b0e880d4080015b64d4808036080adcb0071cc80d001a97c00ba1ddc00001e0800347018c3c801a08000b508000e9027d7100060802a4f0006f4815c2e70ec000a080f9a30001f880360aa64c002008235cf0001c4800a081410d000978801e,
  0x11ec0c0078080078d00350c80482563b4003a23dc00005015c1600048080275300719080280dfc80011613791404b40803d3300a0bc805a0797b8003643a0c400380802c770050fc801e739ae0001c08031ed001d288056080a5a3002a7480a008b64fd00002480020800107010798801202e21c005a8bcfa000181925b000703b6b50001a5ebc94005e08001a319b4e080060802bf9004bb48066081c6a3001b188062080114523ccec803a67a490000c0291a8006c0826aa30004e080140f9f58000c089f42b0000a08012087342f0000c48054080079d0046c481b60800dc900269887a20894e1d00006c80542d03b4000208380ed0005788004080262704d97080140fe018001202a55c007e9665f8001e07631c0034080183b0f62ac803e078628000a0806f6100564c801a080c51b000200804c0800647169578800608086390039e48050,
  0xa18fc00340812cf1000384817a0697c800183cc97800026694fc004c0a896c0008080922f00020c81f60800097026d9080022203cc046c44397c01ac41464400061a40d0003c0be828002808007eb0090a88018075c18006c0807861006540803e08001bb0102ec800a25bbd0001207388400020804297001058804e080011502ed24801e08001fd03da9080540800bfb014d28805e08213010009b480240809a9d000414808a0809995007dd080804399f00054083218004202f224001e08004490e77e8801801ce28003a093ad4007e06a99802ea08001b10224a481a20852c9f000090808005a230018a081ce4017a08407a50000d8801a080499701e1fc80960270f8000c159eb00022099b7c00140804b3b0003dc804c19968c01b2083cabd00045880460801609003e7c80184412ac002ab9be780032,
  0x805873011e18800a08000e59d704c805c13ed34003008002cf02470c805e100002ba170308032a40f84002245d5d800380e8138002e14bbe400120822cd9000798802405cc70005009d55000ba04827400040801327000bac8056362c98005a170a5c0052542a30034a03a33c003a0a1b98001a6ee064005217985000180814bf10013808050092e9e30000208012080101f066a54801608005930df5f080360801a2d00ed248060191d54060e080013308002e303495900060914240016681e70000667c37400488ec77c003c08079a30007bc8014080095932a6a4803007147c00ac75d26c000808000f105491480d8960524001802e174001608001b7061800802a024c6c00140917b4002e01d50800661976ac008c156fbc0012080ecf5000620800c0832b03000398804008003fb0067c8804a,
  0x654864000802128c002a094370004e08000bf0ab7ac8082019f50005a08007c3107f348002646f58000c0800137023120804004392000840808acb0075a8804e08671e1000204807208454bd000048805c08075bb018fe08030080faed000200805a4a771c026e0800223021f9080d29ad61c00720800125183408804a080138b06551c81fc08007571ddef4818e080b3030007c080ae081021700027480840806fcd003394816ebb210000be0800017080050b0c876d00c08b101c00385c70a4001008133cd001e0c802c080018508004c701f73d002e08000710a83c08014080bdcd0015c8801e0801b7304291c806a08000df080014b05827900080801763000a4880040811c0f00141080b608134050007dc802208004b10cb940809608017b30697a480a202b11000bc08042850072b880600802cb7028ec880f4084ef71000270803208032ad064dcc81c608412310000c0828a627d7c02fe08018370210308020080031d201110801ccee9980020,
  0x2b0b50002a0903440054080442900047c802208006df019a7080ec08378d10000e880100802b6f000e88806e080042d01023480400800e75010b5484a408004d50470ac8032080850d011810801c0800cc7018ee880084101080054028ca0009c17fe4801060b46cc002c0aef9400901b73c4005e0d33f800300809f530042188026082296f0001dc805401c94c004c1457c40068324d9c00e2057e58013204bc3c001420a3c4001803a93c0054080052f08006c500437d000a08000a3080060701e9f10092a6df2c023205485800480803fd3001728804e0800dab02ea7c802c080030100bd6480a623011800d207dd0c02a208107290013f0803c0806caf000788800608008cb001aa4800408020ed002cac80f8da3c8c00300306c4007c08010b104a4548036080215b0011108014176eb8005408017b9004c6080d208b20a900002c8102080098554af888142,
  0x8044ad02be5c800c0800a7b17e95480720800eb701b140804208000d308005290134fd000a0801ea100d4588026081b5c500142480a608ea883000030806c0f0e2800fc080d72700054085429eacdc0168082c1430007e48016080004308000b38be6c10006019c8c001e0855ed70000a8809208039b3007324800410f6d4003c08021f1000ad4802a01a400009e0d841c00240eee04004c08005170083f480b60d05b801060800061033bdc80140805ca7000944806048475c000c0f5bac00165ea340004208007f775060c802a0844dc5000228802408007d30031e08020081eadb0000a0800a0a116c00e00813c9300021481d20800a3900aa2882fa080132d00240c83c20818c7f00043080242c8198003a08041650033e4806008041e700039c806008a6ae300003c80020825165000070801c08002a5008d18802021e6f8002a0800257011aac801c080da3f0003cc800605f160000e0803cbf00469c80b2b983e00008,
  0x54a99801200805e73001308806e054314002a291f08004808000f11bbcd88006a53754002829ae940024b3ccc4001e08184c90001f880120805147001074805a212f700012080280305f0dc8002080f6ad002528802e15f7ec003c0801f1b015a5c804a080052700c400801c0551b8001e0f9f2400480a211400e627c710006a085b5a100006c80420efe68002c08000a3034d808052080035f145f8c8020081d7f100089c80280ce55c015c08012fd00ac44830e080c5470001288394151fb0000e6a482400283932ac001a13d6f000b408012cd0b9048800c0509b0003c0ce6080034051b7000080801e2b00104080400800101c66b40801244c31c00a2169ae800300800f7f00bd18804e0899b6900003c803008320e9000114801a08021c1014ee8801ed4ffd40018080010f080013902babd0100080078bd0af4c81ca0800aa90036f88006,
  0x12ec6c007802509c01d46911b40132026ae000100807163014e808006080033b111a5c80020801003000e50801280b024001c0800a39009294811a060720008008021dd00356083d807b97000100815d13000cf0804a08035dd0050548034080049d00de54804284c150001203849c0096080031308006d90084c1003608008c3012654801a11c12000101ac8800026081dcad00020c81480800a750041dc80724c1f40009c095358006e0809a910018ec8030084741d0000948022034998000c0d3650001408006b9006028803c080ba0d001790804c08029a101a6588048a9d8380104080071f15fe2080460800a6725ec9c801208538550002d0801e12b48400020240b0003c889fd8000a080059f00537c80bc082dd330008fc82766679c0003c0800095143a9884fe0bcb11900000480b426b66c002863b9dc00420800a7b0165f0801e05fcac0006,
  0xaa8a000040861ceb0000a8802a0800c9100db84801e07fc0800f0024ee800240812be30005a080660a7a840020428ef4003605c9a8007c08005c90450f0806010cd10003c080028d00cd08808c08008db0a1120800c08013f303194880789521f8000408000c54125f0805602317c003c081267f001d24802268932800360888cc016e080006d2560e080ae08006d30d54a48336080071f006c48801e08000e303e10c80362f0f70001e0810b8300195c801a0800685011800801e5260ac0138022f7c00c0c4fad4006a08018f5069f00805008113b7001360804e08008ddc71c24800a9e0eb000aa082fd9d0000a480460808dc500063080fc080023308004490090d90008083c8690001a881c67faff40060208134007a080112d017318807609d822500000c801e199fe00096721e54002a08645830001e080200801a4d005f60803003124001ea03f1ec0068,
  0x80137b00f2048026033eb0002e0800815003ec48072080f7eb003e70801a08008e9031334805e08001cf044dc0817c08064c7015ea883902377b8008a1ffc94000605b1c80066080065362776c8034080125f0024fc800644eb780072a5d3d4002608036af0222b88004080046924b6d0807e080006d1334f480660801565328848804433e3c00012084ae130000ac844801bc0c007e0800191042810803008013ff00a710805c08002b33b61b8806608004ff05c9ec801c08014e32f574c8026037a38002a08002cf9225ac803c0801d0905972c82ce08368ab0006c080d80803f3701677080180803ca70077a08054764b08004419f690000a080e74900468c8014080011502fe04802a121be0002408011a7063fb8800404aa30003e0812bd5000164800403a6d4006e028c70003c11cfa8001e209f24005e080004f45c480857808293270004d081cc0801021012648806e0d2e2c007e,
  0x1fe9400223338a0004e08196210003fc80480806bdb000444806208008bf0fd57080040849df30001c880060934a3d00003c800202caf8001e08011d716fb2c80285677d4003208030a9000808800a03ceac006c08000c103a944803e0a054000de080076d141674801003ce4c003e0b2888004c022f50005c080008bce0338804e4ca63c04f802671401ec08011270e777c80c40804dc90025a4800e0229d00034080345700073880140c7a0000940804a4100478880e40260700008080091d72ad00802e0809e81003294803c0809faf00e8d48024481aac002a080013d08001fd04a911006c0801237000ca880184b3948008c0801a050eef90804e08018f5010afc80420800e7d0020b080220800b51356ba48192157b78004a02aebc00160802e390235c88018080025f00c9a880080a689800640505e0031408354890000c88012b0267c002a2c58800022,
  0x1c3e58001e0c179c004eda9170001608009ef26cd24801e0585d800440804e53001400801808018b30355908036081c97500029c802408445c10003c4800a16ec7800505ad748004086f0b800780805b49009648818c0800a4912a62080380802c17007670801807214000360c15140016133b480044080028107d1a08016080096b008bec80e6057c8800760801327125424825a0800f53015158852008029110934c880060801ad50117fc80249b987400380803d8500c01c800a2fbe30005c875968006c08104290019a0801c0801cb5000d68801a0bac2c0018227ca40028079d1c001a03ca40004291baf400520800fa11223b8805a0800c07006444809209494000360804729002cbc80580809b9f00119480a4080dd5300016c8036057c700084a025a8033c0800089080033b034a91033a0368640164089bfc009a080020b080021d03ab01000e,
  0x8005c904a3788016af548c006e0800713126370804e44932402e608008cb03a8a880900805dc7002a18819a0802a6b002fcc80ca955b0000140800a6700a6b880700dc6980024080059306f210805c08002870707388048307d7800661910fc0028080038f64d2bc8080082faf7000184806c0800c5b6e6dec801c0804b3b0270b4804290c228000ea9af6c001608004e119c17081040bb82800b20803cf700068481fa08008e1160810822002601002b2080116301448480f20802273002008804e04a674001e34c67000040896d9f0000488002d5548c00066a10080090080050b00df88807e079dec00823d56a800960802eb10006548048080dfc3001104801e61098000380250100060029b70000a021dbc00140317b4000a059a0003960a2e64010a1513c000e2080873500054c8470b3162c000a0322080020,
  0x80048b0b429484a61697c000c008002cf0061c0801ed4d3a40094afea74006c06ac7400b60812b110013d8803aa4af0c00060578b8009e0808bdb0020b4806c08016070066bc809408018d1145f2c80240802ab90026c48006063948006e0309bc00182ee57400608ba074000a082317f000078801808030d10479b8801a080683b001784800c3a2dcc002e6a0b90005c0802a5f0439188066023ad4004871192c054419d5bc010401afec001e0305300034080299b087d38803008037a3005298800208013690060148004027744000ed54700002a0808f9f006f5c80c6080359b0005608024290df800180d0f88000a0345240012021ed000c608d3df3000024802cd8e0cc00160806dc100e9a08042080b8b70070bc82c4081ba390000cc80329b87b00052097eb40002080094900bf788066080110b0290448012,
  0x80f72d0008c0808404cf4800462b5a7400300801f8511b0d480620800d2b1a02d8800408001b7013c8080120806f850006cc805c04e58c0006080adf5006508802a08000fb1e85ac806c05ff5c00ac08006d325623c80c208009c7009770804c1ebbf80540080a729000228826a080251900096c8008080122b38d5748096748c180034080137b216c008048652650008a48c53400440674bc0004084840f000054804a17463800063ef17c00960803c7105900080280570f00008080151128e1608028083598d000750800808008cb0242c0808a02b9dc002441d3740024080029300b39c802a94a848001e0406cc0052b201e8001408016250a8140803008008150274a080120809d150001cc8052080019901f188807a0229c4009001a7ec000608014e700ab88801008000970b65f880b608047fb012094801008007cf009a8c81380800a7b02054480fe0803d1b00c560806a,
  0x8002f5047388807208042d300051c80360800a7fd36ab8835608061f100af84800a041b3800080800a8b946678804605319c00ae08001f302bdd0807e073bcc003e0821475000448801c08010b103804085820800ab5281ff480020801ea10105388010080acd900955880060807075000b34800e2fb6d0002e08008bf01c71c802c0c3bf3500000480040845f3700009c80080800eb101a48c801e45ecc800120802291000e848042081c0d5000ec08012080078b00ca54802408009f7041e7c8010084071500018c80260814cdd0001a8800c08009ad460d5080040c14e8007e878e2c00e03e9dac010878580401a20200580410019e88000408147650017d0809c0800acf29f928800c7d0340000808050e300ac30801c0339a80014081864300079080361f817c008201a820006009342001b0080006508003051719c1009801b890003004f79000040800b2900e59880300516d80044,
  0x6835dc0034080011b07fcbc8008c11b34001e0a664802645bc360014e83661c00b6080013302267880b222053c037a080048b05d1408036080098f022e2c80940f3804003677ae40001808058730038708074a9d66800d80801c0902fcd8800404d07000180c204000180801163089a90806c43f96800022a841c000c01bde40046053f100132080011b08001c901c32d023071b9fc00280810a8f00012c803c0dafac000820909c004208008c3009170808a083429b00004c8064799374000c02dda4001a02b40800540801e4f090be084aa0800a9911575c8024704bcc00640800269a314e48044209c44007e080782b000268802e0829a010000cc801e08aba000080db7d0001c080193101a74880020834dcb000044806408008a514289c80063d1a00005c0644d8000c0802309003490800a04b2040012,
  0x80c01300970c84c069a74c003208023d5000a88805e080478901668c8032047f980030080292301b8788034b384d0005a0801b23045cb48044080025f073b0480520841359000150806c0800647035fe880c0080332f0786d880140800d85403310801008000c1080022d142a110042086dcf70000cc80260802221012940803c264bc800821cb8f400380438bc002e0841c77000048801a0807d3b00a3348058100006562a51c8018080090700284480d40810453004aa4800620a2b00154081799f00034885f41000049b8d9a080060800269c2d774802c7db67c0006123ef0003c0803775000fc880127a8b94003c08013ff1afbdc80720825e80124276810001208001610b448c8102080006d08000e923b06900c2198d0c001808007eb0e047c8034144ccc002a0af6f8000208e3fb3000044801c25dbbc001e0310e0006e0d563400283a9fa4003c02d4d4001e08016392110808032,
  0x80015101f020804808006a100843080480325800056080a40f000b74801805425c000a14c6d0000c01d988003808026050127788064125340010208001af00cccc800208112370006b880360d4f54000a080a76b0005e88026019904008e73c7d0007e08003e50042cc82dc46770c04fe6e352000203c1b20003c144098003008020e7006c9880180802be7001d78802808001af022d2880060800b3f532794800e089f683000020802208003130056348006749f1000602a5850004424d378002a0800b9300d4bc801c191ba4001a58f078001e080178d126d04809c0809809009bb4806c41cadc00246bbe64006c0259b4000a080015108003f504096900080800fe900354880040801a6922341080140953c800180817533001c58800c2f698000820806f8f002f94801804085400ba0c028800d208000710b0e14813a02a74001f2,
  0xdd1f4004608000b308007cd0148c9002a071b74000c06f03c003c033f9c000c080214f02205c80384b6eb4002a0a7938000a08005297feaec80560806253000cb8804896c9b8003a08047b100bfac8138080385300300c80268a9c680066080999b00134c80ca080314302da38801adaf4ac0070080a53b00a10481380801369004e6c83e605f668001608000c7091c8c800801bb0c000a0805135001248801808012410015788054080031d009fc0803c08013d900193880c8080097700a4a88036019f0400d0080002908000b35e4125005c0800edb05fdbc80849234a4001c411ef40134090a741000014800c6afe7400ac0825a2d00017480860803b5900b390806018a570006a4fd9f4003017162400ba04ca8805061d6bf400c68df790001012c030001e080b1b3000da4801408004eb0040548094082058b00051c8002106a600036080d103000194800a,
  0x800a8b1ca56080668fbaa4007e06c0e802744ff230001e2a6f24042001f58400320540d00094083aafb0002e8803808008c3349808807e202e1c0012208c8800b4082726f000070801c08034bb0523c88030080085343dd1880c20803cdf00d7448084080307104ff54800608008f5023f00800c08761e1000038801c0802c39004830804a080165500a3c48042080da1d000118803408009850041708024080d1ff00019880360da40c0024083648b0003e4802a0800f250cb520800e0819ba30003f4802e08000253d0608803c0a5e10007a0846ceb0001dc810e0197e001a208010210040ec8032b5f298004e08004fd09521c86d6080a45900d050800e674d1c009656d6e800641a60a0001e08006f700896480080846991000244803a0b00a000200800713003520801603d14c000208000bf68ff90800a08010fd01a58c801e081e6d9000120808a083acc90000848012068cb80062,
  0x8018d102aa64800a98bfc8003c4d3e20001a08026dd0b8c0480161a640000202779400010240720000e080125300356c80040829ba900015c80200816d3f00049c812406d3740006237228003e0805c8900364c804801e8ec00240800ae500212c807c8cd39c00300803d7300b9dc80ea0875b801b2080557901e4f485a40800fb3001c8c816448f62c0036d71e0800465987640008080031d2ab944803008004450a0a44800c08008bf62779480580801ead0018b4805c9266fc00460801c99003480801208002dd038a6c8086031750003a080009526bd9480020800b930039e8801608036e9072d5c803004dc6400fc08002a103540c80380259cc000462b56c0006269c100014027ad8010208006f100ffec8004a5ff2400660805387001a70800619ef2400304e20f4005c08027b906287c800adb4638003c08348710005a08020,
  0x2b1f8000a3713340006acc218001241d75c008408004090549fc8002bb74c8002408205b50001008028080125f003450802402f568000601a874001e032460004a8bbfc4001008000610800137159ce500800803c5b0075dc800c08066c502272c800c0aa674002a2820e800120800509066f2c8256359b9802480800fb32c37b88342970bdc0066363a58003a192f24000c0806785002634805a7804380020052ca8000a08013810040bc80c0928f440038080107300562c803c610db4003a0800eb7001fc8801e0800a7500309c8032080011512c8c880b408071cb0009408084080444b000a28805a082acad0002e480160892dc50000d8801e09ecbc900000c8074080144507e8fc804813f894005811d90c00cc080835d001794803e0803e65042260808a0804c73000d3c825001d33400ce35f1b005f8528720001808009ad09e9708002,
  0x66d68008008003d1286a18800c20aa000012236aa4001e08002412aa8a08028033450000e08019db0489ac804c0801675010fa481687ef84c00320b3ee8003cd0ba10001c081f9d90015a880ec0744200006080729b00fbcc8072081143d0003d081900800e71328e90831208002ef5455ec80aa131078000cc3f340014212212400120802eb103541880f60800293061adc819a080350905d9288048051ce800040802a130016e080123cc5640062614e28002a080114700430c800a080064d008b50806c019cf800bc0800481003c40800c080153720c038803c020ad0002a080529d0017bc802a5dd2f8001e191c54003a6c70f800240802e93005c10802c08818ab00003880884202b8044c142cd00130080195b004d7082d80800061108b00803a5a1cec00a4080b9b7000aac806a762c9000320946dc00ae02eeb0000c,
  0x802197002b1080160800eb101e26480269e7a88006a01a4fc00060c71b8001208011d7097b0c8012a0f5f000125098ec003e17e0d00076080037377d3cc8042884340002c160028007c08007e10590d0801408007cf00a79880060801d1b004d7480640644ac003c080cb3b00087c8108535c44000608003c7008460800c1e9a38002a0804c5500171c80a8080078d0fd8cc812e08029bf00186880580800dd522198882701883880512082f92d0000a4800a0b1f00000282b79400060801ba704547080d2080158f2389e4801608006230029a08014080112d01ee68804602c01c00020c2de8003603e48c0034c980c4004e0800469009cd8801e08003e505559c801a2d666800063ce72c0096080008908755080e808005d1023b80816e08005ab02202c81f802139c003e080015b031238819e19f93402b6bf823000304209f0000c,
  0x5aed0002408036070122b880140686e000908ddd00007e0804b49026c248006083b3b90004b880280556f8003808039dd00057880520803139058404803c081a3b90008f481a60800fe900167080e20807655019a64805a55e948007802398800300800e5700b5088014080119b2a34a08052080008908000ad01dcf500080a0b940096080074f069d008004080605301516880926157fc01b00800af12d21d4813005ef44015009fd4400c6034e4800360801f0107bf3c80245696dc00027a5490012a0802fc300291c80380801a230be0fc8018082c0c007c14982c00140676b40012040768003c08009fd00cf8080160800049080019105ff95003c02d9b400200802e5b00074c804e0802a6d007700805a30853c005a08029a70165c8827c080060d301ea080402390a000a20b2eb403382d7b94031811272c003601a930002e36225c0002,
  0xa5690010402e01801980804aef001a4880100801609000b888044798e90007e081208b000b5c811208006d90026d081c4080f5db001378807e03b3bc01c2080229d00903882ee05d50c0022085468b000108802c080bfad000d10801615237c00540801b3100084c802408052e500065480140682cc00286743dc0026080089b0025708004039ee8004202def40066030c78003c4750e0002c083c73d000248803c8d299000960ce534001c08001f3083244804e085a1f10000f080f008029ed03bb5080c6369e64000208004a3057260803a08005fb006834801e08c112f00003080f608005ad07b65482300824cd70002148172080011b0831008036080dd0f00041480384db6e40126038ae80016108eac00541000059035f7c803608012790085c88018054a08002608003130fd00c805e08001cd090a20802c080cca700026880de0a5ba402fa08002ab045c088064,
  0x82d9fd000ac4812008026d5028eec81ec08005290a797481fe4a9738017a07583c014409515cd00001c8076080038b35c9d08030080003b080010f04245100988201600030035480000ad40ae4004e0604b0006008007c388f35080244955e8005a7d7954000c08016692542bc8002080155f02e9a8804e08e0c8300004c804608007d3004710807e0196ec002a0e3580000e04ac8c01c008004d50442ec804406ba940004100003d6d2eacc00608008f500322880320a8674007008003b3088ee48002080073712740080be269334003c080562f0004448014080033d010b5c8682080025110c7a0806c07e858005408001c1073860802a080d2e900090c80240800209d1d954801e0800a610d1f888020111518003c18b1d0000c04964800421e81ec000a6ab8a000620800ae701f27c804c47f394002c083d45700038c800a081bf1300184880180801d950bab28806c,
  0x78e63400c008000970276b480b644c060004c198ca80024028bc0000808002d7d4bfd0800c0198c8000a0239f400180253bc012808593a100005c80780b485401120800e35136a7081080800dbd7a11e080ba3311dc002a0804dc90007088080080244100215880180804bbb000a48801c0801073239b50801206ba8400244743b4006e3f22e8000608111fb003c8c8064107e44002608015251027e881f8039688013e0803e7700b75c854014038c00ba08001eb00b018805208925b700008480120212a0004e0800b5d1b7e3c8066080004308000e39e0d190018091b2b500001880185f155800064d3f7c0008044474005a108418005802a648006e08055b7000fdc80342ec0ec002a0854601000240804208005090c9b9480c008001eb080024b02753500a22460480054081d5e500009080d80d2720001a04ae340072082243f000068804e,
  0x68079000a808049970008a082700800779cba00080500935e0001008007f70249c0801403011800060d8dcc0024080346d00175c8004081091b000ad480561ec8f0000408002dd05aa68801a08c6d43000014803012bf6c003c081807300040c810e01b46000340800db70016f8813e08078bf001f5c802008003c700698c801c0800151028d4c804208003fd006300827e08075eb00929c803a081cec7000c308104400a38005408323d70000e0805a08344c50000f4800617ba60008e0800dff00a464804408092a100544c802a02f3f80064080035b00cf6080c808082070027708192080040f03f16c80e20828df500025880e40ac86000180801acf002e50808a0801f4900c684803608020470017d0801ac4ef64005e08002c500af8081701874e0043808024df0014b080060c6d3c00963301d80006080d08500013c80180cba00d0000048010b09004006008492d30000b48090080d9f10001448018,
  0x8004a30081d0803408048a1003918801867d62800540820c93000ab080066a977c004a08b550004c0800fbb2ab4d8801e08027e30011648006081117900417080781023c00012080064d3b2aac80b40849add000324801e080fcfb0003a88048b2f7580032a36cb400180802d9d0198dc801008004cf005afc800608002b30424c8801408000670db38080780803127001270800a029f0400d20c3d9800e40800acf02007080240804e19007db880060800445009d44800803061c024403f0b4031a7982b000642adf08006208007cf43c1b48064086be5100012c80145f152c001208022b7001d50800c0803a2b0024b880b85eb7c80042c080dc00022c12c0001c2bc6680054034920001444c408006c080006b080009d0828a10030080034757da00801cb1d5a8007e43197c0054086a96f000084823608326a5000298800408006230245d0c072080958900d26c804e,
  0x800eb12c5f5c8062080abd300bd38800c1f490000520800829063414802408900d90000b480369907980038100022d06a018807208bb09f0000ac80240808243002774800c08046c9000ea4807e021f58002208005ad0f024c808005880400b22ff13006740bc9a8000a0800be179fe3c800e08043250256788076080048b00633c8050082a90b000a7c8076080058100fb40803e0c1a919000004803a03b5b0004a07c8c400100802737002634804e01f980000c1b92e800180819a270002b880061bcf240078122514002a080015b08001cf0b75b900080805323014708810c08002dd184140800c0805ad3003138800c034d10006208002f511123c8036080298f00f1a0801281709400300323fc012a08017b300628880f2080065503bd94844409816e700001c82b209ac4800a276f22c006a0376e000140800137080071f00d959004608001e701557c801e08040250096f0800c0396d80014,
  0x865d890000b4802a080684d0046f88006080014b0800161011875002a30bad800306252a8001402c810004004881000120808f3f00155480ea874e18002c097df9d00002080248bead800b21b078c0062c4de70001c3e524804e20805c6f002b7c824a24e9a0001808002876c6b7080481393e0003208001b1080044f008b25014808078dd000f9c800223a398002208024290017c48008c922e40070081d0710017dc800e0800be1274b58802a0817fcb0010048046056b0800440810339000e3080180800be9002a40805a08005110037c4801e13d590000c39ed680094a77f90005a230004001e13b120002408005db42bec880201e00280108080115f03f448812a08008bf178c2c82a80819edf00190c81fc0808c0b00173480fc080139311429481140800a39012b94800e062150001c019a28009e157f3c005a0805e0d003c3880be0800ce501a40c8018,
  0x88d05b0000248012080016700c9a880080be8980012596f5c004208020e700c430807808212b30014c0804e08009d900ec74822e48f50800780800751003908800a08008e9001f2c8084a307c40122080152905861883ea0805f3300ce8480760800fad1dbff8804e2200ec004ea1a300010a08adb3700002c8042080032b0ee5e88070a1f6880038080568f0008188052080009546d0ac800e08420fb000058800408000599c3ff0803671d0840012080095f0065408036046d940018c70464006672bc5800a4080110b1dc030803c080075513d528808208022390013a4803c2afd740074026ee4005a01a1800444080c40100036883a201da2c00a808b275d000014801e08002d70163788022031ecc0096a47378006e10000177c19d4802208002bd01cd888096080031302138480200806a3700aec48016080060705160080127ce1ec001881b34c00442237cc001c,
  0x8002950065948012268ae800600800269008fb880ec0840ac30003d0801c0812cf7003dc8801208001070bda748012246c30002050393000700802da9000d508092049dfc03045eec3c020603bf7801925832d400040361d40018080078b0c467480920810523000a5880580804bf101ea088092022c3c000a0808a85000ab0801a36e0a4002e02760000c22430940012080041900f8f8806c080025112fe80801c0800aab20b4b8802a0802669016d64802c0800f310084ac807e080251301c2a080ca0800dd5701874807a88fd78020e080d1c3000474801e0c2c4000440b5e25300000880180810a110012b8802a0810e1d00014c802418e804015c080ed370010e4802859316c0042310020003608015c52c91b4807208010e71b01b0803c050dd801e6089ab970000e4825818857400064699b0008c029128004e02d97c0094081b253000c6c8054,
  0x8045bb000574800c3941e400460800fa700d54880301c64b8000c080002508001b1376fe10078081fd6b0000f080cc0b3598007e080269f0331bc807808001a3026dcc80120f6948002c2830300028089800b000060807e065ba400140e002c0010054b1c0024080003b080003d12816d000e080ea71000418804008002e798a708801a04364c00280802c7700129c80420a4010007808d180002a080006103f4ec80205b34ec00b4cab6dc01e41d7bac00a4151c3400fc08152c900043484204d4af40028080b11d002184800807bb3c00360807c3100e2f08042da0e6400820800f1700c01880600800233007ea8804208006cd00470480140800b51006b6c808208006a30078788012080004311f19c80862ddfd8008808032b3005dd8801804def800260ccd94002a08009eb47c6488016080035b00453c80360802065000ed0803c2ad5d8015e10000957c097c8088,
  0x312a800740800bcf0014608066080247900d28c808e0801c27019158801a0817d11000c5c80280819b3500036c802a01de20004a08015f70017cc803604fae001440828045000278824c0314c000180d96f0009c0acbe80216083155300034c80b208084f10002b8802a0289bc00140801639007354807c080021d03cc0c80248553fc008608002c500df008060080bce1000bc080c408008530dbc188054180001327675080b40277f8000608183bb001af4804e0fea0000501e0760007008005f31d8080802009afc0001006942000600800293040260803820aad000b4100008303e2888064080001f32c1c080540800a49002e98805a08009e372bf3480060802ddf00f3488036089fc0d0000248030080139f00cb6480203c139400a817fdd4015c0803cdd002ecc8276080033d08007ed0057f9001c08006c54685a080cc084afcb0000488030081edd500007880d4080019994c580802e080028d00f00c8014,
  0xbf35d803ae08008dd0cadec8070084ad0500044480180801223002b7480020800161080062f01c4f9001c575b800006080153d002394801a0562c0000a08003b90ec07c803c08005990033cc8152359570000c1dc108000406fe7000080803e29000620800c0800fd902c978805408009554c62e080280790b00048080017b420cc080de44696400c608780c700007882a008002339ee66880560800b5d02872c802a049e58005a01d54c00580800d21001e2480020801bc50086b080640811a79000348803e0803ebf016afc8016080015d0142e08030045480004e02538c00020805f7b00aca080b40800b150017688052186cfc037a0803b8100b060813002a780000c080085900dbd8804a080120d0014248006040da8002a0810399004abc800a295920004e080013db5b7ec80c28b444000588030d0011a080008908001d3025495015c0806b0f00033c802408095b700d1f480b60800ab5191bd08034,
  0x80257300093c8008084776d000034800c08002870b66cc8012143810000608533bf00004c8132080300d02df808018086ef09000070802a08009d90079f4801e0319c00058060930000e080485500113c8156246568009408001fd0121208038106610002408009ad1cf4c8801c0bfdf0003008026810271508008080a2430001c0804c080026b0336188032080beb10014e48006050e880034080b6390006308326081e0a900160c840c080009508001a51d8e6d00aa54e4c8007e1886fc001c02cdfc00a20e60a0001408021c1076688808a137a4400ba911f30004c1e7a58005408c79000060811d0d0002948002153aa0006602e3040010080881900074480660822c750000d88030081d4ad0006188012046a4c00240818d7300024c800608000ef14aa50808cce1aa8035a0203fc00100198b400560fd6880070081ee170000a8803814ad8800c0,
  0xaf8404003608097cd0041208304080017500b718807e08181c0080892d9c01060800b515a3930802c0806485000508804216f24c005a080152b0116c080700800b2306696080c81c9bb000584628a00126519ef400e0300efc000443242c00620804445034fa88058080ea85000138801a08008e902af2c8040b89b0c012e083655900039884b41619a0002408001391a40788012026a54004208001a300c09080240802d1d017ef88096c680f4000e0801c990021a0801022998000aa77581c002a0d2098000c022f40000602a5bc002abfa8e0002a0802fed00b43480060370000036a50fd4003c08014e70086448024bdb35c00ca0800d85029c408102081196f00012c801821a6bc00147d816c0040068694020a41e0b003f0080863f0005d080aa0800a75008104816c080100f012bf4804808016c3002a54803c,
  0x8010bb0030888064021f00000666c24c000e08286e1000238800a08000e905ba6482f002ec3402a608009250058b880040801e95072b70800c08147050020b8800e08057610004ac80400801073000dec802008637cd0000ec800408005273f89f480867bd348002e08065c50039cc800606b8e000300258c0007e0801f970b88fc80b608808c3000028806608282050004dc800cbdc5bc005e08202070000a88042080227503b58c801e0801e4f0168d8807e0854c610000b480ccb08e9c004220ac60007202918400780800d8d025c8c800608006b90339008050d02320000cdb2c1800825aedb4005c0800655002bf4808808075a10005dc807a4a66d800100801763034ae880e008001fd024988801c0dfc50002c080348b02b6e8804c053e80003e048b8c0016082f24500013881aa0877b490000b480b42efaf400aa0c3488000c0800dd5001f708028035fa0010a,
  0x31d454007808022ed0044ac808a0800295926be080ceb0801c013c03672c001ec53af0006c0801f51001de8824e080607900047c80ea08007eb01c528804e88f07c0018019aec00100800e6b0e71bc806c0661ec007e08006a3058d28801a080096b27421480545da48c0040100008306e09480602c40e4001a080055d449828800c080bf5d000fe082ec4877b8017c08056ad0005f0800c081c7cf00036880460263340008032adc00040817add0011048042d953f0002c2e848800f40800eed41b41080060801d410c0e9480aa0801c27031af080720802fab005bac827a133f38011008005950b7ad8802831ed380056080f2650003ac80220804d0f013d888024080047f2f5cb0804e02184c003c1e29ac004a080002f0864c8801c64695000020a09f400a6083a7e3000540801e1f9b84005c0800223080033b01a98d00720635f8024c080189b0017908204,
  0x83f92f00003c813884887400060800c07001980800e122fe4001640b858006c0851269000060809e838f4c00ae47d758026204020c006c08004550052a4827e1e91f002700801d7d034150809008143270021d080100810a41000210805008de1810000708042080b855000adc800402f4fc001829f30400200800191080036d01c78d000c1f7f8c001e15e2a0004c0834e1f0001c8803208018e50022e480482df8d400820800df30125708066020fac000608027c5002f28801a0800755008b0480360800d790149c8804c2fe080003808001bb33941080c025561000280800065080032b0276c100a208041150022a4801a0928a9d000028804e0810f610018ac80a2080044903cde88174082a2cf00070080280800049048ab080120802cb701782c80a8080028d00a2cc80601d95740072080169700109880360832bd90000fc805a080007f035f28803207dfe40012099d9000340800ad90046388012,
  0x8056d50002e08106039804001a5cf9e000d219cabc00a20800cbb00227883947c4cd0000208002bd03cdac81c615294002d6080357d0257c4806801cc8400100916e9700003c80542aab240044100001da0042c8048087c075000034804003a2240024080279d01a81480620800527021ad88084838a90002e08005f3262cbc803203ead0001204c36c00220802a13006408808c0804f91004f90800c32261800420bfeb4001c08002831a3db4801a09d3ba50000088078d6ed58003008da70b000058809408017d504cef0801408018df03e2d8848008b74801ec080089b002ff081800827900004c3712800569d5f2c001008006850026f480060807039008070802a080037302481c80c608011ef04911080c8035d400052c8d24c005a080189d091cc8806c08010a301a1308002223de4006c08000e90231a4805a0801069170c0080048ce4b8007e,
  0x8011fb126dc885d0080009d0a7aa8802c0810a750013d08418036c6000260800067064a8c800c08012470046948006081ca470002f0800a08000c7a31ae4800c08a6a6f00003c80900c630c000e0698a8001004cde8001e0800b5d00ed9c8018706134000208003df0048588084ad9690001268cf54002a08001af068158801e11c6d4003429a3b40072080007f340dd084f808001d308003a901338100200809e53000440800c08000f108001e7134ff9001c111150022e0801505000fb48288cd2f24002c02c5cc000608004a32564e0802e4405ec00120800083021120801411423800101073e8000e082467f0003a4807e6ad8c000660814def0017d480041303a4009e5e7050001208024af005294801808003a908009e30040cd00405ac1ec01400801381066f04804009f228d00000c8032080139f00cb188052c13d0400503617cc0036080d62d0017c880340800283046aa08020,
  0x440cdc00305278ec005a2a12a80002337fac005e08006bba6ba988012080e5a3004b9c8042080003d3ef6108002049124005a080010d08001d301d219005808007271426c8803c0812db500021081c24cc10400b00cec4400420801f750da7c8803c08002ef9d14d0803c0813c0f0003e8805420eb100208042fc004b86277f00010552ed0007e051444001a0800241019780801272e84c00220522a800200e4158005e0802285007c448036093804d000030800c0800305084948802c080010d01f1c0805e0800a853a98e4807a0801b9107a1d0804e0fc0d4000c01ced4005e08002c5268da0800c065bf8005c06067000a6080019903939c803608000b50e2c68806c163140005408059d10006d8803027286800021806d4001e071ff800280800755003c4880440806949000260802801bf9000620802db5001cfc802a0810817001bc88118,
  0x8531df0000d8801408005150381b0802838dcc0003c094ed8003808002872f354880060801d5300079c8036080157f264f20804c0802231000fa8804e02a3e400147612640064083ca57000204803008003e512eea481a608009551fd7b0806608068ff00068c800a0f63f000900ff930004208017f30010d4800e1846900004085fe21000228803e534dc40112080038b7c2e88800208001a5102fd4808e08002dd31ef188030086ea950000788012236cdc001808000b308006a3014a5500128b13700066080009508001cd04fb6d0030080020b04c374803e08001b72a93988190ca4a480098081a8a300009881c80b0158024c0804fa500151080d20801ebb05d29c8004080041905bbcc80aa08033a1004690822801e9a0001c2f23980024080a5df001320802a080055708ff34805a01f6f800180801e89006eb8801a0805ac0016080049302d858800812d10800121b3c34000a01aa00002a,
  0x800119401480801c08082bd000c7880061407cc0024a906d4006205033001e60e41cc00221070a0000c080006714c8388006c10df4006c1914cc0038080029300d58c8064080112d0a61c48030080be8b0022d4807a0805c470007e8802e2642c407260802851001d1080862242ac001cd7ee3c000cc401f400140801ab901293480300840faf00004c80100800f59004cd4802062e2ec001e0800ec301da10801808005e7275e40800a07b63c002c080243d06d0fc802a080031d56d380802208020e702df8480960800209056df0804a08033d30101fc802a2199b8000a080006102b5fc805a0809fdf0005a080cc080110b00814880f00800a611690c8804202b41c00200800e5d00e57c8096a0a7b8034e0800d3f01bacc837e155c6000100800dd3013d408002080398b01c0ac804008000b308001fd01f1c5003c0800f31005dcc80420800191029040801e080048b0f030c800c03b004005a,
  0xeb994002a03789801fe08036d1024c34808a0433d8005409455001de080175d001c5c8084103c74002408001c112408c80420414c0001a78fdac007c0802a9704baec80e40803e7700101480120800c0701bfa8801e08005ab005f64808608004e102426080a608000c108000e302a955020a080ab11000480801208006b9003084806824bbe400060800607007580806c085526b0000388046cbd6b401a40af524002a080151f003480812204d684001c0803bd10009e48032020ea000100801fb5000d808032b028bc006c8bdadc0012080008b3012e080ca08032c900180c8182080b28100081885c2080089b003b04806e9f50a80048741d8800060800dd37dba2c808e6cb730003208002ef0cf8a480342e9df400424b6360006808007f7006cd0801e0803cd100f304802808005db514e3c801408016a90074bc802e08030cb07e54080b402497800120800083080013d424fed001a,
  0xe3fe0007c52072801fa86ef2400180808041000964802e1184280006bcaec4000668f3d000860859b5d00004c80420800083080010f045101003a08565c0038080044500bda4803a412728006208007f701b54480ae28653801360804b77002664834809e76c001a08034a50004d88058024b88006e039b7400061a4340004e0c85e400340802b3100662480300802c57008094805608027b9000e3081c6080148d00750c82f6030ef800120f6df4000a90e100001a0800139029bac800608049d3001f40800a086b2c300003c805c080f0f7000cf4802806fb6400380f8b0c000c02ebbc00400800de51012d480549b4d7400740800509049c7c808a0d4b78004c442560003e0807b170001f48270b8c9340088275e5c006208000df080014b0189510100080867500bf708042c97854007a080481d011a98811e02dd8c0050,
  0x802e1f005f4c803c422394000e1aefa800340810ae9000a50806c0837769000588815601ab44003c91053c0050027a24002808bbb4000808013370014cc8016080035f7b53b8804a0ed494006c14a0a400100294840006c07d1001320800565d48dac802c1a4b3c007e0809ce9008c7880120806f65001a8c802a0d8e00010c4827a8041032a9c803e408008e90518008024081a0e10001b880162989bc003014ebb400300801c8100a8cc8024080927500bd3c801a0800d4f05b810800a0e2dc400d20824de10000788044089950007e09e0cc000a05d30000560815e1b000104800a08006fb1728c0800870e01000042c5368003c3400b00002080201d0008ec804e3bd230002e01d97c005a08000c10f3000800c0802f4d01d8f88026080006108000c5bbb285007c1d2e0c005c08010790036d480ee08003c701cb9083f8,
  0x2103a001620801b910115c4801c046e24006c0800239014bbc80960801f490021608020047ea000040eb4b80008040c78004808018f503483881801f1f78002208027c5056d3c80740803dcf0087ac80fa2347f80054493290002613d74c05d45ffa2400500800b65061804802e0800713042a80800c6c7488000c0801a110018f080020804a87003254803a389a18002a08004ff057a2c800608082b5000258801805bc380008047998003c0800e175e44408094714cd8005c080010d016720802a0801d7b000c1480123a5a58001c08002f501c89080c60803a79036324823c0801c3d00e27c8078082f507000334806408005810a512c80140293ec000c36c044002a081d8b50002e0816c1148e8003c3dedb0000c08012df0cbd18804a07b06400646c4344055a034ce8001808089f50086088070080004309e59880140802e6f00c0d08022,
  0x8024af010fc0801c080caed000d6880440802b31006b8080d209430bd000014801c080e219000cfc801a080abc500031080060800ae5086e348058071a6c000e08000b3083d98800a9a053c002408008050093548002226d48001c02010000380651b0001253498c0024080032910538c802a080003b080044507a1710108229040004e08004c1081adc806c0867cbd000104800c080060d0355e480ac57e75400aa0811f510007d8823e080004f0b2c2c810a5cb288007e080df2b00170c812c080429d003d5481b6029e58022014c59800480801a8701d8c880080819cb50001e88016080059508a36c810a08000ef073f7880166840e4003008002a500bc34803006bf4c002402a5f400621667e0004c0808f230007688126080096b04355481e21196c8004007de680074339b30000a029c7c007208018ad0390488002080235102029c802a080410b001dc080ac0474a800a4,
  0x80001318f000806c0815221000e88804e01f04401aa080beb50022f882f4d27ad002ee080008304ebc481920360f00038080012500cbe0800c132ab8001e0800095080010f02308d002208024051230a880440824d7b000ac080c00802c770499c0803002ebe0000a08000f101a58c806208371e70000c8800c08019ed165af080580800b2d1eb040800808011832e81d0804c093094b00001880260812b690000c4801c100003b06d344800c04526400020c36280036375f4c00400806dc3009234801a06da780006080c547001a14801e080065329f150801e6dbae40054052fb40060082c0ef000b84806ab521380414080017b51471082520802b330012cc82280800283029f7c80020800ed53928d8808ed39854006e08077d50007008004080279d000978800c08363250005a0803208014d505c9cc802a96cce80048196eb800060fc88c00d2080096b53eb988018103b98000608d70c0036,
  0x80005906a3bc800e080026529ae088094080000d08001cf8d64e1002a080098f04e0b48008d6c8c400760866559000030800c080080501d9e8802c3645e000780aff70004c089fc550000788002081db0700028c800a0d3c8000380f0ef0002a09390e500001480160ecdf000021d0a14005a08433c70001d880ea0875c2f0000c4800a100dd00054080078b02620880240d530004be0800b894f3b7c85820227800024080018d97f4088042080074b01619c800a0800757021d208006080002fa799dc800c07514400064f6350000c01b28800181a6fe80038080013700c3c8801208002d708006f10060ad002a43f940001808009f5003950804cad59f800260801a3f00316c801e081562500011080480800133014d208004080349d002988805a0805ec0024094b9c001209feb800ae0800fd9008334807a080026b016bb880ba0803055002a44803602862800a606dc2c00de,
  0x92791c000a080002508000ef06e73101085237400006080035908003e500fd5d004a15056000ee0ba00c014c51fb24021a08027b9001d58800c690ae000080df730001008f691100003080b00807d750005b0802e0800101073e9c802cdc04d400400801ff30d577480020802c39005758803608003970307cc80e2837f48027e384c14026406519400780800cf70083cc81300eae64001884b15400ce080133700201880540e46200028151650000608004d5189504800608043370008e8809e311e3c000a08002e3008a188126088665900009c80120828d8d000078801e9c9fb4003e588d0000060800419030c7480100804cfd0007d4801808002c53b22b4809208004094a188080400800f95074d00801a08011d100284c801e1e6410004c080670301e52880447a86d00196080082302648480920800dfd0251208688027810005c0746980088080e9510001688012,
  0x800445a447c0806a08000e50423548036237d800068d53d90001e0801fd3003bb480100835f83000684804208016a9222a50802620375c0058080425b0050dc809e0806ddb0018688100080017b02f4d8800808004c7027988801c0801b4f0b9730808c475e280432155bfc0072080e6ab0003d08060178e100258080013308003d701f781004008045ef00090080780800335120d50801e0cfa2c002420f8d40008080bb910076c4803a04c338003c08014b1070350805a080010d10c674802a08000df03a1b88038371ac80054099650003408012fd03e208805a080c75700023480561321a8010208818a50000f480280800955003bf4805403ff3c001e4adcf0008415ec88036e08006410b89e4806068d5cc00100801655001fd4800e0803ab7000770804c08001a5093c1880360846f610001bc803e080c2a7002b70800a08003cb010c5c80120803ec90155888006072bf4003c3106a40038,
  0x3304c801a6080004904790c832a08016eb04ede883781f0298003408000e9045e4080c89847f0001c130128002c715ea000a608003a93be14c80300807d3b00126c802413269c000608108ad0001e0801408001af0191188052080850d0008dc802a080013902808080720801aad0ef1cc804a08000e3349d9880420679f4001e08004555dc8c8805e7cfc7400560809bc50008e0802e3d0884000608001bb04f8a8800c08030df002fa080249290e8000cb90a00000e0ba62c001c0801693009a148024075eac001408006fb118324808e201de000480800a63009810803009e43000b4432c18004a08007f71b0aac81840817df1000dec8062083938f0005c880a010b918006c0811e5d0004508768080024108003a1030d810036029a9c00020800115080028d01f131000c09dd6b3000008800c08148310000e08006322a6c004e049a68001e04e9040016924ff00008,
  0x81a8090000c8805e080bf4d00876c814a08091db00226880f81df828002803e9280030080041b080045d00c919001e080a76b005d0c804e0338a0000c1f7fe8014a0800377006a2c80b6080026b0179788010080006d136f0880c001f7e800682c1e1800360800a810028cc80480800de746e04c8018081417d003adc8004093c54004808002ef0688bc80c22cd0500046080b327002b14802c30bf3c023e08093b500291083a49943d8003c0806db1011150804208051f50007e480400a52a0d00000c803c01b09c01fa11fe40003a08006ad0102e4801e08016bd288450804a0803bcb007d5c802a6a280800f408007eb0048c0808601abac00c40820bf10003cc800c019adc000208003a105fb108030067bb00052080403f0103bc8012080004908000e3047fb900c03ef2680074080025f01730080060803347024fc4804c09dddc00140224d4003605c128001e093decd000034806a,
  0xdfee400aa08017f3034ee080b40801a7b00e2b8803408016af00e310804876164001140800dff0034088084391050001a01b86c000a04fab8002c080055103ab508192070edc004202c21800280800665014a78800e080a0bd001e4480d00b2a9400020801a350de5d8804202e1bc000c10eac4001008009fd666c24803e538400001c08001c9043c68805a081c303000edc800e08004fd046018802a0231ec006a080091d00e1f0809e15b2540084b7e74c003a021738027208004ff16d9b4809a0806c2900150081c40734380496080055d087d44800809012400060896b350000b0801e0ec63c002205a3f000f05a9db0001e08000672f742c8038211dfc00180807a4b000eb4801c080094d003354803c01c674001208099bf0011a08042b46204000e08009230c7480801811d130001e0b9ef2f0000048300080010136a63c8096,
  0x809b450041a8800408007cf0055e0801a03e0cc003a080083f0184c8807e0581dc005008010bb04dcfc800608008bf002950802808007cd01494080600800b8905f280803004b8a000541e2928002408004eb135d508084080013305a2588032080084103cbcc805ad5b150001608016f900e6ac801e2ee01800ba081da95000114803208014b707c2b0801085a730003c080009d0c445880321d4b84019854397402920801e89035e8080e0080398b0013c0802808005292dd1d0805a7393ec000e084d15f0002e0807008000ad08001e702814101863bbe9c015203385001120805f0900414c816a08010af019d7880060801ae3000b54802a2f3998006a0643ec00d26b574000680a0d97f000010801002ac30005481250800140c0e80005a021bbc00340800821022794800e17889800fc08001012ea9f082ca044e6401300800ed103eb8c81440806d7f0020dc8030,
  0x5e500000885b5b000a0080ba53000870801eab2f3400c2ce26f00028124320009219021c00ae2f1aa00046080228500bebc80120565500096080055101220480f0079044004408176a70004c4800c0800a21002f9c805a02dc500034261138000608000a7085aac80720800209286e488044080172701c510800a0802c9f000d74801a080356f00092882ca08001fd0214b48238080029310692c833208002bd00f6808040080167526490080080801f7b01a630801804d140001c0b54b800266103b40022080d513004518802c0800bb901c460800408001257fed08803808095e30003688048026908001c61f0200060080d5df00036080964dc454003c0a6d94004208007ed05db8880e00805e49000ce8802e08013bb007314806e0817dfb00028080040812b990001988050059ed800f00800685a8d3a88148080e7050051a88260080015d00d408830602a52c005a,
  0x194f04013e08003591985408044080128f124e688054080159b0035f08018093eaa30000208090081de550019c081ec70d1980094085d86500024081b86dd290001608000e308001b718dfd500140c2a09d000004800408004e100479480020dd810001c027228003e043e2c00ac0832e31000054802601bd7800d608001994d9e4481dc27381401ea040ce000200900e00060237d600052080358f06983480983cce14001008e7b77000054801e08024a1010d7080660800fe90ca65c800e08001e7123ad88190083b77f0000a880627326a40058093b34000e11fb18002219b7bc002a5f7300001e08047170005dc80a808010030242f48104081c40f000c2c8036032b000064080009501b168805c0ce48000ba08010b10049fc81560f4ee0000a080085301bc3c801408002c512b01480280800c7701fdf481460800c6d339e0884fc08098fb005c70804a080078d221a74805e,
  0x802113028320805034e6800034055a5800f808000b303e96880f008001c905f078809608001cfcacfc4841a0284380106046d4c003c0215dc0020026fcc00180800a75013c6c80061227b8003002a3980024069f4000701924e000d2082315300012c80260810f7b0017508064080217d000948801808002510b9058805a080116f007d1c80420801069001d4080780801e01016c5081800285300012080004308000bf65070d008608029d70284e0802e5ff0dc0008080cad900239c802a08001f30c562080a2021ab4001c4d88fc03d20800fa1023340815608001c9162024827808054d1001b7c801ebf89780006082011d0003a480544332c4001287aff000040233b800427aaef4000e05c578008208006070495b48006080a535009588805008a98d30000c8805408069bb00851080e2081ad050004748018595c8c001e08006a100f120808a4ead4c0048,
  0xc789df00000480241842c4000a0800d85094ce080424196dc002a081be5d00181880080800335080049d007329001e6865dc00540326d401000800dbd0013ec808c38316400f008f7c69000014801c0bdb4c00249ff7740030080429100450c800c0d0bcc000808018b3010844806a08018d7000d80801a1ab8ac00964819a004fe08021d7073c4c813e08022850320788034612cc0006010f080002c050e4800de080015b37748c81020800b110984288030b17178009408016ed0264608054090eb8005008039cd01ac08805802389800180800eb727a5788024032cd000845077c800260801a4d21003480040ee0ec00120801bd70046b080060806c6700e094800e080013d048838801c080037100ed30805a063aec002c051cbc004e03be58001002860800c008028d500bce8810e0800a7b059484800e593770004008045f70118b08138,
  0x46e04002e082ebb5000060801e0800e3b00a254803805602c00406a42140044080366b037b9480b208004090172c880b6166acc0046080300103bf70818e02312c0004251604002c02785c00700800751003804808608047bf001d488078080210d018608803008000670385a8806008131cb0004488070436ae8000c08009850a7520802a080b17f00c1a480b408728d70000fc840a08006fb01be5080527b465c002a080438d054168801e08030c701326c801a08015490ec8188066080d52300411480dc0812040032100006d2033c080460801b830023dc805a06f1800008080094f03523080cc0b5df8008208080d700b4fc812803dab400060b70b7d000008803011f3d8004211eed400820800a9f019bf0800cc53898001249e30c00fe184bf800a80805aa3004bc88034080229d015f60803c080175d060e5880f61d769c0356d186d0027408011d1013a888116,
  0x97ab8001e13d97c04760801a170177d080ca654594007406d6dc00a2d09bd0019c0f4488002c080015d01b5e080c425516800360801d35002d8480f620f7c00008080039701c6d0804884a420003a09eba4001e01f710001a080b309002a648028080de3b0002f4802c0804d3303670c802e90b3b800060976ec001a0ff488002a080045501de2480645ce0140258216624039e18935000100801a4d02457080063c40ec004a1412b0004007b0f0000219bb44003c08000fb0be2bc804e080df4b0004a88010080052700c1388050080044309da1880244d61b00048080065b01cd808046080101f0078e481fa088100005403a6b800f00800a8500d658810c08003df647760800e08011451fbf14805e08950990000a8802c361a30006a05f5d4000219fe38001e081345d000fdc80040804459001e24802c,
  0x940e40084096cac003c0800e5746f19c800a02ebc0005a08003f101c4348024080047f013c2c806608008ef04ca88807e1f57a4001808010a500b094803c0b1f2400bc0800bcf2908c480400800bb94fc62c805007dc5c000a0801acf1849388092762244012698f278004c034260000e0ec9bc0022080006d048b4080722c8914003c03969c003c076fa40410080556f00129482bc02202c008c1216940010457c4400140804021002ca48046b716f800d808045410158588068080068502f2588004080051700876080380800c89215bd080240803037000968801e080413b0007b480102ce5fc000cd6d874002a08081af010aa0800e0802a1d00070c8070bda8e4001214ff4000060d75d4008001c594003a0c51c000c80801459002030807c0801b91000e28802c021e60000c04d4b80036af6e4c00e2,
  0xb8d6c01900c68f4000c024f6c0084bb73ac000802fad400283470f4002a1a2a2800083ab9580058082c1fb0009d8802c0805cd1000a70803c25c4080006065144003a08004bd01c96880c2081fd270013fc801e0816e80046af7e8c00200800c2f01c2a4809a08000ef00ec888408080024100796880ea1242b4013e13cf3802d60807cdb004b6c8006080019901a880c03208fe4c004e0b528000240a0d25f00000880160800f3110f02c8096179760002008004430054e0800c09bc7800067bfd540052080064d2a10f880080801f0f01a3388004c2ae400056080011b8216e480b81053b4001a08008150034d0803c0800a1f018e48804e0323cc000a08039e5006738801408012bf06a1e0800c08027b902b688844ea1a8f40236077900010e2b6924001608001154ea9088002080004908002dd06505d00acd389540044,
  0x5da04038e080e053003d20800608002f904971c80aa3ff640000ad57b6c026608008bf001b2080660800d6902077480cc085448500002c8150,
]

theorem S0 : RSFrame.seg 52065459000000 52065459998306 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104011455154000451450451500451410501051555451445414451544114455054555414515415450555455511455115555550545555114415114551455550511454555555510051551555555115455041411555555155450415415150515555511441555451555555454015455504514514554451451551555554555145515151155555514455555114555555511555554551555514511554555154555555514515554515551554555555555515554515554555545515554555555554554515555515551550455554515555514555551555555515555545515555554555504515555515551515555555555555555555455515555455515555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065458991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065459000000 52065460000000 52065459998306 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104011455154000451450451500451410501051555451445414451544114455054555414515415450555455511455115555550545555114415114551455550511454555555510051551555555115455041411555555155450415415150515555511441555451555555454015455504514514554451451551555554555145515151155555514455555114555555511555554551555514511554555154555555514515554515551554555555555515554515554555545515554555555554554515555515551550455554515555514555551555555515555545515555554555504515555515551515555555555555555555455515555455515555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065459 * 1000000 ≤ n → n < 52065460 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065459000000 52065458991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065459 <= b) (hhi : b < 52065460) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065459 52065460 RSData.cov b hb hlo hhi
