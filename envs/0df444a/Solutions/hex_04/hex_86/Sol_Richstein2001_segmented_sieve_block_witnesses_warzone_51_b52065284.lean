-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065284
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:22.082848+00:00
-- url     : https://prove2.me/submissions/339048d5-20cb-41c4-aa3c-327ff1e960bb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065284. Every even n in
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
  0x8000bf1d2e54804e08004ff2d958880a8080028d49606880780801613000c78800608054f700737480243577bc000e04c07800360906ec003c084064001601c9f8000e1a1484000a080155f2e4fe880440806dcf001ba08006baf32c0006031a980078048308002e0528b4001e080003d22d9408054080035b04c788803808011d702a5a8803408003fd2b794081e826a4d0024c0e907803f604d5ac002801e93c000208010b10eacc8801c6c1860003c168048006e0806a8d0002a48016d3d520007408003f50086d8805202837400aaa4bc00001608024af00153c803c02f06400566975d000160800eed03c18c802a0817d110004508062ace424001008011fb1a3244800c080023315d4ac802c022ce4002e1303800080025280001808008ad7da9d0801013c5f0001e0800bb904adcc805a0805b1f0237c09624,
  0x81842b0006a8803808017f503dfb88072080135700ca84805a0803701013d60801e2c9f6c004e4e1a08000a0800a8b00ff54800c080bd6100024c805408023b102d57c802a7beb20000c02cf2800060809a4f0007ec800c080004f08002bd02d7bd005c080386505e50481ec0d548400e24a0f1000263d7894005e08328a500019880b008003c789a08880960800abd00918482dc0801faf00132482ac080e22b000b3c8028023ed40038080c4bb00242c800a0800d4f03dc98802a35385c00060978265000018807e085adcd000084801a01ec5800040800a393f0a80809001e12000143f9b3800160801ad7011d3c802a0c13c800ec42ae200088080072707623081c8080006d1da9c0806201e3a40004297414001e5be3a8007409e24050000108034080004308000c1042109000e084384d00037c803c08000e906812c805408024b50efdc4800a0916c801ee05f0440408381434001c,
  0x8001af8cb1348014080187703844c808a027b6802140855f2b00006082c4080a4c3003fd880420800dfd00d014801a08cfe00006080356500dc3c803c080e419000c94805e0800a6108226080325369ec005e151a40002a080007f080010135ac3d006c7c71240042235b30011c0519e8028e4d21fc004e8edaa0005a094f4b900001480280805eaf00d85480b408002d7103a4c800c69e36400560801e17000f1080fc03a0e8000c0abaa0008a0807bef005bcc801c7fb384000208000830b86f0803608009c70018448022080285b0da9a0802408003df015d08801a08002f93e45a480340286d4016408007cf00eb1c8276090c0800520e3454001204f6800036097a2cb00000c80d810272c005408029e30035f480420811b63001998803e032f3c001c080bef9000534800c0807a2d000a1480360ca500006208072c70017cc8322081761d001d5881322c766c0036,
  0x80189b000b8880321c525c001c08012df00cc6c804816b18c00081e712c004e0800a630062208028080f9770000f0804ab8c91c036c0801a7b00143c805858205401da080025f223b0080380800eb104e550807e08000b3103ab4804035e71c00383f4b7400060802113000d4880480b36ef300000880c0085e51d000038810c082c4bf0001b080fc08accd5000048809608011f5003924801a0800a81006ec880041c4910000e1d5594004c080037318882c803805e22c001805a1dc00582a456c007e369030004252d1e400ba0801e2f041c5882fa0800095017ae48014238eec004808177df000d948036083bf7b00010084f685052400543924cc00020830383000418804208006a10c9a5480160801273001c6880144a1a30009425a14800320434cc003a080d9f7001e9080ec05ebb800180874c870000888004080e0b9001f8080ba09f78b500000c8024,
  0x3648b001420800355008a84808608001fdb39440801c05ffe8004e084cc9100012c81bc088a3d900006c80da08b72cf000040801e0808c1d0014848012056fe0002a08023c904ba24802e37c590005c08022f70bd8f880760803ae10127ec80142bdd7c001e0850dd10000388006080348101573c800a08006df04bbe8803c0800805179a90801a1e9574004008000e90182ac8434080040929615c801806172c00220800397007c80802c24ac18001e9af93c02bebc6b90001e08001c1035824804c08000c7221f64802a06cc48003008006cd02a378801807df58002c0e6560007c080014b01159882a0080184902dfa8801a99cf14000411d7a4005408146b700264c803646c12800740a099e900001080240228e8001e080075502324c816c8f8dac02ca0805539002a00800608019990053f4803e10b9b8000c02d1a0000608008416f9e14801e1506980010,
  0x88661b00005880ae080b17f00974c802a023278004e021eb400820805723001a88800209526c01f20dd6b002da6245ac00920800b47002de8800c036100001e6eedbc0036085e225000098806a0c27cc00c608004552faee880060fcdbc00080801c2d000b0c803a08d4f59000078800c08021af0107d0803808034e1000620803408017e10952688228080036d3d1f8882820803d6f00039c80b4a8423c002c12f85c005a6f8630005213e3cc001424d18c0034080002f0744fc801a443198004803edc8010e01b56c01fc2dde9c006008022db001044810408001f300cd9480460801b3b02d930803008000590369f0800601b3fc001a081a4dd00011080240804b3b0013d8802a080f1b70044e4800a1f260000320811fdd0000c4802a080618b01eaa88004080531d019d40803808031670507b0816608039cd00221482a8080068501d8ac809608001df08e138809c,
  0xb58b00004080230b005ad8802c041950007e080dfb50042ac805e0806fe300478880b6bd00c400ee080d8a1004ad08042080013d08001af02069540d808028d50600cc84e202b8680030080df2b002df880160800bc38e4694803e32b730000c3869d800400803263006648800c02d9600048080f6ad000390808abfd5c400800801fd3054124801008001df0089ac806208004e108006d900528900840a1650004c01e5280026080029302af34805e080898100189081346df448016008007eb00a518801408003fb0039a080340800aa900b71880c80a50b230000088010080122311f238805008003131e2fa8803445de00001e0a58f4004803792c013e0425880138080107301c1b880360804d650002f4837e04de20000608002ab209bec803e080a64b0006b8804e1cd7ec001814557c002a080445101a0488036080076db8cb7480409ca8fc00663d09800024080013d14e5d88008,
  0x800ce330dcac82d00f03ac003c080d48300283c816208010030413a8804c0800481230cd080900edbd000d8080d88f0003c0803c8e3ed8022a0800805048b6c8054080131900e8dc80480fb144004608013df094a708072084afdb0003e480260850d910003808028080060708ded08024175d5800180800e4b2d8d48800c3d6e60015227d7bc00420800ddb015c58803c080041b02f60080425c789c001008004093198cc802a080082300d158809c30ecd001260805fe7000cb480c604dd78002c080366d00086080e4081262b0001a88034080011b02b830820c08127df00170884060804b65006f84801a080004f0eae38800622eebc003a080217d019278800c0818737000780808c158c6800820801d710077c4801425e784001808008e107ac6c809c0800779002594802a065d8000100b8fe0003e08004251eff8c81180803cbf04806c804468aa0400ca080082900d9f880c00802b99020ce88134,
  0x68dd400428aa0d8001608012370b63648020080029300b12c800c0802ce905340480900801b9d09a46c80160800f2524fa68800201f69c001202bed00004081e44b0007c8802601d7ac0012125c7801ea08001bb01ea148126080397900523884fa086997300002c81b4019ecc002408012b303a05c800c03fe7c00081613a400760800b572c6a60800203d41400700a7fe2700000c801abb81880048152a98001608205ff0006e4801208005bf014a78806c0818ffd0003f080500800be188be30802e08293390008dc801a08016db1160208054120118003001aa98007603447c010e0831147000690802c08194890014d880280801eef0060788056082f8fd0001f4801e9496c000487cd0f000300967d00058080ab710022e0801a03105400a6080078b098760801e05b9140062087d5030000e081804c9ea0000c0f12c8000a513b940038,
  0x81d42b00010080460acedb700000c809801eca4001e46cfb8000607c394000c02e474001008043b500105c8020081fa690009c4804003a4c4003c080491f03b49c83b0062edc01f6080023b00e4c082a2166f3c006c08009ef1457fc801c08018a700ca44802608002930a38a0802a08c523f000014801233bc780004080008b0bb0208078080058f4ef33080021d1f7400580800935153cfc8008080f2b3002e7c8054080015b362ca4803602e3580004419910001a081be1b00055c800426b8cc003008015f70040ec80720800089398010805a08000c108005150298bd03ce08000c509458083100815fa1000420810e6c0d8c003c2820cc003c08058b50063cc80060904f8009603eebc001408014e70336ac8006274918004c0800c5b132f90801204a70c01144edbb400561e584800640c9270001808004eb01b420800e080016f0103048060acb064006c,
  0x2d4ec0006c4f1da8001a080425b0007ac8024b7ebac00b4023884000a080003d07f71080088bce20000603c05c000608c37c300002880361cc5ec006a08003fb01fba880481b6cd8002a08493cf0000e48032082acad0001c0805a0a4e24008202f5c801800eae28025e0d6a64002427b0640026019bf800700803707000d9880f8080609d0107f8802e13b2ac000e056e1000545a07d8001c08002f909e610802aa1beb404ac08174d3000fc480240f0bfc002e08002e326a840802c148d38000a09fa8d900000c8008080a0fd0081dc802408085a9000efc800602f950001c0eb6f800306dcba8005a080003b08003a11be6950068080446500a1248030db5cfc001208011ab001bd0800a02b85401520a6b6801ba095a9c026a08010e7044a9080180800053080017f07c021000240eb2c002283f3e8002c,
  0x80052703927c80a80802d4308e38c802c03d8d400240e2a2c005eab6ff000181bd9e0000209d9be500001480360a2411300001080722ffc8c0016080169f2b5a20802008336430005608046473a54004809afbc003201c7200004a3c0680032080123701798480d6a7fe080056652b5c0042956308009a01dafc022202646003ce15bd2c02a408045ef004b0c808c0be75410000048012057640001e6bd74c001005336400540800d8700edb480622a93880028080aa71000ca880a8097f5bd000018802c08012cd0792808028984ff0004ea0a76c001e0837c750001688012080238f00de54801a080044900cb008090515f600048a88630003c021fe8004608001372a99b48026080438d002600802219ff440258080316105748c8596082888f0004a08010080085f0e8a40804a53011400300415640046,
  0xc6b1800340558c00014082089f000668806c087fb170000408024080b8af001328803cad3080005a1fe8240184083059b0003b480440800c25046e74802a1bc488002e08050290006e4803c1396a4002a080029501eb408014080afab0001b8800a91259400960801541043b488062080044f0271048018080127d0030c48288080011b07880c822e0800a39015f88801e0802e7f01ac2480520800d55003e5881761f97d400780971740064346a7c00245ac0e4000e34043000120b9f9c004c09aaac00780855ab3000234801a8141900010d2e010003008f1ae90000308018080006dc7cc8080300807db7000960801e81b7e40102080017b09216080cc08000a702ecc880c606093c00fe08003a109cec0806a080048b00477c815c239f64011448dbfc009e0800b7b0069108024080094d0293a8805a26d50c0084080349d000f14815c0ccd34016c,
  0x800425348f0880360803c710005a4805a0caad800880661f800140846100040d15ef001e20abca401300803a67047f6480c808003770093048024084838b000034801c080207d0aef54803208001df039758802e0acc73b00000c800605e9b00024080004f5da9f881d6081003f0037b4850a0800805042298803008005c9008f1880280802bfd03d6988020a0877800700800107060828801e080b81300027c8020080017500c9348030084e0b9000124807608231bf0000f0802c01f948002806c168002408001eb42612080660802029012b0481344440bc00340647dc003c022f8c004208317800380ff6f8006a028e24000e7c59f8003cbcf9b0001808004c702b10080040800c0b007c68803c0800065169980803c03442800301d81e800a408b02df000020815402bf3803f008010030399488114080261505337080ea0805d5b001614800c08053ab00660c800e,
  0x5a9074003c08178490003348094080115f0283a4801e080101f002a18807a0810e7f0000dc82b208004a31689b082aa16eda4000841e9fc01600806b9f002f048002080012539ff38802e08007ed009c5480bc08005db036adc8024109d74005e08002e700999080c8019e800028282cf00096080017f05f40c80480829b5b000834800c08001e7038904800c06747c000e1200c800340738c0002a0d713c00060a5f60003e082179f0009c480300809887009e14801808007c3022d3c807e080b4e500051880365d74bc00160800e4b001d40824008000a308004b1049d41006c08001b11059d8833e0442cc005205cc88000c080179b28c230805a10b3e4031404031c002a081cd99000100800a08190f70020c4806c08001f308001f700daad00a805a48c000e080059900c8f8800647fdbc002a080009d0800355043b99007008009250127088006084f895000084802c08027b905789c803c0803307009d4c8042,
  0x12069401025001b8007c080326b04b27080f802d5e0007e0803ed703d27c80c4080177b00a73480181132ec005413e93c006e080240b019088802a0802ff9000b4481fc080077308007cf0034a500020808a5b003428804207e89c01ea08010933c3c0080c6080dac9001aac801a2c2640013c52bf48009e08028bb02da84809a2f4dc801fe08019a300216c801431e0140076080001725c6c880085c27c8000c080041b00e56080a20805d3d0003dc80242b3eac004008046d5000354801a094b177000020800c08abbd1000028802a0800f0d017e3c8088024b4c02fa08044ad002a30814a08f219100003c800806e39c00460804bdd001bc0801408039dd010b3880b802e63801b60800abd006f5480185b1a24002c929f74000c08000df01b72480120816c67002ac880420800a8b0e9044801e08020b10015c880460b936400080801727002174801e080060d056560801e12dd3c0030,
  0x800049080028d03198d02040836bc5000354803c08005ab002b2c8038080e0b700041c801c0801a2d000bdc80320813c0f000d90803c04aea8004c0800e7d0020a0802a36692400020805bfd000958801008001392804b8850c0815ed10009b082b0080123100531080320809bb700200c8022080a7230078a8802402d4800002029c84002a080008306e0d8801217870c0004080094902825480060804dc901e0f0801e080071f146acc80440d34d4003408705c700003c80303544d4002a080017b013a10826002b0900006069554013c0fdb240296677560001c08002832314c8800c0d9b90001e29c9dc004208037d5007e30800201bb0c003c08004b100961483d8080078d00ce5c803c080259f0006dc803a2b43e8004e0800c6101b6fc802a0801c2b00097880420acaabd00000c802018838c00660800199080028d00fb09002e08046b1000c2480181909bc0026023320001612bae40014,
  0x3e66080004080004f0e769084d0115670000a0808675003444803c02fae400980803c5b002dc48070d46f4c0038371c84003a08000c701dc70805404d3b8001a37d80c007c0808b13001c4480c0c357240018080062b0cce6480360800295039960801a1d353c00fa0800a9783800880060800265016b2480080479cc001081e9f4000608001df0109b080721a712c000eb9d6d0004c1b5688008c0806a75008680806663dabc00124d7c50003c08001671cc8b880c4080c5db003630804e080c7ff00501c808a0ac260002c080016108005f3015239000a2c6fc400c60802f5101b3d886d804ced8004e2e883400020801723000d58801808050830010588072080501b00049480240c6840f000004801619749000500208f0006c0a41301000008800a0497c400240800fa700261c8080080a8d700028c802e4bace0001a0801d87159f948058,
  0x800097195f3c809018d59c0024045f9c002a080043f2394f0801208122ad00012c800c0800fad008c1c800c034524004e08163c7002460805c5ce02801801558a80138096a72300002880e40803b03020c90801008328310005d0803608002ab027c3c807e0800577022e788006080229f06372c80620801ca50008388042030cbc0024080170f000a3c8016080863f008d6080020dbea4006a08004810e8c38802c09ebf47000010803c088ddcf0000f880c4080107943bb10821c5067480168260a48002621a3ac01380f8c140136080004912ed0080480504f00020503f5000280a3fe0005408006a306afc880720fae0c00bc28326400220c9be8000e0bf90c0018061004002e1f75b001e602da2c011c081221100142c80720843cfd000368800c04a7d0001008529e70000f080320b4c440072080006508000a722faf9012a35649c003e,
  0x800c91002f4481660808a490047d0807e0800da3010a94816812af2c003c127a7c0090080002f080011b413de50002078118001808b0b8000639713c003411610c00120802bbd02292080500b0180003c08001af0213b880640800d1f028140805ca523d8011a0800d03002164801c0d434c000c15468c006808010f300aacc8016035868002601b91400ea08042e301c19881a47f646002680801d690463b08122835364024a0809d9f004f6880187dd28800060285e400440dcdcc008a0814a95000fa080464a103c00121a7810003c0485280024080074b00fd50801801c6800032a7f0ec00c409bb44006208012d10026308064080023b3bfef880060800bfb0069e48002080443f013588801c08006bb044940802c06cf2800a80800b890075f8803649c814007e084516f000230834808013bb0f9a60817a0805ba30289948070,
  0x8008bd006cb48036083b52d000120803674300400440e572c001c361494000208036e304dad0801c0802065039528800c08002691f04a08030444c00004202add40012118f380032062524007601ee8800120801517062394809297e4c0021c20ae7800be08001cf03d6d480365c94600516080d6e100012c80205f3984006c08002412170648018080028100a90c8010080778100a5b4803e01ec70008a4528c4007804d2c400520800e2100dcf880d208044bd01c1648030081c87100021c800895926c008811ac54003608000ef174d08801e23043c000e080000000ca2dc18003a08008831ff8e480f201c21000760801c13038a24801201f68000a808086d700039080980800013080003d8ba601002a080d537002114807e08010fd000f1080187917800066d02a7c00646800f400860b512000100779400452,
  0x3747f8006c080202d1323808024080d1b10005a8801e08034f100637c81ce4908e00046080021d00bbbc801e115e18000e3197ec003a0801d3f000df8801e0a2dd4024c080098900648c81b80801709031e5c803a0f7c500054080a057000468808408211af000ae0806e0801fd3000824803a080008908001af073c51000c03ea4800445eaa700124d4a6a801ac78e0f00088080134905b20080d2080063d0091a4801a0802a6507ad08809c185bf0000c02ff98006008076b7000b08801e677314002e08028310c76808018320df000025f503c005e0801159001a1080a8080018d00d140800608024a10cdd7c80180988ec000c0ab15c001e0803a03036e10809630de9c0026060268005a25d524043e03e428012c08001b101cf1080de0801d21006f7c81020882fbd000110806608000c110564480280800233080064700bd2500868539e800064e111400b8,
  0x8002e70dda00802a1b693c000608009ef073e608002020164000a080035b0b7d38802a0607bc01c21c34700006080051b05f2448002126d6000586cf390005c0bde0801b68f1efc01980fcb1400160836a570004b080080804c0703a3a0800601e9a40082080101f0018f080aa080b71300014c80c60801d63003b5080e20cfd2c0218c8940400107bc4ec001e082119d000d20801e1dd9cc002a08040f700b9d0803271a644001e090c631000010800c088af8001808002a5008008806a59f184002c31be8c003c09d7cc0088080042d4b411c80aa08004c701a66080b40800b8d08d8f8800406cbd000060b463c015c08008ef2becb4801408b4f4300007c8012080105129c2a080400801583002ca0809c080178d000f788054080148d007ec0806008004a3562200801485374800ee11af9c02483b980c020449e1e40006,
  0x800ed501b58080122b24f400101df94c0038080164f01426c8166070e000164081ec07000bd880a80804e9501e778800c1374b0004608013af01602c800891af0c004e080728f0002a880c00800e9b056f4881a2080009525f8b48012080c8dd0001b08036080685700057c809c08000b30a8d5c802a0805e390052f880300d2ee8000e0813ad70008bc810c0803c71041d84801402e34c01fe080302900370080a216959400a20a16eef000008804c020b2000305ebd800050080127316226080340801e07001248821e5ac70c007e0af340002a967864001c08035dd002304803c052644004805d2dc00720800a1300dab88026a9d14c0028a5807c00b4080015b05c1e481ec74b41c000608000b303c5a0803c0b3e98002608005fb0c4eec8036080279b0220d0807e02dd1c02ee01ea1800ba3164b40046af087800240801d9f00a0508048,
  0x88cd3400360809a0f00504080ba0800b6f03633c80120800097021b288122080058f003314801208000c7080030106a04100ea0802135000c5c818a08006f711c6e8812e1ac78c038e080023900d7a0812e0800b1b02f324804e080181d0045388084080403100bf60800a0e8c8c000c080017f19f6148038094bec009a2a2730003808017e101fd60800408c55e50000488026080ec6900020c8064c9dc14003e862138004608002810197ac80261e1330002e08003a947e944807e108618003c109da000506440c000460800be1103224801a116c0000461a6db4002a08542f500036080780808ff900081080300803e0505ea1080180808ba3001ce080141719f8005432e9f00004080c51b001c088008080901700480880400800d8b013068809c4f290001860800191015c0c822e2ea7d801ec23ab4001e2080202701c10c80421992f8002e080064d06d44c80c62471700008,
  0x31f6c001008012bf1b5ea480721ae90800ea6ea2c4032a099330001a080023924c044800a06526800923c2ef4007c08001a30fb10c80e008008292ea8fc8006080360003608014a10b6fa48186086093d000068804803fa48000a092dcc100003c800201a600001c01e528003c08002e7cf99f0808a100002519e1d480d4080074b01471c809608117d10015b8803601e1e4004c0800b5102e284801e08024bb015b58814010a60801860800191c8f62c80a8036224005e089c125000090802001e0d0002e08006f119ce5480180801af3005304804a080092f0025f08070080184d012cf080302c5890005a080026b0092c48140161eac01cc08001afb6db1c807e08189cb0000d8804a08041930003a482400800d21022dcc8036080018508001b100fe4900280b2b4800480804937004308808601ae94001008019930475a480bc080dca900419c802208000e5080038f03cf61008040d9e0009a,
  0x2053940316080883d009d6880240800eb1008460805c0800371030e0880580804df90099a8809209262f5000034809c087f4b9000104805a08019b5073f2880b4080001d0e9c00800a46e18c0012962f28009c080625f006ab0800e080078b0060148034080011908005db01953d001206ca3800aa0805a6700301c803408001c9080030500f03d003608027c1005940802c298f48003c340870019c080cea7000e888068066f280010080033b008e0880200830803000068803c0db0d0002e080b0fb000324803e063ad80210080467900e138822808022630483c8809a348264000803922c00f608015c515afa8803408001cfc56bb0803c2d7d28005008001190bd17880188c08b8003c27c070000401b1c8005408003131c1dc0804808b6ea3000090804e080135700861c804e0bcfe8005406c4b000080801999008bc081b00660e00076024dd40132049bf000de0800aab005fdc802c,
  0x8001c904380480360800ec322496080060802e03002b54801008058f90062f480060c9888005002159800462c7aa4003c768d7400120804ad5001ce080422a4b9c01640826eed00024485ac08003130352e480460881fc1000030805608003f5012c04803c6a495c0048080635f000244804608848650000f08008080035f0e17a0802208034450009b480240803be1000ad4806e0805675000478805208026d508c424802a080115f020100800608000e53ecbec802a08000c766a9e0804401986800889251280024081bec3000b408030080cd510016e0802a8203d4000808001cd010b648070824c04006e080007120ef408034098ce75000018801a04fcc4006a02ce50002c41b6b80004082731d000330803808015d7172400804c080046301be5880800650f800280838ba50001c8802608015bb003cdc80a04af6dc004e16a9d0007808013672a6300805c0c3938005e5c022c029c,
  0x80e6110010488006096599b000014801e080177b0057d0804e0d70d400360801e49000c3880240801c7302c78081260807f390027dc812a080035902b3e0804a0807a9f00052480100804eb50087b4803c08170bf000744803e0671c80058080782b0081d8800c020910003001d5b000c80801de113da8081e4186888005a2b8e9401dc30553400d60800d1335b8608338096479500001080240803c710672f88094080002b0800083068ac10056a7ec94001002edf400244bb2d4004455788400220404a000260ae1640016070b1800620800649250f1c806c080026567cd14806008007e109f0648006019f000012081881b0000bc80a002ce74002ca9620405b008009550e3c1c8054032e5c0008081e6b900024480040493ec00080800cb902f99c803a0807d63002ee0802c0c0988003a0802e250a6bcc8170088e43f00010480d602074800f80de8680006,
  0x8014592052a8806e1686d400760804d95003c0080440a23b8002a4490e4000c0814e4900032c80a60405c0002c0800dd308b0e8800698a49c000407e9540024082a3530002dc805a080524501870880ea8ad7940434080113913db4c8426ba88d00004080393d004db880b00803775000578803601b5ec006408004254e3f0c801e0803e0f0006a8800816bc88006a0ccb4c003649e888004408000430438a0803008ce400016086a1830001a480180930573000024800608016c30c77b8809882f568002806dcf80014080010104cd50800a04ff5c0014080018d08001df0374fd009405222401a40800277511044812616f368001408072c70179b081f2232a5401ae0804a1d004b3082780802eb105a260807605af54004e0858427000258801e08090530004ec8072a9171800120219fc000c082b1a50002ac801a0802a890160588012080cb63000bfc8006,
  0x8005c91c31a08078080035b080062b0077d1026c080fdc9004b08802e0f57840054080244100123c80320916f00012080974300062c808e0800623061410804808026830533a0804a22ebbc0010726414001e0800b110091b0805408000c752bf18804a08003551c31cc802a1f0960006c59b88800120800c2f01507c8030080080501270c80f008005510189c482a4a733c400aa080098f022e68807e058cb400e8080544003c07b5c4009808004eb08f3bc80420800d81036290800a08007612489ac80bc080010f033334811817d15c017c0800049177b5c802a080001f08f138805a0b47e4000c0afa84005a15f818004617508c006608008cb18dc508038674a800028a88a90000e0833acd0002cc8040080026501c7f4803608c693700001880c6080062f03044481b8080118d2e1cec8094080f9110001d48020692fe4006c080028173e1548024091ed1100001c803c15286400b2,
  0x8137fb0008f8800a08000671789a4800608007ed02ea5880320d19ec001008000ad08000d38129dd00bc082f90b000124805205aca8000c081db0006008273b9000090805a08017ff18318c801e43b420000c3b6118002a83b17c0006080036d2a55688074024dc00022c07d0400246a211401145cbdf4000e08003552e8670810008027d1034170801408018b90085e8802a0d841c00240802c23005bfc82fa0956511000028843210000356ee3c4807c0800aab018cb4807208048cd00451880320c61ac00d8081579900020c802e0802ea301db388030031008000608025f7001c14800e08000670bfc0080103d47600014081b6eb0012f8807803155800340801b3b03b6a0802001de600058080251900d6b080120800337a975148036087c40f000060803c800e38002608002ab006824809a080010fc30dc8804e080021d00a92c80062fd54000565cf624000a0800599031f808030,
  0x779840022080b31d003cd887920820663001674801e08000530bca188012488604001830ce04002c2c44b400280800ab50016a48006537ea0004e0808bdb00039c804208008590572408014080017b080033700cb1900284d455800360800a85c697448044080087105c1ac800a0800083080010d03bc41000e08009ad0eb72c80180803eff01845480102959d4002c08156a70021f4802e0802ee709ae6080123562140044081370500053c802a080048154cf20803a08356d70001a4802c1b478c00040804e2b001614801410fc3c007c0801b2f00e70c8066080006b056ca08056080025108002f5014925014a02ed6000c0096615900002082d0080059515dd00844a02b0ac000a049368003608d2967000024801e080157d00abf0803608006cd0027fc800c0800139074e1480540903e1700002480300be9d4001e081c49300010880920800757004724802e080026b012948804204c5cc006808014750121dc801c13c584001a,
  0x8af60000693ba3c0090081257d000954802003c1f4003a080640900204080360f02ac0060d12fd400b4080067f0054cc80423ad71800261f177c00be028ce00020a1c4e0001012048000320806f7d002cec80cc12e14c0018516a6400420800fd1014f308004028128000c08011f5429c308090088a713000090816246ed2c02d02ee00c03d80802fed010b848060080021d0800269007fa50020128edc001e08040910017c0800408038650022688042080125f41904c80da080006d08000830cd301005a081bd7900043c8004080f847004cbc805679d638006061b8980022080118d00401480e05c82ec002a0801eef03578080280868d9b000150805a04f7dc001408062ff0032548022080329f00a1d08068085d3f700004080e4080095f00e038800401c3b000320fa13c004c0810c3d001e3c8026612188000c080059917c0f0802808028d9000b40819a,
  0xb093a40130182814000cca326c000c18257400960800959127680809808004a905fdb0801e2d11cc0006086d60d000028800c0801a2f19bd90801c080040f02f058800e3450ec003608001e70ec8d0802201b8c4004e0802773003b1083de080024b0087b48002028310000c7e002800720868fed0000a4801e080586f009fe88054081888d002450806c032fc8005a0629e4001e0cb048001e5eb0640016040f8000500800295065b60810008002876137a0806e08273e3000c748028080165505e94480aa08002cf071060819e1c9c6c001c2221bc004e31b750003e46b3c400225291700078037860004e22c3140128084e75b0000948004928eb4002608080cb000320803c080077929f6a882462033b40198080148d00c6d4824c07b13c0034081437d0002948002080e9030001888066086eb2d00012480460809c490001b08018,
  0x97568000c08003c708006550057e1036c080d28b004148820206b5140012031ce000260800c1100cf7c8006080a8050007288006177e740004080158f0ab90c808a08011d10d37a080560800b230015ec80c0080153700a834801c40c014000603ddd00006080016f03e01c809608007c9a6aec8803c023a00004e069684002c080166d05967480b20800773d541e881040800e591d4b60828e080222503fa1c81840800581082df480020800fad000e48805409feafd0000108060c972b0009401d958006c0808aa3000870803e01ac74004c5ad1dc00fe080049d00f70081540801b830023e88006080153d2d177c801a65ea180036083eb3f0004e480220800ab5027a688006029b74002008267490002bc80760800337004e3080f608000d303b15485fa0c37500132080031d0bea648008066ee400fc3c779c0004081363300024c800608001af080021d016e91002608117c000c081c3cf000fdc8018,
  0x8004fd03ba308014a1b8b800ac0465f000025d3e6c001003e7cc030801d5b400780e200c00c408076030022748138159eac00bc081d98d000104801207ae58003608f28400a608008dd009fc0808629d9ec0010a13c4c001830a524004827c27c000e085f309000058801608014b7002184806608007e1048540801e0811299000dec82ee08018d7038ad8813808134b70006788038080501b030fe8818a0b98bc02f40800c770012fc802c22edc400181f268c00160815119000708801220000074be64c80d4080024b03dd9c801e2fec7000b4019ca8000c0809401000a10803408032e9006b2880860815787003094805e0802e37004c20801a08001cd00a4b4800c5d34640054080663b00976c802e08001190d75508018080006d080028d0ad22100da080b57300272c80c4027abc01286b1cf401900d259400e00521ec000a080076100f8a080d4,
  0x9c9e8002408001cf325910802808009770018608002026f3c001c0800b9b014f648078155784003e080044908004cd00d7a9019c234e40001e080210d04db2c80303b7bac011a08006550147f081bc05ddc800324ca32c00ac10000d304ac0480263dd2f0007e08161d7000304800605d9080052087c840020046cf4005a112a50001e081b331000bfc802e08008a502b548806e08006d902a36481fe0a7da0015c551858002210623c003c08009fd600eac80480aec0c00427f0698022a03dec4020e15c048003c081b8110002d08032030854001e0e4bb0001e083208300010480409e8e84019e08dd94500001880f603c5c4000e149750000606b0fc001c593cf4000608041ef055e00805408004d5704028818245fb6c005408110c026402b90c004c2ab8a40020932d34002e,
  0x805bfd00504480240253c400b40801073000f948006080069d027e4880180802e03001538801023b51800782d0168002c1d2d50003a080003d0bdb7cc06e0800107011b40812403faf800140824feb00013082160804b5901a44481ea3a8870000e0bef1c04da080011908006a3010a01001e019a6c0004104dcc0042b126e8002608036cd002b4c801608904000425bc1c4002608012af0553f0800407c968002416bd20000e08001df00b7ec801601cc380030080085d0053288024094590003e297b2400641b842400360803a5b00c900803009d6e000440801ac90039f880f428275000389a7a4000300803a4b003860801008000e9016a40807e08003df2fb32c801408007db0c8f8c81b00801459043e1481c0080033daa058c836ecc0760001011c1c00018080900d000750800208038410061e4805808006d31a1a5c8072080028318f8e88020,
  0x8002c50072f0801a08002510152e4809c08058c7000314808a01e670007e0800097080045d0299a5000a01b480005a25c0bc001a070858000a09f95400fe080009d08000dfa3d6790018b517b806462835b400a452bc74003c080d481000db4808a080b70d008728800c185320005208002092574cc801408c8111000034806a0802c0f0b61c08050080082900d1608064080001308001991e5989415e08006cd080264802228150800242cf5b0000c0803f3700472880240800b8909747080029a1794001c28923c00b40800f070014c48002082f1550002a8804e08017cb24f704800c098878b000014804ed135e8005e0222b40038080340f0006c480400389340030081bae700137480480800f47001d0480240804e1901d91c872001bc3c0032d2c8b0000a037af4001251628800200a1498000a0889ddd0000cc803002bee40140080bdef0027ec802a0b44700006,
  0x800259048eb880b408011453106508078080028d015cc0802a05d92400062c8ce0000c037b180104080031d7222c081fc77fa78000c0800e2107dcd0808c0b3498001e0c088c0036ce749000c6080052705359c808408311e90000d48012080f79f0009e8801e080011b03295c80b41755ec00460805441001488803c08007450686d080aa080aa3900c04c800a347c58002a08001510194ac8012080089b0db030801218cfcc0084080c3c70003cc800611653800680355a800647eea6000380f1150002226838c006c21ba9c0248080992900e88482b00838aeb0000cc838c075d3c00127159d800340abcc0004e082ac7d000414800208003d1044de0804008000fb034fe080060807cd500af14800808008dd004edc800a0801aa71d4bd0805a08000e3055aac802c080031d0dfb44806c0804ed10226b4805a08025e101ff188094080084102fa9080840800e8000c,
  0x55e7b0002c0800a9304a648804c0800b9300e040801a4b3944001e08bab00016a043640078b5dab400140276f40088cc88740002021db8000c0480e0006606c95c00240804b25037d0c805e0807d3f003030813e2a7c440114019ecc000e0800d0306589080160830c4900008480504a1f74003658b188005a080124708e1e484023753a0000609bfa6d000014803408040c00b6080a82b0009808198082135b00017080706689d00014081f3130004b880dc0413d0000e02c17c0028418ddc0042132f60003c6c5a1800e00802ce90015e881ce041a64001e080034700a1908076080a12f001224802a01a4f0002ccd10480042080094d00cea48034081d8af0015e4803c90f78c005a024f60000c5c67d8003008047b10013f8804408088cf00122080160c06b4002a08ad8e70000608024,
  0x855bb50000608030d6f38000260800bb7754afc80de08004630a1d38801c0800b1500cb40801406ab68002a08003f504e37c807608348970002e8804a0805f6500040480700aca64002417bb3c00665700f0003e0806c5f009f04800a02f4c0003c02e578003c0800623020bb0803c080363701d6588030080fe09001128807406349000360800dc700172481480886aa300003c831a15062000b8080b8af000750813808002651c2f0080081f505000040803611007c98808c082bdb1000430805a081b9f70001c480e2080040f0089b8801a08bee490000348022685e60001808000b5080026b0ae691005a02cd0c00320800a7f04884881b0080279b01bdd880cc2844e00060080193100d3a080581c9770004408069d3003fe8800a061ecc001204d790000608016d3057e648056d36198004e8441ec007c0801fd3005afc82009e34ac001c08255130005348462019e18003c,
  0x74dd8004408007370d74e08052080110b00d0d4803e3b4a000028080080f0068d0805001ddb000580801a3f02706080c6080100f02a48c802c127cac0046080413b00567080780802063156900805608004cf014a1c802ac40400001c76489800663179dc0008080c2ff00013480420bc7b800300803463000718805878e35800360816ecd00041480bc08100b1001d14801c060054032c01c6dc023204158001500806703006ae080720807c0701250480129254580038109768005a09920c000a11fa60000e080006766002c802808005950e4474801a0801271018d0080280846aad000150800208007cf32698c806c0bc0b4002a085f0b30002808072080348b05a7cc802e08004690254408002080bfe3002a74802a083fac700044880d601caf4010435318c00360801b410e67c88042091a84005201a5e001d02519000468ccd5b00028,
  0x801b5902c4348022019c3800140814e2d000220806a080c4b70002948014080dd57000104802208017b90016e0804e0800313010fbc802408001396dec6c802457d0d4001819babc00b608004c10687b8800a09a95c04288991d400d80411f402620294000008318e30001808003fb00fac0801e5307a400121019e0001c7745b8001808000e506ecb8802a0802923004e3c800620f7d800c6976bcc002007e7340004029db40014132cf400dc08091f900bf64801e080220f0033488014081716d000580809c3e4e7800168f4a8c00740805b010014a480640a1ac8d00000c80b605aa00002808003c7080069d005cd102de0803fcd002fec802802d7740044949b4c004e0800449030e8084ea08070270171b4800e08000c50800685014bf1001608032cf005d3c800808001eb014df48066081852700234880580803ca705b6c8808408752e300003080e008004250937f08034,
  0x1596f0002c052168001e7351b4004608855c1000030803808000972ba7208022080ab19000204800e89eb40001c020058003e15a534001e080a11b0004f0801e2c5d14001c0a5fb400263d61f000664dd3d4003002eebc001e0800125011e58802abbd744001808029d502375c806c02a884000a08062800c839d138000a654534003808007f7028c648024d57acc0006080084182efb0801208041cb00380c80061744a000360b70740174082260d000d84804e080092b014c9084842ebf78004403be60006a0800e8f0078e48032043318000c37de3000340800b3f05aaf880500801e95001c7880f606840402d4080147503d8b4801e42c198002a080088367fa1c801e024dc80008182f08001608057d3010bfc800808cd04000c02fa5c0024098d64002a08004d5036c58804e,
  0x8038dd001dec80361bd688007c10b5100060080316100e850801808239e90001808078678e1000060a3459300000c8090686574001e072a98000250a064022013fcbc00082eb1dc008212597001880c6bc0051c442ce8002a4ba1fc00460a9ba800080800853010258801c2fbb60000c08093730006d880606d0cf80002082dd03000334803a13ac10001a9c1a5400460808eb10006f0802408008290034f8803050fd780002080062300422c805a0e8fd00142820bfc002ab567e800420801e890231cc800c1218cc002a0211980012080014b07d6dc800208004a3103300800a0a93df500000c80540801393015f3c801a8868d0006c220508006c04fe2000940800ef90040f882f408013df2bf95080d80e91600192080232901331480660859f9300009083000801a6b0247b0805c830c680064,
  0x800eb70059e880740800355c34660802208007d303e43c804804895402300800c8300baa481ba08014e70139c880d213c854020603234800fc08003df0255b0803002977000ee080014b10f47c801a08013d9001fa0802e21c12c00120ec3a00054332da800601650d8000c0801c730041a080200829bc9000260802aac7c3c004c08000c51cdcac806603769800560a98040072080268f038008807e07d1bc000c672ab4000c0800f670016dc803c080020908acf480c60800e7d009268805208031ff000b34813e080ba5f00034880f0b6cda8051208031b1008af4805a08003294bfcb0800a08018d100270c805408006110086dc80201d5084001c08115ff002b8c801a082602d00008880420805f330006c48040080015b9ffc9c803608003b305b00880140801c8d006b5080d20806fc00060710e0000a0d9164002c055a240010ae3e1c001e470bc80002,
  0x80356f000428804c0800c25112c20829c08017b9039278801008000c1017448806e91c70c000a063018049e080006d027984802608001cf0800251047b910042080650b006ebc801c0ab60bd00000c80661bbd48001a080172708ad7c8094081f349000f2480500800aab0112548042d7040800360800f590050e4801e0808441001c60808208026cb00093c8096080002fc3b1f0800c624dc801924229dc001a0adf800048054bf00084049018001208145c70000dc80122e8f2000180804c21000710806c5218b800ee0808eaf009b4c803e021ac00034080026b2d18188050037748003c0801a7b0541c08598d93ef0001ab9d034001e415820001c0b956800b4374b80002008020ed014140800a02522400200703f4005814bf2c01680800a930cdc4480260801777004960816e0801fbb01396c801008170ab0011948008046ccc000a080074500cf00803c,
  0x8003cb392d6c80020806409000a588030082562d000b68805808004450c3af88014076b50004208018fd00f3a4804e1507900012080267b0078dc806c36f0f4002a05fd20009a0800427004ddc80ae3fea90002a03b9ac007808000590ebc4481b208003f508006f7003969004c080156700f0f0817c08003d100ec6881260e137402c40810c0300028c80d80676540040b0dd8c001e044748005608016070060ac800c08014e7040c548028080040f22eda4804e0ed798000c0a18b0001e08003f5063eac80120801c2700123080321d530c000a08021410338e88180065898001408858670000b08100317b50011a080008b08000c753210501160800665256e50801004869001da08204070001d4802c08028490010c4802801a2bc00240800f2500ad4c803e08005150799f0803436d458000608069710097d4800203a31800360a58a40022041658002a08008052d6aa4809e,
  0x82466b000fc8802208001eb04c47c8032080299b001d80805801d9d0003e080496d0100648082019a70004a08000fbb48fbc802e082634b000120820408002230091c882d83358a800eaa4d86c000c034f64005e03ba00002006f2c0000408067c10083e8803808001cd00a5288034080153d000c6080960802b3308be3c8078024da400de126168002c2326100066080030100c31480760800089035fb8811a0804ea1004bb4804843d214006e111148003a70fddc01e0080187d001914818608219b50014288108080017b02b308824c08001fd0087308038081bd31000700803c080364d00d1188048069d48003428b57000441ce508000c075f10002e08007e107356c80a408ffa01000034801216d528006c19525000840645280094509ca0001406ce98000a0800e9504820480921213c0000a06ab0c010808001373eeaac8048,
  0x800175047a08801225b6ec00220803be302b440801808006bb36ef108020083cb0b0000508004ac3e18005617aafc000a049818005431e420001a080051b0105a4801c0320940002080134f01e5f080700816207000b10819a2fdf1c02320805077031a5880b0172348003a0807e7d002d9c802a1b5a3000360800c73001ee480120800095025740806259b7e4000c080224f00190c8012c2ac4000727443bc0036024410000a08331070005948048164acc0026080037700e68080160242ac00260801c8b056a0880280804ce1021438819a083069d0002cc816810002a500f40480c0080038f578fb481d408018671f738c809c1b85e400280878e4d0000cc807210001b1575e20803e0805b1f001edc8016cde37800308dc40800e40800c0708523080ae0da754030e087c073000178803a08201a900027c8014171b2400100816025000f6c805a401e680020,
  0x1b6b6c001e080ace7003d6080ae6cef8c001c080004f080017f4449cd003e29d1d0000a08002d732ddbc801a0800d0f017e4880104a94d80014042b00007208029e90005d480220f9c78000608003772c83d4802c0806dcd00023c80520806c2b0026d0802c1d17e800c008011ab0894b880cc0800ed5009b2080cc080006d0c1358847a328a74005e08156c70023e8823c1e0be00016080aa710007d48006080004908000e504522900780825da7000a0880602b3b78006e0237c4000408005db003bf48032084c7000040960a8003c08029e3002550805c0815db1000268801c435900006e080025902699c8094080e08f000294804a0957f8004c5da2f0000e0a8bcc005e08013ed23a6d8802414ac9000380800607021d4080841e4d98010c94d5e0029c023a08021c19c8b000b880a3c0023a8a6edc01c42ba06c004008031f7001a94800e,
  0x84a7000820803e650051b48212081a2c1001b688004080dd23002d608012080073731518c80140808acd004b64808e040068003c2f6400001a0262e40136069120029a03adac01700800b7bb2d69c800c080f0cb0039a4804c0804d8300729c802a3a01e800380b2858007e0801f0106b794807c1b5fdc003608015830b76a8809e08009d9008ad480b4028424004e01a57800a2027074001c05bbfc00200800259012ebc8030d45154001030b2bc003808001cf013b14804eb026d0008208016330e5d7c81d6dba3c0002435f158000a0800c950017f4806e0ef9f8001c080033b0063f080080803a3106c5c0801c0d8d68002a080015d03708c806e153718003a08201b30005c4823a080e9150005d0835401baf801682c3418003e0801e17039fdc804e080b041000320804e0800827002344802a100004705203080540803edb0028b88036,
  0x9e322c0026179cc800120801073021764815c082573f00007c81000803f37049b54804e08000ad27ced08030085f4110000f080f008004bd0294f080de0a69b3700000c8074080a529000574802a0804f7b00def88036081ceb50005fc80061cb740002a5d818c001002fa8400ba080002b08002691bf8e9003208026cb010834811469376402ec08004193e217c82160800083080024106988901c20811e150015e480384d134c00420807b370001d0801008007c91f4cd08018028980000607056c0002080360505c27080780811881002480800c08055fd00a738800408002a14faee080200492a0002208057a900222c8104083941f00011c80a80801b2f037a5483280463d4000e0457e800361a92840060605c9c0018327b5400360800acf019f9080d0381f30000c0762a8001208024cd0058d4801e074fb8005c08001f70eab8081f09ff66000180800d2b004e3080a20801d2101af4c800e,
  0x374330000a08036610022ec801e17ca00000e0e1acc00a64dd168004808163430000a880300800935518628811607082c022808008690032b4818008002516314a483c61a252000643cd9f8002a082c15300006c801e0801a2f17d858806678d9740096086f56f0000308026080e09f007024801e081048d002ed8800a9f30240012080059f2e0b308018bcce20000608dc0c00de68bb4800d40800f17006a10819e0800101080017f15b9d50022188250000c0803c43042738813a04c5ec0082080028109c06080182b1af000085ef42000dc080139f001d88803c080109d0d3590806208000b51cf79c802408054df01431481fe0820377000788824c0924739000010815a545e2c001a08000c1080015d0f49b9000408005091588e080381809d0000408002830cdb78804208045c7005f4c804e0803263002c2880060802bf9057f24800e65c0e00010080006d08af00801e4c164c01c8,
  0x200000394038c80060802275006a8080060806bbf00d32c80900800dab0023f480a40800cfb00176c813808004e1019e7482f208009a901ee2880c20469e4001608013eb004a88800c0803e41023f108038b36680000c080116f0971f8805e642f24001a08017cb02e658805a02e93c000a056e5003200800685032ff0800a4b04ec005c800614001c08000c51b9b94801e0802e8500f4b080143b4ae800360326b400b2080008908001d3047d79007a0cd754005e08d21e7000048801403986000100dc5c000062a74ac003e0803ae10087988078bc7da8008e0806c7300135c801e080162501a43080ce31108c006641b448004608aa68900006c832c44b1ec00e4098074011803a29c00bc080296500e90c81a80810651000204803246d0000024080018d02cee8801602157c000804e0ac00400802777086784802c0801fb50924ec800c080013d08003710182a5001e,
  0x828e7700006c8038828b24008213f29000321ba634000453250c00080882be300013c804e08030e50035488018066938004e3b1be4001c086083b00012c802c0801ac9001cf4800608001b71a53108018019a60001e080179b000f94804208ab2510000a080f4080269f0397c880321440f4002e0800175080033d0142f9002c08000950835a080400803eff0004208020080c6eb0003208048082ee7900035080600806c5b009c5080880798c00012569d2401040e2024007e080030510a58881260801d23002e94833004e8d4023e107e5000b408021f10a1da8800c08022e500ce7080120819f7f0000fc80140803dab00688480a608000f1080044901e22900060805507009e948006080018d968340802c360bf8005a0802fdb04db04810e28d48800721fbd9c00e8139d7c011c039f2c01c0080285d013e9c802a08000590800115035b09002cc80a800078223790002a0800ae7014b048058,
  0x550ec001e0807d03001c80805008006fdd734a0800a03a254006602370001340803c530480288196080028dce307c81a00800d1f02c4f48024033d24037208001b1080044500dd01000603ad240088235fbc005402508c00500557b4005201c18800120800977070b9c800c0801b4f00d7dc802c0855b910000bc80b808000ad080013713041d00060be6c80008acba8800580804eaf0007f8806c08108c7001350805a0c699c003c0823bc006e06e278003c0430f0009c16047800360368fc007803f9a4001e08001a30245008004080733d000df8800c08012b927afe08074085deb9000028837c0225000168080ac37003450822207e4bc02b2080534b008058800201b134003008002dd08002ef03d01d0034080005908000f10a8625003e08035710250c08066080db31004bec803a01b60000022045ec0024085057b00008c8046080023b0416b8806208a12f900001c8010,
  0x8073df002ce8802a36612c00124f40d0001e080446f01596c800227d85000220a011c009208b718001615cd8c04100fef54006a08025010cc888817403eb20002c046ce8016c20ceb0003e2367d4001829ca74004208000530341c080300807f39002a2081420807303013074804e0224400104080527300032880160800239bd6f3c805408653db0000548006080009510768880680805d6d000a188028460f08001e0801951001bcc8038291cec005a08003d7015ec8805a0800aed01c4e481a45aa7e4003c080183b034bd485dc0226dc00581eab6c003c0801f910aa69480060801db70184c8806c304020000c0820d67000a68804237f9ec006208379430007c0807e0c5bcc001c083aa4b000204800c0803daf012474803604b6a8002c0800d0f005950800601ff2400221ed620000c086d18001e10ea2c00a8,
  0x6c6604000c02be94002a084f253000100800c0ff9f80004080008308004fd07446100480800287388830800c0822a1b0010988002c22d44002208001a3016410800e050e840052080030520307080785badc0015c2ff80802b80c265800cc080010d08001c9082f81004255725c0282080060d002aa880f2080017b02cee480d2031430000c0b1e78000408050e303b43080600804297009f30800608005ad002a6c800e0808ebd00317880183975c80084019cd000280800025080004fc8cee1005a25d6f4002039cc1400ac200a0c004a09ca000042080dda100596c8006080013d00e470811a08364ab00004c84b65e9af000ba08012fd00198480100814c230005dc80cc89f0dc00320c41c000044613b8005624b19400128bffe800b2080f40300029480783477cc00d208000fb01f95080500800cfb5fe150816008001b7241890801a0804f6d0003dc800a,
  0x80ae2b002694808c080029307865c804608612190000d8802008ac207000028804e086689f000044801e080009733265080ba080c3cb0005e480040800fa3001014802c081810300014c800a0b9b9800f6481adc001402b6f4007e0801115001f78806a0aa064002a0802bbd0263d0819a080020901618c85ee08000bf02af8080a80cbfb0003c080164f002f388066080980b008f84801608003cb01a4c0801e596d240006085c7050000d88060080158f00517880080aae605000008803a080026b0e0c7c802a88cfe0001a2fcc4400460800815002160800cb010a8001e2ce05c003e0807121009110801031ee10012e0801db712046c8106aae2d8014c080259f0006d0821c0800089033f8883d815c42800220571ec000c1f42a4007240b91800240800b5162b2c0800808016e5086e108076080017b080025f00d1c5004e089e3ab0000d880480800fb53af8188096080e383000ce4801e08e3500062,
  0x8009430362c48020080139f1cbfc48036b1047800b80bde28004a080298f0102bc80060806bdb007778801603c0b4000c08001d307908c800608044ab003108800e0808ac700211c80100812e1b0003cc80141b5a0400100800445013c44815e0e496801f20802c410b55d4830c02f18c024008cd757000044808409950610000148034097bcc009e080285107d1e0812401a53800500801ebb0020688016386eec0006080373f007800800c06dae8004208921d70000248066080078b0035e8802a068d3c0008101fbc004008005fb0051fc800809f944004c07da0c00b40806745003414801e08012cd000f488006099b340006080ab0b0002d08014c7346800b8023778000e1cc6fc06b4101ffc004e0803509000cc88016112d34008c08001850464b4801c0803d0d005304802a08003ad242c588042d48c440002946cc00066080010f080045500d6cd0004,
  0x84067b0000d4803c0af36400760800161080065300fae100306dac4000140819eb3001bf8800a080337f01e0b4804a1415b000226dbcfc007a03aef800a27f09e400d8080059f1354c48028080474b000bc4804204c8900042100010d01449c80121032d800540470a00434081f2f50009b8822818c4280016193f8c00202d761c00b80410c400240801d71002b2c801e08000a3080028109a189000608009a9309c9c800e08f9c47000020800408e2780048084a080110b6556800a20800f4d025e7480fa0800b7b005f1080c8080023304bda080040801f6701f3f8801a48a4d4000a08115390003308060080146f00dc508014080098500c148817447f840003a043bfc008c0803f41001d9c83e8080065b4fc7ac82c608b1c8005e8d6924003020075400380801a2d045af4800a0797b8002a080030515d704802a166ad0006008009e30172b0801e,
  0x8001a53fe9b880120371dc0032027e0000461f7e14007408cd18300001c802808051a7030294801e12b400001a08040f9004dbc800c02952400e40800061083d4c86d808e694003408013931e4e2480060804f910019c8802c0806c670008f08004080748d000a688042096f81f00000c80247a3eec0066080003b0552908080080207700109082340805afd002228803008001eb0079e880100801e950015488002d959a40016080010f06c3d8800c08018d1011d6080240cd758000c1f23c000300727e00030080015b00d680801a9ef77c002208005ab005238801803cfa8006e084d8fd0002148028080463d031c7480620944f8000408000e90233a080240741a80026080132d003044800a0800c8300259880420fd29c000e06ab28013808043cf0058488852080050b255f1c803a08072a3001a70800c16ad7800723f273c0012083a5af0001b0808c08040910022e8802a,
  0x805b2b01a27080ee080184d000bdc800e080094f01a76881c001df880014225970020a05e34c021008046df0008d480ac02244c00380810e0700509c800408001010377dc800c0205a4004a0800065080015d067761002203d68c00a267f15801025b6f8c01ac3cbdec004602cd30007a0e9fb400d004d01c00541fac4c000e080229f005eb8808225527c00560a00d800900337b80024076b40011208001e7051ccc801a01d19800be04ed4400fedbc65000ca01f0a4003e0801147005de081aa08076210003f481c2873c680028080dfb7000f48807a035fd4006c09a37c008e080033d014af0801408012af03b588803412dd400042067314000c08001c962e7c480ae04cea80060d33f38006201bdfc01c8089f3c00f60801763014a2880340802273000c60804208019b1002de4802a,
  0xd7da5400100802077012b1c801e0d185000380800665006a008022082259100017480385dd12c002408037df01e6a4805e08d22800e0083b59d0002d8804c028b30008608001151730fc8132772a8003d201abdc02680385ec000201f018001208061c90042bc80482740340022036ff0000608012cd0087b4807a8a1db00160080c02900015080420800853329844803008006650042b48036080008b080019130900100021347bc004017a09c007402d704002808019c710521c801208025190c1fe08062925cfc00280800a6f1c9d6480540809f770009848060753dd402b408005930491cc816e080028707c8e08334080549d002d4880361a0c4c0002080120d0c50d8800a080008b161de4800e080184306da088018d26d580034d1f94000080aef5000060bdb74006a477150001208089db00039c805a080ec5d0004f8800c08001cfc239a08038,
  0x6e6dc01c808032cf004344815e080030100d43084249608e800302f8038003808004a91b8db880be0822fb100054c8032080c8ef0050a8804c0800617002580801408693650001b88034080006b0356d08008080160f1dbbe0803475f4c800740801e71000a30802261dacc003c0b8d040060031dac002c090d83d00002c801e086500f000080804201afb400220539b800440801e2b0b0d1080360826b9900007c801008004c716ac4c80446466fc007c080078bb0eac4801401d68400302178d4007c080545500035480386e93bc001c0800b990ac6a480680801ec5058454802e86cd30006e080008b01f1748046082d0110002b881741ed98000bc08000f1080029500eaf9004882bce800220803925000b3483d20800e59015b7082ee080499702568c801e080033701081880380b9af8000a096fcb700000c8020080c88d00017c801204739000e20803feb008d0c8062080098f007d48801e,
  0x23c9a0001208009f50193d480480a1b83300000c809c0800a132bd8d4807e080011908001f70148c90036b01144003c08065ff002f04802c0800af30044a480520811fa5001728801a180000757ac4c805e76954801f408104bf002c0081c608007bb00701480681ef47c001093b88c000c05085c008c08001df013114814a080051161b34082c40ced58005a080022d525434800c222bbc005e08020c5018f90803801f540005808000d301e7508006377ab400320800293036b60801c843fa8000608008f500471c81ec066b3402660800a857e87e8819652fbfc0008192cac000a08d0a80060085923f0000d88006a3f2b40012080653f000b28802c06ce600070d34c4000440810a6f001618805a091f54300002c8016080128f0015a8803608004d50083c4800e7afe1000240804681000458800a080118100cd5c803c0805d95013134803208645800c0022588005e,
  0x8099e50001d48020081e5b1000c94805a080045d00910081740f1e58007e0802f570232f4828693d83001e80800eef014e40804c080033b08003d101cc990054080811d010b00803c0e40d800ce02f20400dc081abe500008482b8082ee3500006c801e08001fd058e1880180429a8001412a55000280802f6f00cf60806e0da024001e5c8a68000608025ab0008b48004045ad400ba100004903a140801404c088001202aeec004e0800e5905d68880520805c7500aa04801a7da880001808027170190108012cc9e6c003a2d40f800860652b4001c0805ca7000d5c803e027fb800c6080fb9300588484140b75379000004801c03a3ec001a0800191025d3883300800277043868803a08011ef00f684805003027400120800f250100408052080002b0db74480ba08000e901171880247c9e6000441ee13800240807075000950800a0800fd903ec64803c9092f40072,
  0x28f9840186114b200136080079d0c426c825408027b9004ea4800a0800e09002898800e060bb400c42d6abc00546dae4400200bfb3400300804f910005ec801608013c3001260801ea06bb40042190aa000080800409026a10800408001f70142688024484740018208035e70545a481b4100003b03f0fc807a8116a00010aec240006e037d240022080032bd739a0809e09a8bc0040080006b14ea0481dc1bcfc4000c08008211a4ddc80e408b1c0500001480164121a0009c1567f8018c080153d001350814408052db01063880600f2e080044565d800010088c26d00006080783837f002a8081afe9000160805e046e540092045dc0002208002e3029e2c804e3f3ea0000e0803ae1002dac802201fb00003c0808fb70007c8803ca2ab90000e31ed94000c080085f09ffd48088080004f08005bf039865004a080006706c0688022,
  0x36a1000cc0800dc700b458810c70f38000b60805d67018e6c802408b0a91000014803c13476400120800b8d01f5d08004080035915481880c628080c00300d800c00982100d4001c08029a1044964803e055208000a08029d500477c8030080282100156c80780817d470011dc80f008becc00b60904e801ae1866cc019a08006bb004da880040d2030007808005293ec460801208156050009fc805063b8f400ba0370b8001608205bd000924801220bcf800ba080c3d1006f24809208009ad037a0081ba080013908001cd07589500063a158000142f0ab80070080022d00d638800c080025f013da0802a0816a6b00135c80680803d75000b148028082349d0009e4802c0dd354003402004c001a098a580018080136d001cd88082626d0c01080800161d2db3c82363b6338024a42bdb4013e05a138003e0fa7bc00300809d610011748018,
  0x8001252b559080820806c67015ccc80300802acd0c6534806c1eaa1c0090081c5df001b24800608109790039788006bf9ed4000e08001fd080068300ec81001e089eaf100003480220809c5f00a200800c08027e30287888024423ba0000e500d4c007208017e9012be0806a080022d052b5482ca080146f002e9880148a9b9000180805135000760800c08012b92debd8816c20e8f0000c0800a9f0054d881d008a036d000038847208026c300ca8c800807411c00b401d6b4002243cf6800180800fe928747880020296440012019ac0001e080099b01091c800c1e5b04001e0800551c41cb080ca046704008a08224870001688014159320006c47e018003c080476f000d10806a0801d9f0020ac8018878a9c0032080404304e998804c0800ffd01d190803675bc3401dc0800d810265dc8292c5c0e802785d2f68005e0807af900e2d4808c360d7c000408008e10528e48026,
  0x24c5001f808098f900026083960801279008174801208016db03a45080ac129dc8000c08040450016e0801a0803d6f03a9ac80ea0802b6d001eb8810e09c73d500001c802e08029d708dba0800642d4dc002402376c0008080155f07d02c80040dc2240044080017b0d332480340a0e86700000c8030080026502b764802a02c910009c338658007e0805a4d011de4800626241000721eb184000608200e70005a0803e759b9c000a05b71000062384dc006e0800a8107e8a8804011bf0801340808509005c808366062e6c00ee080015d0822788078080014b02ff2880740801c8110f1008040084c69d000180800c073938005408000c108001851ae441001227c60c008a5bff68002a08002b3005bec8020080089f2e076c80648f2c1400561b3280000ccbce180006080158f0026cc8022036108000807983800760806227006624807e080049d9ad6a08008,
  0x172ccc0256080074b08025082ee35a264014408008f9006b6480f8a0331c0024c8677c002e1e3858007e080109d14f154800e653c20000601fbbc0046080031313d32880020801619005674807e13596800a008078bf0003188006080010d014cac804e0802a970143a080da043774001c0802b3f0008c4801403c5cc00460800fd30018008002080062b342b1480461189b0003e61c3240010080595d0032ac803e08007ed00f988801e0800089029aa483b80d30bc00ec040d3c02504333d402a20ac810005e166b3c003c0808803000edc80480821f530006cc803e0800c6d0d35b0801008006fd00e850800e0460fc004831d5ac0064080831b0018cc80265de9f0000c0842c8001008001390800151090949001401ab30002208030910189e4805416a13c002a156f30001e080050355a3ac803e080b6ed000518807667a7b4009e,
  0x12c9d8002c08122270003b0801009a2900018080005902d8a0807e080c575000294806202336000240802e250006288018058e28000608008cb01a23c8040080dae700138c802a09fd080068021478002e10ea140032031768003c08000b503854080300367a0000a0801ca50030cc8042084344b0001c8800e1238a400480441ec0036601ed000c40208c8017c08008f9004c90826a08bd74004813ff9c01da0e6198021c08009438edb60800a0dd58c00246cda040080081b49d0000f480f6080e7df000fb8812008054df0005f8801c619fe00030080135d002dc0801e095184000608000e908000fb0b9b0900180800061216e28800e8a5ef4001c116994002c50049400041684a4000668ea28003c02bdd00012080023b00c054802a08009ef005a48801204b35400060800e17038c888002095ca40084,
  0x81e2e300027480121e7670000a08035a1044e44801402966c001e08002e306c7788040080401b04fbd88024517a70001808001191d35e0808cd1c648003a0800a3901cadc80240bdc3c000c1c785c001e08002bd071e08803c0803a03010a4080c6080074b001e9c800c0810271000474806208018070038c880340800b2900b310804a086a8c001c10000c106600c80f8080433900058c83a208073f3002ad082c436bfa802ac2f46b0001c0800bcb0073c880180a47a8000e03e23c0040080735b000f6c801e08043af017850802412b4d8001e0800c5f27984c801a01d2a800a008001070800133050239002c08005cf03880080180806f830019d080480851ee70002c080100800e8f003660807208003d1058644804a0de17800049395a000b408002d7007758803ca39a40079e13071c002a0800089025a10803008667cd000090801aa40404009c19fe04001e0235e80010,
  0x8c4ea400760809b9500b40080080b5430003602f6a4003a48ee500020081427f0015b0801c886968000c0aa8800002025f8400c6140f3000120800a610026fc806650000029995b0c00608010930066f480c00805eaf0055648108080b4f70001dc815a080030100591082a20722b4008a01fd9801e0d5b4b8008208002ab00b1b48024105a1400600805ba300108c804a0800fbb5c994880360846bbf0000948046080008303b400803008009f7255120802609b94400180803feb002c3c803c7d76bc00880800551168954801e084de000060800edb125f4c8054080022d00a32c801a0800989135c0880ea0800d8b0019348010383dcc001208018f5013fe0800808463d500005080125a8b94001610c200001808045f5013530806e01b20c03c0104fbc0136081325b000888810a085f4e500008c80520825d110006f08008080006d08000fb043e4100460f963c0020,
  0x8018e500654880540800d2110b7a08034083bbfd000108801213416c0038080e2cd0009f480660803a1303bd58803a0803199009cb4805c088af3100008c801e080745d01c430801808000bf02d40080403f7980006e925a24000c0806e3b00035c801e08001a311d730803a3eed64004216d598000835cb5800120800bfb12154c80042eec9c002c0800abd86c3148018080037707ae34800c090559b00001c80427f3e380250080044f175f08818c1f4340000208019970489f48018afe5840036082ef030000e0802a08a489700008c801850726c0010080159113ca0480d4080025f08006d3008f9d0010080e4e9000954800c08006ad299c94803e221ea00058083a69f0000f0801808000f102a9c0819e0c5ebc041a086f8f500015080022c1dac003c08672a30001cc8028080020b7e138c8014087040f000064804e080010d074140802a080015d0253dc8040080521b02cab4806e080dca9003490800a080213513341c8008,
  0x8012fd002640800c0a78c8002018c1e80048082f3570000b8807e08025f700062c80042d6e94001892d96c001a0820a4f0006b08036080723b0004dc80341e1914003e302f20060a08025e1083f6480680863ec0042046eb800ca08008f90129e48018080c99700063c806208011f5001730801008027c5002010802a0800eb70ba2ac807852b3cc00b63db3e000580800043d31a30808a0803e1d0084b4802c081b87700040c8066033cc8006008001f7012c28808e08094e700033c80b056380c00480801f4b02e84c803a96d6c80066021624052816a5440020080037107900c8084080040f005d9480045af72c001808079390098ac800c0800115035d6c80260d5de8004808597d3000158801e080026500632c801c3f603c000809f434003003d7b40006034108007202362400220cb79002d608060ad00147c801a08000d308001af0414510054,
  0x84e851000340806608035c30132d480040552fc0066080025f4a8da0809e082bb6b0004b4800408054530003cc812808f61400400800449013a0480fc0800241007d0480d20808639000e70802608155b90009d4801c05baf40030095c64002a0825caf000078811c08000e308000e56cc6810040114f0000ec146c3800600800283006fb882ec167850015e8bc8ac00281cbb94004211310000b009a060005e08007eb00207c800622855800080800fad1743088042084acc0024080bc8f0003348022080ff850005888062080179b000a34804e08006cd08bfd8813e098c4f700001c82a4080023310f404806c080014b2cb89c809e248d800096080018d06ba1c800c0800d2b26795c803a080c1190003488018026478004e080a6bb006a7480b0083af3d0000a48070128acc00a20806c97014f88838c308860003408095b10013088002235acc000a59d420003208008a5218564805e,
  0x5c5e700028059a00005a19fc7400240888753000084801e3d7448009c080031d005670803808004cd03bba0804043a82000740439b8002203201c001a080149f2c3e40806c177638004807e478001608013d51f851c800808001f71ad254806c4948fc001e080e53f0007788040b173c8004e07f47c00aa0800a9900b888804608018fd038f7c80180800115080025101106500a80807c49005f4c80de080015b58d85080740809c4d00e9488040080050b06d6988060080058f6a35d881ce03c86401b63823e000660800b11003834803008001cd080061f015e65003007d694008c0803127003f4c8036083cedb000070804808017a5000980801e08016ed01125480783e6104000408029030011ac80200800577006c34800c0295dc000608001af0800281077a990460205488000208a9bc00369e25880040080036d19bcd880c00800cc70e29c880b6080047f288ff4811ab7e7c8006c,
  0x801e2f03f57c801a04fae000180804e05020f908004080152501b708809c0859e9700003080980802113001180809008205af000860800a08013f300e21480060800be95319c0802608001d308003470236fd013c07bf9c00ba0b7f4801b257a85c063a7bced00032a4a05c0028080091d03c414801408001bb01a98480042f07e4000608217c1000cc08014080015d1bf958805a0603f4003405d69c000c08029ab057b0480b01afe94003c0807ef101058c80160801e4903ba608048581550005a080b54b000204801208056ad00b748801e08005ab04dea4802cbf15fc0004080100f240b4c80380857ce900002c803c1c7054007e08100c30001188054080005908001f3078491005802172003860829ec100050c83c008020c50b1fac8006080de6d001388803a0803d33042ec4807809fb8d500000c8066125d18003e0824ecf00012480d00800ddb00189c802c06b71c0024080c1e1002224806408051b90009248002,
  0x25cc68000c0f1b0000bc080004f080020b0844b9001e08077e90014b48370061a9400a4080127d010e7c801008000ad08003fd04518d0096080006d08003290499090014457c700046080003d08004cd0b3845002a0cab90009202754401140453f40004942234003c08a684002a08003970654f08002080fa7b0008e480160800fb51d5680800808004c1003dd0801c08069290106f880c008026ef032bc8802008039cd025c4881b408000c701bb7080c20803277085b64804e97f2b00028080139f108720805008001a3080028d00d601002a081515500014c802209737d10000188002ae3a94008e08000f1100b48801e05721c00840374dc000e082362d000068805e190a7c00de080086933399081200751b0028808001010178e0827e0c8f2b90000048088a9d76c008c18190c0018080b5a30011cc8066100000b45650080a20218ec00c008004cf23d134801c08003df64f59c8026ac361800820827a870002948030,
  0x80c18b000d80800e09429330000348066082d22f0000b880a008023950011888120bbd3b8012e08004e1072104818408012af00453c8012080c02f001770801808005992d7f20802c0804c8003c3c8cb003720800959028ec481201cb3ec00180bf44c01020865b7500002880de08002e7027dfc80280552cc00ba0801a05000a38802408012794471b0802608007cf04b4cc804c0ef52c002c089fa670000c480760800167023b68806e0cc844001e05023000040802a8b0063a88018082bc9d0000d8803c080024b03078080ce080024100ce3c802808053950163ec803048a5540026080017f5d78e880400800137013668837e0311f401d017f2cc02c8828abc00140800f3102c39c80100800295008124800cc38fc4000202f1c8009a0804109035b44806e08006a103e758802436ce8000120c9bb7b00000480a88dd8bc001e0806fd7001a90801cd6d0e8003edac7bc0082,
  0x8099bf000e9080103b235000020800e0900422c80b8080bae300027c800e08001cd5374c0802e0802e0700bc94819a080d9eb0080b08010022830003c148458003608000a7169344801801f974014c080189d000f8c80040821d6700018c802c080e4d30010ac80240801021024fec80120807d1d000ef8805808176cb00106880146190400040080078d01e840806e233c5c0082080c8d5001020805002c3c000ae0c92e4000c051824039c71779c0130080122b017dfc8068450f8c00280806a8d000f24801e08000610800397032779003e080c1150005bc804e01b5c000e80864d6900003080120a45a4002a03d548004e08014bd00db6c803c0800f6b01be94809898cbc4002e53f2c8002a080085f45dc8c809609ce001000018803e0802eb101378c809a324108007208030e5002ebc81820800acf11c440804c11b788004a080069d00291480049e8a1c000208013f90018588004,
  0x80038b0042788006cee77c003c041c4c0068c15434003c036d340046080279b0c38a0801408d2f800820800ae708c73c800608000e504081880324af49400a6119238004e088ebe50000248012082a9e9000168802a08000b308001390c1015006e02a4280070085c1c70000a8806c1d30700030080022304f0b0808a080013d00f51c800608001bb25b6f08032080025f15f164805a08527cf00023880882d3318002608001a5085f1c806a08f2c0500001880140800b2300bb60801c080553d0316f880320806c7700451c80d804229c0028092965300000c801815867c00120800f7f43ebd0803e0c124400fa08000250e3640821808130450000d082f22766fc0366083e61d000360800c080b2ff00ab78801e0620dc005604cea0001827901000428f206400049b5d4c00120800d2d00fa80800c1231c80068025cb8001808078fb00a3a8803404f5000008,
  0x12e65c0016096bc83000018804e03681c00623b62d80028081e5590014b8800208000470da35480220810e07000db0800e0cb73a300000480a20257b00046080003b08000b503d4dd00303389f400840a8cb40054080567100d71c80ec0802353037334817a1a243802220801981056e0c83947ff74c005c13328c00300800337b313ac801c08023b10c2424801808006070800761002de500620800c9d007be880cc0804bbb00d420802208064f7001c74802a361c08002007103800a82f34380094080004908000b504e8110014bddfb800341bc600006608358eb00015c800c09a09d100000c8024080015b1bf1d480541b791400c8ba0d7c004605ceb0001808005f30060608020080033508005e700afa1001802e3f0003a0424d4004203c2e8027208b82c007e0806ae7001478823401f4b002c4080033b08003e5006e190084080c4d300056080580818cdf0003f0801208002ab020bd4802a,
  0x90c68100003c80800801f7b00221c8028d8834c00560800f07003e6880400801127002688804219e62402186f47bc00e80804b4900174c82d808000d308001a30c09a50022155d900062bf6fa4000c1b24f4001c47a18c009c0802ac502edf480cc12402c00c61186e00020080055d2052a0802e1cd214000e08001e701a1c8802e08045c700342c80180d1904000202f728000608018a701a3ec80360e06600216284f5c00d81034bc00dc0807f3d0078fc80a808025cf00a1dc80b0080cbd500127c803c080025994da44803408346910004ec807a10a2b8001ca24ef000c8080008312980082fa241d5401d4c4b6ac00280c9edc0012080286700f810802a0801381009204802c5b006400ee08079cf000288819808032d100ff78800e080033500531480cc08006c5432c74802e4663c800440515200052081c1d1000084803c0590f40038,
  0x20e59c0054054f3c000208013572641708028080001f0ef100800208033a300075481183cfc84010a0800b030016188232080078b1656fc80440804b1301f93480ae08078e5000590800a05061c000204e2a8006004251800164a89ec014608004bd1275e0809a08016f92672c4812816bd1c019208190bb001ec8803c8fda4000ea0800bc30094cc80300814053002aac800a080aa95000c78802a4877dc001e08012af1a2e18802c08001e70ca5708016080872b007404807267e4800018080036d5e12b0802a080edd900297c807209e745d000018803601ea4401d6080b791003e0080180859c9b00007082be0801d7501c634805e01e9a80032743794001608017770009d880ae0807163002f7c81ac080017b0d4d2c804808225530006bc806a6ce67000620801f1b06280c80040800f3104127480120800029080006705a001003601dbbc010a080f4bd0039808064100025101f9c8800204cf9c0058,
  0x80058f10b9848050d7d3d4007c080085300876c800c0803871006f5480440809739008d34802e08005e74dd18080d8c3eb5000300435f0034408a3980058080033500a9088362082c1a70006ac816002f1fc0012759a50000602d804001a1e8ed000a20800d5502ebdc809c060fc4004c3bc79c001e01f8000060080051b0ce7c080120cb5bc00185498c400200802a8301ada48004082d4550003e48038c6385c00424cfdb000cc09dcb800ee08033ad026a5480660819f97000150803808000bf05e1008004a458780092080bc9900053c805a38b4e0002a092a39700004480e415386c043008002c50834fc802a08002510107d0801895f5e0000608022250033b48038b4346c002a7216d000481d8ac0000a0908055000054801a8112f8003a5eb0e401da080062328b2d08002781bd4000a23c838001e,
  0x192714001e164ee0003e07049c014a100000b08000436e4b3100c608026270fc31c80460369180030030138001e08344e30001a4801808294dd000c84800e4119d0002a080849500d2148076080a79300513080481802400078080a8e5009c90803c0ae678004e080031d0c2e14800206c548000c471fa0002e08002950e8e84800c08017e10bd02481fe080001108000bf0f78f1002a0801d1b006ce4802608006df036d30850808003a14806008050028a60001e01f67c002a0de35000460809e8f006234802c8ef994003a0800fb501f788805c3df3c0003c01d068001c0800515027750814c0758f8003c08000651a4700800408019a90053b880f008026c9022ba880200817a1d001568803c7d86600022952fbc00120800059037ae880620224d401920da0f0006c080eec90015b8801808008230032388024087621700014080a00801b7f033180801e08007092313248018,
  0x14ded4003c0c21ec002a080049d236f9081021662bc000a45d3f8003c08004634ecae08042080042d080083300366d00180800f6b4b3b1c812e0bf81000d00800f31047b508014188c680018019d0800ac080006b08000df16344100060800d5502484c801226a4b0003293f35c0006305260012008057e50025a083d008003b9015e40825e0bd8dc000608046e501aec8801208000fb08001670bab7d000208002650695f0800c3063880034020f100030333db00014a98b1800060800493009f2c801e080012508001c10ae401018618c944002208038cf0245d0803c09a548003e52dd1c005808b18d100002480ce9c6230013807fd000004080015d1456c880062a5cc4007808002e70220ec800c0e370c00800804d9b00080c803008019cf0158b484c80804ecd0149bc80100806f85004a04812608000e50fa878c02408000b33b1540800228ab040064080010d27d1ac800c,
  0x3a9ce8001602b0d402d0080003b0ad91c8014080c46f0001cc801c5c307c006e11e10000100800b6f00f060812c080296f01279880541f5c60001408047990226e880c0080dae7004808801c080089f7bae00800e02288c005817befc011a08004a3005d0082221cc704025806a134003209f6f8001e08076f101562c8024027d240012080f9a9000100801607d6c40096080011500fa08804a2a5edc01080a6894005808006a3080085f002bd500f20800107039f70806c08dc05b000028800c5e9b80001601995c0056203a280070971bf8002a1b8c640128080360500ec2c81ae22f308002a0800a7b02c8d4805a30c0c0004408005b311e1f8800a08004070b6454803208047050017c08090452260001808008411bc1d080960800f4d17033c800c1e24f401f65a444002fa08023270e396480060af140000805a5b0005a,
  0x511bb0025e12ce0c0094080013d10443c806608001bb012120800611f814000e03b2e800040800cf1002610802a0a1e8c00140800d03002134802208002ef71ca9083f608000890c011483020800ffb463880800c4620f800d00807b190005e88018019f9800141b82900078026180000a3430bc003008298ff0002948054080121d015c54801a081819d0025d080700855f6d000330800811fbc0017208001fd08002870075e500140aa80c000a08000ad079860801e080003b65b9a480545695d4005004d074000482686c000e0809f3700ec08802a1439ec00960885a23000058802e080059500da3480440221d4007e0eb3a800d67e795c000c0803b7100d05c800e59abd800220800b03001d7c80b608003730057f884500803e050079e8808808001bb05c7d88054080c1730003f0804a13016c007285b4a8004c0801795029a6080142fb8580078,
  0x8852800c61aedd400cc074b4c01720801c3310ca4080e00248000100080121f0012008012085f3d100006c803c0873cb1000054806208285d300046081600869a0008a08004fd0049d480de080041b619470803208013f303b6e4806a03da58000e080b27b0087bc804222dac80112080518f01194c80a2080018555707081c80803ebf00a8c0812c080a88f00c738800e0cc1f40024993644000c080169724f6d48006042ce0002ed436ac001408143270001ac808a0857a43000088839069ecf800eec9fc9c0032080004f069b98801c01ec30006603849c006203f16000362de9140082080069d3439508008507820006c0801d8708e55881c695184c00d2479d1800440801723002d1080ba290fe400603042140004080a0db00221480140362e40066080004308002a5224f21001c01de080018770388002a1d02bc004a,
  0x80008919093882940ccf600054080040fc53f88800e080756b001a0c80720804919000b9880fa0803847033da480664842780012081e60d0000cc803208032cf0005b0800c04aa08002803280800cc0a3f5000d808003470255c0805008011f51101e080780826251000070809c9d6688009008030df0006988018083ae1f0000588024080223100166080720801d710135bc8036074a10006a080238f01866c801ad80c380024080085f016e408058080004703cc9080b4080021d18e5f8810817a52801b808005fb0217d8818c0806fe3005ab080ac08066b90007f880c0425a7801c40800821007eb0800a080153d0160d4801221c8280020080d37500050880040acef000c02ee2d00014bae938004e4704a4004c9fdc2c011c05b2dc00e208003cb003ca880600396480138080224b10af88801408023530f940080c0080139f00d18081200818643000bc0803a03b8440002,
  0x53de4004208013bb03559880360801e250a6e548036080080f0137a0805c0800397041d98803a0800779a0bf6c812c079bcc00cea78040008a080eac500619c815c0800133080033d02cf9d003a08001378dfc0080780800089038cd0805008047fb003ef080241794e800422fa04400583ebadc00480800283295644801208000532382c081400802c3500b44084d40327e8000a0800a3d0029ac8012278820000c080d433002ef8803c276f90004e0800035048dd480440800641022f24806418a0ec003c127dac00800800455143dc4804c13be6400121a5f500038080088378aac082700801021350e60801c080107b0023288020d5c8d8003a0835a53000654800c080017b1eafa4801a0812e0b001aa880ac08008bf00ad70801220007c00740806fbf00232c80061062380016739b0c00126e728800a410000350e33e0807e0803d3f02bc3c805e080129700d96881aa0417e40186,
  0x3a2b9c001e097600000608006790059fc80340808a4004408005db00fd6c80e20801d710015c0804e081cc5b000cb48084b1453c007e099a2001d0624500041820f4f0009608023830d8f6c80060857e800140344500042025034000a0846e59000048801a08001af08002b300b3ed000a7c7c70001408602830000c88004080119b01a4608074087dec1000028805a0ffd0c00c6080bb4b0033f880fc48544000dc082a7ff0009d8804a22127c001869e3d4000c081cfdf000dfc80a878db5c001e08001e70079a0807c888cd8000c1b60f000560800fa10ccc0480160cd3c8001408047b10058f0807608023bf0efed480720807e01007ec080680811ff9001790802a184534026a0fb708016808008051f9fd882d408571c30000308062080008908002a509257d00520800061080025720fcb9000208008e900915480be0803d19010db8804a04999c004808016152564448004,
  0x1b499400820801bef00cac8803c0800355019a7080a408410ab000188800a4e4bb40008080e1fd0001f4801e080ea4d0005c8803c0800e8f00343080400805a290005108030080024b011970805c350168000a27f3540026cd8b98001202de740028080002f0800043d33525000e034a1801fe08149c50003dc819e125e9002ac0a2d2d900000880100800d3d00c618809c1a47e0006c10a8680026081429f0004c4807608004cf0374d0805a0800fa320cd2480180801efd0019ec802005fcec0010080038f1b8a3c80ae0800cc700147080080895eff000020804c546d08005c08003b30a8f70802801b300015629b08c02180f173c002a080279b00253081ce82b10c00962dce48001011ecf8008408004931b7ce0812e080020b13f4b48006080bde3009ab8801e065a94000a0800f5b000f48802a773094002a031c8001140e1fd800069bec5c0008,
  0x8c6ac7000078805a0800e6b457194809e081bfb500014880520813d57001cd48078190f8c01e8080a44d000c8c803408007c90056048008080069d017bdc802208018d901c12882640800f071f3fe0821c0801dc504f6688126082191300008480c0086ee990000b4800c080006b08004cf03fd8d003eccc5f80024463fc0001e08005cb003afc808a08001c10108d08036080622100040480280af52400c6037668000c023d900192191a9c001208002395258b8800208664ab00007c809008073bd0147048040034074003808002f5080049d013e65000c0cd76c004892d0a4003a02fd7800500820c1b0000c8803009f906d00000880600803bd703a6a881780804fbb00796885dc081f7e10002d0802a030654000208370c700017880284feac8000e047c74006414eb24000e080356f00eca8801008cc479000018805a0a1d57f00000c800208053ef020ad080549c158800f4080127d047ca080c008440e10001e080da,
  0x15ee08004a754b0400ba08005ab01bf20801008001c92c3d0080189d5ab0001a08009e301c4bc8016059250001a2e58cc006415caec001e114588005408002f91978b0802a080040f2007fc80cc08d48c9000054803608027ef00dc9880840804e670005708006193a3400141fad4c0036080a207001d50805a080022303d244805808024d706e07c80ba0800089071bc880060292140024080052f07cfec8050c187ac000a08024d9000ff08030080014b03db9080140e1598000a6bf8440060080160f003bac809e0802e2d092128844808296801e208242cb00062c800435e68c007e08003d1ae1140812603965400080c70f4011a08007458954f0803c1ed85800180894cdf000058803c361450006005eb100018080b6830018e0804c03c318004208011270034bc800c0a55c40006080045d00d92080320800a8b006b9c80dc0816c03000c848066,
  0x804369040768801e084b45500017c804e080a45900025080181d764000280803db5010470808a0800a99012354801e0801025036ba0800c086a28f000048800cda10900014081f68000a0201540012080012509c750800608100c300027c806008009f586061c8068905aac004008002dd1a6b2c80e457d80c040e80f1f000540c73c800fc0800a671b6e7082f4080011b00e71880860806a8d00130c802e4ca5e00054084f2010001f8806808263f300059880040800b5d00eb2080080bb030002208000e33a8444800603ad4000440dedd8001818092800120800065080038f054efd006c158e9c002a08000ef6ab788803a70f86c005c0800397022984802a50bdf8000c0e1a60001808002590cd1b080180849c85000040803c2d8738006c1515d00082080ea71005a3c802608033a30007a081920f29cc00e428522c018c0801aa70af2f4847a2dde580040,
  0xaed6800380800e2f14f0c88016a4b854004808009f70780e4801a04283800a825b7d800ac08077c500546080b60801f1b00074c8186075ae803a80c31580258024b6800a608047fb03330c8038099e45b000014804008020fb0e1dec801e080041b0f8c708030268470002a0227dc005408005d5184e0c801476bd24004028c62c0012110e68000c081045300015080020838639000094804622e960003808000f101eb908078dacf0000760840b9d00006c8060080166900b37c80540cfc3c00140811351003a3c800a0800af19250b08032080507100299c8004140ed400500912ec00160800cb500b35880380820309000898803a08005030035f480544f5e1c027e0800a3d0949d085580802d7101a0008006082c9830000ac801c02f3f4002411ac6c0002080315d04e61080041e2268009c07a490005c04ffa801866fef240012,
  0x65ca006540289c80072085ceeb0002c4801402d2240016081c30300168080020800b1b034514806c08039af0015a4801c08fea4002c0816f5100176c8006c7db28003c080008908006ad032ab1002a08006f705c1d48018088f9e1000034807208003cb2b8b688040482bf8006c02e770000c080062321fbe8809c02da8000241084c80026039efc003c080302900647c803a08004b1003c00811c0e4ba80036080059f08007370037ad00042dd92c008c0a23a40024020794008e033108008008993806d20808f4b004094801e0800757a44ad8801e0d4e8400400801c4f00a224802408002bd03468c80180802501016c8c802a080014bd4481080c208007e106badc802e08002b3058110804808004e101d400805a02c52c0032085136100036880240800a1f1afba080660817177000244802a0800a8500fe808048309b90000a7881fc001e82f620001e2dd4ac001e,
  0x2a78b000346d26d80026083143500077c801c10e21c004e0499c8001820edb800083aa048005a090ebad00001480120800d8d004570801601c32c013a08002b300b39080040801a2f004de880a20a40c4002c0850c690000ec800a080050bb04018801a10a054003c08029d500193c801608001850784e08002080066502bf9c801e1384a000a602d38401e008010b11299cc82c40809ebf0003cc819a0802033002cc880fa084d68f00005483560801b3b0045c88006080029303dad4802e080a26b0001b0800ecfef3c0024080232f00122c8060080235100346c80520801e250059e8800608000430f546c8014080e0f300052c801e08004d51ec02880040800cf70493b080380342a0002a080032900b5cc805458def40076024fd8002645e00c001c261bf400ae0fde1800e68a70f4000c08012d100e2b4807c0800da303ba8481ce080026b86952080f225e44c008e,
  0x2f4a9800503560680052080637d0102fc8134047c6c0024089ebcd00007c801e0805f7b00855880ea0835ac7000094811888758c00900806caf0014c4803e7fcd68004e051ee400160803805009ed08012356e4400f6080076137d940813a0803ea100843484d811fe5c00302794440002080051704f3b880340ac7700090083b7fb0005d0805003d330003408019cf001f68800eae053c003a7cff680042c7401c0002085a8bf000050808a080098f09089c800a08002f56187c88018084a4cb0003188002080728f00b8dc8024080007108002c5099d05007608008cb14598080c26bc44400f608073810008b080229ca50c00081e5104000a02c628003009b0f6500001880020ac184001e072448001223bd4400280800a5700f4a4801a021b200004078f180018080102b000fa881700364480124080017b082b008006050e440662,
  0x8043e7001cd4821e171aa8005203caec0014081d3050004e4803c0ec1f40018bc154400360808ac100510880960810e1d000134835a08028bd0031d8814a7d5ba400580825f07000084800e0226b800646a5750001a0bac8c000a048d3800320c212c00160802e1f0009d8800e0804a7d019504800a07f42800720c05340032060020003408000bf01abf8802a5a15b4003c06ce3400d808ab21500002483c0083ad2f0006fc805c080076101651c801220e6a000160800a3d01e7bc80c80801ad5066e54800a3787500008186ac000180760f00058280000308000adbfdba100080801a9301b430804c08d5ec900001881142168d003c03d95f0002c0800abd031b58801e5968cc005404c67c000408006cd0065c480140f76c4000a0855f450001b080320800409061484802a0808015000268806c0800115080022d016d810042117e54000a,
  0x1ccc4032486825c021005349400223ad778003608002e78bfb54801e08a45610000608024091a04f0000188006104ba4001409d72400720800713accfc0802408000a3035f48811833ac98002a020a8400147754e40028080074b27615c8014080075138c15c800c026a4c003c06ead4000a08000bf0b3130806c08001cd0109688024080191b0016b081220800425560fbc807ea3ee5000281ce480000612852c001ecaff0800200801e4d0581a883a208000ef08004cf02072d00c40802831001a4c802a4a55d801680d7e3802fa0801da7004104807e03bb0800424912bc0050082b67f000224803023276c00660aa50d10000088004788c40002a02b14c005c08cbac003a08003dfad8a4080126b6f4c003e0801fe10013608004358f98001408020b90148f0804e9212d4000c8b652c005a915da8015a,
  0xb3e38000e37ff7c02f8080eec9000aa4832a0587e8018885c3280046449694001808209dd000444801a06a35800604d79e8000a08003b32af95480120801c4b0070b0805c1670d800187d59180042080332b02cca4801c0800ed103de54805048679c0024193424005e0801bf709b44881aa08407c5000114802c01dec4000c080150b003584800a245c70004408037f30019b8805404b440010208024850145b482da080039708d5b8802c08013df109ed0817211990400060802cff000b4081a408021130142f8815803da38002401a180000c0802dd300df8880100803059003378803c0b12d000180577e0009e080007f07a51c803444d7bc00920826fb90001a880100820f830000a88006080078d03d3ec80681409fc007c0800e9b002fc480c87b5414009c080dc3f007d248090084d951000344822c080062300705c80e40802e03029d548074,
  0x8022b7002c10804a0de3d40094034c2c0120080025776956c815c037eb4001808028bd0079448020a2b53c0078080671300154c804e08003ad50c78081360801795011154816a07ab40002e0340bc006e08001330af348801cc63e7000200801837004510802a3a6afc00280803c71000714803c0c276c00780834f55000054800202458002580b861000060e4d7c005860e664009c08025b10005f480920805f47002af8809608016750da9448034080129704494c809208001b1105500806627f164010e2059b801fcc1b4e0002050e7e001680800e5d00c2b080c02fbb70003a08009070825b4805a080163d004998806c10dcd000060800b8d00570c80860800463026d088028080098f007338805c0c8ff000345c3cb8005680bf6c00280e9dfc000c0800f5b020b5c80260800ce3003658800a0801091007254806e0801a110077988028,
  0x73c184000a081d72f0007f880800af6bdb0000088070371298000e53c41c001c0a446c0002080015b0147b0810202196400340800acf001a6480620802ab90403c0803c080040902a8a8821c241cd006ae0490b4005853dc84003208000351fc520800405c9580036026db4002408ed61f00006c804a08036350376d080042f10d8002a097674006e043108001e080085d4132548040049614002a537bb800840844df100018080300800265010fe0803008098cf0006c0800c4b3318000e081a65f000de480225b4f58002a0803dc900d1c4801808004cd056ea4801808645dd0000cc801a0802cdb063c20801008004a30fa14080320265fc007008025190145ec807a07c92800f608013870057bc80840813bd10001c48132080006704de70c0100bab100044080040f305a6880b20c3b040096080127900304881400283480052080f6610013148012,
  0x80025f024600802c0f92f8000608017b3000a7c80280844cef0000cc801a080023b01cb988018080084161c5b8806a0802add00278480d80802e01001e3c803008001510382ec80cc0801ea10367bc80e608006a10108e0803a2e6cec008644b0a0007c0e8bd8005403d98000120b2b9c0072080701901ab988044b98bd0000adc0374001456232400421cf91000040807dcb0011e8800c078030005a14a80400180a2b4c007e066e100036080b7550034d4800e08034370765b8801c08000250726f0837e3a503c02ea08046b1000be080180a3ec7b000010800408043c701900880b408002e7080033700540103300fc5a000360810c5b00033c801a034f000030080f8d10036e080d20800fef08561c800c028394001008051f7000ce4804401a714002403906400360805cf9000298800a0800cbb02c79c80360a1ef800021cb43c00060800359024bf8801e,
  0x5661c001403a78c001c08001c1aa8d1c81383f66b4002c315f04000a080551b0012308080080007f080530801eda32f40048358e74000a08006f10201308030099810004e0d4274002c08bbdb3000044802e033900002a1608e400960800557014b8080b40c0678052e08006cd02610c80061a52f000080c7be0008e0802615001f4480620f914000520800cb30021b4803805fa8c005e58f5f003fc08f041300001880060800551025a948012080025102ee18800e08002a502cd2c800c0800df30069bc801e08001f7028dd8802e08002bd192d14802608089cf00b750800608005d101396480548f1d540036052310006a080017500f0fc804a0d70f8002808002c5032538845c083cda9000360804a44734c001c080002f20135480620800427005ef08186080144500133c80de08005570043a881bc01cc90015a2b6fec0018080008904a3348036,
  0x8013d500ce7080180801dc50464a0808a14742c002a08011630af9088026080188501aa04800c08010bb518d4c8078083898100038c80b2080240503264080f0067020000808001073d7150804808000fb078dc080040eb158000608098c300a6a480c808011270010f4806608001610800355010cf100160853bc001e365a78001e080064d004b9c801818a314002c080399b01aa748052080059f01188082ee0807303000eac808c26f17c012c0c689c002e0820af1000bb8803c0800ce5268c20842808003010081708036080122b03b7348036026ba80016080199900366c80261e0340002e4b2574002c0834d4002a0ad938006a08ff3400080acff4007c020cdc002a081fdf90003a88074607ca00052080001f0868d4803c5713140152aac9e0025858273003960804c07000694803608059d1001088803a065cac002c080011b066bcc802807520400d8,
  0x8000e5019ebc8012080337300fba88034080016700dda080300bc640000802d730004040875000a8080edc5000120802036fda00042080013913dbfc809a080a24d00a87881866a52c4016408005150046b4808e0802a6b0005b880080800e35011878800408009f70326a082a2ab670c007e08001c10295608040080060d104160829008007db01ed008018188bd00028337380001e080025f134d3c80180805afd0078cc8014d05d3c009608018fd005ec08030080032b009e208048080fbf3000110804c0944b8002a0805bd50094d4802c030e240046080004f080038b08dc01008c0809319001bc880b40800871b58080801c08009552b4c2880de083135500011480c62e3e0000c608013f9001f2c801e18b7a8000293da4400c6080035b55976880d2d66c6c0234080e7fb0010c484e603f2b0000c08004a305a7a8800a080083f008124802c06d2d400102012dc002a08bcc80024,
  0x10116c0038080dcf90002248012088f32f00003880280800a6165af488060080127118c378800602d9fc001238239800c81586a8007e4f79a40048080114510327c81420800d850013f881ac080062f0242208022080046302c3ac800e0800f3100254080ae080062300496c805a0a4050006a08004cf31014c82940229bc0074080029508004c100826d002e08000950296d08014080085f004448800c0855d00084420308000a08000bf01ae44800e0800df3001c88803c199180002e0802a9d03fccc800e0808fd5000ea880420800cf70518fc801e1a2018001c40bed0009c08073c90033d8802c8b3e8000522cdffc010a01bd28044408010510021408046144dd400480ca9740056080071f022b288030667c4800220801bd900c11480200800a8b001e94809408007db00a65c80e603496001e07c2f2000a008016ed001da0802404f2d8001408005931469b08042,
  0x80051501c728801208011c304be1c802408005d130972c806808008e100ffbc807e08070ab012b80800a088f159000024807e08000d31e8d9080ae080534b00129c809e08004c100a1f8806a08004930032f4801408080f500424c8024078e8c008208012c1005fd0816208033c106429c801a0800089080025f0bcd39003619a5040028080167500bfac802a0f18d8013a0802911020834805e297198002a384ce4001e080001d08000650a5529004408005b38341c0802a08000b5080010723ede50162077e8800723acb1405202a9324003216a120005a082ec1f000244807081b31c002a3e0928000ed11584004212f4e8002e08558f500029480c608001c90b2cb08048100002f08000b30758a10050d327000078133f300012080dbc700016c802e08c1ba70000908018c358e0000c080034708005c900b83900b60814281001fac8010080017ba8fc5480180802e5b0059348062732008003c0c0e90003c080009d01c1388076,
  0x800eb901b72c8014c5f30c003608001f7539c18800cd4c6f0000a30a854001408006490f7724804808052090005a480420802467005f608066080010109f7f4800a01a400002a0803a03000984807e2aeaf0006608000f104716c805a141450004e080ee7300534c80fe0803259024ad88058d96ea800da01dee40286023568001a0be85c002a08004cd0063a0808808d0300140082b10041e7dd60c007a080136d013460801e08004a30042d4801808012b5109774802208001eb00cb108012083ccf70000b4802008029750bc4dc801c040e0c005a10000430d21e0803208003c700bf54800406a0bc000608001b163f3a88036080565d000e648006080004908000c50ee8910030080102504509080180808df7000360803008006d3009600805c0800985010e68833c08010c9000f508082c6cfb4000e080091d0799d0800a37caf4004208001670800295084199009e080037301d084819267a7280280,
  0x874d7d00002480140805ced000574803c0c4744001608004630124088048080049d04fde88048080f79f0009a880360800be90943bc802a395d780186080132700396c800c1c8e040014626444068408032c900b284804e3f4fd80036080d12d00559c802a08001010800355017249002e18d1340026082061700035080900800c11003650803a2b41fc001826b7ac00680c1e43b00000480063b063000b826d780009c0800d0f0458e8806277e694001295ea200036164d5c001c09448830000248038bf89dc008e626d300014080005308001b71e22d90040085d673000108804208227ff000294802a08012230581d08138360fc003b0086152300016083700800a9f84e700802001acc0002822c1d0000201ee0c00121eb5b8000a080013705670c804a144ee0000a0832f93000054801e24f510000e0804369009f04800c08029870a74f4802a04784801f6,
  0x8432d90000b4802c08194e30000a4800416098c00900305f400240909619000054801e058d10002c065788001c08020a1005dc0806c0800aaba4f508802008029d700084880b8080040902c8988116328f7c00b2383ad803240800a7b002fa080b41e583800500801727009db8801804cc58000a1df3c40032080f2ef0011f0804c080191b0246d88014028e7000280cb220001402b978003c08001670ad38080060d35a400520807fed000ed0806c1453980008082e46b00026880360800713a9cd2c80461cd79000080800c9503ade080160783cc01a003ca5402226deb50014804ff2002963124840168080b05100208c80420800f0d05e7e080660a795c004e080092b011c3880ac0804bf700666081400800bf5127520801008002ef0decc080060800af3031dc4803c01a94c0014080015b017bcc802812eb7400060ea3a80012,
  0x88ffd700006c807e6258f00060080103f000ff080140800e9b003b38802808004551ad3a881100800859042bc880dc0809c01009a2080481438b0000e04e86c004205db50003608003fb080040f00bc6d00a06c15e4001ec9b02801828501a4009a0d5db00054100001d369978817c04bc70001c08003730e80f8800e080713300e4c48028072354009e2299100016036b0400ba08000970800329023cd1013408008e90c6bc8808e080317300560480cc27e694002c04a504002a041f7800120c10cc0046501a980018080136d025c6883021ea78c0280080611b00537c800208020c50007c080220d950c006857b1640016021900000e081195f0001ac800a080026b02289080380821ca10000e0803008053ff001000826201c71c00265d36d000f01b11b000f4081363f0023888054080025902718080aa228854000609e96000a6,
  0x3233402d20800949031dc8801e066e0c0010080019166c42c802412d2e400063a2ca8008c026750005208001c9187fbc80380801e6d04352c801e08031a9081a0080180800107918830802e02a804000208001619df0d0801209247c00780c262c000614c830007608014e70166ec80ba08000f101a8508180080848b000ab080388ca080003683e8140006080220300d838803665f984003008001850234748016303d5000060829d070004d48032080023318d16080820abd83900000c80600859e010001d4807254cfd805420807271003514801209bc5000240803b390033c880100806d99003ac8802608116590005a4801c080018d7bebd4802608013190223b8800401af7000120ced9c0032024d88006c100001dc8545083ae080232f0078dc80640848dc0026084f7a70002c080600f9080005808001d300c0f080421f4f4c00ea3e8e480006,
  0x8017ff001dc4803c0800db7027a74803608000dfb5c4b88038082cc0b000118801c0210f000ae0800e356ac9ec801a08026d503158080840801a51000988801224bf3c002a080002508003970b9f01001e05b34c004e0803f7900329880160800a4900f21c80500800a7500cf44805e8e69e0003808c5a73000050801e08d1d29000014819032f94c01ee0c7b98026a0b510c02ec080004706d7f480020428180028133ba80014223310002a3afc84001008177df0015cc800c0809c9700a7dc800808026dd00305c803a5b8fc0002008004c7003980800a4ebcf40014080024100fadc80160801c4b0488b8802008004cf01c4d8800a099d51f00000c80541c485c00780230c4000e1fb6b000b208024af004a4c8018a07874003817311c003608051110336e0801c020178000c01c3b000aa080051500d72c801c679c44011608027a701fd38825c081f00d0013208312,
  0x80061f06b150803cc9e008009608049b5000454802e08830c50000f08012080006d08000bf04ba7500960800059029c40810408015cd001ac8800a08023450400bc80ae0995f0d000018807a1f77d4000408091d9001f44803e080014b06de7083480503c00048084252300007083120800fa31e477482a0080597b0046b48004b2b87c00321761e0000408365f900004880540802a55003990801e0818dc9000cb48026080060702f9688028080c641001068800c0812ef50000c080140801231000c388042a7f36c001006728400360238f8003602388c0032081b67d000158804607d5ec004e0807033019d70800c0801f9715ba18804e08002cf053a0c812c08044bf017d54800202ae00003408018d1000df880569815fc0094080195b0031448318032f64016a08501b90000408028ac0470016e080685700243c802004702c00120800e7100e0f0800a08014712950ec807a0809e0b001f188022081d8bb00009c8024,
  0x8149c5000f6083540350880026081ac150001b4805a0800883002458801054fa68005c080095503fca080520800d130431dc833c08217d900137480081de63400b408085db0001e48040291e4c005633b96000420251740004080e42300039c80024e6dd000580386a000181ceab0007e07d394004808056e700b7fc80d407e4cc0214776ae40092080017b020d50822608000c708334c8002080085d00e7a0803ab02df4000c080a463000204804e08062e9002058802c080067902dfe0803c10f0e8005a0725cc0018080b82b00398c807c04abbc000697800001443a38a8013808097c3010bd8815802876802c2a2c0cc00cc087d740020b6c09c001e080135d15004081240800647007818805a0763440006213b28003808006fb005af8804e01bb2c00f60adcc000520d36bc00480809cd7001a94803e,
  0x801fe70009248078080003d0800095161bed012c4bbbbc00c6c7cf20018603003c000e08015b50435888060776d28000c080024b0f262080480802ba30362b080846a5c280378080253d07a1c880107fc428002aa6a87400e0050774011e080017b01231880321e959c000c0800fbb0bf78c80480804783001a2480a008009f5073f2c80360a0830001803288000f810fbd00034084a38006e08006f100707c82b87107ec0010651294001e08000e5011e80806008045130065408008100610002e9ef90400381770dc00e408eff401e610a4d000d808001390119e080040804625034308806c12fe40006608072b30003b4807208006b9029cd0816a334a8c001e08059b3000500802a0d628c0100080091d8d62dc804a0800b15007628801c080010f712e60800c061578001e08000a301e51c8012080028103b088801e08002dd0369fc8066,
  0x801d87058b90800e080b0ed002fb4801e081fddb000d78804c2bb1e003a83bbef0030c087fa80014560c50004e19d9a400480965ec00040917340072080145900139880200800b7b17f9c880580800f4f0019988030080aa47006b58800808002a102189880340802e25010b3080080800b8d006e208018023150010047bd10001ad0d3cc0004c81d5c001470dddc00606cbe5400580807a0f0086dc80300bc6c4006c054dd4005c080df5500715c80120800871001ca8805408009ad0539e08096086a3250000448198081c8df000154805a080cea50005f081680802ddf0008c0833c080c9eb000c288126080006708002bd095625004610000717a1d50803c081a309001098801a08070f900128c8016088f87300007880540801bd70ee7d0807207aa8400680813d15000d648088438da40036594540000c080be93002fb8803601dd3c003c08002c500e364801433de7c0034,
  0x80022d02c22880480808293012278801c51f2100014737c18004808029a1001888803408059ff0014708008080015d021ca0800a0803f79000e4c8008427c9c003c3219c4000a022350001808012b50023408038269830002e01b21c001a01b1c000043f67f80042085e87d00003c80c208001fd080038f018e3100ee08124ab0002dc8128080035f00e05c802473ec74000410251c004808001857d8f5c804e083fb09000108801a0d43cc00c408193db00012c804e7f0a100074080084156f678811803f828001808ffb11000018801410000670377c08084050e88003407e330007803846000f818dd50025c08698d10001c881040d89b0000619c01c002205e7a00054023b3800484be08800960801e2b00b52c803210000f10bee388012814eac005a08039790137c080540262a800b4185ed001ea080e29d000c3c8006,
  0x8023b101cfc88002d623ec00401aa90c0006080bf5d000168806208006fb1b21d4801656dc18001408001eb0105408054086338300006880360817dc100019c80640821419000f54800c080027700fb7c8002c8d1a800c001d378003c080028d07351080180815c8f0009a080280802047033750800e11e124001e215c3800a002bab8023a0800e5d00438c84da0800c91037e3082a608010210175a480142cd86c0012080035f08005e700845900280801639041c588014650e000048306410000a0ca6bc0020082a8e700018480060ce3b0003c080085d004588809a0803121005afc801e066c1800440806aa30005e0801691533c00680b937190000048048aeaccc00360804121000d2880c40800a6f1cbf608008635ef00004080026bb2a418810229520c003208006cd005320801e080beb5005b0480e40819a2700070c80820b962801640801da50008b083460800bb7070c5c8416,
  0x80a1e30001f0801e083d6a90003948024080092b00fa64800a1e142800a80801c45006c188018080715f007ed880440800fa701b170809008028970181708018cc1ba0002e0804087003b6480c20807dad000f808180080f7e7005180832a08017cb06edc484ae022650000e080191b0093a48006080a3e10002a880040807e550008a080240800c415c0aa881b80824e83000758800408001f70800277008fa10078080385306cf3080420825b310001a4801808023c903b3ac8006041cd0000e080348100050c800a2fd60000120800347004ddc8020080351d0004dc8006080cf3b004b50803a02f4fc00020a75a80046093e04002c16732c00420800fbb00253080180800097079e80811846fdd0006c08000bf08000c1047629001210001a30b7ffc8014096e61f00001480900810e77002da480dc080092503b8ec80d2100023306f8d0836619497c024886a30400180b6e0c002408233b700023c80700800dfd020c4c801e080076d03a5c0806c,
  0x8000df01456480900ba74c001c05268c00f80801b9100215c801e02172800ac0e6880003c08037f703751880029f6214001e0a364800640a47000008081d177001330813643b4740084080527301f83c8224080346d00377c83e81b35f40002732ce0001e4c28bc00720805bf10004408010432d200008a1e5b00006080be9f0002cc800a081c631000570800e080b58700059c80b21a973000a80dc0e000d40801a4d001298801c4d55c0000608013430c612c8042080016100a5f0801e080015d08003cb02c4fd007825cd94000808020b90044548028100001354722480aa279b9006545c13f8000a080a0f300957c802025e52c000408005ab00423c801408004450671d480c40800da30cfe7c801e15ca2000e4033408001a0800943364b14806c0803c5300c7b4803a08002590e4408802a6cef04003e080cf5f001d78802e08006fb0148d4800e,
  0x8026d50295e481ce0ec12000103ea6c0003c0805fbd0064c8801e0800ec3015b9480080800059249d1c80040800137080018501032d000c079494001a01ddf80028031c68003e069a7c04ea05ae880018c237a800741bde10007808003df007d00816c08030910444788050090848000a08055f300129c800e0ac5e80028040ae8002a0801ecb000834805008032b300cecc80160805e5700085880080417f8001c080062f00fba080322e0aec01ae045d20001a0c106c00041ada440024059d3c003208007270046b8801c0498c000060808b210010d480aa08038410738e080ba081364009c080014b00b91481cc0ab7d4021e0806fa30048a0805808227a5000c3080680800b65239aa08004046ab8002a30f1740066679ae8030e0818ead0000d4800a08003df08a9d8801a02a1ac0016d963c800240800dbd039ba08002,
  0x8790b7000030806808010c9011c808070369420005007eb00025836a91000100fba9000de0801b83164034822e0837b2b00007880d4080a2310003d0802812a620011608004270a0334803639aef8016c080155f0acfb08158080016f1d4e00801c03b5380050388c18001e05a0dc003a08001076ac1b8803c678c00000e08005030fba8c8030081943b001b4480160600a800240804c1b0210908042080007109c15c8042086da8004a08003df67c4e481ea08000bf08002bd0181e100560800599002c9c804e6f1688002a24db8c023e040f08018e01a984018c08064c70091ac81747898bc008e08002f502e170801a08072cb00778c8018427f7c0016080103d00b1c08030080122b001020806608001c137f4f4800e0801c2b008d88807c080048102838080127f326c0008027fa40010060594004e095430003808001df014b608052080361100639c8200,
  0x12a944008a080336b001500810a191204013e080e5cf0002b0837c080e61d000138800608a90e500003c800e0c0bb000300453b0004e1c483c004601f6f8001208001bb0809dc800209c9a0001c0376380032080ae71000e5c8004137eec004e0802e93002ee08090080007f08f640801a5331940054086efb300003483c408027b900462c805008212db0010fc8016080351d0055508050080008308000e902c0b101060960fc00140eaafc0030080175d26681c805a0800e570104c8803a0800d870d4214800c38267401bc080016f08003b300fa75035a080007f0800191021ab1003c080028311d198803810e24800640847c6f0000c08036020d54005608014e7002a68800c080224b0266b0802a02d544002a037cb800300800a81003bc880421e5bfc0004080300101f95c80b008000f102b04c8048607264006608004fd010c4080300a9060011a080332b00dc9c800a08029d70006488024,
  0xfd6f000b40800dd30e3908819e7e9a7c00e818d9a400180800eed0041f480300897edd000084806008004ff0113c4800e082b01f000790801007ddf000364eb85c00063ca2780020080013708001670bb199000c028d80001e08052a501417481c0080236300ac44802c05b97c005e0222f0006003c39000421a47bc001801ce3c004a24fc5802623105cc00de08009fd0070f884640803cf703a3608012096697f00002c80300800c310019dc802a080d1d70078e8800c04261000461cbf6c004a1462f0002208116c3003dd48020783c1c00540801645000f4c80161346880030028638002a080812f00021c804a0801d6301a8d0805e0e4f9c00020800907051ef080220801105001e54808a08013f3002a7880320800283048a7c81f00b013c000e0874b6f000098800c190b20000407c4b80018080abd3000498815209d8dc0118,
  0x4d10000e4081a85700025880144fafb0012608001a308001cd02e00d01900ed3fc0024084fb6100012c803e080badd0057a0800605a4b4002e3c35b8000808012af00137880d2d0d62c0076080002b1604b8805a0800593892d1c808a0800b510049b0802c3943580030080625f018268809408001a537d31080ae08003d14892f48078080041912930c83c609c9cbb000018819a080a6df00019c81080488240012043d50001e7e976c00a802db6c0036080191b039cc880460219fc005a0801efd015588808026e918000c03e5a000300800e75269e4080460817f830000b480260ab2c65000008802a0fba0400042cad14007ed791f0002609f3c40066022da800520809e0b00303c808c08013ed0e9cbc800a1aa7380020079178002e76d004003002981400780227ac001a0806553001e988522037b4c001808150b900025480a2,
  0x80817f0011e8800603ede40054884124004295511000740268b80004bcba40008602bd6c000a080006118f720802a0804bb50044ac8086080051700e2c083e4080d591007c8880e409a0d000700800e4b005190813a084d4250003148060080030501444c80044bf8dc004204cb3000020801b3b0024bc801c09f6b400360ac4e80062080202d00835c80647e899400240e69f4002a0db9c0002a080244d0263dc80300800ceb00a014806c08366dd0002c4800e0807e6b0175a880760301ec015e0802a1d004330811a080749b001d548034027fb4008a08025b104734080aa084068d00025480120803d1b00228881740800aa9044320812c01c67801ae0800fef001e24827e8406700022084e5350003b48038080335b00337c80400800259098e8c8006080ed110000f080186225c00006080096b00b70c802a0eeaa0003e060d7c009c7191d40016,
  0x8020e304659c80244ac1e40054080022300c3e4801e0804dd70048f0801e080042702b6148038080157f00733c80340805d13014f04803c080eaf500035480060810dff001098805c0811b67003ca080300c13c00034d69638008408009d9001710800c083a7cf000198807e080138b000e4c801804dfc40078021dbc00686c0814001608000670b05e0806c01bf48001e023ed400202fb69c005e0807e6700027083e619c9dc001c080024b09f5c4800e0802527000dd0800408b8c970000188060080f96d0035588018baf648004a98d1e400c657de88001208083d50001b481d80802485000744801408002f50442b4803a3bb4b80264bdb82000680800095080011901e35100d61dc27400320801a6b0509c0812cd0f85800600800dc7367af8801c03105000c008000a308000df133b310116572884011a08001d3010b5080b808003e52d4620817604781c00480806a69010e44805e,
  0x86c1cd00008880960801c4f05ff9c80105042f400f803362c002208413fb000558804e08005d100290480de145530012e035eb40300080758b008a0480fa045c00005602286400400c161400120800be90924f0800e91bf140046080078d3377b8804201aff40008410ac4007c080028108003b300dca5008a01ebb8000803d268003c0800b2d02c5a0810608081af0033548012041b5001222676ac00040c018c005a0c36300012080029500576c803e080087122be30806c08016b506f478801608002e3080035b005fc5006208014a1086ee8857608464c300010c801e47c9200034080008b080011b08b039001e0801d69001c5c801e0800025080069d0e31c1002a59b89c001a080045d0079a880061ce2cc0046060660001408013eb0028888028110a18007e080065b19e90c802a085ab8006008004490124c880680800259005e288204080028708002ab01cf4101bc0ad5b80016,
  0x8003f1108120802009b320001809ce90008a0aa7a4000a0800da335c1488026080026502d7948012c3dac8000a05b044000e0800a6f2d6f38803c0261d000960c625400f60801085035848800a08441410000cc801a080051b002e7080100800a99004dd0800e0811f0b002b7c8030081ae670002248166039be8006c10b9300038080438d0006a0801032d840001e031254000e084bf800a808005e7023278802801e6d800240800943130080803c08a99bd0000188050072c2805863738b400240841aad000084802a083ae4d0003c0803c08008bd8f4a088012080051b24e31c802a0801cf90719d0800e080470f0242b48018080154913c3e480420800971015a0080220843c63000414807208014450549d8811a30444c001a493450001802cfc00006072164000c6cebf40060080586f00059c801008002cf241a4c805608595e5000050807c0ec35801b8,
  0x80035b051d3880261dc5ac01720921d2d000018811408000b517b68080300804165007e6081ca080021d17512480968375200480080006d08001190635e100663e69540040604dc4003808034af0010dc800608036af0008488052042b4c003c080300d00138c803cad5134007a0cd790000408153b9000e2880200890023000118801c080f38b003db0807e080032b00d104800601f338000e080136d018184804208039b3002788800a29f9dc0032080298300b270809008002ef024550810c080092f0040c8803cd3cec000120805bc90007bc80540800287cc057c80181f22c401380805e1b0078b4810e331b4803248131500360152730005c594ef8000c935c2000100831b950000c080a40d8aa800121c712c001283a1100018047a80000c1d282800540803929058040806a0657b400aa47d4580010080103d0018d8804e63d3ec001e,
  0x8cdd000042082a7630001f480ac2ec1f400989c1a3c00c40800409006dec826c020b3400a818ff04020208001afa4d24080120effc4000808012370019c4801e0802db3008b9080540a7a88001c0800283046f5080540800125080018502158900147e7120004c65fbf8002008004ff074ee8802e0800419006f0c8228080008b080028701ca3500fc0801ff30063e4800c0800049077ff48006080038b0e9e80802c081bfd30000988036080051586b264801603f7500008080560f01448080362d595c000a064b00009818485002e0395df000bc0804d6b009fc8818c0bb78001b60a538c006008004b10032fc80100803c170027e4801a080013310f90080ac025158012209850401680800239c8cb7c800608017f3002708800a05111400180dd06400301ed9bc002aaaf4f0006c08009230324d880363817d40006080387d000b4080a4080e6530005488010,
  0x8001a30e6dc0804e08000f10185ac81a40796a4002a08000430800119048fa9005c4dac5000520805a0d00ea0c804a08000c508000c7018b49000ab510ac0074080009d01b2fc807e06da6000a0080006d120de0803c080015100ccd8812208271750001f480120bc180000410f128018e080acbd000f6480220800869012708809e0b4c140028080a9a30002f4826c021a5400060831ec70002788090191258009c0800065097fd080245d05a8002208055d90009cc800208001d3080026b03a34100ee080074509150c80060804919002b088086080121d1ee8048010080032903090c8030080074b1f9344803c08004a308004cd00716500c608004490048a8827e023cfc001e4748900088082bfd300090080cc81295800240b56e0005a499584001e0803b81000f30800698f6ac008c29188c00120e7cc802460fd69c0048c75f7c00167021e0003031cbc000142c63c8000c,
  0x8020270007e080144da118002a08057d1002d14801608094e10026b8804414ec9000363d6f7c001009b94c00fe08000b508001df04ed89004c080254f00609080262515f400042cc994004e483d2000d403d98800c6080004307f06cc0960800481217f00801e0304e4003a080060d0134108168357180003601a6c40012080083f003ed0803c022c68013e080483d013a7c802008c6c67000014831e184a80002408000fb1cc0b8802e08024a10620ac802608086a7001ab08028051e40014a35de94021e3955d000180800377080099b004541002e08d9ec100003c801e0597180030080434f001bd880ae7c3554000c080097126e44c800608008cb580bd880087700a8002e08003a10596c4801403eaec00dc087f45d000144803019b06c002004141c002e08000e3039a8080300a22a000140805f11006b7880100800427080052700b2f9006008002e773b6a8812c,
  0x2f204c000a07636800123330b4001e080011b080055d01a9b9009c056be00008080015d115750801e0803cc70228f4803408003ad00ca8c8060081afe70004748018232bcc004e0800065074fa080260800db72a04048090d2982400580805f3b00048c80ce08003fb07964880222edd84000c0b880c0038080c0050006f4805207b738018c08005a70235e081804c692001b808188c5000dd0805202eefc001803ddac00020a4f38001e286aa402143d4c7c02640e153400143e5804001e7bfad8000a01b32400360807e7100c58880ae194e74001a08043b5000ba880420801369249fbc800a08c5e9d000060806243b7f4004801df8c00b4b9c48c0022021ae000200800097081920801c047c88005407b54000f20c46c6500000480f608001bb04c310826e07c65c0038358424002e08000ef010b188054,
  0x5574b400062993e80026094a94f00001c80101fa6f4001a25127800ea08ccb5300004c806408011ef24713480240800c73011b5c81ee0803d030021b8823e08025b108478c807e70bbd0001e0a458c003c0823f59000084800e08002a103424080c00206c002ac0b1f9800cc318c500046a9d21400980805c0500134c802a080f877000440800a080c5a1003294801a0541e8002e0802f1100b6c480f80802e7f000a6c815408101ed0000fc8002025480001808dd9b70000108016080030101dc7c802608007577358f8805472ac10002e0809e9500018c80068dcdf800680803847013f58807e044b6c001c087d55b000084801a720310000a0810edd00036c800602e71000307c60b0005608000d306b8fc805a0444b0006402266800ea15fa44025a080010102296080900900735000040821c0807fcf000428808e08055c0020080059500f7fc8210,
  0x30bc4000c08003df2db184802008005812a41848010080050901dfc4805c0807295000ebc806608041bd00a288812c08a6ae90000808102dba6f401f20802f4b003ea880940800551256410804a080026b00860c801c080010f080027700f30d003208784d9000140815408038d70181c880126e883c003e5b3538001c0801df500aa4080020803f3b04d7c480341c8ffc003c06c6cc006c3c416400c0686b74024208001c9ab9a00806c08a4fc500008880a6083b7170002048018080017f08002bd014bbd00aa06ce48007c08027190022208038738850006003be30004e02492c01f2141b30013e0801b6b0017a48090080283f001e4c8196260f58004803d6f800505b1be8003a09fbc4000e080009d038b28800a0800305033b4c80a2080c8810001b0808602a4fc00a065945400840854a2100030c803008004090251c4800e227600001056aa2000a402c4880052,
  0x80062f33b18480020831ac500053884e403e010001202471400d28ad72800f096d338000c08002ab0800853005d31000e15ca04000c080120d08f5ac80041287240054080081500438c8036080028d2d5d00801a0db67c0024071dec003cdb6e14000402dc0c0056d0029800108bada800080e825801000384d80044295c60000c4a9af800902f8f4801ea238efc002c477f64002401c1b4004808516fb00008c80d2080e339003d408030080052f00b62081060801d710392c482420800e6b017870802208036e30073748032080051b4a0cf8802a0807bfd00d31c804e04a16801ec039c20004008002ef027a20802408adc800301fd02800142ec670002a1def54009608005d1003190806a0802ae30016bc808408003131ef264804e19912802821a7a8c0024025bb400c2098ab8003a,
  0x80082704ed50805a20fb1400060800119047f70800e09cc04002a0803341004c60803a080230b0b226c805a08175f90004f8800c0800e17090a208044b0def8004208827c001e09c8780028080783d0189a8802c128ed00060080276d000670805a080c3b50002b4804c080230900e97c80540803a2b00141c801403facc000a0801a9306ad40809c08000ad05e758801e41b884002cc5a5d40172566610015672a95c044c034d8c00e80a7e14003008003ad04365c80120803f41002fe88060128bc80006089793100003c802a080078b0e671880420800ae70095f48068095f50300002c8060080215b00307c80542c1fbc008a080058175a058800408007c3027a808068543a90000608019c7135694801c081b4f70000e48026080011b3061a081300800337080033b00f2410104098e2800c408001fd010b3080440b21e39000008807831ea78001808017770047c8801610371c0240,
  0x800683017c4c8212026cf8002e09915c000c08161d70004ec802a05a7b000480801979069600801e0800557011b14801409f034007297629800243dd75000a00800f310058b08012afb9e400320a2b68f000008807e6ac6f400660800cf7039b2080960bc584017208046c7005eb081e00800ffb07e810842608010a3233b5c809c08004a944f9dc806608055fd0003c0802008026c3056d80801e080363500173c80420cd7c00010080cf6d0002a0802606bf3c001202e9f0004808005b300cc208024080c15b000158801e6d286c004c080009d080019916c38d005ac5dbd0002c6ed8f800ba0e19a4007c2ef58400180800727731334802a0802221005148801402b5a0001208188400d21bb9980256080002b07ad3c80260b65a001563b1ab403820ca650015030a29000a408005ad0bd54880640800fd1401c40801408021d70100588004,
  0x16ae98002a1b4fa400260806e4500f998805208016e1008e44800208004c1013cc080120801807008534806c01b13c0072080009708002dd02eca1022c512e380162137d6c01b0080010f08001f71137b5004a0819c1b000110817228671c011c5da2bc006c121eac0012261e38000c32cda0004608003d1007fbc80320855f0700019080dc5dee68003612441c004a638278002408000fb08001751c5531008286efa4001e080038f67617080060800bb70269948162623e20001a037ab400a015813c0080083779f00004c82262860200014080061f3e14e8801601c3a4003c0804fb70004ec80fe0d0ca80042090d38d000014808e3f1ae803fe0381a4006c0800cb50e4ddc801669c2280036047afc002a080035f0074b8803683516400061980c0001408000650800443046f79001e08044530019b4801801b11c0004525b040054,
  0x800337029cf4c15816f0c402c27e61b000321fe934006a08000434170a8803e0802fb3001444802e080004f0f98a0805618e1f4001c5b64dc009e0800293153ec080180ec7b0005e0800e710f0aa4807208005cf02c0d0804208004c70e6694802419956c012c0808acb00aa3480183ec72400d20810bb30024a8800c08017ff00a32080260eb6fc0060081c2dd00014c801205da90004603e82c0002021aa00072062f2c000a08000bf160ed880380815967000608805e0801229064f44803c14e65c00f20803ee7002c6080cc56cb18001c08003cb14dc9082040ec3280212080028300da8c816c08035d5046a94801408009c7665674813e0816d7100138881fc029d30000e0812503002c44800a080016f010980801e08003b9057ffc803e470ac800540802b690005208096080b30300b05c801632656800f89381e8000a081a47f0007ec8002086bfd7000140801c,
  0x80451300044c805a0800511004808801c0801993004b90810402ca9801300801ec509514881ac08000897729f081441f5ea8047e0800fd10644dc800608000e90800139016801002a094c4400060641a000020d22bc00ac080a7590056ac80da0801297009650801605ddec00080800edb02650c8066541328001e0a181c0012080032ba57c88804608003f515d344803c0e24dc0002080059300326080346f08e8007e5ea2a400020d56e8010208530400a0080a44d000924801405ffb4002a5e545800780803d2d0017f8824c43f3f00186080061700bd7480160802395000a0880082f11880004471d2000120dbe64012e080006d07ba60807e080756b0062fc80220801e0700d920808a08001a50800427008875001469bfec0058cce7b4001e21bad800200460b8004c2ffca0005a0846240048028c44002a08004d5056c288192,
  0x80e31100032080640462a8063e02e184000a0806e800aa0c17440024080151f00ae7c804c363774000c0804ecd013dac8024080993d00060c802a25206000440808353003fc88036080004f06e33c80060818695000a6080043cbd48004e019e24002a403428002a05460c002408009eb003f0c8008448d0c0036a8bf90000a08009ad01857c8044080aceb0001f4807208006830204b081320801b9d002ef4802a0801619003f88800c088c4c1000100810c7642f8021c314010002601e6f4050495116c0072058b08002e080061716745480ae0801d1b006240805408015bb07bd98805c1353e0007c303d98003203f4240016112c6800262700140010080161308202c8036bfa000006e08023330cf284800c080663100193c805a08050fb00a9d8804608009ef1618a48018080090532ec8c801418b90c0018100001308000bf1bdd550084,
  0x1ce388003612e5840016080249b028c80809e080c3cb009a048024080060d009fac80120801bc502a658802a0800ffd00c5a480642dfd2c000e080b381001060805e08925c002a150210004e027b04007a08003e5016f008004213a0800b007bda800ba0808ce300107c870208004cd349de0804c080366d002f588008080501d005c68804208252950005a4804002112c004a01bf200006089e14f00005c8040080096b026b2c809c71dbdc00180800a810027848012083a253000438806e0800b150306ec8058189fcc000635b230004234a4cc004a08029c30048b880180801669028a18807e08003b308905c80544c616c002e080040f1c3c088006a45a4c001e01c020000c0803c5305eab8801208000c701dcf480b608096cb00975880b479c67000420858dbf000284803c0806661001f6c80100818253000aec801208133790010b0804e12681c00c68c134801c4,
  0x8054eb019f50821c51d03802a60800edb03b55c803c0a19c40002287210002816602000620800de70034ac804009369c0002,
]

theorem S0 : RSFrame.seg 52065284000000 52065284997724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100414414110510504514410114500100414414014510504104010004510504510004114100504414000104510104410414114110404110410110410500504400114510104014014114510404514414104500104410414414110404414414514504505515415554515555514514554504554515555554555515555555515155554515555155555555555554515555555555555555555514555545555555555555555555555555555555555555555555555555555155555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065283991808 0x0 D0 7653 = true := by decide +kernel

theorem F : RSFrame.finOK 52065284000000 52065285000000 52065284997724 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100414414110510504514410114500100414414014510504104010004510504510004114100504414000104510104410414114110404110410110410500504400114510104014014114510404514414104500104410414414110404414414514504505515415554515555514514554504554515555554555515555555515155554515555155555555555554515555555555555555555514555545555555555555555555555555555555555555555555555555555155555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065284 * 1000000 ≤ n → n < 52065285 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065284000000 52065283991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065284 <= b) (hhi : b < 52065285) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065284 52065285 RSData.cov b hb hlo hhi
