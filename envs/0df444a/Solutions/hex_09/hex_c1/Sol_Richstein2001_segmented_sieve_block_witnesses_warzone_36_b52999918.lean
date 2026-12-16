-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999918
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:11.60008+00:00
-- url     : https://prove2.me/submissions/de075867-df14-4cf8-b571-7a75d2028a0b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999918. Every even n in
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
  0x3f51fc002608005cf00cc3880280800509022a8880121be8d4000c080b9150007bc8008080077900a13c8006083e29f0001708010c51ed000c20800277009fd4805e059a30000c0800089411e28808403b6d0001208003e521ddc4800809265bd00001c800667be50005eb48e14021208001191d70d082520882f21000034800c0800fd10016cc80c4124b0c0030a0bbc40050080748900160c85200800fe9010c5c805002bb4c00168963a0003c080cfc5004008800808fd3c1000028801c134a6000020b401400160803a1f00237080062e53b400180802593040cbc806c08009c7003534800201f28800280803df3013878803e3dbc2c004602c580007e08006d3004bb48002080087100db8080240802c2f00cba8800c2b5160001e851164001e08000c7080013d497759000408000df0800107048961001208348c7000204809c08015250013bc8006080348b00ce58807e0803eef00201c9622,
  0x80035fcf4ca4801208000c101d448802a05d84c005c08021b50064948010080016101f7ac80300800b65802524800c08024bb005424803661bbe800240800d850023a08020083cf790000e0806c7ff198000a080103f50cd3c8050080340f001ff480340801d7500282c80125bee88006607719c00f88b054c001808000e913ee14808a9f564801602478d801be0800eef0194ec81d8021774035a080007108002bd049909000208ff7e1000044801c081136b0005dc802a08003350457c8804858a5c80018d0e2b8001e715dc400b0081500100011c80240813f6d00094c803a080f97700048080320e3504005a0805093004d78803c080029319ce70805208028bd06fcfc804408111b3003cd48024030f1c00f05d01dc007208001331c1378819c08000670f078080441ebaf800fc0c49000142098988d00000c81ca083d9f900011880300f5d38004202b9c400ba0800cf10014f082e6,
  0x9b7dd80088080021d02fd78800c0d17f0009c472fc80006080136701ea5c8032080016f0af32880421bb87c002a2939f000480800dc902128080d0080260b00fc6081e0083467b000120820a080035b004cec813a0fc66802f2080025100dc2c801a0800223038d80803c08237ef000178800a0800c1190348c80200800b5d02bbec80182b6d74003c02d82c000418636c003808004450080ec8028a333bc01a0080026b080040700977d01cc0812bed002184800208f689b00003880460800fa30029ac801204f7b8000e08a164005a03b548002e02edc4001208069470090a8802cd187900138081a0a70003e080420a3cdc017a02baf8002e654084001808006cd05aad4800c08cda4700003c80a81ef1d403da0347800184088b18010a29fe9c008408004cf344a7c80300862dcd0000bc802a080dbeb00390880a80d53f800407537c8001e,
  0x40c44c001a042c20012007f1e000160814b79000d5c805c222254000608002410800259006611005408001cf023af880108ee948002a0800ae5336abc804408019790a2eb481aa0a46d6f000008805e08000b3280a4c823608007c9004fd0839602dee4013e01b148000408001a501c620801a04dd640076080040905724080068e6ddc00420800d01698d90803004b450003807c5a0000408004ff2050c8800c1000007080006d9f4d4100260801c090cfd0c804033896400f810291c000a130a10001e3e24ac005c08007b50a939c80340800377004ddc80360801c8b03f738807e5fc484012833ab940064080ef6300099c80440812a370005448018082c5f700043481b40fee4401403360c40174083e69500010481307ae9ec00da0a1b86f00000880ee0802a2501089c803e0800dfd00e5a0809c0cac580010652758000608021c1011f9480a28876580020,
  0x802f510102848018aafb4400080800397057854808250a15000bc0875cb3000028800408037070146d0801e0836a03000354804e5b9308017c081acfb0004c081c8080e96300331083f608381a70003a480f60811d67002ac8802210b39c00308e803c0050433ab40012080295d01b4d080220a6a56300000c80060807bd3005760802c024fe8007006ce880024100001d2cf2e08020080d58b0004a0800c232fe8000a0815c73000dbc8006100006b1ddfa8804e08026d502fdfc80fc0802335082a648014080727100853481082ffd1c00ba080136704d198816008083cb0004f884ce02e38c008a08007cf33b5f8800cb4b460005629ede4001e05468800281e8d48001aa5448c0012049370004208003d100667c808417247400a2080061f03cd00800608025190bb804802e25cc3800240808a1900f0f08072139e540024d04d3c000e18ad4800fa,
  0x8001671bf024803843579400360801625004c88800cb1ca900012080c997005f44800a080158f05a8b8809685b3840042658458005c0800c4103313080402db2b001164d657c002a6506b000040800bb7004d888014080275f09e90082f4081cac3000548845008584230002c880640839b09000570801a3b94d4004041c7cc0036757f5000420a601400482023bc000e0adf60012608204a700016c802a0800049a43bc0803a2a24e40002080011901ba5880180209480064ba5fd000120806d27000f9c803273a108002a0883bf7000134807e08000df08001eb089559000c0868a0003a47a7d40018080030516c41c800638f8b0003c08005d1002e6880260cd364d00000480822158f8004201c92c00360800025284a48802a056d9c00120800449035580800e47d46c000a0bc1900006877254002a08003a100f870810e,
  0x8380110004f480940803d9700039c80ec0805e9f00c344808204186800200872cbf000028809604108c002838d9fc006c09756c020a03ffc0000c0900453000018817ac18324025808006fb02e2fc803e02ba68000c08000971d53f0801c08015372e8e28823a08020ef08b194803208039cd01552080280807b770002108032704e7c002a08007450065788004aeea900050098270001808000490800053bb118100120801337010f54801e08019a90019a0801e02b4e40004080314b01eaa480c20a474fb00000880180828d35000088805a0a582c00060810c03003208801017eae800600502080014073fa000660b315c008a0bb58000780802eb10a2ad0802875e7c000262be08c004c1171bc0014080312d00697c818a06e5e0057c0800e2f0046f8804808036f70514f8800608003ad00a014819e227f10003808004eb0988a08066082a4d90000948028,
  0xb7d9a00142092a24d00000c806e23cc0001ba530acc004e08168bb0023d082e208100010001a481ce0802dc70009308014087ee750000e8802a292eec0090080546d0290b4801ea552d8003c0800d010082c080100800b570013e08014080d28001e08002a1035144804cd24bb4000c038a6c018c45003c0068080b07d0026a4804e02bb88000acc7c5c009e08026f500a71881540800e3b17487081a6080107b00c0448322043b00000218f7b40046080064171385080860806fd3001c4c801e68d8d80052527574004408006c500be7c813608030230104d0800c080057703f8b8801e77559c00620849ccf00009880f62dfc2c00060806bbf016a8080168626ec003cbd35c400bc08cc2ab00001480fc1540ac007008018ad05b7dc803c08011d10edb6480380801efd0017d48084041fa4001008002f9085524803e21430001f21109fc00d8,
  0x804729013b1480280685ec001e0809af3000a50808a02cc64003e0402e0004608005030231548026080004308003d10fe9190040080092b00e7a8801a5721a4000c080ea5f000154807206b498001e276e5400465481f00102046bfc002608001a30fc580808a08008ad0cc19c803c041d9400060800e5908f788c05e126e04000e41c2d0004c0594d80038086e8df000058807e0800dff0217dc80044cec54006e0672080004080203301dbe0807a080044fa42784813006ae0c04140800f0d0017dc80564dbe380006084b81d000064802a0eae380046339a2c0062081412b000848801211cc9c001e0e2088004608007f7003c5480020800eb1005fc8802a0805d310003448070080e807006d148014080040708005d5007da500600800517015cd4803c07d21c002208017ff00468080120806d99000624802002569c002e0800125030fc0805a080137b012b4c81d6,
  0x80890b0008bc807e0203d8005408001c901970080780804541001430805442b038001208000f100f5b4804802abbc001008007cf0748148002808810001c0803c35001a88800e080d74500020c801208041bd002008805e0831a7700009c80260804d33003fd080480803637004280806c080139f1b84f88088055ba8005cb95fa000840f8a0801c8a8a9880232080085d00bd2481260801ae31d9f2881940804ab103a45081d20823de9000684806e15989000120b9b32f000004800a080010f044328803c0800b03021b4080240800e1751c858801e634d9400b0152474000a318d08003c0800281009f3080ce23ce7c00584dea94002047e85c00040b2dc400e60801bbf005810803c1601080012080802100088c805a047aa0006a15816c029a08000b31c86488044080864d001f30840c08046df00d518808602b5f4003a047bf80110ae3638004e,
  0xd9dc5c003630ecc000b4080170f065d6880060c71121000004801e41fc90000a080031d270b4c807e0842e3b000180803c1281d800e60c0d040012082f07d000328805208028310188c4805459256c0014080101f128a3480a008010b1000eac80f210000352b7c80830408088210047288318080307102b1e8802c0802ce30051d0801808e40b300004080582c9430003c08e4b800a41471d000960f02d4003a205c50000c080b3e1000378807808002ab1c3ea8800608002090f0e4c80080dfeac001808224770001dc800c08037f70004fc807802e72c0024084724008a01f828007008000e908003ad0153d9032a0803bd7001dc483ea399d50011402c028001408ac1f9000020805433ba9800060861999000164809a08017410168d8805ad4559c000c02073c00180801163352e54802c0889fff00001c80100aa97c0002080001f08003fb18d1c1001609f0fc0038,
  0x39773802bc0800043080004f03ee8102765b203c000811edec04c250b100000a080683900045c80240801c4501fd3480060273a80026082f2a50001b4800c1d33b4000a080006508000fb03be21003c02cbc8004edddbac003814ba14005a4bd9e800a60800bc301962c80120800709002898805c08001cd02b340801803b990001008131570002d0803c080074f1de2788008d9da6800041c15e000924d6074006a08033cb018fa880140c59c000be08006650027b48036081480f000fd8800c04fec0005a30bd6c004e083d7710004508038462700001c080e0d7000cd880a80804133000d98836008002695e82b8811c2db78000900806971003560801e08004b10253f480a80801ca300a1a48090085eda700005c80580805fb3007b24801e080c5c3009d38826abb5864015e01b698003008007c300668880462f7f0c000608000a7028d40800808000b30480508042,
  0x436380016e4b345c00022797a0002808059d1010b3080080801b591cb040802a0806da501ba948040028b0c0018080052fa8303c800226f09800b20810b8b000a5c804801d04c0012071be0008603aff4001ec3e5180006081408300023c80dc081f3730009cc8020080129700107c8082052350000808004e11613c0805a082451b0001948004080534501fcec8524cdaf6c03a608016b5009cf0806c08003c7163b1880180800241080025f02f089003809ebd8001c0840c0002c092528002a10002f900955c8024cf2164000c6de614003a09c540001408a3be500002880300809167008e7880044754d0001e080179500456c802a02b9e000c6088128d00009c8002185e30004e1f29ec002a0802ddf00196080a608005db007d64805c08009e3072bd480060804513002a10802a08006fb0247ac80224ef1f80018080199303f348806606282c0002,
  0x4c2b8400240816d8d0005a480300802e39005f2c801e08005030daab080100856e7f000030800e08001192e4dc4809c081518d00085482ca0e7358031203f34c00340814fab0007bc800e0837f4f00008080040873b0b0000d880421c2444006e0800283233c98801e3123d4001c0800137080025103abcd000c0806ebf016c8c804208012df0038b8800e080092f003f7c804c08000a7080046906363d000c080108701380c803e084c66d00004080c463c6a8005417b95002ea01d52400ae081ce7f00016081260800d2d227b0c8222080015b0800313013bd100be0dc2fc0062080078d3b5070803a03f264001242f558002008000f1080035907898900166c470400120800869126df8800269933400160801c8d0dabc8805004cd680024089dfc7000050800a02da14000e080010708001332077a1005e0804b5900104481a602f878038e0803ffd005ba48014080999b0068248070086513d00015c80bc3c071c008214647800fc,
  0x82998100006c805c0801f010100048082356f88005a0801dc50235148026079d08000c1e90b000c60806f9d00363480be19ac28021608073ab00f6b4806e0c7fc0010c08090250007f884ec08001cd133ad08008bc3840006028a300006408019b10017b8801a026e1c002a022030002a696ebc001e0801669024e60801c08010910fbe9880260af76c009005ac34004e09f32000640800e3b01d328802603898c003009292c0028080036d0110f480a499cc7400280800cf1001e6c803e65a4e80004080002b08003130f150100a4080556700fd788046080354100e82c80c62800003c2c9a0c01e726f3c000e0807dfb0004a880240800a8100230080e408001c90105e880480454e800120808333008f3c800401fc44004208533cb000048807809fde3f000018814c01e370010c08087a100a128805c08552000160a7072d00000c807a0804807030c808036,
  0x7025c000608001cd08002a1007be9001804ae18001c080013302331080120824c4f0000b4806c0800e870016a4802a0dcaa0000e08000b508003a1074aed001208178f100076080282e4f70007a0816c402200800be1512a3c826c080770300406c801e38cee8009c020d10004c33547801b808062a50039088070032f580008088a9b9000028800402cdf00030888090005c080013708001af018c99002e080172305b734800e08091d9006880804c177bb8001e14ca6c003608004d5010440810401eb780148828bb80030081e2650001688020080037701b3e880e80800a57b5e97880c208006f1004b1c80c409129c013abeec58026e081248b00387c802c0cd5d40244080042700705c8072944f88001a081d201001aec8036080ce4d001d0880420b50fc003a047880005602582c000408005d18a52bc803e08018b3146fb0804002f310007a08071c900049c801c,
  0x800313062cbc800a0800b8900a0b0804e0801f39006174808c01da94000c08000e9018b0c802e08002ef0299288072ced414004205ffa0000c0b4b2800f22591d4000a080b94700327080300800049049470803e0be01c0054024db4008208003fd1a73d886260800be900833c806025b43400a0b1633c004a0800065065918801c0775b0000c080206511fb0880240819def000390802008021c106a630800a2140bc002a01e8b8004408000710800089034b21000a0714e4016a081e4c10012b882be0800c5f25aec4809c095f1a50000148154080025703582c80120ff2b8001e18fbc4005602ca700010080a309000a50801208060d90040bc800e02cbd000303e9b30000c081c53b000088800a080405d010d7c80a2080d17d001ce080363fc0e400a202af3000445b118801ae080004708000ad12ec1d017608b6f8900002081d80801cf3007470808a0800167126654805c,
  0x391a0001608001af0e379c800c08003590482f4803808475250000a480340801079093b34800c3add0c005c0812c13003a64804208038c50036b0802208011273f5de4806049c35c005a080374f012c78802a51e8bc00780807be9001c2c80085cac7400760809539000588801e0295440006080017501bc30803808002ab01ce808072da467c003647449000640e32f8000c0801bd7013650800c3404e8006c0800443083d60804e18a38c005408013f316934481a002ec4c009a08000a308007c901b7f900c652a10c0354080011508001750333b5001208001c902b1108030122a90000c168618007a1810c400c6a4021800de0800d55004964803a0802e6f0007f88086080068515f5ec805e08000c502a060801a0805d670124c48088080006b08000e32ab6c5004a08006fb18398881201b6bc800ac0800269118290808602440c012c08074a7015a4c800a08074b90072188014087d4170001308006,
  0x49ee4001e08002933125b88008193028006436c2a0003e0a846c00840803b53048854800608f0b8d0000108028080550d000540806808015c101f3f0808408002ef0744f880cc0800b8d001ed080060801b05018d8480100800071080026505184d0098080011b0189c4838e0802dc504a838845e0e4fd4003a0800c9d005238801e0801a4d005f7c802a080188f02ef688072080189b000aec809002c5d4000e7fe2a8000a139ac4001222d9400078478bf00002618904006a0c1f38002408004b10b8e90806e6b7cc40024056dc4003c05d124002a6d8f40003a01cb9c000280ec28000616120c00ba0cce680022066834006804f37c001c5a585c001204f84800560801c730039d48094080f58d00020480920231200018080028745d3d08192080a1ed0009d4869601d1a00090921f400054084578003c,
  0x87213d0000a8803c080a5a300990080506aaa200030028c00021c27420802ce09c7d40156080ee4f000480801e08010fd0f31148024081b4cd0013bc8068916ab400300b67ec009636c5e000121c540c00780802ea5004d5c806a081bc5f000828800e01aa8c017408005c901b1ac81620a227970000108168155a200010080009d0d02008012080229100354c80540800e171577f4806008a838900006c80365ce6c80044054380009a074a0c00560808159000e6083ea0801741042b24801c08204bb00012c805a080149900bd60802c05dec800c60800aa9003f94801c0823c6f0003fc80440800607061ccc8010128574006c08001d38e2ef4804205c04000360825ea3000114802a080011900d800803c080004308000b333388900680dfeb8001608002230691a4801e08000a704b6908072081ffc100129c82cc42cf3401180378fc004e0248b800200376b8000a,
  0x80576d0003d48096582c08001c0800fa706b2808096080075503dc448200080060d007d3c803c061b5c0064078d5c003208001e70138d0810c13f9c800ea216ec4023c4524d400184978dc000a08001190156d8802408008c317e140804a034eac0066762320005e0803a5b007d0480600807ea700765c800e08b7c3b0000988010080006b0c4428800e03592c009c2ab2dc004e080025f0082e8843008004550e66b8816a081b5290010c480160800cc74fc458801e08006bb42aa94801a080e3270001b8803408007db015d8080260ddb6c000c08039b30495ec80300801f7500382c8034112ee4000c0808df50071dc8026080049d179a108082080062f015b7c806208029c3004948810e04e14c002a08008e10680c8803408001eb237e70808c08005950032f8803605d67c01c6080082924aec0816e080446f024024801408005fb080065300448d001e088f00002204794c002a080153d02e7588078,
  0x802519000b6c80040a071df00000c803e052f580072080341301bbbc8030080477d00bcec805aba36d0001011ac30015e0706e4005a0800f0b4ee740805208001d302a3b4800e080671f003580805a08000d306f074805a129f98004e1c048400126895e800121ab414000c20deec0018521e0c0058081d1590005c480bacb929801801d0ef8003e14faec003004b364002e08000e3530d30804a0801297000df4801c036b640212082d0790006e0810e08010b10245a480fa080047f0211b0812e242e9c00ee080076d05a258800e2cd4c4003a135a080020080c5090009b88028080191b07c638803201b88400068c9218000c0609b00058080000d080041b524401007a08036610004b480fa0804d8d00751880480800d85058e1880f80a209ab00000880c008014331d9f7880780839db50006c8803a098da6b000024815c080138b02880c805a08000610e5c688032,
  0x2fc5dc002e04d7600020025720003c1adae8001c2a3690003c08000610ad4a8801477ef70000a1cd9dc00180800bcb10a6f480320800d2d043d18813c080002f0800139354b710180b8b1b003b00cabd00358206ee00092080092f02fc74800a187338000e08003470284b480240801693000d8480180259dc00184cbe9c002811717400900800c415482a4804e0e5a8800140804625001f9080180800c89001880802e08000592221bc800e436df8006008025cd06b0f880180801d41002758803c080017f0476e0802e172884000c1c4bbc002a01bb5800500838dd70003b880280801813216b58804e080ddcf001764807807a5ec002008017f5003e9c804e080085d01b68080a208003fd00b23c826249a6b8039c0bd54001080800655034b3080060800a1f03f324800605b9f80080080018d08003c701977900485878b8001008005c971c028800e,
  0x80673100f644804e080033d08003550186a100540d997800060807f4b000f148058083594700005480180b3cc40012066be800800a93ad900000880520802f0b094fd4801206fa200056082852900034c810207a2d0002e081c8710013bc800c029874004a0823e99000628805408022250f850080b819791000600800edb00d950801812f5a0005008203570008008070080090500daa0809e07af5400e20b6820002c56aed801b41d12a0001a98bc4c00b40a8c2c02e8a1970402081645ec00240800737091fec8092058fe8005e55db2c000e5d77600016080008b028f14801808009e309a1c4801864e2c400b005abe40010080df55001374801208004eb0058b08098b7fd40003c042a18026e080195b00350480806fcdf400940ee6d40020081073f0008fc80cad5aad000480b0be000140a081cb000008801e,
  0x8014d5131fbc809c0800185080020b04a6e5005e0805cd101bff080300800b99093210803e030b5c001e081393f0009b881b60800065080055107939d00040804e53010104807808015f704560c809c08293d1000654801e080063d0079e08026096934000c0519dc00280dd25c003c080010d05abf4801808009f701833c80120b2560003e0812f7100018480540ae584000a5f2cf8000c3493b00072b0eaac001e080003b080028705a9f1003006759000da080305b02060c81c608001bb094e9081580800c73002d2084420942c9100000c803601c230000c0807fcd005da880083a3d08002808003a10e7fd88030a752d8001208016bd040d34800e081e8b9001228805a0808c1700083c80b23ad7c00168130470000e60c88c001008ea1c0050080157d00c7c4806c08030fb00181480400f575400383dd744007c072264011608004a94a9ea88244080068503fde082c0080433302a5608012,
  0x49c3c001e081297d0000c8800c0808405014f30802459f7380006080642700ae5c800a400b4800240a82a00054950328009c0800599caad008008080a2c500d3708024d72078000a0800241021e648068592604004002bf2c000607c8d8003217d26c007e077968003c080e7910060a08040080217d001aa080780269100066080015d013f74805a2c4750004408005d185b9b880340800653027d80805408018b906bf288026037904001c07cbb4040a08054530004c083e80802b3f05d5d0814a080365900984c803842a0540036081737d00010080361aa83c00280800a99003e348020048ae400340804a6b01314c800c0804505005f048012894f60001208000d304ebc4800206dd98004c07386000143497f800ea1164c4003410148400380c82940070080076100249c80620875c130000c8809027515804c2,
  0x80046339c9fc8018080077900500480240800101080025106410500020804969041e408060080116909e0008034080d8290029b8806203170c00243f9cbc0046128a00015c08003cb0051d8802a0a7a0c0014277484008808023bf0284c4806e0804fcf00032081081ceb90028608007370141cc84e0080020b08004a3014fad000e2df658006404c320001208c58c001209a20c90000188002080371b0004c4809013c64c003608005770803a88034310ce0009608000f1019d34801208a675f000030803835672000ae083d34003c022e6400547da92c000a1e381000502df3d00078033100001c0de288000e050edc000a08002a5017928801209222c00a814d08401080be41c033220263004d80b9d000032109cac001208004ff6c1858801816026800c4080015b08001c901374100140e07b8001c0800ac100ff60803e,
  0x80014b08003a103824d000a080576d001c08801e04b81c002c0800161019cac805a022cd000240803215000d588022080336b008dfc800c03231c001414552c00300800139956c5c8078186a4c0066080b465000268824c0801c19049090804c67af8800680800f3109662881cc08000d308001910120310120080144500375080aa0864c430001f4808a080d4dd000ba881ae1fcc74004802ec5c0008369b3c007e0800f6b15cb30809614f8cc00e4aada3c00420801a21006148803408754750000f0801e080015b08002ef070b85001833f33c0080080524b003b14801c01a52c0048082379700060c8198080254b033dec8008080035b00c64c807e08003ad0149e0804609c54c00060804bb30046c880680800dab0241d8802e7b9f6c0090076eb401ca080a075005cd883b208001754277ac801e0803f7900a9c880480800d2d0037c8805008011c500183880040800b93002370813e080a057000a74803808084af004da48034,
  0x80016f08004c700e88d0192080083f006270800c08014590096a88008075058007c0809287000f3080bc695308006c08000f10a2080802a080a47500709c82ec0804717000474805a0800047094f2080bc063a58018022e05800949a0b00000e1f6324000a080125f00d710804e080044900381c80021d1a1000820803d1b006f0c803c832434003235b370013c08012b3279408804a0801d9f0007ac80240801ab900a94c803c077bb40030072424017e082857f000bb8802a080732b001c148014080051502aa24807008003b901b4ec82ee08006bbb05a7081b60802abb00579c828208016a909738080560804627018d948012a526f0000c0800aed041438801c08004e15f61608020037d2000840806ceb001348804c030a80003608007d3a3c2b4802408002a502963480380deb7400ee080040f00f48080ce5de8e4007e080068310e958803c03781000300e1b3000f04d27f00042,
  0x8001b70758b482c80628bc015c08017f501d66480260809a1300a7e0800c030c280018082762b0002d8808808036e9033b58804a093095d00001c800408838c001a080a295001fa8800415a83000240f97f8002c173b9000480e7040000c09cc5a3000008801e084301300013c8048041d74001c08102130002ac8050080796700271c801e0336c800881ca2f80122073f04002a0801343009e2080761f9c2c01080800409003abc82960ebad802bc080002508748081163d7a94001208004eba658b0804e080094317bebc8010080457d0006b4801808007cd1974b48032034a6000347438f800660803aa9000c5480320802c770056d88070080aec50008888056d1f89400944a1804004a08650000340504a8011c02ab60007e0816b950024dc803005591c004c08043330025d4803608000290800377099001003204acfc004e080032b0235008076,
  0x21b40006008080bd012c00801208e824004a3bc36800423264ac002a0803121011170803a0800f4305c5d48078a886f4000e3fc250001208008bd006cd4800a080067f851ad8805408013d9003bd080d8086064d0001e080d40800e270abea880780803dcf0039b8800608080db00088c804208008e94071e8804208254bf00035c804003957c000e08179db0000988036bec37c003a028c08000808001f70116f880e20800293187a3480ec9e602401b033174400ca08003131d02088032080e2c9002854806408018d904a97c801a08001990439188066080025700caac80760d3680003c2758f80062019ef401c2ae43c0007c02c20801e019ada80066080968f008bd4801802c3c4000e080044f975890804c080448f001008802008003e5005578804e0814c6f00128c805211f8c800860ac13c003cbf40bc006009372400161552c800da,
  0x7cda000042080387101b834805408281e1000144801406662c0042aa586800100800373067278800c0607b0001208055e70006cc80200809cfd0026e48046080008b029100802a119bec012c08008150097bc81be0800aab04b938819c08000e50404a0810a95b484037220352800960800e95001d248022080161b2ba1188024082d5950000f080300b2ef0000e0808927011cfc808e08038ff001e18806208002930281fc80300807f3d003d0480280800e1d315f9c801e0800b230c84d8807239f03c000e03f03800c40802e3f0095a08006083ebd500003c802694b0f8000a08001670800745011fdd000c08116dd0021fc80180800595972d4480324e4e08003c0837cbb0000b080a808001b100fac0801c027498004e021edc003e05ee70019e1de2c40394561c240030093dd403440800d0f18032c804e0800ceb0385788084844600000608001b1033af480760805125000f488024,
  0x8002bd006874802808015430033cc800c148cec00480558b4001a59a3d000c60803ed70078048216091091700003881c26804a40468080944500062c8004080f4a90002f480183bbe6c00500807163003724804008b620f000054800c0805d9500084c80780815df7000324804208053450003c0806616b66c002a08000e902766080060800655036eac80480800ffd00231c8038080047f0067cc805208003a900b4f08008070520002a08004e1005ec480700815691001e6c8008080059f646234800a0811e930002588062080050902561c8004080048b00f32480300800e5d068f4c80967f9b30004e4a90f4020c0cacac013c76a0640020081485b0002bc80460802419007968806666029400420b6f880014043fc00246023dac02260800dfd0128b880fc08007c303ff30814c0266080054080138b065bf08018452c00002408005d524fa58809c033e80000a1297d40036,
  0x43c6fc0024088cc9f00001c800a2b8df8005c08119e7001cc0802a081d2cf0003dc80a202c2a800b435914001e6080030100b8c48118080045d00c774810808008290032f481fa04b640000a080222101d934800c08004eb01baa4801a0800eef01ef20806408408c700049880660d221c001808008596ca2e48036080ecbf0023d0800e080118d0012c4812c08005db08248c801e1313800132080042700358c804c04896c003001c0a4001e0800f0d002a18806e2003e4008e1959f001521e337400ba081e4a3000e7881746aeb900328080006b08000c1892aa100560803b23009fac80180832f7700013c800408006fd0022148078080049d00e0dc80240866095000024809253b8200058080001f08005570eb8310030057d500096051b1c0036080011b00fa0880ae023c040074080c4550001248024709cac00520263880002d121fc009a1006b0002405c3580056,
  0x800d0f20c394802a080033b03d8c0801a080085f0189dc801e0a36cb3000010809c8f331800cc4c1f0003fc01c07804560818ded0000c480280801f0100ce4c800c40ca7c00180bdf54002602498800960801ebb00237480161fd9a0003c8b4e3800a80807aa50002e8801ec8c6dc003c0a2f3c300000c80260cd988001604f26c002408002d701b564801a08015b531d05080100806e29003b108012080d28b00033c800c0a8624000e08005b3005a08801e04d44c004cb9d2640050738a840022080006d1cb180806808e029100001080f40927a800c008097a500997881029ad58c005c080013726eb2c8004080098901251c802c0373e400601361b400d232726800e20807bd30049a480a83c2a24018c08003e500d65c807e080010f06fc60807408031c70094e88124100710018808a9fd900002080240800b998b1438807c082bab90001208026,
  0x7eef88026a4d478c007a22822001180803215079cb083260800b23002cec80660602a800120803847013b8c800a09c36000bc08002cf08652880340800337007f808014c54ce8001808002dd08d308801e8449240004b5e2c4004a081aa55001970803008004cd0167b080d60811225000c9c8042080da7d0012c0806e080883d001acc801810001a30e3d4c8012080041b1acff08046720504003e0804d51001ac8800608116ab0005b4801c02f664005608032ad001a0881800800161080059901895900060d14a40010085afb50001a480a40844a6500034c83b24601400324080239501d86880a417ff500040081a981000930808c179c48004208019a301225480220800ed5002310804208ba70f000084801e02c8b00020183e900022caaf04001e08002ef0059d0809206179c00d208004099d60e8801c080087100699080380997600078049eb0001008000bf013470801e,
  0x8025e1002400803808005157c35d0801e08095f9001edc803608013450041488064a7a1e000300800043080016f3054c101820814f95000e14822c8b614c0030670bb4010a0861d030000b080605bca50004e080035f005cd480a01cbd2c00320821c610001d08052080095f14e01480321dd5d800460f669c029a08082090032288044081f04b000160801e04fa140052100003d10fa40804a05248c000601bda0003408018770ced18805c022f00006c4b44a80052080015b080024102b19501b2083754d0001a080fa0800da33c926482580800a49003eac803c06fdbc00360800101080038b01ec7900aa58592c00460463f80056070fb4000402a654002409dfe6900000c80600802795007734809e08006f70089c0800c0812a6300036880240803235011260805a703834000a07ef18000204256c0042082ef570005908060bb18d0003a096885d00002480120a87c80108,
  0x11f180008a082941100049c8576080005906778080520818ccd0006cc800c08133910013bc802a082237f000b108012080009505834480503ebb1c003a08005cf07ca88803606c7a4010a080f58d000208802a08002ef08006410069bd00d28437c0000a080c623005b74802a08005fb0375188074080025701f1308144081189d000d18803c06cdd0002408011a100e1288004a0da60001408001d308003e5010d69000408003557045b080660801ad70053ac802a08003b307c7108012081dabb00012c80f80801e89001d6c809a23f14800c61b52ec0012493968000c0800665085d40800c08113ab0008b88080a2f00800b808709c900010881d63a14c4001c02d18c001e022de80056081328f0011548070080035f00981c84da080161901c428806e134e4c00120805a4d0003e8800a080279b00074480081ed0cc00520802f6f0004b0803208621950000648004080050b2be324801a0819ad5000230807c08006ad0046f8803c,
  0x80033b026500800c2b28980090491ea803fc07a9f000300800565059a70804c08010af01c3c88054080094315de9082e211853c000c05cc34001e6ec268001a080142f00799c809a0800a63003990805c080ecf500404880240956500018135980001e06b79400d8080ab73000154801c08b2db900002480240800d790024b4803008b5a33000084801208a390003e049e64001c08046c70035ac81200800ac102706c807416e8a400fa080264b001440815c0801d39000f1881c43aee80000601e9c400120bc510005408001a50829b880d808001df008f18837219272400b2213330009608023351355f4808408002cf02d0b4801e080009523424080323217ac00348944440020080443b00047c802808012290425ac801a06de7000400801085029010800e082a2f300038c800a70a1000074150e98003a08000fb7b114c8074080118107789c819e,
  0x4ffefc017414b86c008a0801bbf192a088342080052f00572480ec0818a9100058c80fa08012fd1d5038800203d62400240800c5f0367e480340800b6500558c8012080018500d470800208009a900355c80700801aab06f9e4800208d6f67000038806c08001bb102d7080ac0800035080008b087cd900ba08000f131241480fc080205102b08c8060080189d02460c80c2068bd800120802635005f8c804e98e8e8026e034d64036608399230005a0809008021d70462c0801813b5d0003c060948004a7dd0dc001204ace0000c302858006c08003e5221870803c083456d0001b880180d8f2800e40b2d00004e080045500d7b4801e0800293b17ad8801247076400400a6c2c00560800905012748801e0dcd24000a0800af194c9c880f6080e98f0004a4800e080103f2b2880802408016f90037e8803608026ef00214c80b8080631d00914480c6080004308000df1b74710072a24df40146080059f3417a08030,
  0x7387000dc049728006608017c9000c24812c0823df500014482900e467c00ea025220006408005115a29e880320800e4b24cd9480164c3f98001a08045a3008bc480787b05d4001c1a538c0096080c8930002408068096e52f0000108052ade9d4002c129f2c0028171c840038082947700099481540800257080076d00ae3d0014081b62300056c804008229c004802a33c004a08020fb03f640805804ef300062080eec9000ba482fa08000bf4d1a88817e31e81c005a026fb8009008add5500001880f00807a800320801247001eac804c0810ab7000144802c080322905e24c800608049800101222f8006c0802dc5029550802a080413b00f294800e1389a000425d2474005a0327f8007208011630056848258081316f0006ec805a08004cdcee4e0806a08001b14af934801e080015d080024b01df1100507f9270001204e7f400660800d0f0a3fc08046,
  0x5184800520a5c8400500832c33000304807c0427ec00aa080283f0071788052121f740018a478640024080c42d0004ec80960800223009420801208007e101c08c801a01fc180064080003d5ae9408018080035b0405908038072b200058080cfef000150807e02deac00ec08b22bb0000ac8198044bfc011a08038a704e83880a8080405d002548806a080026905baac80ce08000e308001b101dc994306af4f5c000408000f109084c802601a0180016526a4c00a8332124001822710c005a01b9d800e60800cf78a2b6c80e4080083f001f1c8096020b5800660804be900113c800408020a1002d0c8018cf3f6c00240801bef0c263480422aa518003808001c9035d6880fc080076d0083c08238161f70000e4b137c009c045614001608009f70027f08038080010d046ca0805e5296ec002408002c5007bb4802a080108700ade8803c08006bb005cd08050,
  0x803139008124800c4b726c000cbd1764001e0801f7b0ec2b0800e080035f47348c803c0801c4500167c808885b5ac01b20800047041f08807e0fd8640006ab20c00004080050b013e78809008746410000a880ea08166bd0008c486360800cb900cd0880300800a3103838880200807f790002d88010080681700040880e00a30a8001c03dc2000020d159400060803e23000830803416672800780800e9b249e88803008002f507cae8801a0800ffd0514f480060800b5102f1e88034c6d5f00026080025f0351ec8012087c9af000040800c1569b800960814c590026d48036080242901a7d0807e08002330f90c4803a08002950056a0816a080043f011d1480a0054dbc06120817bbd00040880060895bc0012080357d008a78803808003fb0f7fe8806c1c0c30004808b39fb000020804e0811d83001f6c802a08076690001f080580800265278040803c02a1f80062730f3c00121097200054,
  0xc19d54004008007cd11eb8480300800ceb00b9dc80840800a1300a944801208004c1011148800e02dd9c006a0800097090df880e608051710124e48034080df01000144805a0b3dc0038601e92c03580800371421a948062080137b02bb40801608008f9046d34803618ffa80096033a8c000606b670003e0800167681eb4800609c63800960800cb900163480903798140034051654000ea0a9980018081ca1500072880160808891007c8c803008050290004a4803e0800e1d0c45a0805e29f88c001408058b5006a0c800608000b50800251044211000a0abc2400b008003554ef1c483d2080063d2921c883c408007b506add0818e0818ed70015f48004080023b00f35480120800f952d32b88014080006b0360e0801e080180706844480840d94fc003a080004706a27880d4081008d005080802e0800593b0859c800c17160c000801b5bc002203c2e8003c0471c000140800ceb0127e8802e,
  0xca0f800020252f400163533e8000e057a24007805c554000607096000b40800125014788816c080075700e16082fa1477740306080030508005cb00ca21005a34053c00602fd65400080800313314eb48036082d865000970801e08003f104724c801e0856371000268801e1441ac004e08074a700c9e0800a08000d30dac6480500802e03014924806c362e34000601fa48003a08017a513bd44800c0dedd4001808023f30caa3480480802185048684800e08193030001a0803c0805551000b08811892abb8035c0801a6b032800803c080028d4029f8816213d11402fa080c635004970802a080069d004a8c80be080016701cb00802ad240d400300869b0b00018c801a0a1ad9300000880460825dcb0002c4800e080297500a9d0808408001759e37b8800a080151701fca4804a15f5c0002427dcb80040083de5b000228804208346a30000548026021a1800160802e1f0044dc802c,
  0x5423400014080a5a300044881e6082c4fb0005a4808e0801aab1925d081a60801cb5000c648024370d7400a208022db01817880400800fb5006df88158321d180024082f365000620801008007cd00a8c0806c080018d6ba5b8800e08002e327b83c82a608001cd7ee78081b00865a0001c02e7e8002c5a5dd0003a48dfec001208013c3000e88805a02a2c4004ec9e5080024080080f0380a08062156e9c01720892980020087db800180806c59000e088064081ca53000180800608006d3033564800e080062b5df3388052039abc0018080649300cd4480320800f2501fca0807c083385f0002b8810808a4bfd00004882e4080006708000713658f100aca52ef80128080025f1155088034080050bce1840822e0470f400020807dbd000260804e08edb401fc080015108006df00e7fd0048a19604002008046b1000fac8076080003b080010f314611002008048790023b0807e87862c000a080044f0075c0800c,
  0x806b9500206c816608a86d70000188018080044f490f6880080803a630725d8802a0ffcec00480803f3700056c8078bc4574003a0ac470001e333b7c01aa0a41c0014c080285b01790880b208094c00140808351000494802408d6fbb000044802e08005db03ed78801215f0fc00a208136430013b0806e08009430562fc80041dac9c002601fa6000064012f4036a08001e734b18080d8080737f001a10818203ee4c00540eb5bc00100800c616d749c801445c2740010067c8c000803c61c002a08006f10067e8801c08000c70800265024421000c222798008c276cd002260cddac00d40816a950003bc8006080008904bc1080660801d63176704803099409c00fa08cf29300009081e608000a316e7ec818c080298f012804803e080013308001990301f100700806703006570802608006df00ea8c8028aa7b1c001a0809aeb0004c0800a080181d000d14800220b0480034,
  0x323c0000c0b2708003c257750001208017e9000b5480b808001c901734c8440a8eb6c001002c0f4000e080034709e620804c069df8012e25858c00303d1cfc0006080008902a4008004080008b0d489880ae080e219002e148006081aa2f000630801e080a2230059f4800e08017e10018688094080023b080059f006f910102089b6cb00006c80b62cbd20000c06a8f800300812eb300048880b8038f2800864b10c40016080037144b38080e002894001a2093ab2b000024825408008e10c3ee48006165568000406f24000741475d80004080124700e7f0804284ee44001802033401b0080011907c2cc800ea44560003c65cab8007c080161904797080320853125000034801e0800dcd001b7080666ea71c0012080a4c5000220800a0c1f2c017408054eb001eb48072841bc0001e6c4a4c001a0800049465910807228d0ec03e4,
  0x3a371400a008003cbba4d948098080223102bc94801e15c4c0001e083bb750003c4806a080004f08001c1034e910062045a6c02f20a0ab800d203738c03321e6400008452f89800820801e0b039a5c809e5ffed8008a036bd4008208012fd0332a0805c908648002a08013f901e31c80600b594c005205a2d000204dabf00096b177b4006a081929b00009080424a80ec0042080fda90007f8801808045f50064088018091afd7000048801a244724000435421c0024775c5c002c09112ad00001c800604c6a000ba080a4b90081ec82260801279080ca0816805faf000cc85501801ac43ace000d0052f80013e03678c005caf468c0072027ff8000a0800265016cd4800e08013810352e880223b961c000808020ab09d01c8036080da050008788010080015b504948804447e070002ad7e27c001e,
  0x8091d90001c4800ad318680012080011902fcc4804e080001f08001250ad719000608003f5580dac80b053dd4c002208474bb0000d880240802bf900e6a0800808007cf009b30802a080059901d72c80d208022e50076488028080026500ccd88032370154008e080077300772880240800c950510c0803c02c83800d8080024b008718824e076a2c00361912d000423fc874002408009f73b20f480360800313013018800602b28c007c64f68c001203c45000120890cf500003c8032054cb8009608057c500422c807008198410019ec82cc0806d250005fc83906c2dd4001c0805db9026ba480de0591f0001e0bc99400300824ac004808002a500ab54803608030d1064218801480447000460805c2f0006848042080325d0005a0804803bcd00044082991b0004d8803a08086a5013df480900814ce700057c806008015970027fc800e08007b5002978802808009073346f880500803b45026e18801e,
  0x5414d00042080023327ebec8020087a6d70000d4800a0802a8900064880060de2ac012c08027c508481c812208a7681000070805a08047ed0243d4800a1bb7a8000c08000970cf210804808019b104aa00803856cb7000401069b000800271f000160800a630b2194805c08001670cd07c801088fa040036080f42b0031e0806e12b3a4013c2ecfd4012203e55801e013a6780354178d20000c15b608009a08087c700785480420807dbf0083d080e608003fd00662c803a2b2cf000e608010c9000d4c80121acde0001865b6900022134004001e08065710045308108080016f034e60801401e15800584f954800120800655003834801408168f10000a48016100001132a870c0840801e25026358802a197e5c004a0801b9d03766080040c58f800800800e3b083ab88162684b5c011e08004691d8a58843a1b7ff4002a0209300012,
  0x363e8010c08002952213a0810e080637d006bac80480802add001a64803c022fd4001e0586800008080a10b0081d0801e08247a9000134801202d73000a0080013d017250805c080099b0043788172081645d00032482cc080276b0017b480040800ae7026f94804e08005814d6688802c0801c73026da0805a20a994004e0816a1b000d10826e332f4c00c2033050020a0800cb5002d1480400800115121eb4805a0d6ea8001433a7800006080439301552c8036117f28001c08002330271b08060937f5000d8080864d000ae081700803eff0009808024031108002a1eb11c000c08a524b0000948046065ac0003c040f68003c086a5bf00003080020590bc00606e1eb400040800e3b22ec6c801a080145900203081a807890002049562f80378080025784bf5880c80804bb300ea28803433e1900032099c64001e5996b000160800eed3abc0c802a,
  0x11bb9000ae0849ec700033c805a08001f765f2e08164080154105a278806403c570000209cb2f300001480820800a1fbbdb6880180803c29002dd8803216b1ac00104c9014004e11a49801c4c1dbd0031608000e3707f4c807802817c001408029e900d5ac8028820104001e07c560004460b588000c0802ea50490c0803aa764fc0032082da25000338816c3a3350010ed23fe40042080c02f002c7080380b14000090080033500e1e0801803eb90001c080022d11c80880440800859074e9080240800925007978809aa182e40014080118306d15c801e1dd6b0002a080959b000a3c804e2d0b20007c08021b5004c088038080199300aeb8802808009ef08a888808c0802b3f04b53083ca080db1d0001bc814c08002bd007724800c0800449067144806608003c700b6c0807609077400080826099000884800c86663c0064080e129000d8c80380800ab500a39c807e,
  0x17eb6c00380c400c004e08af6800480800e5d47dd188006080aac0040080618b001c8c808c08070ed00086c80a0080037301ac64804a0804297002500800a12df5c005a336b28002c0801a2d2027208006360e9c0036084046900044881c2187624075008001af4eac0c80240800611005f1480462ea31000020798dc001c30c21c001e026598003601d7fc004a0817371000b7880180801d6305b448804e08046e50020bc800a080062b0043f8803c0800b11a1df608012080051753067c801e083f2db0000c0800c080010708001c10be6690026080024b00e0b48024080325d091f7c804c02a15c00140807d53000244803a22caa0000608029d7044de4801a0804a89002c60800c0216580058049db8002a19428c004e0b57e8002a11b464001e080045508009fd0033790012123aa4001258e510003c25a7a8000c080001108000b325f801003c4963f8006c,
  0x8014990088d880ac02ac6000a2080007108001c907913500240800443030d1481d018d07c017808aab5500002480b60800eef0165f880280891a8f0000788048080043f021be8803208019fd000964808408006b9005da4800a080034708003f50101e900060800e750040ec8014080aa390014b4803c7441cc000408000b3080035f01812d006206c8c0001c022e48006e08280f9000064800a0800cf70a5e88800c04cf80011608173170001f4804e0801fb5002588822061e7c801d6098adc008e080028d0f8e50803202873c008a0800fe9012488801003997800180899ab50000d88060042e58001408577bb000100804206116c00580b7114007e0801169001170814c0800e713ef5588028080004f08000c71d0179002601ce14001e08887db00002080220808a0b002b8c82d00800d8100159c833011013c02647725cc008408004c7006dd4801a04c8580018080127d243c388010080cdc10026288048080060748bd188012,
  0x24eb4000a0800c0b018060800e080026905b62480060805c4d00ae88802208003df01d0ac868ab55f60000c0803085011aa8802c080247d009910801e08066cd0007ac8006080096b016be880300b3e97d000008804008004ff0301f880020232f4003008d60fd00007480340816f9f0003548042363eb800120802d4901662c80600800029d9ee1c80440c24e95000004802a027568004c080010d00d7a0802a966084007a0802135022c48801208187ab000a4c800c0804337005ffc807e08006a10678e082ca08ccb4001208001cfd919c8846c0a70700006080570700b70c80546220d4014a11bc68004e6eed340008080010d00f60480226b4cd8003011a948001ac5aa7c0072094628d00002080460800a990046a4805040643c001c541014004a0495f8005a0846fe70000bc8012099eb000ac080016f571ed88030076f6801b808009a303cc6881140809ba700034081a4,
  0x8040f900096c8254a17c34006a03bc40017c060bf80082083fc790003fc8156080040f20b5d88008086ee57000028805a083be87000064801c08003fb265b84806e0803d33039a40802e0805171010fd480240867c2b0000b4800e0c8200001c080371b028818800c080002b08001330e9af100500948c070000108012026a7402400800bb700381481da4224680012080063d00dc64801e141dd8005e0800071105a74803204fb5800060a265c0004037b2400120811f8d0009008030be1d60002c01d378000a09a314001e080019102fa4881280800139080021d0126390442088914003c0801f0f00855c802a08040b10379088060d87cf800364beb440020183bec0010030bc40044080acf900167c82da080100f01bdb081b204328c001e08001bb529730801c22c33800360800493008c4c8006080024100d5c0802c3de0b8002805e2480056080d39700085c803c,
  0x800bcb0b0cfc840e0811f4b000328827007d2d8011a10d3a400720801e2b000c40800a037494005c080612d0017fc8034080312100492c802008000a3125cfc801c096f4d5000024806085db8c002a08000610e1780801210812c0066020a30002a0800377c55344800608007b57e7d70804208559d500009c80620812497000ef8805a0805f7b0013fc800a080429101a6a0808441f17801f2042cb400d803ef6401560803f7d016a5882c009360800420800cb30214948036080033700951880d633df8c00201e2d140054080121f001b64801008023d500d7648008030ecc0042435860000608002f90d783480400216b4003c022a34000608005fb42063080320801acf03d25c8034081825100278480780beefc000626f718000e0803d210271cc8082039b58014008546800ca08004b10800647003edd0134080bdbb006c14804203906800360808fef007c7c8100,
  0x1ee88006c01fd400758080033709979080d815fe20000a4b9654004a26655800a20e11f4004804837c004e08001c102d758803408001bb06f1e08008080b8b700a690803408006230719288038745e08002204a34c00121b2b500030080006b10ac108002080e4170006f48028080150500ecf4803c5b386c0008b3f9e4000c08008cb5ca184801c080038b01032c8072080094d0031e0836808111e9001df0824a10782c000cc40a6400260c13b80016160ca40096080033d075780801abacacc00281e1f8c003e684e8002460898c4001208000610552d0819c08078070188e8808c0800e8701b380804c04db6800140801a0304ae40800a0800683a20fcc804808003ad00ae24800c25761c0066079d58003008003d15978e880020805ddd00041c801008008dd3660b4800e09f51800180cea58011e0536dc00ec,
  0x803bcb01d038812c05a6400078080144d37e29081c6080067901026c814a080303b07b15080267ef7c40006067a68001e0800745010e448072082072f000f088024080280302d0d08006080282100374c802808002698527ec801818524400140801ad50046ac8004307d94003e0808717001ee8804017e5d8001a080169f00307c80220800b930eea408020080007f0800137036b0104f61d6ab4002c0a4aac001e0808cad000380802e08017410b967c805408108f50000e48044080264b003ed4801019145400fe04a27801f00915b9100004880cc080003d1495e08098081231f000df0801808000fb08001cd0cbe01002a7baf8400365f9e400004080052702218880420800a2100162c8092718e5000160e745c005c0c14b75000004802208f0575000018809c26433000300802eeb00bb50801a2f077c006410000e5b24844802a081165d000780802008013070e5540800608016eb02396c80780800a93009c748016,
  0x5868c001a751f88004c7a81400014081523300228882da080eb07000744804e0805f63000eb88096273834005640f93000063e9cfc001202194000100f2160003c080092b01cb78801403e000006a080087106624c806e0802717003890801608030d1009594802008023dd014edc80d208008cb9121408094080191500091883aa1dc84c002201a58000320806c6700d9cc800a0808951002fb880ae08717ad000084801408ab79100004c80c0080031d080035b01a7d500c608016e521df88819621381c001e0812f3100255080060806187002cc480a445fdac012a0586c800780819697001098802408001af0253b080240284e80042082c68f00099c80120fccc0000c0828b97000078800e2100c4004e080033b01f6908060080183b000a3080480636a000484739b0001e080d54900052c805202331003060f2ebc02820800043080009d924d21004e08001cd00a73480b6,
  0x800805002b74807a0800b1b002828803c080025f811b408004a1d408004e08001fd0126fc804804b5f4009e01aed0007608002f90065f4801408001d30e932c801608048310146108066080015b10e9b4806ec72538005ea199dc00240e304c001a080efdb001e5080660800829014f9c80a609b628039808007f7676f78805e083ab400505a17bc00061dc200001614337c005a08cfa0001e34eaa4011c0800d0f00154c80180800be9013924807c080121d01dd5480140803635000acc811a01d54800220800049080031305f40d001e04252801ee080faab00097c826e0848133000090801e0ee734001a08046d3005c808016080f65b00093c800208013df005810801806efe000340800241080045501fab9001288c6d400420800f4f004350808a112bcc000620e050005c0803f0d004c1883c00862b8010205cbc4005a7fac0000040802e6f0186d880f6,
  0xd966e0002a531894004801e0240020083e0450005fc800608003c72244d08072161914001cc75f3c00144fc4fc002e080015b0bbc50807e0800a9f15915c8018080019908001b7027c85009c081cc4f0004a4801402d31c005a0802a1d053bf0800a080189d1a7e4c800e0c48e0010e01a74c004c0800ce500f8f4804a080024101d6d8801608001f303e724808038ecc4009a080006708000b50323590056107b1c00e8080b4c10008ac815246cdd805822b750c022208003a9428c30801c08003010800371005bc9002ac33b9400320802573001060801c0d4ad8002a080040700422480180807d63001fd4801405ad04000c12576400225da9e00030037680003c1fe5580044205a800040080007f0c660080360a47fd500000c805c021c8c00720851d45000248802e02fd3c001492bd1400580800773001f44805c0800ac108992c8244080009504da6c806c,
  0x587f000660800679004b4c8046029b3800d831897801940804d41000e8081d2080326f049e3c802a07e888003c080011b02b2f08078116520003605637c051c080650b0011dc8026080065bb6d7d0800c020548001c080008b144f60802c08000c708002b3018d19001e333e8c00226080e8000c080ec4d002fd0800e081a8570004fc807e28abb8001c0f1920001a0b8299d000004803c39387400060438c8005402654000240800a9746d4f8805a058714003008206f90002248010080b2ff002c1c80080804859003154801c08662570001a4802604a770000408005db33e7188020020b18005a0374e4004e0802b3100053884f61e8d8402aeb56e50000625acbc00780bfa8c00060228f80096080229100097480360aa29000043c6a0800f6110d54000608013af00e1f0801e09db0c000e08001df0266c8807c,
  0x47ac4004e08011d1003ec8807006aae800140813f27000830809408009eb03532880445701c000760807957000b94800208181f9001090801c08d8f9100001880320954dc0022209af0014a0802c1707a0ac80065e30500042080016108002c500ed5500561117a0009a080e7cd0002c4800e08157c7002ef0804275703c007639c5a0001439473800120800aa900170c80489fa38400060800b5d0ef54880100880ff5000048804402cc50002e0822d6900024c81ee02e438027c08076df00926082d008229e1000080810e08014d500a15c80a608191170014e880420800907058494802c0800641798ea480a60802795007cb0800c08002ef1625e8800281488c007e0804d83006158800a080a0fd008d54808602e318003a4be6c400060224280060028ab80024080023300f870801e116ebc005a35bec0000808001e70800257007f1100420a5394006408001d3030e34801a,
  0x80015d2d7e908050022510002206b1b40030080592100801c802430f8dc00327eeb60001008005b308005d5004e01005005caa00030080074f06b90082400260800084060608001608013bb003024800c569de4009208003012e3150846208086e9002b3c8120181d5c0052080259d0080888048071388006c080036d9fff0080240804c010012d8802008b858001e066ae4001e0804771001400806c484a780042136ff4004c2c6fdc008a9c45a80042080094d0527f4808608074b700e398808e08018a701368c80a20800b93001c38805a080085f03de54800609ebf8000e08274e500011c800c0ca534f000004802e0800aab001d8880185f2c08009208a4e400280c2ed4001202ebf0000c0801c2d001ba8812e080480700730480ee08001f3051ae082b208002830a9b3c84500967aa9000024800e080ac4f001780802a08350400900828cbb00029c803c,
  0x82ef330006f080bc49db2800a208b309300004c80044a29ec00140665240010623ea400c2080024b00ae408070c5b020002c0800ed1005ff880400802ab900cd088056b9d064009c0801faf01ec448166420ca8016e4cdf1c01d408202c70005ac80b606bcf800600800623006dd88004455ee00050156500003a0805c050036fc801a081b9790019b880b808001eb0ec5c8806008001cd06c79880487eaab800620800e59231d0480480800f95197134810e6a42580094080006102f70080960800043080010d92661d00380800655007054801058a994000c08ca6c300005480060595e0005c08017b900336880de0829b390007dc8250c66f0c00aa0801ad50a8e48804e080df69000724802a472dc80442673e0c009e0800a8b0a8e38809c373b50005e193464001e0802d9d081288808c08001d33067c08010235f200032085e519000034800408008a5308db48012,
  0x800e710b1cb880786e0368004c0802911084ae080980801f9700091080702ab4f0000801e8c0001e080148d05ec7c805809da93700000c80426ef670003cd26408002c96e0800022080159b012ccc812e083cd6f000520803c0955180018080009d03a858802e08182c9000144801e080045d04d0a0805a08000f108001fd176b750272041b1800d60801867084ce4833c080b0bf000204808a3c31b001e804cd00003c048a8800160802ae3000b7c802c062014000a05a810001e0c5394004a085dde100016080461f3be4001a08007e10035e0802808002ab00c0f080300800175014bb0802a0809ba7003d7480ba02f9b800200800a390d6be880300aa8480066080597b003364835a080094f009c6880ac080010f02c6d080380d2800000c080048bcbb62880fa08017e900819c80540800869006f3c80e06da7dc0022034a28002a080e3ff0020dc806008003ad0312cc8072,
  0x8051070087b48012080003b0ddc88c04208020ef0db1bc8012caf8c00002080134f000d1c80040b6dfc0066080063d0c47e88062046a44005a045550007e08420fb0002ec871a0217c002468f240c005410f7b400420815221003058800a03651c002429be5400300801f1b004314800208aabb70000c8802208052ab006bdc800608006f107fff8802a0a5dec002608003fd1a0158800ad2a80c003c080ae4d00030c800c08024d7000e64802405bd7c00480800cfb07326c800e30a6c0001008315250005a08036385df4000e0818f11002488804c299b80005a0800b5104dfc480060809a610030c080480802185004950803c187db800c8cbcba8001c08bdd00014037a78004008196d50005e88062cc619c04b6027ce802200800e1d11a79880420a6692300000c80021ea73000161d9a9c000c213984009602a2a000bc,
  0x8029d7000560801001e00000020b85bc002a09093eb00003880180803cdd00531880247bfbf000400b28f0000c0dae08001e0802383011c4c808436f4ec027e08e5c6f000028801c0803c110004e0800c1c25280026a29b84007c6fe22c00500805f770068e480600bc35c001613bd98009e0802665031f0c802e01f56000063e5c740008020bcc0018080c07d0003a48012bd7bd00058080401b00468080b0ae4d60004604553400560800fe90bbeb8801812bf48000a08006fd2f81ac807e176268003c08009f5b1189080020470e400064c7c60009a080082100360c80a808018d1001824813a08068390128a8813e0800dab156244812a100006d170fe881ac0800083203900827c0802db300461880b80804eaf03f1c880e0082bac9000068801e1bc00400460418b0002617d874006401b6fc00481475340030,
  0x80496d002464804e08001c9008d40800a080ffa700092480cc08006a1003b04801408fa69d00002c8010862fa400260800b6f006580802208043b50057248050081ba7f000664802808008bf00bc0480140ab40c00960800bdd012d488046080188f00458480080d0ebc008e08000610800167036541001208002d700cbac801e081626b0001e080540800185114078823608149ef00049c80540808425004214862ad945300024080092311fab8803401ed20002601d0e4004c081654700089480440802a4f011bdc8016080071f00739880240e48400048080008b1bd2f08002080305b0007b4803a0cf228004228494c002a0803b9b0320a08018080d837002a908018080014b3be8008038080038b0caaf080ea044dec006608002ef8898708046038c3400d21000017b4a140805a08001c96696e4800c33a9a400c0082824d000aec80260866cb90000e880f60800a7b0135bc80420b684806ac0800137080015d0218a100060819211000a74801a,
  0x813124002e080cd9f00613880380880d71000028800a0816d8d0001a4808a0f9d2000b008001eb08001fd010ac102a619881400e426fbc40012086aec70000588024086a40001c08002a1080062f0094f9013413e8e0000a080930b000474802c04840c00f008377c300016c801861c174003c1de93c00101ad414001a080127d0507588030080048b0082b8802e20a36c0018309264007a05093800340658500024278b68000c0801733078c30805408009ef2680c881164af0fc002e5ecf800020080a4f3008fc0800408000a7026ec880120801dc50090cc8042077af0058808021e9000d80827ec87f5c001e0818abb001fa8800603d76c000c1375cc0070080357b00068480480800e87001cbc806ed6d6080042085609b0000648028080594d00704480142dca1c0016080016100e8b0800617d4bc00026b062000540800f31004dc8804e,
  0x38a67000460806283008dfc80660803995005d48805c08013f300ee00804608005bf004f148012086ed5f0000f080440800b1b2d158880183d2b7800160800a1327de0c80f608006410fca8080b4080f8dd000258809e080b311000a6c8178049074002608015c50327e0839461e5e80018052ae8004e0b3484003e542b10001205d1c400f0050834003a08009e30018188050082d4850001588142080074f003a5c8122072d30001e080050328f76c800a10000610bb8008014358dd8001e0804dcf00c6d480e807653c00022349b8004208009250177648058080026b8941ec800c6b5bfc004ecb1ae0002a080095fa4cd9c800c08004fd08005ad004d4d003eaccb38000a08209cf00105c8012080432700aec080502b38e0005a07c0b4008a0ca558002208001af08004bd010a950008080521b011fcc82440802fa503d4f4800208055fd000748814e118464016208056830018a88182,
  0x800d8d0155d0801e0e6964002aba55e000780802a4f03cc30804e4d3dcc001e08014e30aa388807808008ef07a0b880d8363498011c2581c000ea01a95400c404dacc005c080c3490008d4800404107c001e0800b233eb1b88072137ab400780c2f64001408000e9080041b00f7ad001e83cd7000dc08b403b0000188002080295d001cac801616036800300827afd000078801e0832a1100029480360804e0b001ec0814a080002f0588fc805602f08001020386540060084f07b000034807c080024b317e2c800c90a9d4006249e77800102b8a380056080c51d0004c4800a080004908001990651a900c00801d9900e89880a2080a2bb00ddc4804e23aa08005a078e64020605d4580148080029506e418819a07f9b4027c080089f008a6480460521a0007e08006fb0021fc800c9b2254007a7a2a7800a608101870034bc802c31f6340072,
  0x95c9a700001c80d2080232703fee0836a09633cd00000c814a08016752d937880f208cd8cb00001481601d82b402906bd23c00069657e800426d7d4c003c0944f11000014806608014210676a0801e08c73db000044800a0805c330027908084080c473000228804e080a7bf00041480120e49a8002a08003fd0622d4801a4e35c0004205e0b4000a1452d8001808001bb0146588048080155f1dcb08812e37021400e808d7a400260812373000290810e08612cd00013c81ea0e56800024026d78006608008e102b05c807208000a3020bc8801407c3a000600800407148ca081f8080fe69000e9080f01a6650018c0803623005c0881bc08027190e9cc0803a080038b017904801208018350855488014080e369000c8080341c84f8000c080a4ff000300806008000a3099fc0806e19a654002a9400d000460800407008c1c806206f04002ca0800185074f84805a0f9c880004,
  0x83e597000054801402a1f4002208023ad000720800c0484c8002408011f506054080320250e4005208001eb021ca880d42e50d000e203465c00120a9698001408273ef000080806408006a100bf58800603837c0044027f3400780888b4300004c80489fadd40108082320700013c869603df58001c0804c1502fb50802408000e506a938803c0c76b0003e08042b500df0c808408002ab03fac48058073b5400021fa578003014fbb80004062af00030d870b0000607ca7c00720805dfd01ed8080600b5ec0007e080dff30047ac800808005dbc9a544804c0b4cfc000c080064700fc6c8014080052f0042a480660802ce90011b0804ca75cc8002a080045d37d0ac8054080599900033c802c08180a30001dc805e080028d08002930277c9000608031a9014cdc800ccc18fc0012080015d00f36080060800b57001f1480080804735003c3480a02940e40020,
  0x800493012a988002080394d047bc4802e056538003203d33c0072082c30b00025080521028ac0012080175d03a938807808dbe9b0000188030080031d00b568800e080c3bf001484804c05076c009008010bb00aa4c81a00a738c004e08000bf022a68800c26b150001c01f00800501358d8000408006b900f750801244802c000e0808357000490805808cb200002042b54037e08000b502d4a082b2080567501b52c8052bdee08001e25eb94002a32c65800560620e400160807673000ff0804e08030910041ac800c080065b020e2c80180dd5ec00e437211400420f4a400128080003d6ce270806c855268008210003b900c1ec806e08005d5039d48802808006df391a28801eb42a540098089b7c010e080013d080071f011021029e09698e900000c8068545e24036a08005ab00ee80803c0800f316a57388006080074f19ba44804a08010af003c08802e,
  0x6d3d28002ad68dec0002052e10005e080081512edcc803e08074fb001f18802810c728001410e500000a08001af00fce480260802b6901fbe08048374290023481d798051c071f90001e93ad2c00280438cc0030083fccb0000b48018093f79300000c803808054c5005e4c8004080084142edcc801a05633800040a22a0003008003591140c0803001b4e0003c0803d91002b98803257227c0012162320007008000130e3d00801e085f01500003c8018080405d000c3c8036080020b00da888006080257301c554803805be640040095eec001e4422f000c2046de4012412ee2c01340800eed0c304c802a080f60500084881260ca70c0006080cac300221085c89a6c80003c0812e47000258803615d26c0024080a98b002bd480260802e0702bdd8800403b700003e02197c005e0543d800240800407bd37808024,
  0x80332f0007d080840800a612b959880f094e4d800e807e558009003241800020800cfb53bb8c80942ef85400540802113004284805c2fe0ac000a091e1db0000188024089e4430000f0800c080e33b004bd881f208031d500470480fe080025703a078806a082e96700021c81e00800e3b02540480f806284c00400801df5007524808c08045bb0020b4810c0802ecd01629c802c44f90c005a634b28009008003cb0b1e9882282e6aa8001843a2e8000403fc90002a082a52f0004748018574d64003c77447400080801fbb001244802869237c0060083b7f50000e4800208016691a879080360263ec00dcc1faf402ac0805d65001ac484160800fa73119988004028380005657127c0022b09f10004808004c1447f00800208006f1500f5c808e854be0002c08036530195e8802e03d044000808474c50002b4800abc203802cc0801d9f1213108034,
  0x80018d01cb18818c212be0004418f0b800220805ced01c734801a08000954a80a080600800419006f208010080011b080023b0177010002076fc4001c08003b900d32c800c080d4f900018c8062057508001e2d06a4005a089d3a90000288016b4824400380800bfb042e5c805e08000df0800139081c61001a048bcc002208006d330b1d88062080095f016c9c80780808af50058fc80480803b21029c2c8034080723b0004a480e048c464009c28348c01b459d15c015e0800025a47d6080303b5900060408017bf07fc68804208006c508006d900269500264e78c8001e0802309001ebc80460800d8700afe0802023b820000a086244005408006a33fc48c8002bd66e000520801c0900771c801a1cd3a800040829ad3000180802a054aa40044080804b0138ec803408009d901b48c810e08009f5017760801e09bb50f00000c8050080c69700325c803a080392f0003f080b60803f3d00223c80587b66fc0062,
  0x6fddc0024080050b0092748036925a20000408001670d0e7880ce0800e3b02a4fc80040823e8b0000e48012080013951135080ae0800971036d5c80b008474c005208000c505655080f04e07b0009808004eb0c032081e408023270068e882a84af01803100a876800600800a391c0b18801a59461c00a608004a3003e58802a080fbc3004734801e0838f3f00019880080800a755f76e88030aa07e80042081101d0001fc80220296a0000c082911300007880180ed258000e0808d710001e480c43aa49c0012080312d046dd080380e2fa0000c08377b9000118800c0b56f000c40264d8002061d0c800183953d8001c08020b101fbc08044189fe8002208016750391bc803c08065a5015f0c801207de6800420802ce10061ec8014d4dfd4002e618e70004a01a9fc00ac08013ed00963c83f263f3800028120cf00030368250036c,
  0x80021d00faa080542817c8001e2cf084007c01be4c003208079cf0108e08066293b3c001c08002d763758480fc0800aa900c33c800c08ef465000024805a02d1f80014080037101c1f0800a5b8fb400061de830004a080beb10001c4800c39d78400180800be10cbef480160800e1d004c6880320815bab00010480120802f4d09b54080f67a66a400100c0bac006e080521f0032c880a808bbe110000588214080136700d7a08026027cc4000c08079390001f4805228936800f008222370006a8827e0f1d74034676b930003804f480000402b998002c133060007808007c30067f0803c033db800580803d75001ab880020800d8b00138480160abbb800800800a671c7f688034674250001e060294010808142e10003b4800e080266f00a2e880e80512280086055cc400f0080a37300a0c4800c080004f080009d05a10500220802507002310800e,
  0x8003df11c7188126080074f009c84816e82b09000200800db700da30802804356000020805e39000a848012a99df8003a2a006c00020802029017bc0801224e104000a08010f3035ef8800208184f30007f4801c0268a40080082162300007c8010082701300018c80ea08006530d37b8803808020ff00bb48805e1ecc3c004a570428006c08000f160ff408276be5e9c04e010a63c01423844b000d40800ae7092188802a08005d10da17c800408041cb02070c800601b7800032af40b4001c3aac1c001a0806713000ef080280801b470025e080a20805117000564800e080a59d001d00801008000490d4b20800239e04400a60804729000810804a083565f0001e4800a1d1f18000c4e8b50001408016d900e3c8801c612750003808020ed00d600809a0801e9513ec9c804e044d90003c0800083033e2881ec3fa3200582080220300296480300811641000654806e,
  0x80603700166c800c0800f430479fc805a197f1800066504ac0006080630d000bc0803c088178009a080058f035eec80660a7058007808076f1000438815c0b886000c80804c0f004430806a0800b8d5018dc8026080004908004b108111100460828caf0001ec80bc0ba464028c08063e90216cc80f06f7f7401500d2d2c02be0800cbb484068800e0402ec0012114fe800840977ed7000010805a05ec6c006071276c001e080358d0037a080160800a9f006654802a080a2b30011a0800808043e1001930802a0802ec103781c8006080023b006e508016065c0400600808153000504800e08018130d27d88088089c0b5000018806edbbe7c001008018850840b48074080015b01ff04804e0387f800ac41d4800014070058007008d0dcb000018800801fa68018a051b4c047c0801c3d02935c8052338898003608015670e049c80060803ff10015c080620804115000c6480b2,
  0x802fed027f18804205ec8c003822eebc003408004e100c9e4806208006a300b1f88070019e48005c08970b700011080640800551214308801e0524c4022e1623900296750f64007c08003010833ac802c0d34fc002a081679300236080100688800002afae5400be08000ad016500800608fb44000e08032630029d8808a105bbc00480800655003d84806a080006108001af15a021011a0e26bc00f0081d2430000b481042fbda40036080022d006a488030a494b8006a0801a51052074807a037ff0015c0801bd11b1d38807c04da00003208015490b78fc804c2d63fc00360800419014cb8822ea4e584026a0800a5702cd488050080a1c3004f78802e0810ed900429c8014d7b3dc00542154c40066080036d0603b08022080032901e72c8036080566b0080a0802008004a319e6a080281e2a3002e81397400080b5b040000608001af0393ec8048,
  0x3afd40008080412100d51c80fc032dac00400a66cf300000c808c0800c31111b8c81f836e74c000a080007f1cb018801e080152b003954800c2d8bec000c0800bcf3d35e480140aac0c004c0801e890097bc810aa0da080330a9cf18022803020801480800029080052f0f8a49000e04402400100801e8f00882c80483b9dfc0026020c60003a0803871039a5c8056080419303be00803a08004cd140d3c809c080065bce607c802a080002508002090654010054080030100b3e8806c080b939000180801208015650062ac80120843ced000138803c080059f0f90c0800e090749100001c80580802f4d0006cc8026349688005a08001330270f48022080395b0016b080a201ea44002608007c9025f6081fc080057742bf5880780800dd3051018802c080031d5e8920807e0e2b44003a110e500050081f18d000d9080fc716308009a8c1c54000e080db6b0018b880b40283a000e20803aa900101480ea,
  0x840490003c0912e91000028803a080040f00906c8048c5c31c00180800c890028748026055d08004e08372a900035c80040bf9340198b920ec00084c354c00040800ec34d85e480120807e6700dd28809603833400500b379400dc08014331a8f2c8096080b0fb0024a8801e5d0d8c0062080031d4607a8821a080076d059a6c8036080035507b5b8834a18885400243f02140022512ce8001a082514006477784c004a074758001e1f6c64001e080a0b7006c108006080063d2d544c807c080118d0bb44c808c089704005e080055700b328800c080eaeb003a20800c08134bf0007c880aa05d57400060e20a8000c08030590232d080b80800199044220820c02a86800840454c000f008436cd00032081180806fbb0022b0819408015b51293f8800a52dbd40056080161930f778801e08015c10189d480c008014b7004e448012080195105f0788046,
  0xa12704001e95e2300042080416504cbe4804808000ef080011b035005001a0851197000128819e08063d90006dc800a08092ab00e0e880da24e62c01ea080664d006f90807a0807a570159ec80f60b76700132cc5bc40178080020b00f12c8012080097102347880780900a800cc083eeaf0005108006336ccc001e1872a800140800d130197e0809604483c00040702fc00422c7d08000c080007f0e3a30808a69bd3c005a05a76800060807a9f0005c4801e78c60000380800ae7198d90802a03143c004808006f71d302c80420808491001838844a3cac0c01da08003df2307e0800c0805ced000e48802e10ef3c002a080092f001cc8804e0800161047d9c805c0800313013834800a2946f000068d9714005a04c6500024317c58004aa0d054006407817400aa0347c80268c513d80012451a04003e276998009c,
  0xd61724000608001612d5f28803208053e9014c44802206fff0009608000a313e4d480061832880012c781bc001808014e3000e04803c269bbc00020800ffb00257880246fd9c0001611a744003e08000e50800355016ac9001208311930000ac8042089cf000c008001cd02e310801c058ba8000c080006d93cf60809608013d5038acc805a1359c002b2023dfc0458080146f02b56480a8080315d00e54c800c0beccc00ba566db0001e08c9a4006a0800e5915bf40804a08006ad006a6c80280a55340006080939700c9f0801a08083a7000d8480040de81c002608002d7008878801203fc640004197b2c00cc08082f90009e4805601bce8001c1798e000320db7b4008e0800e09001920806c0801271006768805a030bac003260a5b000a206f164015c026284016e080c02900477880160801b7f0049d4802a080094f019cc88066,
  0x821107000400803c080b9830007d880060415e4001c0804fbb010074801a50d550001808004bdb0ea60803c08001fd0800371034e59008411b2e0007e9e1d94019c08001e7080045d00aca5003845bccc0004081c303000a44800c080013308002ab018ffd00aa09ec6804aa0847e4024608009070135888046080001d0cf6fc803c08008c303e5bc803208001f7139c0080be0dc1040012080db17001020805a08133d30000cc8038084820900007480b80805461000eac80180d91dc001401f85c00302ff4f4002a08000e3017a40804808c04210000708010080599f00f4b080667c2c9c00980f4814002207a19000569e2d8c0030080384701f97c8052080043f3e7c608042080268f0633e484d632a590043203b50c000c080197900547c803a080069d12f300803e0803a63002c0c804006963c000208000b3080030501d6010012080017f073634800a0801a8900a0f880240801bd1003d80800608000830776648018,
  0xaa54fb000008800608279ef00013c801c08000f108002510ae48d002608004c7011a08801c080a4cb001410804a08eb44500002c803424882c001e0800f1704aef8808a186cfc0056080016708003b903fb9900280866119000198800c08003473b79f0803c080139f045ee881445aa6b0028e080068500ce948326100007f3c4d18823e17bf4400061967a0006808003d748ae10800cd4f46800a208034910799548030717d34005810024f700126c804a080028718d4f08042086a4ef0000ac804608001df080025701b18100360802e79075d44801a56a7a0000a1df0f4000c080002b059e5cc03008010b109158480864bb218008403d6c0004202a65c005a15d6780048080a6250002c88094d83ab001da03cabc01e0020f640062080fa990003f8801c3ae1200002093244300002c801c96b43c000802ee4c00780873f40028080023302a654806003b55c00260e61e80024,
  0x1c5344008241157000cc15e8f8004808001af094188803c081e9f5000a5080ae0800125026ae481520806727002290861608043bd017d54802c02d32c00400800e9501d8d480020800049067b88806c21c1300036080565d02ff24804210000133c19408034080006517ca78800c080016f017f40809c08281800540801d7d00402080567c099400840a6b4400a0080010104d1fc802003a6e4000c1ca33c001e432b1800580800b6502a8e8802408010f1010620802c0811ba9000bf880121915cc00040810b5b000a2c80121aba28010a0800cfb001a4480220bb0200074a711580010080049d283c088008080215b00c568803a080644900030c80e40800a750685a48566080300100f14081f812c0d000b804b4e0009c5b8318000e4a8f0400160800aab2142608026080299b04b20c80840803b2d015af4800480a57c006e2c4308000a02f61c000e,
  0x821b5700072082c405b6f8005a6e0604026c08052c700977c80040800713302cc4804472d064001e0802c09011840801e031b34003025a51c0016080141b008268806608008f5007d4c806802bed4000a0800233017a1880380805b250028a88004080035f0800551006e110020080148d02a710800c0b0548001608006ad0024e4804a0800133d793d880182bad08001e08009eb06080c801e08005c90aef70801206782c0036276e800024080955f0065688030080b65700510881b408002dd00507080ba080204d09243c85dc0804e0b01262480a85edf34001a080184d04d3c080040801b65007d58800e0820f5f0009f4803c080469d0012bc802ac43f9000180804c210009a08054080d9d3001df8804608018c101d19c801e61893000500800e170bc3f0805a01c60c003009ab073000014801208011fb031f18801008021590009188012238f44016460d6cc014208022b70054d880300801b73002688801a,
  0x209ea4000e066070005e08543d100009c801ab56dc00078080139f0320b0804808000ef9482c0803008006d330cc208046080035b00e70c80680349b4001c0800107015e6480020800f530029c881c013ee5801100801cf9074a088012080d15700097480ac08002a105bbb480fc0810639001c8c85780818d150004b4801e01eb480012080021d09c32c805807b1ec006608214910011b8800206d1d40072a34d8000181c59b00010081e1ed0008d08072080044f004ee4800205f678009a0ab78c000e79fe98004c08004eb00552080241083d800e6618d04015c97592c004808dfbef000034802208612490000c080b60800aed003f5c80181cfa24008806e334002a09bac0003c385f980030080082703f0488068084155b0000588046080158f0018b48038080ed1f000244803c95ae0c0012081ccc700178080a6080a93700bf3481c208000b508002ab0455710288,
  0x3f288000e0824b6900115c801219ec68001e515d4c0046171c9000c8080bb270019a0808e080300100456c8498081b4fd0000e482be083d82b00007880260803ee1000a7c8036088b6150000e08030080013903e30080a20800a7f015bb4800a080189b00364880f09d10280080339938000a08513f70000b4801208003f5032f108006ae10bc000808022bd06d6fc801208004bdb36410800c1d2fe8000c080033b0888e0806080d860002208015170059f480960210f0004408067e50012b8802a09d9c4001e08017bf048178803c0405a000420807bc7001324803a0800bcf2c6f588144080122932bce0805ccc5c480150080631d003e08823201fb9c01863aec78026a0812aff00120c80020801ec500ea4080240802e7903dcb8802a080af4300169480300bb031d0000048028080009534acf4802c4fcc3c002808000e30424d4801a0805e2d004288800608015971982ec809608e5a0000a,
  0x800059030da48012035928005c080022daee5c080ac328848008c0992b0020e0e6454036815f3c400040800209009f54800ec27bc0002808000b56ddb50802c080029305c40880300864883000208805408008a500bff080040800a6f0296e8800c080003b080011bca3b91013808095050004808024080067931642880ec0804021024f208024080017502cee8800a08001f34ad24c804a0790700024049868001e07d5640004080730300170480542074bc00a42a7e1c003a08ef8000a41f316800e2080031d2fddd48044080063d05143480100800089080035507fc8d00120eeba800440805633005d20804e0b260c0034080195b00297c825a080059f015ef881489eac780468080762d0050588006265ddc004e1648e00074022f1800ba083a0b50000c48006081392d00354880180815c1900060880420801ff3021d7c801609b176f00001880c007330800440800347144a70804c,
  0x805d310143b4806a08000c708001a3041be101040377f800fc080042d039a60824a0803f9101871480ba08233a1000c78802c0931000064080d12d00019880ce080222506ed4c801e080058f00a8a0802817385000600801d9f06f450802c08d16fb0000388054080c97d002c30809a080009d1eb58c803c0800eb90ba9e48156b20b18026a01fdf4001e0205c8003e08012b50d594c80060806f7900082080220d7a0c007e080d1ff0050a0801e0825ac90005dc80120800cfb25704080740800709004408804208037ab03500c804e08002d7005ea880a208030e50515cc80cc080093500c79481f8080fa2500128c8196080031300b340800e0800c410073348052151800003e080046900647c80d2089e6002140f7428001e088bceb000084800e08076b7000520802208013af1edddc806c08281350004ec8050080038f64b9148004211dc4004408004eb0064e48046097e0ed0000188062021a0c004e03fba800a008001eb080092f0083590066,
  0x438870004808024bb030cc0824e0680cc03701817dc001208177a70014a0801e080121f2d4344801405a9ec00300828a470000a480be087785500006080482b20f0010e08026530008ac81ca0804db3027da080460800115031824809c74d78c0050501164001008005c900567c800e08980bd000080802e08055b7003e1c800208007e10492e0804811687000400803d370042f080381fbaa0003008004630638c0804e0801a2d0939f4803a01d43000367ba734016a08003a91f81d083e808008696bc4608042028b54000c06ba0c002008cef40042477ac0000c07c058000602b88c001808526af00018480100816ceb000ad4804a08064270202788208b8c458008c099d2510000108142080dc3f0006b4805408026d5003054805c0800107ba5dec80280358a4004a0801ec7000bf8800408002e3005340807a042f7c00040818df700072c802601ec8800a2,
  0x8010a503c6c080f00835e250007e085c40805b49001098805c08002a59eb6a0807c0c1698002c08442b5000070801e04240c001805077c00d207c540001c08004930057a88014081b66d00136080d2029a7c001663663000b40800a7f009ac880d20a1c1c00120800d5540db20801e9f3d14000e0802fa50026d880787ace28001008254170000788002080219500326c802a0806b05000ee080060858f2d0001cc80040802221001fbc800e2eb3d0003ca09b9800360809743000be4815c08003f500e90c80f42fd9cc01a4034dac046a0a1233b000010803a2bfd94000c0800bb901e84c800608003590b731880803e3d0800160803ff10004ec80025f75c80024083e77d000040801e06305c006408071f500078c800e73aae000121a9d5c00280800c41002184801e080558502409080d417ed4800600801e49002018805e088690b00005481220800d2d0026c8801c,
  0x8026590070c8810408007130abe208264081237f0000c881720806da500864c8008752be40016080025900f168800c3523e00008020710001608004550193bc802608029050681c8807004eb58001a08004e10030a480240800a210018448006085936b000050819c101da800020800d5507e2ec810e033ed8000a0ed29400360ee15800148032f0004206562c00600809881004de480160800b7b01dd0080060802363001b9c80060800ce30015d8803c08013eb0c8130800e03645402524b053003f0080049d0ba6d0809a82641c00d20800101034db8802402b1100030080856d000570809808004cf74e820804637125c006c04a424000e0802089016960801c4eeaa80012033c9c00062f8f380024080a9bb000ff0817608002b300d21c803c128d5c004208002d73d38588030080a765000358805a308f24001e1cf2980054080101f002d108028,
  0x2abc8002a104e24002208015110350a0801e65cba4001e08025bd02a7f880302ab0b8000808000e5010dd8800a0800bfba684d4803c02b23c003608004c708005ad003241002611fa64003a080001d09ab00802a0805e85024a748042089ccc100004880720801ab9000a2c80020566c0002417e288002a0839e930000bc8034081506500282c801ad16fc80034080011908002e7022f2100060820bc90004bc8018080317300d1dc804808003fb00df8c80ae20f3b8007201d9f400480805b0f00a50c8012a0a520000629db7c00c808004a9434e9c802e08adc9f000018810492ae60002432e588036a02631c021805f4ec004003a3ec00a4290d8c005e0801fff0056d08024105528002a49992c00020805c4d013b10801c080017593f0a880320b2bc4000a080064d003fc0806208029ed008bdc802808003050c972c804a7b62a802380801df502dca88120,
  0x8003fb004ea4800a02a57000060800515095334801a04471000b808000f1080058101f74100240abd98001e0801c4b01f9d4807225cdb800204ab7a801a4080046303a75080de2751f4000a080004307ec00803c38c1480024020ac000f208000ef0286f4800a08002cf0053e880120ed36c002a01c4d0000ec8ffcc001e086d877000158806408011ef003e708134080013d00cc68826e080c1ff0011ac83de027990001808000b33628808024c8d828001208003c70147cc8002080b4950003d0803c0db818004c0800061b7ed00807808018c7000c30800808000a71af60080044f7958004e02ca24006206dbb8007c8e9ce000320802e930017cc80f00811ed900011c80a2081ab43000188802e080021d19d3048030080026b1c493480020801e2b03bd58801c1036e0001e8a077400c0064adc02421f12a004b608018430026ec813208003adaff2d0806c,
  0x8002095d189080120f35c4004ed7271000200803a2b0006708088080353b00bfa080180800f0b033a508002289fac003603b080001008012bf37bc6080602941e0006c0805aa30006a882522261ac010a08014a100737080d60802c81037f5c8282080076d006ba080121e1404005008009770048f4800c2e0e940022080103d027e408060080221b00c1808024080025708004a30117d9002017d218002e2f1f6c003602883000740800c83001d688022bf292c011a0b48d0001e08c8ea5000024810a080236307f5808144029d68000a08001b75c142c801a29d1f0003015f41000720819955001574824c0802ba900e68c809608e160b000028800a08003adde0b34800278e7d00052144da40090080f5b700330c805004fd0c00ca08ae17500007880ae5f05d4002408015c501908c80142ad4ec002a080c9370009c883be080008b64a1cc821e1bd340001e,
  0x8016d9012968804c381cc0000604322400022e6330001c0800c95005c588018084a8810000a88018620208003867688800100805e8b009948813408e1377000020803c036cc800600e93a8001c08003d10410d080740a5188006404080000144db798013c08000d308003d702cee102900535c00046081a55b00191482a808016bd00493480729d7c800004162288000c080574d0014a0808008000b5d98b60800c0806065005de8801c08014e71709708060080018507f3b08014080142114bbb880964f480c001c4e9e64009885120c002e239718003e0800fd337d56c800a080003b08001f30bc1a90042ca988400362682d800e408002e708007790087f100c008030cb000bd0808c0800223166ca882ec0a2a80006220a484003c24fadc00240800cf700115c850401d1d4004808001c9080045d0111350018033224003cd90574000409dff3b00000c8042,
  0x3e68f4001e22490800e8080b9470008288066050004018e1f62500420147af000a203c3d4006603fd00003c0801307013978801c0800c5b019d70804802bbc0001e0800283007e9c802a0807133000630803208028bd000f2c806a1d82d8006e080033d08e774807008005290800923002e8d005a08cef51000048802008003550325a8805e3bbdf4008c043a5400e20800aa90015308030080007f08004a9066571001e0804289004224801a080474d028ca080360263d4001c86fed400e47ad00c009008005fb1ea22480500ac06400120800125080032b063471004028cdd0001e0803413044a6c82ea029e0003724c29dc005804d01c000c1dc4e4001a047f200004080059f0fded880205d5d9800221042d400320801499026030800a2a116400480816bb900074480c208001a5498c0882e2382b94008808001b71ef3cc80540800175843f6c801a,
  0x8007cf06b758817811b0080014080007f091970802e32c6ac002a056ca00002060f5c001e08006ad0800851002361004656c394003040de74001435d31c00ee595a100020063710000c08006fd48f6c88046080055d080074b00309d001e080003b0800067452f7140060e2914004e0803fcd003558802a08007e10601bc8044038f3c0022080276d0090a880f807a738000c0805f6500bc00807e08162df0003bc80d208031670311608016037dac001e081e52700034880900800a6f007a2880f008188410002888032080009d06a8d48544096246f00000c80ec0268840016265ea80054164ca0001ec8cc04001415498400063b2bd0001808002bd06584080220ce064002a34ad780014a1810000281f8c90021008076b5001cb0801e08002b300858c802a0c4e00006e082f7a7000884801233e900000c0800133072c68806cbc8ed00066,
  0x80510b008a148084080040978fdfc8094cfb334001e08bf8f300004880a4053f800292743394000e087b0b500004080eec71cdc0008080c8c003a08009231daea0800201a6bc001e1085600058080b0cb0030f0805a16dea4001408027af003a94800608006df00bd68809a080962f0004a4800e021d480070080096b00b0e88008b6c13801605451a8019a0807ca3000304805e080002b080020b0b6569016208058a300054c846836755400260804ed7001df8800408433000260805507009664800a080187d0a695081d40ee1e8000e02c1bc001202c2b8000a080830b0024cc80083e621c0048080001d08000710b55f5000408b659300009c80124854d80020b3aff80030115e08001e0231ac00de028ed00108080050b00452080c00800aed09ef2082d451e238002626f35c00640835e870002ac806c01faf4021e8865b00114,
  0x800223084468808a09552c700000c801e0801f91002bf8801eca33a4003608003cb2144d0806e2d65fc01b6080023301394880164a1f6c002408063c5000cfc802c0804c1b009f2c802e128ac0000268f45c001e08003a94d62008084080015d00af5880060801f0d139f9c804801e85c004608010c90013b0801e08efbc005456dec4003c087588900008481040810f0d000b4482681d9034003608005d1002790805407bbb8001e0299c4000608043bd001d4080ba080064dce48ac806c082097500027c8186463ed801940800cc7002cc0800c080031d029d28804c08009eb92e230802a251a6c01b004fcec0056069550003c0202880018313498004606b4e4006e08106610009e080a80800c7300827080bea2fe64000c080086901d3c4807e080c6a90030c08032080396b0021d48048023dec01320809b77002308822c685e9001a4080004708000bf063b59004a,
  0x80064904d41880027a80c400e2080253d055fb080b40800d81018138802001c4f8001e0801f9901983480b40800209080022303a3f500640802c0f09be74808402855400607864bc00421999b000320963f4004c080224f051f54803202c6f0005e08711bb000024800eb3ec18001008019150129788038087371b00002883ca0390e40018020dcc003008013572b1d9c80501923f4003435139c004e67fa4000447f2e98003c080001d08000290bdec1018408072cb0005588054027870002ab07e64003608000a708000c13de091005a15a5e4001a0806511003b68801e080015b200ce480062a94a000480800c83386a50803089c6500066024b14003008046f90062d4803608003130507c8807e0586c4002202d588012c080013308001670b1c0100e608044a1006a8480ae080012504fac883d008015d7029d78808608041ab0040dc801001de8c003608001df00f42080fc,
  0xa2aa380088070d28003c08006ad1b8280806e0891b0100008c801e0832a6d00098880283ede880018d32ca8004204e174005a08247850002d0802002ab5001a208001af1c032c80140800b512f5bd4808aa85d100036081832f00010c8010029f4c01140800fd90b91fc80380ffc4403284ef474001808001b704971c826008026f500114480a80801db3000844802e39b6a0009c0970680026080166d001f9c800a077b3800fc128c7000a823df00002a69d2b4001e08004bd00861080444309d80088080371b0043c880440810bb30004f0802408000e90800223033f89002408027ef0374c0806a080325d001be4806208970af00003880060800d13024cbc804e080263f009680806608788d100018480a8044c840046080089f003f1883f808002bd00f8f8821c02aa90002a080149901453c8090dda95c000608006f7a0cfd08052029b14000608008bd2d2b808084,
  0x1f90640168080470500242c82b20800c2f003ef8801cdd268000060a893c00e40862b850001448080180000d1802cc810c1a010c00c008007cdb34e94800c2d966c001a0801d9901d19880640800053080031d111001405036fbe0004c4dfec800120802bf300411c8020b056f400420806e7b00622080be080025700675c806c08198af000144804a08016a90207f8806602aa3c034e08000e907dc308180065b7002c40aff36f00000880c00800c61001e888024986840000413ba38000808016d3002ca88016080040701446c80380f37dc004e080290000a121fa400180ab407700000c8032080027708003d700fd89004c08000df0167d0805a12e964001e080028d0eb44080540b13a800300c7b780018080d1c3000a3880a808f714b00004880b48fa45001aa0809acf00168c82e4082dde500065c807c0803c3500066c81d68b9370005a08060ad0073cc801c0b5c5c000e,
  0x802b690114a880180843bf50000d8803e2c0f5c001e0802e93010c60800a7cca640038080298f03b7a4807804674400ca08009eb9d54c88128c337580088080042d04a1d882aed22b340012080008308006c502007900060803e11000644804647ece0003c8a514800560801f9d01061c81bc1281ec010e288ff8024c08008bd00b170801c080a535000168807205e6ec001e08000ef013878802408001f346d430801e080017b15be2c80480c10bc0008095c8c5000014807603ad8800f0a2abd8003c08001a501d190802c0a02e8300000880240806703021cd080d25552cc00e80801ab1001be4801e0803f0d006540802001d00001240801c270fd48881020800049033a5c806c080279500495c807a081ae510009b8805204a2d40006080387d023f28800c01a520007a080398b02cb348030081432900025c81fc08005c918a9d48032c129b0001801da40004c0802983005988815e,
  0x81a900040085a17f000030803e11d1040028042414000e08009e3015028800a0809e5f008bd480ba08000b304ae2080fe08006831d3b9480cc8a892400a001f6140006080634f0015c080180802be7000bd0805a08001f315f3848066080022300c3f0800808008150272008018087bcdf000070801c08ba8801da08003050139448086080b82100035880de0808261012674803409e8bc00560829ec100062880420801b2300088c80100801fe1004d1c80aa389b900094251a18009008003fb292ab8819802c268025a722624012446af1c00360d0e900002080031d00517c808a08250b50003f8802208003fd019d04803e01e1d80018027418000a037a1c001e3c13980002b1b3a4008ab98e4000240855afb000148819638b3140246080074f329f4083780478b0004a0698b4002e08013d5002b20802601d69c0028a8e4b4001e,
  0x800e5d011f3480a2139a88010a9a29dc0180085331500027480360796e8008208127a90000fc800e061b68005201dd840012359310001201c494003c08000ef01dcf4805001a6e40058080e17f001bfc800676a8c800380211d800720803217009314814e799db8001e08005c90603fc800c2d6504002c5ccfbc00be080069d0042c081fa080022306ba1c81c225fa08000a08002ab006504808c080815f000ab4804e0801b6505be8084f8082818f000370802808007eb1a4b40809e08042e300976c80540804be902bec4800c06ea4c0028080e135000dbc801a0804a5d0094c0800c0834d1b000608801623f64c00186083340036080018502b260800c080010100e1d880440849913000340801c080134f0127c88012080e8ed00059480a401c9c4001e080025902bbe0802809418c300003080840c835800080800557ae89d882be9a1dc401f00801ab90013748086,
  0x806c6c003a080025902c9b880300800c5f0034088012529764000c0808fd500cd8c809017d80400240801ad50335048002084f505000040803c12cbc80028080018d0a594880440803d43005b908174045e38008a2627440208080109d2a9edc804a1b4e70000464f128002a130d94004a0784a001c60df6bc021e0238e8004008000a7131088806c080b2b7000240821c0802ba502eea880481f6308004a034fdc0018081be15001b5c802804eedc004e05962800e0da04380028080ff2b001548807466daf0003c080042d003818801608045c7002b4480b60804369026cc0809a5633f4006e03b3f00010080949f0045f0806e0807c67013cac836011a39401860801e1700078881565fbacc004068e974007217569800187b80e80042077cdc001401e7240006080128f001010802e5a4434000c,
  0x8368d100064480880800469375f0c804834130400360805db90012f0801a08000c50800167283175000c08003133bd434801c0801327008c64802cbe85b4002e0803925001c98806e1bf74c00b20800b6f0ae34882280dd658028e0801369000c24803044570400262355a00052054ec4003e286d000006080063d0045c48048d00c7c01ae36b1a8032602b1fc00280802e93005214800e080380b003d1080240300f800101ebe380008bef9e8004e08037610329ec800c080016f013124802a0e4ef0002e0800a9902de4c802c0804c57009d54810c9d1064012e0807051013f28825e019eec000a56af1800120f91ec002c0304040052a4cd18002408045ef00fe108044284d9800240800f530ceda08028080386f01197080080865327000040819c211c0801d6093120700003481f828a62400880806e89019cec8044062bcc000c,
  0x80378d001dbc802e08012b3001c9884d6028a9c00100800e2f0744cc8014087364002e028578001408038cf027bf080540b28945000008806408002b300a5c0806e0811b810028f4806c7ed7fc02860800f0b001500805a08001fd080028100aca50042082cb7f0004c880380800745003638801231d70400420820c4b0003d0804008000a308000fb02541100ae080085317e98c80260806cfd0006b8803a0808ab5002afc80540803e65056eec80c608009f506f720801e035124002a080570500ea90804401a6a800340858a27000060805608000df099a6c803621f3c80010080058f150dc88410080348b0008d8804c0223b0004a081f585000134807e076d60007603279c003c1d8d1c005008116b300226c804c08002bd03bea48048100003b3d14cc81ce08070910020288290032098003c08075d100368080248d269800060800fa308960c80180803dbb000b3c803a03c4080044356b00001c0800eef06f3a88086,
  0x38d3fc00425624d0002c086c1b700003883c6080a207004f4c804608005a70dff20802a0808cab00c29480120800757002d788002515b7c004c098a3c900000c805ab12a480024080011908002ab08b711000612107400020801ca501fb40802e080178d028254805c08012d1003ebc801808ea61f00001c803a08a37f900001880b4080eabb0031e0802005bfa001180d2c90005608004a910ff0481380806989007c048070080146b0073748182022ab000ea06239c008a081ca8d000dd8820a022f640166083a9ab00004880740800c31009a0080343e45b80032c7def4003a08005510ef9408018080092b00a350807e0a019f100000c80cc42fb6400140806a6700937c800c08001d306a7bc80421fcd18005888f0380084081482b002580804e080016f012e34800e080442900677880ee0802e850022748126080051709d560801a080254f0017d480228605c8002604138c00fc08072cb00091480f0,
  0x80277f04f3bc818806439c001034ac9400de0800257050550804e0801337001674803208080f5000650800431eac80030080004704dc88800e0805d0b008bfc806009577c00040804ec100596480f00787a401b6a3e13800080800025080003d15dc19000a08004a312f9e4800c285b1c004e814f20003c10000713b29c8800208035bd003e9c8066022b980036297b54002a916bf8002a0801ec70d8d0c802a08198cb0010308004b5d2f8004808013930142f8801439c0b0001608001c146971c81e806dfc400960801a87003c28802a05e624002a080ea35000620809001fdc0007e080c0370026bc82b06a57bc0020080280d0024648088080094d002bd4803e06c4e8001c080009d6509a08008c77a1000ca6ffc84001e0800a57851880805008b060007013ad000002a7797c003070b9a400d028f79400080800be9063304804c,
  0x1a6200016e041464020208016b5001ce0813408004690174f8805a080bf7b0001f4801808005bf002f8c806408006a30689f480180837e310000fc801803516c005a0800a3100c0d8801a080289700c0d480220c3a8000a80251700012080684d0019bc808408004cf00495c83f207d960002a032d7c004c08041330245348048080099b021b4c800202ff60008201c0ec007a08000ad023dc883e2080223107c80c800c08004093e16248054097aed700000c808a06a2f0005a31b8dc003208016bd2b8f08801c98d3c0002008006a3c99080c03c08199f3001da8802a109ae40072082b14d0008f080160800191106cec8084080013db7842480141394a400100822a890000fc800c080c0bb000744802c04fba4005a08028070206f08090080a30900cc70816802ee40019e0800c410022e4814208000bf080025f029581032008000a30178c0804027e4c000480802c2f004650802008036f706b2f0803a,
  0x854c41000030807404c478003c080048b004d308034080325d03d7888024080001d080008310fb01000227dcc40040080741500050480141983ec001033a554005008000a308000c70d936500461ea57800140807a2300f3208016080035908004ff004e6d003e080ba25001b288108080010708069880b8080a52b00358880b608016f900b95480fa0800eb9015fa880060399cc0066080038f081480804408000430a2f58803602b5140022067f6800a40a700002be0a664c01f80fbf3c001008008e100228c8042024bd0001208002570800503009bad00363f07e000840242b8001a0800e1d00b414800a08007ed06e550802a17b404003e6c1cc002ca03d74402340800283086b4c801c03555c001805accc001827a9bc000c0800061080006d0fb52d000c09dd52900000c800c02226c0012083d68d000540803008002416378608104086c91d00011880ea2c693c006438943c009e,
  0x8008a50493cc802808042d30218f4806c0775140002181af0002a18bcec001e3e8ae0000c0800f4f002db88004536040000c6476e8000801fda8002a08212ab0000dc8046080079d028398803e0821d430002ec802814883c001204f218000861dee8000602cd4c006a0805f1100070881e272eaa4007697ace8035c08003f5091910814e0800ec300270c82c00802c9f005f84801e0800d5500cbd8804c0800653019380804a0808e910007b48024075f2c000a08000830540308062586b04006608020b103f400803c080f2ed0003b88006126d1c001c201234000c44d48c000208004e115593880420adbac006a08002e30053d0800608003a1005f6480a217f880010208008dd0e05ec83c20817a530000e8808e0800fa7056904818e6740c00058080561701bf30802a080362304da5480f26065d8001008002690797e8800252af2c0052,
  0x33fc90002c080049d0068688064080078d05379080924ecff4007c05a714002cb577ac000c0854fc10003148030080fd7b0019c48048058a6c001e08004930267b8802808061ff010de8804e08012790026c4817a2ea2980048076e78007a0371bc038e7c4988009e082171b00086c80060802e25002ff08022100014b03d25480ba08016eb00fd0880900804fa500172881c4080f5830018d080e40805a4d00153880300811527002288800a02ff94004a266fc000a608005d1156864802614b4f8003c080268f00bcb0807c34aec80002081f8cd00019480423e48b00064080038f0061f8806c08000e30800139026731002008009770034d0800c75a8580010d93d58001e8b3b9c004208016db0015a880060233ac01680854e5100003c8036187350070208033cb000f54816e208dd00054084749d000048803e2c90d40040080629500a77c803205d5c80006,
  0x8004a30ade08804a08007b500e924802292f79000ba08018ad001df486e002cc3c01000201fc003e0800e1d033980801e080ca7500307480460483a8005ad8180c00b40800d2d001bfc801408003d70d25fc802401c7bc001608000d3080026501fe01001e0800047080015b0670d5002a080027702775080b69cf4c4002e080020b19f7588026082253100028480e20aa5f800180801ef70017588002024acc0004080dbeb005664800e0ed2c000640800593008cb8805a0801df9098c1c8048022f7400140c8e9c009608504550000a0812a6dc3bc0092080119b2182d88060048ff8004e094d3c03600800bb70fcdac840e08001370800139167bf10070040590002401cf08000e080004703e5548010080060d01905c808465f874008a08173b1002d90800c083dc2b000348803c0956a0002c03e42800280fd0f8005008012b32ce08880100814980012084cd9b00006c8042,
  0x8b637b000034805409e71c00120802b3107b520800a08f229d00003c80900800c5b003d5c8018a2d59c0006080013d08003df014df1002408001f701abf88018080092506829880080800a8500c358802a3136cc007e080275500287880300839667000158800c63f6a000300c3c400048080029506ae50802208027ef0006fc80080820cdb00009480ca080e1ef0008b880f008001eb02554880541b534006c20d382c00340c939c0008080050302897c806a080055d016ef08128068ba0001808000ad08004c1023211004208011c3001cac801c0864391000204802a1a05e000500807735005b40805808ca759000090800c69afc8005c0800fd13cfa408006042ddc00240803661009ab4804c080472f00353480080866c410000bc800c0827d390001f480340803761000bdc80120801ae315c2a0805a511cec00024160d8001608da0ab00008480060800061095970812008001e7080035f009bd1009c02f0b80090080135d00ae488048,
  0x8025970cf64c804203abf8000a05c94c01b8082448100106c80120976d7900002080600801b41021a608096080062b0028cc807ea7e898001202381c001c0800c770080ac800e0961c000224df7b40084080f7310015cc80440d33cc0162346a68019609d284007e0800011129000c0300801e7100bee0800204af0c004e080332b07ab0080a0080045d027cc080f20308d40292080aa81001bd880f00800043080006104efd901e80812c8f00098880461dcbbc005408949630000248012088ab21000090802a12aa1c004a080afa3000308802a89793400221b59d00036082dba700024c8006080006708002ef0349c9000808005930057b8800c4edc10007c080293f03d39881ee2140540052064b48001e08000bf76d574801a06650800480846e410000388042037bc400163414a801522f83e4001604ce7806260800e8f05a5e4805e0afe900032,
  0x8000df041870803c0806b1100804881c00fb718000c050640000e081689d00016c809c082b1d7000104804e135eb000820802bfd01b75c826c0806ebd0008148174080019905396c81240b961c00560a0176300000880be08055d90055ec80e008061c900128c802ed54680001870a19000320824b9f00021480ba04cd0800340800233010d1080542ceb78000618888c009006fccc000e0d83e0000422f15800620800a3d0024a480344ce80400380800c110870a48082080006d08002f502e639000208718430000dc81241f0c2c015e0807e0100cc5080c408034d302326883080804f2d01d66881120800e170b99dc800e01c888001e08344e300048480580bfacc0030548a54001403c1340072081b9dd0007408024556df800c485aa30015c0800259036e2880ec3c09e00010080092fb28e40801243cd04001e08009054213e0805a0801d7d000cb480b0,
  0x1c1700092144214014408004456d50d482ecdc2d14015208027ef000b4880bad7d554034208032f3000bf080480800aa907f8a0803a1d88540002090bc8000c0800d5502ef30800608005090175cc806a0805045001110806208005fb01f9348010313adc000c080044f91a9c4800c29cd6c00440f70e4001c0801a05055f5c8032080161504ee48803408002a514127080360d21ec005608044530188a880048396700018387540003e2995b400d6080b1b90025c8808c080305b040700819602f6ac003209e57001ba08113510018cc83aa0a3e580004041a60006c1337b8002a095a60700002480361e43980054080db55000420813e080457700300c80120800a638fc4c0800e080368b00770c804c08003b93ef934800e0818a2b0000b0803a04ab8c0026080f755000cb0804208002dd2a55fc80d608002b301f800800609b168b00000c800808006f100889c808a,
  0x80067902730080060800c9d2d864c8036080003513a2388038080074b01ca4880b20fc45c007a08000ef08001370107c1000a037f8c004e2d3ab0005408111df0005b8803c3738f000b4080017facfbd8808a930d14000808293d100010c80a608041cb001008812008002dd00580880080501b800466ba4a4000817701c003608b1e69000040802a303e5c009c162d6c001e39c038003c08048ef000c8080dc1957080068080055d006ef8816620472c01b01aae7c032a0800cf7700de8809008000c505b81880020800107037e7480ee0801997077208802ca43fe0002a51028c004e147d10002a0814a9700121c807208021af02a57880420c9d0c004c1cf05c0012076b180014080005908001f7266531002a08002ab02c5c4801e100003d0f5000800c25e9580082080dac9001c14808a0800665055b90805a0f549c000e29f5000006080a0570058848052,
  0x2d7fc4006c05d7fc00160800da30c7d4081aa080033d63225c8156081267f000e4081aa0807a2d0027e48060080332b021ce480c297c4d8000c08000c502887080221c71b4000608089b90003c08026086127f0000a4805a08067370002c08072a9a1ec00300800059041d34802a080082901b09880ee0e3c4c0270080c2030019ec800e080011b03dd3080b40250d8005a9151dc00060aa1f8001e08000c107f48c805408001e70259848064081fc2700024c803812bd14003678d4e0003608079af002a4c804210357000be1bc42c004832579400500802969003a0c81980b76a4001e10ff580072080a10f00056c80060803ba7001118802a080465d042a54800408000b308001331cd3dd00361d0b20000e082a45d00037480160801021044268803c0802f05001020803004af40004881cff00018080016fce2500802a1da3e4024808361b50001c48378080025f0073548016,
  0x80100300b598857e6d8cc400161186b000c801b20000107b73e0001a056584000608006ad005aa0803c08006cd007c8880041d4120001208002a1020d8480b0080074b0312348022042a08001e1ec534007406c86c001808336a90000ac800a08003350050d0804e080229f000a8c8020080146b020ce4812c16921c003c0b155c001c9219cc00320293d8005e01ee7c00180803bd102c4cc8002080098500a16880ac080a3a9004e608410080069d00dc40818408003b30089588036080017b080023303a0ed00120800d690015d8801a04534c0082080438d0006f0806e3afbdc00b808002ef031cbc804e7e3d08008408002a5034680823c0801a930121a8800608026350e458480460276f000fe08541b100009480285dda94009c3adff4006e08003d10fc8f0802a0acda4001208021e90328488030080134307c8b8804008267ef0001f88044084b0a70003708036,
  0x802fe700054c805a854268000608003cb0146f4802c081ed210001fc80060817603000a2880040800b7b00237080180807a59001800802a24525c00860bce6000dc0802ec3001308801a05afdc0064241cec002608010210014e0802e08605cb0000fc804419a53400a0082764004806102c014009c40c0042080022da7dc58801e04d06c00160800dc7036480804e08065a101575c812c71729406ae7606b000300243300002080137b04ab6480588349fc000208003130320c8807208004b108005170046c500281206b40014094e30f00002c80600933075000014808a8518b8000602e994003025612c002a0801247018a488006dc213400281d1bf400fe06bb10000a02bddc0054080028d3cde548018c10d1c0002a16a20007208024c5009a5480220800e57001b18807a62128c009c080044f015a7c805e0801ca31a3190830c,
  0x87d7e500003c800ca816a40038327afc006008018b900d9dc801c0800e870ae654802a08004a900901880680c69b8007c0867dcf000180800830c9100012099512d00001c80460800d214bf0c0801e080860f00ed9c801e080008b02764880d2099c53700000c80b0027d3c00602c2edc00a253f240004604d34c07f80bcd0c000206ee40002808005294b44d0801208006fd0ccb348008072b14000476901400900800a6f01fd34800c089183b00003c800208000bf0331b8801602f304001208788f30000d880501b7748000686742400400800cc71b9b7c801a02e9e800ac0eea7000320803cc7010504801616fb6000260800c118ea24c809608008bf072f38804e0802e1900a7a480840800a99abf52c80786a26ec00d20c44f0001c531e5800feb9e96c011e080006b0b364084c408a6591000038800a0800dab4f695c800208012b30425e08022,
  0xa8e10001e0801c5506bbbc802657b0c8002e08007eb006b04800e08dfd87000010801621666c0080080a5e90024dc80f008533c30000ac806608013d5347558802458b010006601c36c002a0801d9f00809080100812faf0002d080b408001991cc1b881b808331730009388160178b78002a080033b00abe480b408015d729a1748032080033701a0a8803a0208d400e408c67c005c091b0e100004c812c035ac401ec0801633003d4c80b8080139d0195e480980256ac001c0804cfd001524806059aec4009c0800709002454802a03c7b0000c06697800120891bcd000054801408174bb00059c800c38eeac00540848469000344812c08a9a402e808025bd000874803c93be54007008012970ab9cc803c0801d1b0138fc803c080010f080042702ef5d009c080102102a15c801e0817905000348803c080467b001b3080a208007c30b625c803c0800d5500141c801209a83001040802063016a088136,
  0x78b14005a0828caf0009e0805e030e7c001a7439b000480451a00144081f7410008f8809c0802597006fe0803607fd6c0004080131903729c8024b6c244001a1b0a30005a055d0c009a053e380344080124102c60082ac810758008208013c302efbc802c3a277c003c088b9df00002c800408001f711177480060a044000960800f0b00261c800c16c68c01ac080ea6d0028ac813c0821f65000a4480306082bc006208001072e3448800a08133cd0001a480a413a8340012083bee5000268806c749f500016180abc00300800e5d002ea48032083ff530001408036305824005e08000ef05137884202d85c8019803cc480038551f480006080106902a434801c08054d10052d4809e18eae8000c089eced0000e0808e14877c0062080038bb39a40822608009ad01bb04804e3d26d8006808002573ec6d8805a085ea40082,
  0x8002811a52d080a6080016110692c8012080091d256da08020ba50e0005a080335f00053c82fa0807b71019aa881c008007db0898c8800e26eb940018080f38f000a9c8004108dd4002a080026b01ecf08006942b7c000e0800e570042c880120800dcd0025f48042194a8000100838bf70004e080320800cb3001f9480b450058400104e519c004e34f578009c07bf60000e08038a70016f4800404cee4004207a088000e12a60401b003a8940018080472f0024bc86046c2bd4008c12607c00702e287c002c081b29f0000bc805808001cd0401c4802697e2080004080422300d650804a080433300113c805208001dfaea8a8802a3cebbc00240350f40020024824003c1aabe4002208036ad001320802c0807ba1012398809a08003d100ed3c804208040a9001d70804849f98000486504300030080052702c0108018081ae00086,
  0x8006d90281c080160800f31285fe48044036dac00240800419005e04810603a728002c0553a000280b09d0004208006a1054bdc802a08015cd024198802008010e7227128807e0800067080017f239f25002208225bb000138804e0800e27004884860e082410f000080801e0cd32f900000480520887c5b00012080260807e670146fc802a08001bb636100808205f19c006c037af4003c08058c0038083d15700005c8070080083f2b32848050083f24700051480180800053080008b0e878d001e0807385000250802824b4000086764324008e08002810376688062085458700003480be080079d00af688066080042501307480502cbc6c004608003052c77208248988330034c080064700de18800e2754c40034080038b02085c804e080045d77b3388006080207705025c809c2ed2440092035890002246d5ec0012058fc80012084c98d00030c801e0646680014080023b096a00800c0a2628000c,
  0x80038f312b44802a398f1800e2087e943000024801a050a800006067bec0012080e2d3000a1080720833bb10007848046d7976001e802b9d000ee3f174c003609d0e7900001882be1fb96c03240800c7305f1248074080033700ea4480060f09b0000c196a48000a3f600c0056080f8e70001e880720803fad00104c80349375840086080b713003c20801e57b6bc001609d4b801340801345016ab080280806f3d0008408054080ef93001038804e086fc40026080283f01f3f080183fc800001c067098002004f598001c983730004e0800295013a64807a1aaf4000361988fc00060e17a8007208f430700004482c20c5ee000260ecf0c00ac11d744001e080025f080032903ed01000c300000397bf48807a081875700075480b208013eb02a090813414a758002a3f9ebc00242d4afc010608033eb0034808020,
  0x639f40006a160bfc003c778ddc0054080328d007efc80060800a2100294080300803c29000a20809008007f7002640815e838ec400340ad694001e4091a000a8c9baf0004203198c00aa0634d8000c422f20003a080082311bf44800605c220005a06c3b400561084c000660265dc00820dfd100006080cab50008c4808438967c00541462ec004e08003e500730880920800d2d41647480180c3724004802384c002e97a92800b6086d5a300014c80760b8b00048008012bf432000802a2a426c00240800511096564807802b85400722e9470004a0800bc300ce6c80543b3714006c17d5a4001c2006f4003e08004cd038608801c6d149000ec09c30800422c581c003008001a308004bd023a1d001e08439b500003880282fe0f8000208003a901bb84802a08542f30003108012,
  0x8006850795cc820a080061f009ae082fa080024b2652cc808a2e8e58015c0a55a0000822bc7000900800dbd003e9080060813c39000fd4800c02e3c4000c050eb4006013c97c00a01845cc006e1cbea800de3c2c9c000c0f2c3c0028080148d001c14804e0802573087078802a08007d309b93480440807f43007ae48016080025f38c670800210da14001804828c00240d2a04001e080ecc30019a88012080a55b002444800a082b0cd000060805c080434f044128803040b5f800a8a9dff8014808020510a9a58801e0800f7f2e4b8c81da080114706ad28803008b77670000788026080044309e3b4805a0803c97004d788024084dd0005845156000aa058a540030080229d0102d48004028e540042080033b006720801203237c00ea25972800d408003e501394081140802ce9003cc881ec0e0a4000fc080089bd5dd18819821f0f801ec,
  0x80112d05cbd88022080050902a3cc80140809c2b000be4804e0801ec70067c0805a0813c4300323c80180801c990e047c80220800a7b063f78802a08013f337baa480680818929000bbc807608897cd00010880440800d550091008082082adc00120830e8004a0238dc001c0800b6f03a8cc8054036144004a025750024a08043cf00efac82e4092b3ab00001c80120800119080032b0126d1001c1b69a80032080008901f70c802a0e2660004651765c001227d5300012080e0b90008c4801a129b08002408001990246d080a898da400078020d1001143e37b802b60808d790005ac800208018071bef68802a0f8ccc00580805e450007bc80361f52b80030080017508001fd009e890020080d67b00596880120ad6140058bc604c00720a86300026d7c03c001c0fd3a4009608001330800335041dc1006e38efb4000a080e22d000ff080960804de1003da48032080118303aac08046,
  0x801115007aa0800c0858b8500007880800800293081bd880240239800060080018d080021d043941002813dc1000080802b13016d2080340801d690108d8810e3e4edc01340813ae30004fc8088080e14028a08434ff000290808a080018516e4c484de084b1b1000180803801b310000403d7b8002c08024d7005dd0804e0551cc00b8080a10b0074648014080098908009d90019ad001c081212b00108c802a067cb000080800d21015e208064089e2070000a8800208020ab00d834806a0802e57006cc082f008006bbd5c8e08076080035f06edfc800290b630000c08101bd00063880240803a670659f08016080052903d95c803008000c536cfcc800c8ba994002a28db08000e0800f2900833c806005cbb40096083978500035080b808004c10643e08066080028d00a3d48032300f70000408001a3501be880128cba4c000c081216d0000e481d60ddf80011e16533c0212080098f007b208292080fe090011f4819a,
  0x81c8350003a080180833787000170809c75392800160807295000a8c8020b0fbdc000c17fe9c00220800fb50256b08006081d4710006fc801422c69c00b217a498001416d8900412080300d00086482f608035b701076080a00805a3b0065a0802408000a3147048804a02fec400300802795000794807803e33c00ea2274e0001c08045d9047e68801e08074fb0006b48048086e4fd000114802691dc300084080247d005a68805808004630148f8804208001af00c36c80a2080615b027c90803c5c62c801e2080e177003ba4805a087a363000020801e02ab6c004e1c4918008e0801d3f06f954800c08001a51927a48036080007142a848801e08000df02a21c8056608440020408099cd00066882dc08351eb00008080c4080e6c5002b6880321495f4000ab9bf80016814c1f000420802ce3018b1c8060dc0f14001408dc7690000648034080160900138c800810e2e40076,
  0x80052721b43c814008006f1b239f480600ad38c001e080564d0018a0802402bd080006080082315f52c801c087b2270000e480240231b400320805c4d000878801808081a70025888070055cf8038c175d8001aa08001d3080030103a415001808247ff0000ac8048080413b0046dc8022022c08003c0c159000060800df308c76c802a080c46100561080060800971001e9c803c0817f35000234801e090fce500003080d8308ca000140aad90f000008801c081831100048080380816c7b001610817808093010007e0816e1c28ac012208036cd000a0080220473f400181472940002d85e780066080292102b7ec802e0802443038e20807a1320f40028253adc00140806d0d000f8c8078080388f05b2d4801c083bd9d0003b4803e04a6f0001c0800e1700127880681c8ff801b6080011b080028d020c9d41e40800737095c4c80540805b190002f4800c01f89c005a081d1110001e0802c0847daf0000888054,
  0x8021e5037cf0802206cd7400920596a80036080128f0ec38c804c7f39bc007208ffa004ac08024dd01b9e8807893a258008408008bd00659080180800b890bdc208460080b69f0004e0800675e0f4002c152e7c001c0800067041d9c802a0e0310000e0803d030009bc803608017c9001058803060e9380022039024000e873338006402a720003608001512702ac8006597ee800180800065aec0a880080801b3b113758805a153b14003a0804ed1026640802a080058f0132cc80b6080017b080017f108e81002e080c8dd0059dc805642bca801aa266d1c01ea0805cdd004dd0803204577c000408015170028d4841a10f29001c80806703000960802c0a8b361000008801c080486b005c10801a084467700043c80962d521000340803f3d030c788020080254f055148800a080084126937c801e05bbd800020a72fc00300801e0b07aaa4805208185ff000c90826a,
  0xa3b0cd00000c807e0f481800020816ed90009c482767e71d801cc080002905a000818e06be9c004c1b34d400380802e6f002bac804008009fd0fedfc803c04c05c003c0809bcb000e94801a080458f000a788046080cbb3003bc4800208013190446f8815a62036401880801d5d02213c80300803dbb002b648016080006b08003cb025879003608001bb00a2b4c06ecaf870001008231af000870803e0827b1100012480280807a9f00093c8050080e747006d0480580800277307974807a113c2000d00805eb70003c081b80800e1725e6d081260800cf12c1b1480820800c9196378080360827b210004bc805c03884c001203b66801b013e368004608007db0ae36c82b238650800260804ce703d6f48010080872b00c5f4803c08013570062dc800e0802beb0024e8801620790c0018587b14003073847400d408002818eb644800a080202d03f6908012019e3c000846058c00840812a3700011c8042,
  0x800607016cec80262de44001080800b6f01817080a8080ded10015e080520813a9900051c8092082b47500006880160801a6b0065f48002086569500003880a60801a5103837c802c6d2544008e0812e1b0002e880084ed5080012111bec01c682d8380014c7dfc000121fec8c006042d924000608001cd0099108024110008008e0800fb506e274802a08013eb0c1ed8803203a3e400ae14e988016e08019b100528480060809ce30061d08004080006d047d18809c4476900140080003b1e5c30823e58acac002609cc0800f608026f501ce2c801e01bec001540ce68800180cc9a800600b5368001808005ad4b1b78807436ae50002242b37c005c38ddac007c080011508001c101634502ea77889800401e6fa8000e66cecc00b40804dfb00da24804e0801fbb001018801c046a7000200800abd133b70800408001af071fb88012,
  0x80d9f10009f0821e80cadc003a0800a8b01bba0804a04f544019c03e4fc003208219fb0005308010043350002a080a2d1005814802408000c502b164800e948ad8005802d6180048170cb8008415519000122a612c000c0802135004b24809208001150b185080ae080082300922481aab0e28000c04f5a00000c028fd800100800be927a4e880aa9cbb3400a2082918b000110818c1080b80402080222b06a814800a08000a705e800801208000e509021c806e0d6700006631276400042026ec001804c92c000808024bb0010f4800a0800fa31125d8801e08504d90000b4800208002830e241880520800fd9002a24805608000e935cfc8801826b688006436e550001e080002b0af47c80720800f29011bb0800c031d58003008121b1001788803606cdbc00ec57f5ec013c47e2fc025208000a708001e70511c900242e7d300042,
  0x80adf90002d08078214080005c080457f00ae588010080045d158ec8806e10b4ac003c080c1810093dc800c4be8e400d20802903003db88036167e7c007e08170150002308028080021d080031303ba61003e08006a12da1bc8006080028d00c65880721fe40400305796440034111054014043c66c01b608001cd6cf340801608038d5004fa4803c7f0ac40084080083f3c9534801408023c50045bc803a080514900088880bc08009f5d1e70082340802c8101dbe880cc0800aa907ed00800a05e26c00740802b6f0042c4802208003551500c0800608014b702acfc801a08000c507dc8080347aff2800320800e270106c480ee0800209292f988026072e4400220800e21031488803c74e29000240802a55088278802a0800dc9110ae4805a08002cf3f8b8080260812b110000f48004ca1d9c007808030fb00057c809c080a1c3000a5c800c0576fc001e130fb000c20803e1d00250c804c6827340102,
  0x141578005205d9b40014080f7510000ec801008000df354774801ea49700003c08010af00c558802c02cc50003a08b2f0f00005480420802e07001128802a08000b508003590b20d500a8c5d3e4005a0800281080055700eca100f2080150b00100482c8366ad400980840c790004fc83dc08006f10039cc8020bfdd2401540228fc00425dbbc8005a08001915b75d480080aae7c001e08001b70243f880460806ae1005034806608000715b02c0803e3aa924001e8a5d88000c0808d910002f0804e0805b4900038c8076080019908003770094990014081b36b000dc0806c10e088001e080139d01ec7c8004046fbc00267a997800040f3f30007e0802dc7001e3c80540962a5700000c80d85a22ec00e40410ac02b208007cf0072f0826c080189b0092388054024eb0004808101ed000740803c08041ef00c3e8805808000ef017e388078390798001e36d074002408053990005f4811a,
  0x8ff778006c0afcb0002c06d2f8009408003050ccc908008080af7f00194080220809215000d448038758a34001010000611c9df48090080152500596482a208001bb08005090181e903e808029830149b8806c0800edb3cc8a0803208136c90003d48306b66bf00024080150500219880160803599027b4c80140c71f41000004800c42169c005408001510422ec80880800c4173d6ac80361cfc68001e080003b04b5048050080c75700061c802e0800745004da08030080e615000180802a080a9c100587480360ef7c0002a0de774006c08126490000cc802408000bf080040901ec85002c16c244003c05692c004c084c17d0003e4802cca4e7c0582a18558009c94063003f00801d21003dd0800c4c23e8000a081ed7300026480440800a7bceaa64800a08282190000a88026080019908003130259f5001c0806f7d00080480541ef7a4003c080949f00771c80120801bd7011ee0804808bf05d000090800811cec0000c,
  0x8002231e9da8804608048a10051cc80540934f2300000c80e003874c02580e08f402f80800f310023c4802c12b98c003a0800dc7028de8803251645400480800481004424800a08001cf080031301977100120800e711e68c4802a170328001e08002930188dc802a080588d00e5688032083c90d00013c802e08221e30009d88014480f80002208647b1000024801a50a578001e01a1bc009408048cd00780c800c0800fe9289344805c5cf9fc00060825d8100009880340fbd6000020803e81006c8c81a20800c91023e388062080008b1514e480dc092bd40578081b00500081480341000059c017dc802a08070870008d0803e08034690078ac80be44c50801204bec28003edd54e400240805d95001324801284b71000600811737002630800a02fd9c001a1ef758004808016cf0010e8801c080062fcfb700800e081a9a100010c803c08179950003f4807e0800bf5005c308048080047f00ede0801c,
  0x5d12b000760ae03c002608000a7579478801e1c8e8c0084020ca4044a0d78c0002808000f102be30800c0245e8004e056d240116080490d002f5080cc02ef78003070fb98000a044304000e080101f108ba8800436d1a00018080092f0074d0801e0bc5ec001a08003b92b97c0800a023c4c009008043af0005948020080628d00087480dcca0aac001808f8bc001e0800d1f2153588048080a8d7005f2880120864b4007a039f80008208009f706c78c8018080c81100078c8206080007f035ec08460194e80000201f2940058c2ea04000601fec000ec0a10d800ba3b93cc001c13272c0006080090500765080187d0100002c08006fd004058800a08047fb00063c8056080058f0049d8801801fc88002a190184001e08030fb067358809a08004a908b64480c2a56eb001ba0803d7b0111e48092,
  0x8055fd008398800a081fb910007148008080142f00411480220800133011880805a082871500036c80545da644001a0801b91004df0804610097400302146bc001a086b6ef00007080a00868005000030801403a7a800166421d40030b734bc00142f93440048790aa4009a08000b308002c5022411005a1ae47c00fe080006b02c14080d84731b0005808092b9011be083200800c9101b6a0811a081854001e0811d4d00013082b008025270516f0803239cb74003a08026ef0016f88012080642b00975c80180795840014080077306068c801204b4d800660800ffb3289dc81240804b49002a84820c08008e104da348018027d54001208008050043588022080013d5349b480120800071080009702e0510014d93af80016379dac0012086778006008003130afbd88018bffef8009808ee58033424b25000080805da9005920801e0ec41c001c0803533000834800e,
  0x25351c000c95d814004e507920000a08001fd080025f00cbc500600573540086200d4001ba08304af0001a4801e081698d00087082780803bad037e2081ae021e6401c2053f4002e2080409102c13c80140801efd00e77c80180878f9700016c8082080a57700b460801409bfd5d000008801e080305505c26c804e70cae000060800c411cccac8028952e54001e08010a53baca8808ca8d0f0005286a63c0014080397d02600c80d002c7b40098bd9dcc008a080076d0092c0801e7386bc002e0805683002b6880602c0da8006608000b30253a4802a0800bc30021d880060dc1f400e00ca984006c290a8c004c082777b000234800e9ca0f00436084e49d00003c82fc0cfe0c0012,
]

theorem S0 : RSFrame.seg 52999918000000 52999918997486 0x410410400110510514114114555140414415454515514515555050551555555455514515514504455555515555514414554510515514551010550550555515514510551515455154511555505514514505545555455554555555514455515455545554555055150555555455554551555555415555555455554455511511555555551554555455515415555555555555455155515555554455555555555545415515511555555415455554555555455555555555515511454554554555455555451555555555554415555514555155515551555515545555555555415555554555555555555511555555454555555555551455555554555555555455555555554555555555555515515555550455555515555555555555555555551555555455555555555555555555550551555555455555555555455555551551555454554550555551555555554555555555555555515555554555555555555555555555555555455555555555555555555555555515555555555555511555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999917991808 0x0 D0 7586 = true := by decide +kernel

theorem F : RSFrame.finOK 52999918000000 52999919000000 52999918997486 0x410410400110510514114114555140414415454515514515555050551555555455514515514504455555515555514414554510515514551010550550555515514510551515455154511555505514514505545555455554555555514455515455545554555055150555555455554551555555415555555455554455511511555555551554555455515415555555555555455155515555554455555555555545415515511555555415455554555555455555555555515511454554554555455555451555555555554415555514555155515551555515545555555555415555554555555555555511555555454555555555551455555554555555555455555555554555555555555515515555550455555515555555555555555555551555555455555555555555555555550551555555455555555555455555551551555454554550555551555555554555555555555555515555554555555555555555555555555555455555555555555555555555555515555555555555511555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999918 * 1000000 ≤ n → n < 52999919 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999918000000 52999917991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999918 <= b) (hhi : b < 52999919) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999918 52999919 RSData.cov b hb hlo hhi
