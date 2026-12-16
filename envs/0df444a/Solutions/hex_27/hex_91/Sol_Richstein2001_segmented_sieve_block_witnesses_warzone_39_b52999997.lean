-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999997
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:25.921352+00:00
-- url     : https://prove2.me/submissions/2f0e1efa-9f44-4347-b6eb-042655e828f2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999997. Every even n in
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
  0x80addb001d308090082bf21000070809a0c4bb4002a080de6d0005e8800603b22c0054080118d01dff480ba080124100636081100801cb5007780801e080163d2ed41c808a5accb000b8026f4000ec080071f03fbd8800a01fb6c000208024410c1c90807e6f4bdc00ac08c1cc000e0450a004ec08194e9002188814406fb00002208009250065ac800211ca980058080035f14e1b880300800f530054d880269e25a4002209734890000188006082d34100006c8006182100007e06de0c003e07aee80064080585501f8c0812202a55c003a7a1228004a0801a7d000c34800a23dea0004e57b904011a08476bd000330800e08024a1005024801608057ef0008e8802aa5b2a4000cb7d86c002c0806ff70006bc80f40800ed11825d4808c08006850de7dc80160800a1300a69880080931e27000038805a01d5ac004c080076100a02c802a085826d0000789618,
  0x5affc010ad48078035a01cc6c02760801efd0445d8801603a23c002a08039950055f88030080010d075288801401c9d0009a036444001404120c00dc046efc004a22c3780034036240002a090c63100005480026356480054080974900464080163d8f9c000e080361102868880424291cc00765936b8005a025e9c006008014b10028d4804e0804729000af8801e0aa86cf00000c80300800119399dec80fc0802e2d004194802a08013bb115dd08036ce988c000c02b2b4003021912c0078027654003e08042dd027740803c0800be901cd1880160791dc0030410ba4003c0800277080028304ea5d00540800ae7007fa48026155650003a021ffc0054042d8c01be0384c80580082e4ad000408806e08001b1178b0480282a285c0002080057701295880360936fb500001c8010388bb400780f003c000e,
  0x13c63802be0801ebb00378c8120080064100720c8266608c00001608128bf00108c805674e34800189c5cc8003c02038001845d1bd8008c1676e0001208058a30071fc805e1f398000365f4e64001a0330a0006008000ef080032b09b6e1002201c464004a337258000c08003ad00a0f0801e080392500f334800408001cf08006f70087e50012080474d00073880500c8228001cbc20500078069f00021601b144013a629020053e0800755011f9480268137e8002205381400120800cf7001ef0801e069a1400081d8bdc0006080023b146278807c28caa0007e40aab400c601f548008c02da40000c0802bbd003b9880180801d5d025b58801e505ff4009c080029300592c80040c783c00680b74c400a824755c004852313c001c0800373773f1c8012080364f00141080380800e4b00c70080fa,
  0x2a9cc002a080002508008dd06be51003203ed040016080146f2589c0802c080373f001f58802205bca4004ec73a58010408057d100460080ac080136700c0d881c84c6428003c0802ae3000720809008022e10010808062080092b03c62c800a0412f8002c0803be1003f508072b440cc008808003730b38ec804a0802a4f0006088036080009d041b9c800c398e0c00100800bc3020e2c813408d17c001e062c800040080794b005400804408000e50a9fd8802a080006508000a7069275015414162401c808096a90094ec83441cef64000607a37800280800233020c8880320800cf14722dc804e4d891800840800aab006400804e0801d630236bc809008170ff002554802808008590043ec8062228c100018cd030000e2031d1c002a0801a170485b88048083b38009c080073702f3a080080801b47073150800408005b372bfb8805a080871d002bbc80e4080183700a88480660800a75038c40809c,
  0x8012710038a080240805a9d000498803e2e1c7400280800e172cfd6c80845e44b400bad529d0005a082e93f0004a4806e08013690d1000814e080850d0009e4806605d2b801622e3974011402468403d201a0280044080017f0a6b8080180820100054102808006006f1e8001008012af009fd88012080007103201c802008016130011bc80343ae78c001a08126590003b88046080011b012b948006080014b0227d080ae080023b01500c805a0800359006c6080021ccb7c0040080a51100453c805605dd900028080040f009060802c2d32f800280809e8100b718805608038c5006e14804801b82c017417eccc034864370c008a1ea61000580800c770a0c80803e08046450003c4804e03d74800ae14e35402f20399a800ae080337f0165848030081019f002bd48036080017558830080d201d19c006016f92c0008080568d00298c8034,
  0x3c8f9c00125fdbd80048080ce2f0014088096080d7ad000134834e078d600034081df4500043884bc080229d0d71c08084080e6630014e8801a08007eb02eedc802208005db6e73c0801208bca5f00002480060802d9d0007b08038194d20002808002690cdd108006028a6400540800119026f948024080b0050001a48014081295b00024480040803bcb0033e48012080001f3567008038401e9000c008002f57c763080ae0397ac000a0807ded0019e080380c9770001e0279d40028080004982ddcc800218bfe000d2080146f00628c8060080035f01a9fc8070087e6bf00003c802005d65c017e080009d93426080180800047080006123df3100c20801855000a9c8214083fcd10002f4835c087665700019c80d808036f7000e9c80480720440010434034001a080008908001cd26dc8900e244e6d40026080106905ae18803c7e911000460801a89010b54801e5cf268001e08028ed0186fc808c04bb0c009a,
  0x800b1100c198802a9a698c003041d5ac0174948eac00620800b65004fd8806608056ff0005a4845408032f900297c800c0800067084234801e164700003e080c197001a3c8022080031310dac081d60af6c4001e0802cff00305880364a5d5400160d77c000d808000970800133060091000203f0c4002e08006830049508072280fd400084c0b1c009a08013df0069a8800610773c00140da32c008a224a4000460fcdbc00a208339770000f082fc46c38804de08010e703852c80e0033844006a083f48b00007880260e578c00180cefb4001e1c0310000a080144d0559a4803c09585c001a08004ff026990802801a2e00006080cb3500861c804208000e908002bd077f11004a080127d257134806c085eefb00002c802402f744005e0801cc900162080380ec8f0000c080015b01ed48807008006797e7d588012080011b08001af0497dd002a08029bf0136808032,
  0x80010f870288801ac4f244005e080564b0008588024dae89000241f91e800081af19800060d85b40234080037108003770152250058074bbc00620800fad006f10808208023c5001aac82ee86ed700098080006b08000e3072101004601b68400020795b0003408001610970f880960800e4b00168c80060800359539df08002080bdef000a84800a080010705cd18802a96fd740036101d1800025094ac002808006791238c4803c080211302fb5c8044037dec0006080684b015b48802e080098500387c801e08079cd0168008032080312d007ae480b2081a1e30021a8853c05e04000100800241313020806808034a5045370807824386000902708c001f208c7e1d00001480a81f9954002408002a5007bc480d601cc98003e08121b700017c800a241ff8002c9df930001e08006d90047b48010020ae4002c0801b5509c8a4802819f2b4001e1512300024,
  0x8001cf044d78801a061594000a12c4b000080bed60002a07abac0040025b6c001808032d10006b4806608004432011b080260850b9d000124808208f100003c080d94f006e588014533f600090020b40001c080052fb87b08803c1f1df00036cf6a14006008002392a786c807a08dfd2d00001080060800dcd3d9754803c0295ac0214080015108001b102a0e500f2080068300cfa0855c84bb68005008000b35f4ae88006080f5cf00035c805208006fd2b408880f80c717800040837243000120801208000b30bf664802a080035b008e688012080103d00d9148032080332506abe080160803143002064809244c5f000f0080051717b1f08028032fa0002008060df00e260806017ede00088080de83001d7080c61be19c00d2b192a0018e080082198c9fc80ca0dfbf00012031efc00260ba5000070080006d046aa0808c08013270309f88322035c04001e,
  0x42f73c00100801c73003c5480604e0624001808002f5008c1c8072080022d0d2eb88060080010f0127f8801eaadf3c0018b4b49c003e0779c0004008394e70000c080245cdbb801207ba0f80054032f10000208312ad0001c48012111c38001c1783b0000808000e90c4d208028803010002c080b7130068c8808806397800ea0808df5003dec822202b77002fc0801acf0264b8810c0486c0003c1aaa680086100008916b83c801e9e0d8000cc080018d0be1f880ca03b04c00980ab65c0058080d6e100012c802a08005990040e080800ec4a0001c0804d050004f8800608037070011f4807e08009f501a22080201f292000120820ba50002448012080260b0607d8802e0803cb50008dc802cd916fc005e06a9f8001e0800d010068ac8084080341300e46c805a3be590003808004450363808658080179b000990811c081482b000f988010,
  0x3b29800720a1ea4000c12bc1c001e080006b033d208018080d98b0043b08002ba5e3c000c0218bc002e08030c7001a588042d42044005009212650000448022589d7001be02e08401f20804a7d02f33080880801843000ba0800602b25400da0800f0b00e3e085528349dc00c60945f750000108028b9f6a000120abf5400020800593217228802e724c2c00660801d6900a7d080260816a33000b3c804008001f705439c801e0808bdb001db88024034c80001e5283cc00200f8354002808036cd000834801408049e501320480b208011a50019f8803c54bfd0000e080813b001ba4806c1f55cc001c08007272c1e04801a0800bdd001f10809a08011590c6a8c8006080094d041a908078080134500f4208050170d80005ec5f0dc003e53a098016c08545a700003083b608002590586dc83420841a5300008080360800577004dd480480b82ec0054,
  0x801bd901d9348008084884000609eb2800120835b4300056c80ee0802dd3004a888098084079b000248808808012b900f228816ab8decc00be214a58006e08e7d4f00001480b20800b5d0c52988056590d340010090c54003ea5ac1000481f52e0002e080065b03a14c82062060680250080f95f000168805a0800d3d00c8648090023b14008a080034704bb7080145787c8003008007130a73c88030080539901314880100801bf7000c1880060865ec004a01b6c8001c0807a230076b08002081de8700159480300802e5b0b0adc8010049a6400560817f9f0009a0809612968c017a0800fa301dbc08058080a28300483080e01b985001b60fc80c00102392ec05de527a380030426b680010a2f318001a080022d27527c8018081907b0002a4809a3083d0000c6e25a8000e033cdc007608015f7002cd08024515bc80078,
  0x808ad1000568800c08003730d7a40806008024df001180801e0266ec00c61b9b780088080215f00631880960828ebb00051c804a080bb9d008d8880064adb3c006c087eef300002c80340803d910018e480c608026810195908014530a280042081a0050000f4806005ef54054470e99c001a109b58007e0be0651000004800461b474004a083a487000170802e080021d00dadc802008008f51953ac800a08000e50ca9e08020081034f001c6080760842a1f0000b4829608005a7a9d998804c08009a900369080680803aeb01ffa0804e0402f400300834bfd0005e4803609a198004808d938004c080026b191a9080501b8a5000280800269ca49a080363b9f7c0030080a10b003fcc80fc0887e8f00009c80d208006cd00460882ba080177b060aac802ed66f9800020800d79001ff4809418744c003c08a507700002480ea080016100e070800c022de8000e05bd8400662711900046,
  0x800199043d0080300803f3d04d72080822368a4000608006ad02f910805033ed50004608018131c761c821208020ff0582408270082b53b0003e082020801583006b4c82d80800eed2aa1fc802a6fd6a800ac080aced00300080300800d851afca0800809029000360802afb0401a4807e08008dd040948801c080011900edf0802a080009d01c1c4800e08032cf038080800a0805ae500090c80380801b9d0018ec8028080115f0012fc80123f1d88003c0861745000030802c045898002808001fd00c7f8804e2c829c00663fc6000038365ad00004080bea9000468801403be60001008008bd2298c080480801a2f000a5081b20803c4f041d0480400916ec004a487a98002a08018b9034c7c802e0522d8013e2e671c044433084c003c0804bcb00030c80300801aff001e6c800208002390d5b388076122a540014348a0c000a1de080006008076690033c080da3da23c005a,
  0x81d305000d0c8058a070c4005c080667300742c801c08002090d66a480380800b57001a44800a0801c4b0009308018080021d008640802a2ab2140084080611b016f5c821208010512ece40840e1633fc017e08032c901f5d8812e20000072f19348018d02d3c0022080064d0d95488012263f7c0014a8a91c00360903343000020800a081737d0022148042080acf900016880120806697018c2480960d12f800aa080050903821c805a172490005a08075fb00d364807c126ec40026080a12f000c5880641e6270007808018e505a000805a08011390a817480aa0800305c08c0882fa96d7cc02b83cb864013c15a8b4002c0803611009c44802236c480004801c8f000d2080b2a9002ff4805a417528007408021951103f0801603d92c007a0f5270004c04cab8001208002c5085adc80560806253000d888018080690100b0f8802ecc19bc002442acd400aa,
  0x807e29002580800e08048cd00082c8004084c87f00008480501e4eec002821d38c001e080011b01d4f0803603c264000208006df006dc080c6149cb400060214b80034092f4000c8022f10012c0801505004cb8855e08000a308000b3016875003a253ba800060803c850041048048080594b001be480c805300c00ae080035f244420800a0800053a59aa4804e0800bb74c4b50800c0ac908009008001a52fec68801e0800e5d37cd04801a81a778000436b34000428b791c00ec0800c950062fc80305d286c00340801b2f0019148012090b499000018803c214200006606813c003e0367e80096b7056c02e26309e8041e0803b9b0028a4808686cd8000040802fb300073880126b4d7400720804d9b017970808c03ae680012080096b33793c81660808f3f000ac880626af924001e0f49180004a553a0002408000650945788002,
  0xb6c1e4004808062270002dc8024080107b056a548054080023300b22c807e080031d2a4248801408023dd017930802a09ebb4003c0212fc00a8080307105aa6480b879a79c02840802353001f6c82be0800425055960826ac36c94000a08002410800337006cd900060224c400aa2264a800040832d9b00009080061cfcd40012080283f020160800610a10c001ad0cee0002208091f1001df480f03beac4000201d6c80028b702280026080020905b0fc80040600e40002080bf5d00257080400235b000ea0805e1b00b4848050022214009644569000700783f0018c0c66d800bc0802f5704f1c0851a29e0a4001210cfc8021c08010bb0045908030724c5000300f4cb000022281ac002208008330162a8800808000c70183688012080095f0d59948018022bbc0042080026b143840804e080203305c8c4802a16b7f00028,
  0x800f433f682480421257e8004222f204004608008830055c8809e080002f080044517084d00643650640018045a8c0074144d34009c08001a300a904804c0834d0900021c805c08006cd00f77c806008ffec019601b0d8004414a34000d808003f16bd2b082ac0806ff100021883cc0806a4b0108a0801008238a9000f008062080092300db5c8016080034700c5d0803cce47f800ae260424001e0c9600000e0801fe7000bbc800a09fe10003625488c00320801079381100804c0903409000018806e08002e3080057701177d009021fcac00101decec00720800e4b087d688008029ab8001e08060ad0002bc807018542400c0080397d01119c81760f9ef00202080154300165c801a081fb65000ea882a40800049080026504365100e601ae6c009a080bd8b000390801eae456c0020046b2c000c08000ef0800119041585004c08016450088ec80360933180026080003d28ed9480ac,
  0x87551d000100801e08004430c9db4801608140d1002418809e5302ac00060902a6d0000108022080069d00afd4805449acc40066080059500b148811601ad94008839000c00c2080116f0053d8811e08028970008f480ea024378001e038cdc00420801105029aa880540802c570670e0808c08070bb010b3880287ba3f8012001ff680030030a38005008067e50094d880660238fc0030996a64000c0800bf50fc364836a08011a53a36e08050081ff2b0004008024043738001279a524000c080cf6d00402480040800199055c7481f4070714025cd3df64004808004256cd194800c08048f7000a2c8038023d7400061288f000365357fc005a0b7950002e02856c00148beaf4002e080038f1b855081e008000c52bdc7080684da460001c0804e910008b8800c03ab90008c0649780022084514f00017480fc85dd240008,
  0x8011c3066b688004030ba00062062444001e1000b930024e0805832de7000060808927002844801e497f5800120800137023f04802608026ef005438803a278d84005c080138107a51c80b208009e3110898803c080008b19f5908038080241701034080be03edcc009c0499bc014008001e703a19c8016086820001208000e920f36480620803821035b588042075b9c00e285f110003e03282404f85ee76c0076c050e8012e0d0edc004208004eb187388800408055a90020108068028660000a02ab1c000645be8000121c359c003807afec01ae08003970d4250803c906d68007e080157d01aebc804402049401840803b4501d7548012080fc59000888800208f283d000014800a0800029103fb0803e0801241100d3c80300806f4d0095ec83340801f9717424c81a6059a40002a08018850592ac8024083488b0002bc800a0801b410035708008,
  0x800ac1001644800c30435c00021509e000b213830c001e48000034e2fc0c04204592400362afc90000603c36c0032088a78d000020803c080058125dc98800c4019b0003c1bfc3800c60373b4004811efcc023e080363502bbc08086091087900001c864216a7b00018080473901bb00809608015650f001c801e080061f028748803a0a0764002408019b101a724802c1b356c00a208018c1007f4080300809215010be0801205594c001e0800b99001b80802808220db000e10800c02dfa8000c0800061080030504080100065a1be4003208f6281000050803a08029d7042b64803c0804ffd001d1c8072047ac00032080095f1c4bcc80ba0805219000ba880cc78cc70010e08138eb0004548016491c58006c08073c1000ab0802a080d45f00075c802408009890928748018080273700129c80ae0807b5f00058882661f9bac031209ed60d000008802e0a7a0c004a,
  0xd148401441a4e9400625f9ea0000a084a85b0000e480564c43e0001e0804cf100415c806a33f930006229ec7c005808001190535d4800e0800ac109728080880ec4f0002c0a84b8001008004190bb3c88018055968002c0d86100016080597b01200c80841369d400f211805800c4036c9003de0801c0902a60c80145a512c004006d7c4000808001e7026b04801607fe300050801350001e24212c0012080089f001c30809c080529700e4c8809c151f4001fc0ca09800e40800277589800800c0800dab001d28809e0801079001964800c080059f88c184807e310c78002248732c003c17016c001208006fd0802c880fe0809aff00271482802b91640062080049d9fc03881f008038b7004f08805a0825f1500006c802425ee04006c08000e9080017f0f44f5002a080adf3000150803808002871d9980801e0800cc70982c48064,
  0x9e9b8f00000c802a080004908000972d9c9100128bfa64000e0803cd10015b08012080177b25c13c802a30fc98001092f7d8001e2f4e1c010808fd1450000248020080116f031694802e2c6eb0000808006bb003e20800c082207b0000c880760802d4d000894801e06e5e00074080023b00c548801c080058f004bc0806202eaa40090080222b090424802e080285d011d0087080808663015810804ea0212c000e080055133fd28804e08000bf08002690d780d00480801d5d000a5482740804cfd02360480260fce78001008000b3028e78801e07dbbc003808007b5002a1c801e8e841000340800edb31cea8801e068874006e711d900028081391500030080c60b025c00022b2e50000608093b300101c80460800dd5007b1880203ec998001261661c0144153134033a9bb2d8022a054d840010080bb3d00b0c4813a080fd6f0004308010089fead00003080420826f330009fc8060,
  0x429a000040801085000ee8802408004d500fff0804a0847c710003bc804c080240b01359c80266729b8002408093970034f080a80800d2166964080a608020ef03f89483b608006f111d3688006080a1a50004548018458efc00160800059080006dd3da61002a0801df905582480a8082cf09000474806c6929dc036008002f915b8a4814a0805c7d003f3080068485a4000202d640009608002930167748066047378000c186a30004e0e2d84000c9288dc005e0800655010bc0809208006c5003284806a08001e70209b8806608001df029ebc8002080605300c6b880dc0831067000240806e244fe40018080346d00064c80a207e590005e080103d1719cc85000800dfd071a048012080032b027110806a08054a90040bc8068202dec00dc08111790001748138472794005008002dd9a042c803048a3240048090f140004080886100035480503c6bb4002a0804c7f005cf8802208017270079ec8018,
  0x59cd8001208027550bb73c85e804498c030601bd48005e2c823c00080e98cc00223c40f8001808068090003a880360802f4d0012b48084211ecc000e08006f703a0588028080f3d1001038801a0202e400400a22e8900000c802008017ff0bf2ac802208001912929e08068374ad00052080485901764c8054c0be5c001e046b48000e0e74cc00040b2dac001e0ab738004410bda0002808000bf08002930368d1003c202b78007a080d7a700032c80dc192a5c0042038da8002a080314500828c803021bc4c00061f42380018080001d0e0ce8c0989b4f8803842022400372c5435c00340805dd30042b48006080494500061880ea080062b0783cc80060417a8000e1b5f14005a080063d007e28803a080082303cf84809208211d50014608016080a98700468c800c08004c70046bc805c39fa9c0004052bcc003e,
  0xd54b34001c08001a302265c800c0800a39225b6480c00802c0900168c8084628f5c009e2ff650012c0800ceb055c2880fc12c2c0002e080024b0fc06c80120800a81003cc0803608059bd0009b480800809b590009c480160800cb30018488044080014b080028301a3610058124bf000361129440042084c3b100030080380e43500058080052f1b2ee0803008000ad2e3380802608025f700a09c8046080268f0023e8812e366244021a04f938058e0257c4002002a16c001e0804f250009808034080b91b001b7880380803c01006928803c080027709bd70803c080018d00c0f8800408004c70e7cf0801808418e5000180803208017630064f4800a0867f81000048800608019a300762c804408008dbbd664480120811999002ad0800c0800c2f1bf8d8802a1af594001c54201c002a080c9e3000558803608010390075248054454cbc00265ab8d80040b0872800560800b2d0060f4801c08044db00d91480ce,
  0x125100000c080023909c7988012038a6c002a05d57000368b30d400180ab931b00000c8020087d3dd00006482f20810b9b000bd08012c050f4005a080002908000dfa225f9000208039230004348012088385500011080241ea048011a080050b00c54482a008007f7001f2482260800af1002ad880380800139080048b018b19000a0d16940078080160701164c802a080217d009f60803e4aa6bc001018f8dc003c080055703344480420800295020c5880600a066800680803637001138806a36e4e401c408008bd00b9448024ce4cf4004c55f644002c08012230029ec806a080049d00c270801e05db3400560801c3d002788802a0801d39009c3480c020c78c014458a6fc0366080429102a5c0802808005d1005d308002064604000408004eb00d2e480180802f750017c4801e894a98001e0801b9111151c80242be00c00ea0ccde000140827c2b0009f88004142b900026,
  0x8003cb12db30803cb9f0280122080062b002ecc818002518c013c02306400200800a6143459c80e8195a5c03260801537021ca08016214e6c010e0800bcf001db88042cc87cc000e0801f990875f88042082050900076480400800125b65f7480c0084c97f000144804e0825b7d0000a880143d5cd00066080826f00c26c8022080889300ed6081c8080004708000ad0cd171007408001510269f88012140ac4005402139400dc0de72c006e4797980076080293f002b5c800c0800713024ccc8210188db40048080a41d00174c800601b7f800206f7598005853dbe8002c04118003c008005cf3dd00080120e1014005402cc14002204827000383ff280000a08002b3013eb48024080055100b43c80500800a8b001c0c800c081052500574c82da5bd20800ec080547102c2a0800a106d94001a071ee800b4b2e1d0023a0824fcb0003ec805e,
  0x80028311c8e08036080014b5087c48068080015d080078b00d9f500b20801ad700ce4080c6080637d0008c4800e360388001633a8e400300454ec0008080049d00a58c802a046a3800127138c4000a15d65000360800f95451c5c8008080444500068c80300b6ddc006608000adbf96988006080028102720c80040802e970950dc80260800b5101a338800a0bdf24004e26fa78005408008db2cb4d0807808007270151e0800c450a98015e08016250c82848442080045d08d618828a035924004c5c5ddc007230d0f80072162bc40032188e10002e08006d99321cc80620651700012ccf8e4000a88222800120f9b7c005a08018fd0e1e4080a20802af100a62c80e0ba9f34001c0801b2f00546c8032080b7d1006ce080780807bb300071080066b258c001008000e301b21c804a392cb000a601c2e4005608000970615f880360845c5500011c802e,
  0x816e0700020c80dc0800d3f03e87480600800f430689f4812e237c8800c00801aad0059c8806002fd6804b0080009709821881740800053185b0080180804a0f0004d0800a867a74001e080097101d58080ae01bb64001a080010118e090c06a081c41d00012c8066080004705b4d08012080189d13e354801408003593cc1fc80180f457c006a08000e3120c0080e00800503133040800a04b63c0090245de4000e5286700088080701f002d60812e03c154024c0805e450002cc8040067e240150080068302c34c80922d69680010100000b7c06c8c08cb1e270005a084c1a10001cc806408000a3080015d0aa515002a02dc600038028fd000840527d800160800c95618fe4801a0800a310216f880220820fb100072c806e080023b03d228803a0802627012cb4808008484f7000034805406583c005817b344003e04a72000344360f805b4080041900a5b0810808000591e87808010,
  0x8009eb4d482c80be080b6570001b0803e13959401540a2f69300000c802638530000a208086cf001774823a080016f0489f8810c0bb11001f2123cfc003c08008db07793480080f22dc0034080037100bf0480143f95e40048935e9c000607913800040800185d64af0803208071ef00c0a4808eaafb5000080808927001c00810208053f30184fc80300be3fc500000480040800871026cf48012081f5110000f08044080856d0008d8800a0801fbb00acec80687c5db4002e080138101030882fc0806703005450810c16e4c8023008029e9056c488258082078002a08016e5004d2c801010a9040038080b2490001ac8004082134d00027c800eacca8000ac08074e7003fa8813e0245dc003e0800bb7002db080360810cb700021480280800dcd5fa2ac80068479c800082467580012080df67000c44801608005db0d8438801e19940400a8057c2400d208003778392f8803e,
  0xfd2640070100adc0026080006b08001cf0b7bd900940800a6701bb4082720806601000ae481da0800b230022588010080071f718038803c08037f3001f5080180802db5000f60804808000470a8570802ab678ac007e08007577bdf80800c4ce528003c23b7700044080844f00d9b8801e50c6bc00524be62800480828eef000288800803149800301a3a080004080134f021a80800208472a300005c80581e24b40132100002b754ea8813808138ef0038b8820c80b360003a0802e6f044874806252b598002ac6c19c0030310fc4010605a31802ea08010b100fecc800a6e4000002c0800dcd1111a8801228bf2c001c23b8fc0014085077d00039480900800c832c05948016774ac8005608099c7002c748016080043f5c7900803208011830046fc802e08008a524e940801e03443400a20801003001a40807a0809b6f00477480700800059239334806c0802b690058a48014,
  0x82b46900008c809a0d07b801da0802e85003b34800208000b518fc40801e080023b008df480720801ae30f1ee080766c051c00021489f000ae06a624000608000c70e2fd88030700a18000c08002833e8270804c080040f0075a8804e3dd46c0048092f81500003c802c0800209080026900ed2d01c808008290040c4801c07464c0032c2f57800f6b9e95401a208010b101afe881160332fc013601af40003e080370304064c8046085698001a0800af1016e9480180800f17001a74803a080001f08000430754e1001803fab0003c08004e100d7e881ee03b5fc019c02b584003033a1640054080e1f7000dec80427374a800f029dbe8002c08181d5000ce080581716f000963dcb24002008108df000d9c80120808bdb0022608004075ac8006e082f15b0007f4803c5e1c84001008092d50009248002036e6000420800eb70034fc803601beb0040e,
  0x13e32c002808ac76300003c805a0b991000300fa4d000660a0f8c042e0810d35004178808408031f7001b40803408020b90007388036034dac00140804453000e6c801802681c0048080a7d7000194802e1e4a88005a041d0c0086082914d0007e880ba08007c3011bfc808208000890800185030cf1000c0934c5d00001880080401c80052080cd570008c480988b6ae4001223e9d000880801d7d000cc080fe080d9d300041c806a088902f00003082cc08022e50006c88022703fbc000e01bf3800281283e800240800257080058f0068a1000616bbac002c0803167002e848040080011b08f9dc803e1cb680007e89ae54000408f1cc001e063540001e35376c01020801e0109de0082f4080170f002ec8806ec2c294022c08000df08000e9034c4500566d2fb80036080044910324c80229520f8000e08001150bb8c4800a56ad08004e0801efd04cdc480c8,
  0x8e764000208000711af9f0803c4d29e8007c0811fcf004bc0801e25767c0032084ff93000160803c080f7430004a88018021bc800be080005908002ab066dbd005c08003c7008944803008325490001c480240b19ac00600336440082191a18005c19a2a0002a06760c000408000c51b891c809814a85c004e08013370042388150020de801661b0e6401ec08232250013bc84680836ec900009c80b6a6f118001009cd3800082e223800063db8ec001008009eba2a2248002080098f002128801ecde244002430e9ec0006474b08005418d2a00022082282900117c801eb01f60003865f53000f408016eb002b0881fa0aa3bc0078080015103ca0c800c5bb0440016065ca0002a080241701d9c4800608002a50800527011d0100200804a6b0022c080649838f8003801d368002408098fb000d40807c0803f9101d4a8807a,
  0x8002b3071dc880120801999002cec80480822cd300063480460800fef06415880264726c4002803ac8c006ea11da0004616928401b20c983002e00804465007710808424b71800080801357000de8800c08006fd00218080820805e8b00248480c0ceb6bc00440804d950144f4808808076df0003e4807479fcdc013608002dd7d82908050c66230006008012d13d0450801e081056700085c801e08005cf0188a880460800935003ffc8002b35e6800c40801eef049320805008001332c7e80803608007e1001ffc801e08001cd081e78804ca0c140001e080001d0fdfec805a020f100246087fb5500003c8062080f847000800800c29c408008a4bc524006a080023b08002cf040201012c08001b1017b0882940800bb9009a8082e2080615502037c80d408c7ac001e3368d800240810fa3001db080480800a497d4a00801004a8e000020296bc00280800f1702a0e4805408044a50342fc8018,
  0x2b2b3000640801709043de88050080028d01932880fa02021400b003c254000601d4e8001e084db190003d480049c2184001a080010d080015107819100340800a672223a88020927a2800820801c8d0888848060080071f0a9d94805028765c00ae0b68b80244080035f024de0804408184270028d881fc0800df35a6360833c62ddc8011a08011450f59c4801e0800edb1105088014080006708001990af911006408008271322e8802015aa78000a085fa4001e0e57580008044818001e08012b50d3b94800c080061f0097c4801e0824d610001d8809c080188518e120814e0e265c0024373fec00204ecd340058080152b0e931c803804605400304eb5ac01ae0800047080004910296102f02251c00006080010100e27c801e0939b9d000028838e08034a50005dc80660808bf70012f0808c103208003008003a90ae0888058046f38000c0800223013650804417c4080018,
  0x27c9c02a802029400760800151d370e8800208084af00061c802a0800fd30022a0801008000530690008020080083300afc0804208005032f2cdc82aa081e445000168801208004490202d48060080050b2465dc800605b6f8000808003775677588024aab66000780800287c0ff50808a2da64c00ee08000e51368c080d43e73c800ee214b0c000c02235c00bca24694001852987c000a0805c09005ef88054080033d01a3408006081d4af00008480320e6110003a02d5f4041c1c41bc005e0959880230c31cd8004c08003fb00bf108012059cac000687a4400006080206901572c805402183401740802ee7018f9c8008080dd390002b4800c0800dc7002e548072426c28001805fe48000c04439000220800a93b124548018084b3a9000114807e080067f0040e08330080319f000f00802602296400160802593003c788080077ed8003c,
  0x9b61270000108024b14978000c037bd0000a0801349021fcc8006080260b016a1080200810f3f000190800408000b305fb988014080008307ea60801c081f79b001098801e08000c101d244803e080009508000b5591d3100e4080c2930009f88010342288000c0800359114450808008214cd0010d0811e08018f5070764809698e75800628fc5e40012080565d0182e087f808008ad97bfd080284ba320000c0804b0d000f4880c608003b901b24c801e08000ad0189c0803001dd600018bf499000020801ba70e387c8036154540000408031b101c3988020112988009608007d301058c802882572c000e70aa20008408bb280094080321d04ad90805a08005fb5c190c80480ef5ec00660800511015c60801a30f0940034309b3400183dd6ac00080802b550006ac80303bfb3c0036032368008816f4b80282080a6030011ac81a435490c00980835f5d0004ac801c,
  0x525518004ec45ff4000c0805dd7001984801604183800500800ab500ee7880ae8af62c00040807c93004bfc809cc67644038a0b1f7801fe300054004ea42110031e0804d1b001554801e52780800020800b99001c648006204368006608047050003d48018029d34005a080570500186880604821c8000c3c01a000060cbac4002808011fb001d6480fc08006650099fc800c08000c708000d3012b95001a08004b15e4d8080061947ac0046060918001a2a286c0058164394002008074e700c2ec803a02af9000060803a2b06bc3480181f3974001e08001a3015ac8801a06136c002208003f503f4e080320800c89013bc4805a3b11580046204b7c02f0080c3110002e480ac081e833000f248114080078d1986e4862408010af00102c8008080006b02275c805a0b22d0001802c660000c0802db502ec5880281a29980014,
  0x8045ef005b1480080802a13000d0c81ae0800017080003b0b478104641bae08000608000ef010054807608000bf113c40801e08064150033fc80140800d0f01b40c800a1124b800361e3234008c09cee400dc3799bc00c808004690192c480060666100004024ca8002a08046b10015fc801a3723a000f4080004945ce888152cefc9c002e0800cf1006c188056080276d001534801015cf0c0014080007108001b7060f2d000a0add90000808057a10089e08018239a500012daad540016080208900c72080300800d21098d00805408059f5002ec88006080035b02ca24810e08286e10000f0827008004ff0be8f084b60700bc002ca64d4c004201bf5800360802d4300098c804e080009d03740080520800a9700798c807e0230a00152ce657c002208250f7000d38801208000ef03f69c804a0eb4c000240807225013588800c0801fe7001f60804c6d66080054087cadb0000608014,
  0x801bf700e1d080700db2100024560478017a06477c01bc772f74039018933c00120800d0f00b4a8804e0800097019104806202c66800a2830a7c003aa07b80015608000290ff3fc800e64e6e8004e098ffc000c083175100004c805e08001910800617008e69006815efa8006608046270042dc8012080017f064aa8805808001c900b74880320396d4003c1e6194001e3b0240004e19d73400cc0800eed01691c81ba0813c690004988006846ffc000c08055630086f4803243537002ee074a5c00ca03db60000e0be14400400820c7d000ef480f262ac20004c08087cb0011588356083c3c00100801b5502493c800e0512e0009c064f2800160800833012edc8006080092500dcb0805a0800a9f003d44800c080595700056480260814b390016288022026eec0002080f94f003e908036080c9e300019c803c08031ff0077448040,
  0xf7998001e08024d90027b480029a014800240800c7700e920806c08079f70006e8800a036a44001a1fdcc0027608000c703496c83600896b8f000044800608209cf0012f880420d9a6c0076089887b0000d8800208183b3001d9c804e4136c800280e6688003c08000df080033b02a27100020800d8b003afc80220805e49003a38801208001b7a4808c8014100006b1a9c2c805a083291700024881b008002950e90f881f00807efb0007f88050032c08001205c794002e0800d8d03bb08803c08001333811508018080024b7d60a0805a080100308835c802a17aa9800120801279006ad48054080094f03d1dc82422460f8032208024f50d0d1c8012229b600020080c27b0034608010040bc0007e082c6830003e48008027ea4007e08b90f300003880f4080bb9d0007b0800808075fb0008c080040801fa5002268800e7d2d5c001e0c452000a6021cfc00c20800cc715313080700804ec100a0508020,
  0xa8b0c004805a26c00480f135400b208004a3806448821608005fb0d898482122f6258006423fe20002408005e7003d688026080249b019f6c803c03518c00e804590c00e0102194001e0e65d80004034140007208005bf006084804e08bec0004e0f555c00020800bdd6c44e0802a075ebc029e08000e93a6e90805011a550006a0ed12c001a080a5430001d880c40800047080005908eda1001211fcf4008c28fbdc00220803cdf000420806606c84c002c11a3ec000c0541640096080004f123dd88084024e900042b3d32c008207d32801d6748f34002205a9180050080368f052588806c0800347047900817e08c3fe900005480380801433217ffc800a080030502688080060800fad348e34804408082d5000b0c806405ba1c0044080010108005ad016bad01fc080481900075c800c755e2c00660800283080041901a4c1012c,
  0x1e2f400420800989008088802409c450002a082f303000054803c08aea4b0000848024082434f0000e4800e1b9640014232f39400688e4a14000c0800b6f0025e480040800d0f0022bc804408462730000748030080de7d00779c80700c0fcc003808003b900a43c80ca05e380015c085b5490000a881a4294d80007a603fec0250086d31f000054813808013f3032d24800e08013bb0078e080720804fa5000dcc8060080353b08b23480100621cc0036040710002c028718010e0619dc00460624f00030080c8e7005cd080968fcb2c00f20b1a40005808002590103b080080800337c1f300807037032002a24f5bbc00360805d4f00031081a808027530f67e0801e080046903c9e4803008389b300030c8002132e8000340809167001d58806810e9e8006017aab800420806ff10090c4805a0800ceb003070800a08008bf03618c804a080c3010011788036,
  0xda298006c0800bb907f17080a21243a400a219e1f8001a08002e37e1544805806f36c002c180000b384b0c803407d66400121aac60001208003f104383c80de0800199017100803210db7c029a08002830255b885280a4cf8000425ad90005a0801fbb062094807ad38c8800240823cd70000a0801e08112cf0001cc8022080015b01f32080261e1ae400340800a8500264c8030294fe400c60805093001e00801ebead0c000c080d28900048c805a089ecd100001880c808b554300003880ac080023304545080140803703002518801e083d139000074803a1fbe58000c08017630b8260803008002ab005f408008080097701fa90800c0805e2d010df8804c08080cb00900080b60495ac003c080410b01dc2c80dc7acc7c00b40805d4100083481b80f742c049e22625000f60803d1f01b3c4803c053ccc00420bec2800241af360005a025db40058,
  0x47324c011ea49ac0002a08004fd03e6c48002023a680012083f5d10005848006756118000408017b30012f08012085c98d00012c80aa080014b18cce88136ba51e4009e1539b004ba05c30400ba08002ef007d5880300a25e800a215ede400145f794c007608058970007b0806e01d29c00120473b0005a08001d308001e70a4ac5001698ded0003e03110c00060821a670015688066080a0b700448c801002a03c001808004c7080055d005ae5001a0800de70075288178080022d7324f880260c499c004e080017f02fda08036324f94005808002a10209ac8008082654f000064808e8f7d08005a41121c02600995fb500001480b8117ce40230148f9c029413256c00120a352110000088028080184d0284b8801a080119b15c454809c951d7c002e925d100026d03b8c0066081be65000398809408045c70035d08018153180003c,
  0x967ac005208040b70032a08084033d0803a2080580d002424805015c86c003008006d3020d14801c080107b000d8c804a0e82c8004e56d40c00d691518000ec547c480274d4004000c0d4ae40002aa5c00c0024076cd4005607a308008a080135d001f648042080457f01a7e0804203d12400285a122400360800bf503b220801a1b7f0c00060933a00036080c20300013c803658fd38002a025d8c0112a079d0004a535234011a080003d79286880120800b1100467c811e082418d0003a880ecc8c3f000128151f4002804407c003608009c7021c308032080013300d6cc859e08020ef0c12f08048913f80003c57b4d8010a081e07f00014c80b47ea4bc000608017e900328080180678b000a60855b4002608005cb0149a8800a25c404004808013d915c11480080806b87000a348084,
  0x800b890518c0802801ad900006b57cac0038081538b000374800617ccf8003420430000120816d7b00111c800c0e7e1c00062f28d8005408a162300009080a208000c108006bb026b2d009e080012502b8b080dc0f676800620803199012034805a15d6a0000aade22400540802fb3001e9c802408001510f5d0c809003a0ec003c10eb640032076c6000240800cf1840e18807008001a3036f78804e3870fc0002080017f03a7a88058a1ac4800a208000891ee034800c08030df076fec8140080275f05faac809c0a486c012a080683900048080981af590004608011a704fe0c80120800a63a9dd60806008000df163ce0806e08c57fd00001c82680800d030084e4803c080acaf002cc4804814b1ac0074116bb40010080092f1c557c8024080003b08001cf0a3ee500080807e7300d2c4805a022e880090158978001e399a3c0024080d82f0004f480662ba4f80012,
  0x8030ef00ed9c806e92bf48007e08149c500074c80060802c090005508022080321d00309c807e08000610800071192d5100d4080586d00029881180800137080041b0353e9004e34f9a402a803da5400be080134f042090831428fc78001608003e508e74c8014324fc400220804fbb0008108014080254f000e08808a08003b31f5f14800c330b9c001218aaf8001608004e10d7cac808c0824d9100011c8012027050000a08000e508000fb08bf4500060800ed5001a708048080003b28c800800c4fa2c8006e03de2c047e0800989018bd080380801f750068e0802a0804307045f4c80b20802cb701e408809c17721000c80800cb5020920800a08015c100429c8006080006b080067f031b01003c0b6e68004831aef8001425579000b40801421002708804e096bf7d000014801c020514004a08000fb080016718f701003a35db1c001e08006d9020df0808409db7800740801aa7002e6081a4080059f029d2883a80801bd911c8e882c4,
  0x54b1000240800fb50e4d98801ad461f400240800af300904c800a08006530f92b8801e080b46500030c803c080130d0577ec82300876edd00006480760ded98000608000c702d06c805a0801139018a088018070cf8002008002870a7f0880640800419017160802c08017b31893e880b253edac0006026898000e13b91c00425d0e480016080013900c8648026c62ec000460801d410a19ac8024024024008008e45c004e08022b7074b3082380801091030ba082c0a11860001609666c008a08005bf008a608014082b6f9000128801c081a97b0003c080360852cc100005480260803d7b005fd8800611682401c22e14e801320803c6500085480e40800b3f1f42fc813e0800a9f004d3080160812eef000504800808084410001cc804e0800cb9004ca8807c50e68000240800f7f0401e8800c0a15e000180252f0001e0803d2d033204804ab7bc600046080035f59baf480f0,
  0x80f0430001008070402ea0003e7a807c001c1361f4001e084760b0000f0808a035d3c004a0800df3001538803a948fcc003c0eaccc002001b154001c03044400d20800061082c8081ac5de75800540c6c80001c08132eb001518801e080affd00263480360800e8700312080ae0879889000114805401ac7c001e0801dc50028208008bfe870004e5e76ec000c080072700562c8030019ebc028c08185870000b481a60800a1f04bc88804c080652f003b4081d608002e300ca3c8066094b3800e805ed88009e089ce8d0000dc801208005bf00b6688004080097717d6f0802a08007eb1205f48012bf5b18006619a8a400800c80fc00280801aa7013e248024080cea7001254800e080036d0955188024097e433000010805a3764e4005a08000e510310880fa080e2fd006bac8048080661d000564847601c6e801c255a87c003c04f6240046,
  0x8041bf01b00c802008002b3140924800c7504b4000c081014b00029c801208191ff000a10800609522d300002c8082c6a7400002080006716504480040805d1700939c8018093bf2b00002480540a7c68b00000c8066080a289000570804a100ef400d603c51000060260dc0002080136d23f140805e080041b2cccf48074124db40064021444009e093b08046e080566b004d84822c08032b702046c80e60804ea101eae8801e0800a63b70d9c80660802b6d0007d0801804f760000a08ba7f900009c807e0809f95000a50803204a81c000a081075d0009d880300800083028248800c392e20000c0816e9b0022088042081bfe500183c804a08729bf0001d081a402829801ae0c7d640062086a63300002880220800dc7001e6c801e48de78006c080543b002d90804e727374005a081c30f0001e08032080025f6d3f1c81c20908e150000288238081bcf50010f882c6088f6b100004480160805383019b908008,
  0x3e38c0030080083f13d84c800a08002230620a0802a08065ff000564802c0bcf3c0022261a50001a06922400280807861000b948036080a97f001500803c100001340b0d8802c0800c950087708028025f20000203ba1c000619f6900052097e91500000c82240806c19001c3481a208041e70509a080743f0d5800182f84a8003c08002390090d0802e080010100e994808a080020909636083360bf6c400f6326388004e0863eab000054800e0800af3142bd0801c08002e7019a2880181967580006c1bccc00620808c8100ec3880041ba5f0002008011050425f0801e08115f9002a34808ad540c0000a08003713ced3c80205d0634001e61153000900369500214080033b080047f00a39900aa962f44009a0d99200254080004311af5882b00301c8012608009d900453c805a2c308800200800d4f084ef8806c0800a6f001ac0800c023eb80022,
  0x800097175afc81c0080062325dd2480e0081acad0007fc821407086c00ec17230c0144080f265000284805e0297f00018080243d00f48080120650f400bc01ec8c00dc03efc4000e0800bdd3c2f50802aa04a34003a06b028001e071ed4000208058c700f23880f608033c100d714808e080007f403b00809c0802f4b01555880020801c8d00107c801608025f9037998801208001f303726c80aa08053b90024e080540801625002d9882e008000490a11a88044082a4eb000d1080be62a21c013a01c3c000165b005c000822a8dc002e03e47800380456080028bb4f880044516a600006869d4402701aea5400fc082cd1d00041c81b444703c000c0801de101f47c80080801a7b0326cc8034082a1db0008c48024124fa400060798300018025200006604124400481e9e1c029c08000c5012494815c080127300a86481b0,
  0xb6f247000008803c0800cb950bc30810e33974c01aa080074f0073a08172080048b044d54803e08007615b960080e808c4f9700003081160530bc00ee0806bff002238801e08003b91e5334802a0791b8002641c15c002a71c968003407191000541999c80048366ca800020800a7b01abfc801c05984401940b942c1000004800402328c006003bbd4008a0800eb1002a1880024af69c004cd85f7c006808961550000ec81963a278002ba0801fbb00135482024d764800ba02658c001408213fd00009480180800d8b00176c805a5d99c80030c61268006c083ce170002f080181c5820008262b374001a04ff58004236dcf4006c755374002e0801d2300ce10802008166c100203080e8083fba7000120806e080c64f0045d480ca298770001e7064dc001e08008f50021d8804e08003f50c6e7c801402f8240120,
  0x8000df017478803201fb8c000a080b0e1000f30803808005d1013f00801208013f3002aa4804e8591c000220800bfb16476c805a080121f001398801eba5b74005401d1cc002a08037c9010590801408027c1000898804008005ad002f2880d20d6d7c0056466928003408044a1004f5080b4080013d2ffef8800208001eb44963c80b808016e101c2cc8050b4ecb406dc0802185003b1c80927e09c80084078a70000a08056b1016fd4806c210534001e034a58002a08001f70106a480241dfd9c001a06bd68005a092f4f900002c80300801e3d105efc8028ab0954017001adc4000a080001f08002ef26f7010068289d5000c408ab88004e0807a9b000f6c8014080160f11b1d480421c4f200024080050b7c0e9880120801f7b00c614801e02cf480016080e09500047481d60800251a6a0e0800c048ae8002a0c75e7900000480640801fe1009bac800608017bf06fea0802c,
  0x1402bc004a0800823006d408078073e50004c0859f800080500980028080238300a7e88036080027706087c807408000ef129dac8054080a0fd0004fc807e0801edd08c9e080c0109820000a0321540014065cfc001208028df033d00804caeb298005a03929400241b696c00360805e8b003300809c0800463003b88814408000b53d41c08054080006d09b298801847c9e8002408009a90359a0805c2c55380070080ac270002b881fa0a4c44005a087016900016080d6080900d002d84802a08001c9008ee081682d9bd00006080003b08004b10e26bd001221b22000507c9dc0006602bfac00fa08014d5003480801e0807fc900e5ec80120c99600020080f079002c60802a08050350003748030080201d0017d4803c08ba701000014829803a3ec017c08aaecd00001c81e002eb34019e0818365000a3080540d1848003a080222100a8fc80a8080059500e55c801e,
  0xc96840044080232913928c81603957fc00d80800c890028ec805abe5b58002a11fc4c00140818b930000dc800a0a4448000c084ea13000210800208002d70ff50c802e081061f0000f080300802987009cf080740805e85005e488060064708005a0803c0d00bf2c81c6080121d00f3d8800640b474004a21114800180839b63000418803602e6fc02b208009779c3898831801af7802f40800a750037f080281791c000320800acf44438c8034045f3c008a08000a30e5560802a13a49c001a2bb9c8000a73569c003608002090442f88060c83058000205779c008e080365900091881220c0edb50000048010080016708001f30104ad002a21da4000860802b69000574802e2ffaa800020810519000434804ca7b4ac00200801357002d6480640800dfd0040ec802a08010930ffea0809c01a0e80054687300016a080130739d6c4846809b75c0184,
  0x801949006c348066080236b000968801ed3ff4c001c080b387001284800e080138b0c77a88024080032908003350163a100c608013430ada648016080051701e3488032080029308004eb008a5d001c0801f990474e4802008132d9002ddc801c08082b10006b4801402c7dc002a0800aed00a2088030029878028608029d7001efc802408010c15098bc80e4080405d00447c808c081d8270000f480a283770000720801c8b00360481c80804e4f00346c80944b504c000e08002ef007498804c0800bb70078908038032cc00006248e840064081b9c50001a480300802acd012c6c804a0b06a2b000008803c15b6000088080058f0470108002087e240016c8a240002a0805c87000804809016d2d4018208026c3001808848408001af2790c0802a37a13c00440800ceb186d34804e268d08001e0800ae7192c648028080042701f9d4801e0800935004500808c08073e7000e788082077ab4007e08cdf130000188008080143b0be048800a,
  0xea1c4006008014b7001cdc806408152950000fc8002080735b000a288064080004f03efd081080800503004e00801e76d1540038083f68b000064803002e81c019e3659d806360800f3102887480ac76e21c00380801f0f002594801204bf20002e0802f510016d480180800a63017424808404688400860868e5d00004080120deba40058068b14001803b10c00300800755012984802401c3bc002403bb5c00c608030b90309c080b008331db0000e0805a0b8a3c000a077c58002c08003130943c080be094c4400080800e215d2e4c808208003d7004290810209aee0700000c807a0802e0706b1988016084d7b3000084801443a63c004e080108510cc28802208104e700018c809cd866fc025808000590427d4803215fa18043cc6ec40002c08b305d000038801008012df002478808c392810007c02c2c800480800313289f388020081ccd90001a88012,
  0x8001c108002390097f1011e08033ad01b3b4819e080017515edd8801a08020b90094ac80b8174e6400a8080037700f3e4805608089db011b888034100950000808006fd3ce0c080a05a1800010408322790000b8819c0800851095c4080120805d65000264804a0801aa7006ff8819208002ef01c67c8046080e02d0003d880a80800059139ab88014080016108001fd01b861001028fec0001e080299b00255c808c0803c1700676c80040fa4f4003e210b1800580801349001038801e080055701335c802627be1001480491a00368389d700004080023b58f1e880180b824800023ae4f4004e08015170015888046080024b008f0481bc080070900249c81c2080655f003270805024eed00006084be23000094803c080d55f0023bc8042080094d02daa8805e641e5c00200800ae50d94cc800496e1fc009608002e3009d3880440743300060382e70000a08004fdc68e448006080153d00cc30800e080040f0270948018,
  0x814f150003d080b408007e10028b88070083af2100064880960800065080015b39e7b50012080508301f968808a3ddb8c010e39997800141796c0009a08ba94001a04328800969741f400d0a1fe4400aa03827802e0081ec730001f881e008054b3000408803608002b30059f4802017f2dc00540f3244002208037df052c20800eb4c13c007e0843fcf000158809a08a82e70000cc800c3ea74400623c225800e408005030036b080ca01cd4c004e0800445155400806602ada4001a08172a90001008096084c29b0000bc805a5310e0017483ee880138062a38011a08044ad01a62c813056187c01b208007ed13b07081c208012410aee74802408661e70001fc80102f5cbc00060801c450722b8802c08001a5d03880800402995800060803dcf042aec80b408011d10012b48042b2728000ea0830ebf000084804a465ab8000a080728f0028d4801a,
  0x7d35bc02ba0801bc501551880400800b650133988014405ca0000a7455e4003008000b55e757480020802197015f8880185ff768004c01dfa0001a0806f1f00cae4807c0343740012cffdb00008080001d100003d3eb70101200800e21182440806408005092aed48801a0801c2b00109c812c08005290050e4810e080049300e230801e0ed7dc00403ee6a4003c081ee1b00039c80840800259014c94803c0db09c006612e730004438ae78003c18bd70009686c554051608001d300d0d8800c2d25600022021edc006008016250c654c808c0800b5100496480600800653082d5c801c080403f013c5c800608003df009e40800604958400900800ceb009e7c800608002ef0f2058806609025d700002480480447e4005402fb440002080029500af00802802355000480800827079920802a6845f4009008030a300f39c807a08316670007a8802208007cd00d3148062,
  0x46cc8400a60235c8008008025070d7768809c0537b0001213772c002808000890d7fc480020800cf70cffc8800a08005092dbbd480a8080059303caec803c0800eed01e2c48050071cfc01e60802f8302a9b080341000029aa44988050a20148001c088f581000030807a2e46cc00b4080efc3005ce480a20800233080052701255100dcbdc588006e080076102131481fc08008bf016224804e0800c0b00271881c82573b8020c19a180007008001df08002a102526100020801a5100581c8016080064992583080060808dad000a14804e080a3db001ff88024020280003008006c5d56d2080247c9a58003c5d49200002354a1c003c085853b0000dc800a08260d70004b080cc08008239f370880140817627000f1081aa030124003028bf1c0072304ec8003c404e0000580800011080002b14feb1003008000b308002cf016c51005c08018f50088b88046080061f01881c803c08001510323ac8350263f3c016c,
  0xb96d0c003c2fe5fc000e08012fd004f58801608f3dc00260c9c500052086437900020480120e05680042029d8400b40aec0c0068080ed070026a48070080120d00aa94812208007ed17e228809c08015f72be530802808003d137cf808020073fc0059e0221dc0086bca008004e1d4484000c0800f070a105c809c6145f4001c080069d0683dc80ea08028d501380080a20804e8b0129cc80420b09280012416c040042081090001a60115c00469c85b000a80800eef00108080f0080136900126080480801a3f004fb08020039910000c080051b002ee88024206ed0002a0806f3d0009ac803a080010f01add8804433cc200010351300003808001eb080037701bc11014e0214d4035a0714c0039643650c00500807d390015a4802808001396655448014080002b080006d11c2f5006c1c0d6c0022080136d0112e0806e08ab87b0000448048,
  0x80063d387d3880b4080faed000c9080c61de3a4004425834c000c0254a4004608001a30df548803c080c97d00078080020b1cdc006c08143fb000d0c801c08013df007a34801808002950999848006080306700579080ce0800a130da474804c0800425007bfc809e0803923000ac080cc081230b0008688178080075100d398834a07448c04d208010730aa10080120aafc4000809fba7300001480161049a0001e72662400020c55600010080219501e3c080540f9708000e081aa6700019c801809375400302af544002a08003fb079f88802808006df0038888042047d6c0048019e9c0078080007f08000c703ddc5004a08002f57e325080540801b83000ce8800c0985d0005410ba4800b45b0a6001e00afee00360183f2000d878c6d000940238380042081b1b700018c802a08468e90000f080f81001c000400831b1d0000c0800803fe30003a,
  0x8000c19b9830804808010e7001760806004dd20003c08063430012b880184ba5b8007e04f5f402260803db50005d084ee024c34005a080086900faa0801c9830b8000e080336703575c8064492084009845fe8c006006dcf400180800f3100ea5c805a02d470007612fe64001a036410004008001cd08005fb014fd1003028eab0002c08058bd001fe8800a1a199c004208002770245408134023cd8008208027ef0af32c80d411f92c0018090022900002c80060803aeb0005f0804025c2300006080034743dab48048080076d0028a4803015e67c000c0f0e3400320803fdd032ee880b2080005908000bf03e725008c08021f10033f480de08001b70fa4c080ee08020c50146048188080214905f41c8148088824004495c2dc002808005e7005454801e788370001e08001cd08c52c80540921240026080070976cf0081021be29c02040500d400ee,
  0x3604000820584c40050081d2fd0008bc82be080363102512080340813ecb0008888038049bb80064080072705688080a40801f1b0c1df8825e08028ed0b747c80780f04fc007e0800b150044f0807e0efccc00dc01f98c00e601a3b0001e0688e4001c08013930147cc8038080b8c7001cc4801e980390000401c2480066080033501386c800e08000f12d1100802e0801ce1007b0c8054080033d01413c803008009e3007d1c803e472ee0007c02f0880078be6f3800960801867003f548126080187f01a9408012080c15b000384805a0f81d802a00800509cb4588824c08009231f95f0800e11654c005a693a40003c08004c1017968801288cfc40066d01e1800280800fb3004338803c08354a70006f08044080280d0131988136080f6530054b480260804d81020530804e0360ac00345ff334001808008db017484800e0803c1f062d80800467a8380044,
  0x8788990000d0805e16d43c00060a46b8005a097443f00000c800242f77000ae081854d0007dc802e08491800a40802f27001070805e08039910005c4801e0816e5b000228801e4b27b40006080007108001392022f100c208a5f4900005c808808002c505609480060808c0b006630800c08000975d20b8800633a62c005008063eb0084a480242258d403b20800115080028108d181002608016d900955c80420802e9d02b5b0803c0afe55f000008801c0800239ac7a00804225806c0032080103901c348800408001df01a850801e08022b7109f5c8014080359906f76c824608024d7004d20803616daec00100801e250016d480cc10a364005084b3bc0096080047f01589080de08001a5080037702c9fd01cc33192c000e08c740003a080269f0074ac80241d616c009c08d0991000054806c08001f301e954834a026ea0001008009d9dbf240801408404d70002f8801c083fe590000608006080f8a1001344803008041e701afc4801a,
  0xcc9b00040048ed0003e080edd700082480ba183580003c08004a902d98880ee080268f0c5e148002080993b00ea88806408001c908002b30311a1002c080279b0013a8804c1b0990002a06330c030e08052eb005200804c308b080008088630900005880344c8e700086080055700644c81a808004b12a40d4828208000c17217d0801e0816b1700030c806e0800a7f83cdb880120802ed30959a4802e0800d3d035538806808005db212b2880343c5640000c1fa988003208018770bbcb4805274d1e0005008041f3001300806a2c2eb400120eb9f8002408028d902a2408024080149f2a6228803208007c9010bbc80125633900010907e90000e08002bd292484808e2a3528008c080026504da80833c080130d12150882b60800d01004af480020c1238000602e5f4004878040c00840efb2401fe18269800101fc1880020c21508001c01b4e00008,
  0x82548d0010c080720bd972300000480a2045238014408abd4b0000b0819008008a5080096b001c51003809b980001e7cb2d4001e14cde800361b7fe40060933614000a03dcc8002652260400464b7d100060080148d0d071080960a815c00062b07e8004208db0e300003c804a025960001c985e48001e7838ac03e4083297b0002648032355e40003408004934790288002d86e3c000c5e3b14005a08264d70000f8803a0e009400140853a4700025c803029660c003a0a9578003e246544000a13f8a8003e0800b15026864800cc9ddb40010daa804000c08d81c001e08005db138c008044081ab130009388202a4af6c03ce0c783800420806965001b6480040bb61402e40808f2300049480460821f19000858802a01ec6c001402759c00180824403000134803a0862f80074,
  0x803c0d000a708048086b78b0000e0800608471e30000dc800a7f0440002a02bfec0008057814002233f13800b408003130669f080a8937b60004408f7cff000028800426fcd000a80801fb5002100801e1d94b40132034320007a0254cc01480850f8f0000e480a408004c71b47b481b056890401ea0800b570205e080060800fad001a04804805e6740026080016100c8c8806c8803a00070080a4690003c08090aeaaa0001a0800989013b8c80ae08001339b76b0819e023c2400540bc954000608546df0002208244138b88005c03e26000340804919001cc8800c0800dcd0167a0816e080004909f5c4806c371904002c8c9cbc0048080006108003e505a215002e357bb8003c08001393d077080c001f7d000780806e95000a8082a0080022d017f4081a04cdb00001201a924000c08005d102f6d480b408006bb0035fc804008005fb020124800e,
  0x80032b2b452c808a0800061080007f04cd89005a08014b70078b4802a0800f5b02fc70812e8ed7f4002e08020330232f880120800527026b148006dbb0e8002403cf00004419bea80072128ad402fa370b20012a06dcec007e080002f08004bd073e31000201bcc4000c4a4eb400d00802ba3000ec480f802755c016007920c00b60af00c90000088016080455300042c80543fe0f400140803b2d00142480700800515003444804a081bb1d00017880a6080094d02673c80de27cf0000c60dd61c004a095091d000020800a080210d00a65c80120654d800142c52800016080496d000ffc801408016a900272c801e08001150602908012024eec002e091fb190000308146d7242401f2080283100590081ec0804159048778822613d55c001808005cf00bbec803e080122300e470807002b710003204408c0016082440005608002e30066bc80480fa78c014a,
  0x3fa24000a080157d003b70805c252d58002808008bf6dd5f8805a08a40230000b4801208000c10c0b10805a0800167080029302ec45001a08004d501ea488022080143300e3c48042045300000e051ba400160801a2f0009d88012085065d00006c80020adcf0003c080025717bd08800a080013700cf6c806608001d301651884ac080006725d360801608000bf080013d012a5d002a0801307038160803001d10000180800acf0f35d0801e0800d8700ee8c801a08047b100442080ac08012af0b7cd8800c08053fb0003f08060133ad0003208049730017fc80162f81a0006e28d95c000615815800281b65880036080009d01d97c802a08004a3014388808c081806b0005b0807203f57401380803a7901d1dc816208005fb56f54880d80801d3901484883a0c47b0800323e0b1c000a080467f0325b0801808046030004208030080224f05a780804401d2880022034ac400624d017000400800971003f908012,
  0x8252df0004d080dc083e1b500031880502d326800a808314f50000c880220805117000b34804a311f9000720800de72e37d480d203963801cc08149c500081080121359fc000c0800d55032364803e080108503122883c00f8a08019e0800277152e3480100802333006c9c80420804307001428800201a2c4001008006551a35d480b6080023901b8c8803606ed2c0076080089f033150801e08104bf000114803008003fb00be14809e1d4d58013c16ea20000601c6ec00900818f2f001a4c8008065854002e13c368000c08000e308000e504263101340803659004bf880540800883c3b2a080a6080330707032c800e1dac8800880887a8d0000488054b346c0000608047870011dc800c08202390001a4802c0bdc1c006a04ddf000201e7bb000280800907006d2080d850e23004ca458fec0474091a8400760808aa3000ee8803812e168004017ad98001a,
  0xdb9f44001cafc9a4006e1543e800722ef6fc007c5038bc008608000b306271080d805b3a0020208034570051b4814020b99c0030085099500006480760800623010d70805cbae438005208269bd000aec802a08007e100c9608018658c5000b04ecd3000940828885000c78811004b9c80018a09ac8001608005d10a8f8480322381d80064080010108001a503e1c1000c08007730043c8804208178df000594802a08000c7039d50809008000bf013a70806e0881c5b00007c80d0029d0c040e0f8688008008002092df0988036080067f0044bc80641eba6c001a083110000a080010d14dccc807e19926000240690780104ada430000a46f26c00320802089005c0880720801d7b005cec8042080131900a730801c080098f093b888020c78148003c08010511d83008012c5261c002e0800e9500288080320804207015c6480060813a4100131080c0,
  0x802653003ffc818808004e102845481cc08281ab00090c807408017a503bdec809a080276b013020800c0e6388002c080021d02e1508010423210001e080006d08c70c8036080b34500592880aaaabccc000c080086901d254814828e6fc00a42c567c002e0801afb013a2880b60db754001cc8be84001e080044f004ea8810a08218e3000184809a08011a13594608218035a50003c08002c500a97880880d9a58006608003fb012f9c80b00800ceb3e1f74810070776c01be08163f100050080700867a6500012080081a45f00066080101f0059cc801c225eac003c08006bb002db480082c9abc001678b478005aca0e54002c080a10f000524811e0814107000e1080c008005150f61508026d437440052080262900072080240800a7f34e1988018080004fca885880380804ccd023ab88004080065520a87080320804ac3002264801608004cd00ac20804e0800acf12903c809c08002090e51f482c0,
  0x68ff4400048bb2c4002402a09c002408064c9000384805a080246b0459c080080801a2f00151080280813f0d000ba08128080017f070a9081540e9a1800743dae00005e85640400121f6b60003008002e300f3c0802008005b32b6780802a0965f0b00002c803a23f9b80030080007f0440e8803e02dca4002e0817a13000180808c0903b80052054d4400360800c2f00211880260a615c003c7ad14c015a04aee0002a080068562b77c819a08383810001b8816003403800d83bb6c8021808002a50077a8802e033b1c00bc01feec00848118ac000a0800067027c1881580805f65015da880f60eff9c002a0916d80096080187f008834801c01ae14009608003593d0e78801808007d3001ff880a434325000900b29f000a80809b5100032080040b32c80012024654004808018df08211c8224080fe2f0008a4801c,
  0x7f26c01920803a63000a508012083783100027c803208016d309d0d880100800f4714b4b880140d6300003695e8dc008208013870051f0803801b0e000e40d4758002408010f1001eb0800a04d0c40014080039706e65c80360800e7d05891884060975fc7000024800c02019c004e0618a8000270da44002208000670434a080741a1f38019e080f859004fdc827a080643900367880ce14815c0004341604002a081576d000150800e2582240028093a5bd00000c800208000b50294a080220800301356d8480260801b83000e50801c2fdbb800320a1e4f500001480220821035000750807e08003d1461004808c080227500b11c809606653000780814687000140800408000b503b6588006c739a4008c0550dc005e080202d002358801408006d90740b0806008028970063b0804608016ed000c6c805408042b5018654804208000f108004090125e9017a27ab84033e059bb8025e,
  0x851f4002408006f7007a1c80b4080179b00c51c800e0802cad002668809008017e91affd88072080684b000c2c800c0856d3b0001dc8046d5918000500292a00042080074b13121c80120b67f800660803ec50234ec800a0801c330173b88080070898042a08538bb0000fc80bc9ca724003c0803109000fec80120800089dae0d0802a2aeb7c000c09f55c007e04bb680036080002b05b28c81d208004bd113d4880123b51340042080060d0218d080140ae6080036081827b0000f480a24e03b800841bd8500102080010708002d701fe6500760801915030300800c08018ad26fa4880180811c9b0033a880320800c614ca59c806a080042d02d780802a2261ac002408025ab0008c480ba080428301a790808008004fd28a8308190190a1000ec09a7f802281f6fa800040800b9b0fc2a080960802813002b4480620e63f000880801fe7031aa0803c080061f0029e88042d2f7ec0018,
  0x805a77010e30801e047ea400b01cfb040006651098003ca462f000240807bfd002788805e0819be90008dc80d248556801520802eeb04987480e208cd60010808000a3032c10802408015290017288048080045d006b58814408008c3001e3083b408505f700019881c2080056520f60480120804b1f03b2e080262755ac000c080039704342c803c33e53c000c08002a10a1c44802a080097100645880060814261000bcc800c0803aeb001aec802abe126000100ccd80005a0801d350014dc800e0828f4f000250809a0810d2300354c81040818ac70000ac823201b030004e03c3b4002c11a8d40010080329900b5bc81dc08568eb0000f4822008003f1004e9c829a08015d7001dd080ea08012bf00abb48050084fa09000184801017664c0026042410000617359c0006080145910f778804c02b5c0000e0d099c00400a9356700000c800c0800095080021d017ebd006206ab28006a,
  0x80d4ab0015cc800c08001b78bc95c802a080062f097bc08012080409100303c808a08002a1018c18812e080143b35b9b4813e4e1c9001da067a74007208003fd08db6880040617d0002a16ac7c00180832f7700017481ee0800c41265c30810208413e10000dc801208020470008d88004080049d004200801208b39e700003c801e08004ff5a45608030a38e4000240804f190028388012080006d037224803868774c022c0805ebb002d6c8036b309a000960804783000d8c80f20811255000910824ca946480018080089f0077188006097a5c0016029e50003c0822645000078802a08095ad0073bc8042b8a34000180808f230001b0803c0936c9f0000188060020a78002a0800db7032d8480a4080010f0216f480d801c174019008001b72e926c806808004630fe66c80ee0813b6b0000c0814c1f8158004e28b344002e080014b080028700db310074af23b8001008009a3057738800808001f378cc088004,
  0x80172318d180803608036d1002194801c080085f004d1c80360d73d0001208005cf772cec8008421c9c001e080017502a8008076081d02f000f9c805008012d10030048234058abc032a4885b800101b9be8001e080019900d2e480180800287008d3c80240334bc0042577320005a08014b7003b0481042b488401660ddc5800ec080451100a9008070082e62d0005a0800e081701500030480a6080062b0614b88002023f4400be09017fd000018802446d9700002026b4c02101394cc00480262dc013e0804b6d000a408280080020b0363c0806808123190026308010080076d061b3080020800925001ff4800a03b718002a03c5f400a8080224b00201c803208002e3010f908016080011908001eb01ca65009601a9b80050084d89f0000f8802808024a1011b68808410e2a001821b4b1c013e08000ef0f2c20831008003b90efdc08002189e24007808001913808b48010,
  0x8011f502c1a0809602ed24000c0e587c001e08007bb008da0802e0292ec001a615af0007e0812fd7001aa4810203b1b0005a083cb210001ac800408080230071f4800608badff000018802a08313e50000b4827e080010f01383881540a6d70004a02f72c001221c2f8001c08460450003608104080042d62b0e88016089364003e08495df0004908010083495d0003f0800608002e300b6dc828a080316d001f3082a407ea68000e080018d00c1cc804618828000422574fc000208002e308004a301692900842cb6f000280800043050160802ca37db80070a4e9f8003008000bf014d18806e08003a10084dc802a384d48021414469002400875e39000030801408034f100a9e880220800c0b00d4ac8050080014b1671bc804c6bd684016e080040f098010804a0802531017b0480360801697036cb0806a080332500081c80a208008710053e8819208005bf00525c81e208009559c77908018,
  0x8461c0352080da59001c5080140803d9d00957880067ce2140022d78f3800060801eef00137480360800259080051700ba610018c2d390003208ae93d0000bc80340800c1139cccc80e4b856cc002a087329100007880260805b4b00679480d609279002e20804393010824810e08011fb00717080de475bfc00080335a4002a28a110002416b5d80018027cc800300804735035bd88262080125f00120c81ca080018d08002e706c2e1001e08009e31e755c802a08000ef080013d0d5e3100041bdf0800080800fef014738803c080438d000c40801007aca0002ccd0fa8008403d3c00004080019901f4b880b40802149008910803256dc7400c0080025f013e5c816c02430c006c0800223080094900851500e40800515006cfc819e080006103d03880e004031800220806f6500036c806e07551800340383d000aa080696b00082480820802f05097548823a093967b00000c816e0e57b80014,
  0x93ec24000408029a100d92c801a080125f005cf08028080057700666080260800abd002b2480060801bef0074d8800c67f750001e18298c003c0801a7d131f8c80d61eec1000a432d4d8029a03545c0064a2e64c002608006550329c081c845ffd00084080006b1c293880d6080060709dadc809c080045d08a354803e08024d70a2038800a0ffd74009e0801979000cf88034080102143167081b66c2dfc0138038754001a098d800040033000000649739400360d0d28001209d65c001808003ad021054806208071870061f0800a0aa13c00140812a510002b480280803dc10243b4802a088872d000030800816018000f0082dc290007a0800c06ced8015004c4c80016089d6c002a0806c83011a78803234cbf401aa0831bfb0003708228080012508005bf01402100060847017000044802e080159101a20880503033f8004e1ec95c0084,
  0x800e4b043cbc800e08021af0017e0804622772400320803701005cb0801e7b51ac004c0807f31005d3c80502f3e640004080102b00162c8026080834d0059388066698a2c005a051238001e080ced70007fc8034613d0400120800dc70056a0801a081309f0001b4801608001c103f0c0800c0c2b98008c366dd0003a085281d00003c802003452c00240801b2f002dbc802a08003e5977d40801c0802ec3000948801e39f6b4006802c8dc0048080a7290009bc80a60800029080002f19bea10078080024b00b31080840956a07000018828a08075bb00390480a03587dc0024080332f00cdd4827009b124029403a824005608004c718dd4880460fa3140002b5cf48005a088acc010608012b3001968803210001fd03d64c800c0801d89001b64801ca3173c001241ae10000208021b300737c8006081f2df0005e0800408007cf009b8880620865c4003c31978c0018,
  0x80bc41000a3480823aa6e8003c08000710356708048080009708001fd05e4a1004e48d0a40012105ae000140800f7f0160a8802a08004bd00773c803412990c003208122b300261880b835fb6805880800493095aa882420834f5700079c801008210a100036c803cd6f49400027730f80054080b04700c43080300801b910aab70806c0806e03005cf8801c028860001a0802ee707aa64803a08003018f8038808027a17800ac0820665000120803e04327c0006080047f35aea8803a0800f0d057c6c803c0800815019a94800e0f691000b20803ab706426c80080805c8701532c80061d0b90003603b24c0016080be9f0001688012239e8c00de080018d0b29f8800208022bd018b84802e493f38000e22da2c0012083c36d0000c881060a06bc00420924b1d00004880320892b8d000094800a05b410008c0ce858037608016bd00402c822a0800577348f088372103b14001c,
  0x32fdd0004206439c00220800c2f02e9088114080022305010081520802717000d5483120802d1d00177880600800737021b78826a087456700005c8160020514001408509b7000224805808002a107beac806c036894000e0806bff000358809408000c7080016127e791001201f3ec00200804a8100300480420254a800460802e250008648014085c3400dc095104300000c800e1a4680003a0800b6f059b8c800c0c8b44006e084281b000088804c08011c3002280810402c4c800c408001c101719080a808038e3000420838009335970000208420080102b046420803a01bd5c0032039dd8001c08002650b24d080320400c4001c0800557017724800608027af01ac58801e16ee7c003008008f91a2c74803e08088670022d08024080657100e5d880165029440038080078b0895ac804608e3e0008408040250048a8802a02c55c0014a789f400300f55b4003a686508000e,
  0x4d11c0142080148d08b3e0804405163801cc080e053000180801408035bd001a38808808002e397fb18800e0259e402e2080061102aa588094020dc00018439410001e08053410028d4806219cdf00034081d539000108807e0802b33000a748056080042d4b6a00800a0f446400920bbdc8017408030df072160807e08270c10008b48034080cf7d0005648014080952d00a30c80280804f6701728c80905f8cbc001209bf400048080051101b630822a6d4c6c009a08bfe610000a8801a2689e400220800f4f047cd0800808003d71ae96080a0080009d080041b027061004e04a7b4019a7c5eb0006a0804219000b64807e080fa6d000b408078080008b08003a903f57100deab6dd4014a080028301140081b8233dd0000c08b719300003880040a1490000c08000e50124f8805c0800623014a20802a0fffbc001808d408700003480160830031000690800e08000950800209019a45001c080099b0034d48056,
  0x14cc2c001e09cb1e7000008806c08003010f8b10803c08017f300c238809a08007bb5893a4801404878400100bf4b400120800f670422588050d06be8004001b43800061821fc000e2fb67000700800097080010f8ca9310044a3fad8001e0816a770001ac8010080080f46e834800c08477e500012c802a0a0b60010a032d2c02b6134be005be08062fb0011f480080808cc000408003cb02c97c80060800cb30111c0803e0802cad000854801c08000f132c454808c1783c400520800841017df0801202484c007a08001bb03e07880602fc8e800600800d3f0022288024080025700b1d0800c65582800245b68700042228e3c003608c33eb00002080420eba4400460801139002610800e026d5c000c33ee2400665b0b10001c083212f000438802c0807baf017380805a08000b3080011b05554500400900fc0002055898012c0435d00066,
  0x13f6c4000c0c2f9c1000004801e0800c1106c100806c08583370001e880caa13f34026a0855e730000c0801408349550001d88078080042502aa28801eb70694002e080a4c500027080200800ac10066d08054083566300026880043276600192026dcc0012036258000266ec0c00de63b1e800e20823bc002a080006708002510a6e0100c008000a7126480803208002c5005da480101cbd5c00020802fab000578803c3e55800036080101f18976c80960ce1680024080001f23f320805a08003e5171164804e080055d0800779003551002205c6f400026474e80012080b0b10003a4800603495800640808fe1001290806812b84000d008039a706126083ea0699e4000608009592a81c0804208002f900960c803008043e100168c80560800607043cd0800c46a1b800b206240c001a188480003c01dfa8030c08018370015d0812c0ae5655000008805e7767cc002c,
  0x39db7400060801f7513ab78804059db88001a0803d7b00574480042f72c400900800a7519de2c8096080035f7af880800c01f608005a0800455005c1c801405963c0064091b5400e004aedc02a60815be10003888102080399b000b548016065f58001a0802b4b00372480161ae6680084080047f0038a0801e08e7ac006203476000a208161fb000fa4803a890238008c0800dd34b2e9080ac8808a8030e0824a190005bc801008024fb016bfc80c855c33c009401b63c004208005ab2ecc8080182260b0002a0446c4003e08338d1000080804608073df0001ec8012082a5e30000f08014370e3800480b8028002a081ac290005cc802e17914801bcb29650034808366a30002a0801408ad8800185cf33800160800337142044803e08c2b8d000020802808060bf002370809e0801271002fbc804e0dba78000c066da00066,
  0x4fea980012080033d0381cc807a080011b03b9c08022072f3c0086082795f00031080280386a00002080006703a46c809608007136a7cf080040802c41003288801a241634007001a2ec002018dc5400181910fc000401f29c001a093ef8300003880060800df3003524805e08d17e3000060805008078950007c08420143e000270080011908001b102ea2102be1cfda4005e13b228005408223a500024080201000011173e00800408025f7000af88032dc7aac00220e1c900018080008308001af03f7e10012080010db8a664801408010b10a0dd4805a676a60005e081cec70003e4803c03da940038073294001678cc90001e1516140032030550004c080096b12382880060800185871dac803065c934003008001a5010fa48032033dd800cc132fb0001c3d7b08030c08003a900a800802687d19c006408164c30000b4801e08062db000690800e,
  0x800d81003e6480322dc4c0008e3d33bc002004285c003c046a2c002a08080e7006bd8802e02f3dc002679c8b0000c08004696176c8807208046f900040c804c08a992700003c804e08010f30135c080c20803c350008448222080035bdaf858802801c518010408027af0c3020800a08021d70014ac806013785c001408007270c70948028054d5c00240813f6100047480c8080105101999c82a008091f900b9d4825e08000ad023c0080160801ca504ecb4801423c51c00400800e2f02f52c801a3731d800540800959596ab0801cda3da80014080166d00b4d0808208011f5001494804e08000d3041370801208476e100014480360a41c0004e080179510a34c804e080ecd70006d880361676ac006013d07c008c080042702068c800a080e2ff001e9080140804c7f003ab880d20806553000314802a080024b79a59081b610b44c01a8081ca6900008483f00203dc00a80c252c0066,
  0x801387001edc8400080462701563c80ec085b2f100017c80480802c6901aca4802e080111508a600801808005e7005fd080800800859007fd0801214d224005208043e700ead8808001f8f8001608001150132cc805a17cc58000e42305c000a0391680054080c5d70092708066080766900065480080801b650538ac800401f2e40002021998006a431124009e080035f07e898819e0800a57038bc4810c0801dd706ccb480300802fcf01fc148032080014b022ac080100806da5001b60803c08000d310d6b88086322264012c08981a90000bc806056ab9c003008034c9008b7c801c080033d08003f5010af500840800e87001614800208081b3000860806c0805ca7004b0880c4080024108004bd00dc8100ec49280802203790f8003c080011908004c1023d9100060808dcb0074dc8042080006d1087e08044080125f03deb880040803d9d00fb10815c080f44b000438800e80c8b4003608000c50800115015af103e209cd2c00e608003ad08003f1008301002e,
  0xa293b400a407553c006605e9c000a00816c63001680806608067130047ac8200080421f0003748202080c6f100849081106625100102522cd4004c08001c915365480300807d33000bac8032193b70006408046d50032b8800c080033b4bfab080260800bf500f0bc81000800e710032ac80069bb578003826f72801440800e872df800804608000b308000e90ba47500240800e57002724800c082218f00008480440800b1b3e2114826a31d7b8004008236ad00028881ec080cdd90002a0800602fb5c026601f498000a6f94440006a6984800320800dbd08230c803a0240f0019a080a4ff0061b48006103430003a1ca694008008005cf004b14800c08015cd00541c80420c77c000541154c80030271e880028057fa8001408005930067c080d63268bc0006036fd8008c35953000040803ca70028f8803208388390004b4801c080152905e8548044,
  0x153de80004bd8100000c378228003231e82c005808029a700f5c480aa0801159256580800c9f1c5800520af77c005a1d0eb0002608082850003d4805e0800923001f08801472eba00010116340007808014cb00645080fc083587300040880784a9c8800260801475006acc80460800e0900a5f080500805bd50005f0803c080fc59000898801c086dc070000c080385350f000c608034bb02d37c80960800aab46d158800a0908ac007a08027b90c54b0824c0ba6980012081d7bf00062c806440d4cc00fe79c45002022047440146080019908002f900ab81000408006550c22c8800e173e4c00700470340026080122900697080d2b0fb9c00ac0800c31a1cc7c80784d2c740006b2c2a800360800f4702805c801e08013c30f171080860806785011024806a0ee470004403768801840800071080010d0c75610066080bdb30045b48092406750002e,
  0x389d800040808369001da08038080055702f150801e08018b30b91ec80180800a3903effc801c08002770c1674800c65699400ce0419080046082f27b00096c800e2f1230004808010a30138e080280a31700024080ca7f000168805008003d7384a2881720816a23000924802a026e500024056e9801bc428a3006500800335081ad0806a8ba0dc000e0817a0002e08ecbc001a081a81b000190802a0e1524000c04f4e4000408004a904c4f4805a0800f2503e208804a13508c002e6b923800182a5a48002408014e71350c080b44126380054154d100024082076b000a088020080d82f000e3880840800517d380e0804e03aafc002a2d23b000120380a4003a080475d00dc08803e08000e501e26c834242bb88061e0800139053854801c08013bb001ac48042043c2000308a54c0004e050154000202f0e0000c,
  0xc04a18002a0803605060514801c081c67500012c80c0035b5c003e1ddec000a6070ecc004e733e4800c247fd1405d008001fd080025900e63d001e080022d06966880664e91cc00a60d5f60021e0801fbb0286f4800a14d570001808012d1007ce0800e080a355000bbc800438add40012080010f0b1cd880440800e7d0031f0819c055488002c0986000006080016124773c807c0800191046b8480180801d69109134800c7dbd4c00140802bcd009344806638524000060804ded00097c802a0800a9fd1ae2080d6b2b39c007402941400280804f7b0021848032715ef8003c0800551004ba0800a2c5c2c008a023328016409e95000649e64a800548a24c00020080ae9b00320082a0080360700f740821008002510186a08220cf9660001808008ef237db08018509400007e0805dc7000264802c0ee234001015a3d40032,
  0x808c47011a24803808105d900267480f60800d0100a83880a008005db0089e8803c021ea000cc08451810000d88014080b4770002e0806a53349c00420802c801080804067002e3885d003d1e8004431777000967ea5f4003c7c0eac003a0253080002130a2400720800445003d70803cd1a8c800a80c31480016080032901b72c8008080138b3dcd9c800608005290383008064080395b000a9881b0080a11b000bb8801e080958f008bec800e0399800042080d4a50040c4800c2388d4005a513b3000a0080033503af50810408005e7112658809408006f100b7c08194082185700009880243c3070003401bc1800fc052050017c080010f08005cf024c29012c0b67a001723f35640054082761d0004148036084c48005a0d0cd4009208000350abd90803cd5f608000a080326b003b7c80020801d750008c08030088cd13000020800a0462cc0002,
  0x47a198003c0802353047c1080260802e9d01769c801e080150b1c1588810e080061f12e774802a080468b000728807ecca8ac000a08b6113000018800e080052950156c802a0820a1900095880b4106cd0002e08097c30010a480aa27f8800018080570b0036508060349810003a081ba39000084806008003b32a7284800e0bce40002e08009550026048054080a0db002784801e080efe9000600807e0801349007b3c801a047270008eb24334005aab2d000116080048b004eac86a61b3918001408000e9063fa080460808a5f0005348024080025f0244ec800c08115f1000294800201f990001c03a9080050020558003002fc7800a60810cff00095480060809ce3003de080720800ac11916dc810424afc4004008065ff0009848018080009d02e7048002080555b0005c0801245a49c0048031edc00365316200052080263b06c2dc800c6b468400306dee1c0048,
  0x803191001ce0801a0822505000a3c8022918348004e12b124001e08003e501f410801223274c000c03e19c006c080074b011814803005e41c007229ee1800240bee30003c083a3c30004c880c04f4688000e0800a210c455c803a0802c0f000978805c01f55001b608200ef0000c480c40804ac500ba0c80f208025b10007588096080016101e62c811808000c10c8ab48386082fc95000430813806d54000940800c95002a78803032809800180812a630002888012850f2c005608003d708006df00521900ae2c750c00421bb338001008037f1008d78802426f25000543b8f980054080043f0077a080328307dc01080c36d40028541554003c34503c00ce080d591002b88804c080571300105081800804289000390809203e7a4004e10000293d7030801617ffc402c0281efc03ae0801db300a2f880340800709011a00800605ea940036,
  0x9867bd000014804e80ac10001e2c3cfc00f493162c001a03cbc800066b8094003608cb6000461584e4002a080000726c280806e080049d080052700341d008a337c7000d806286005100877a85000140811a081ed6d000f748084084a1bb0003a4801016e6e400ae0b0f280068b8fb58007c2a7a40000c0808ca70013088014080071f00d00080060833a8d00015480d0080290300674480545776a4007804e0e4007e08004cdcff0c0801a0a6f1c0004206f940018080384106c6e480120805bc90278d080842e5828010a0800355006764807820788c036c9549ec004608000111fb9c0803caa8938004e0c6bf4005c081db150006ec822e0c9a78021008706ff000118800a080005308000d32b18bd000202402000300806601000500800a1e378c000220d9f8002e081173b000e7c8018080187105a7d4803c094c47300000c80a2,
  0x80276b0127a480180808eab000b948068ba463c00120801cb7005528801c08045e3000510807a2b62a40016044f1000148a66880024a0cd80009008000c7295e20800c2336f800ee40fe5400020806217003de881800801ab9000c8882221c53d400941381bc001a08ca8800820d118400020800d8700e9c08018084de5d00007080280800a6f01efc0821208002bd09b41c80b808005995f5674803208244330001288018154288001c0801d710014a080120802221003c6c8054080035b64e6cc8006163c980020080025f472b38801e0800c0b50f2e4800a080217d012a9880c80bf1f801a208057a9012b1c841c08044c9002224807c0801b2f02c994802c069164004811911c00460800bfb012c00802a0800d2b02b5248012080193300d45880120800a9701284c80060800115080016703634900a4b4c7f0000423f658001a029f44000c08584ff00026c801e0831cd5000280805a,
  0x800b9901575c80840831840044ca916c000411d804000608395d1000438809e080635f027f1480660800083080009502ce7100dc0e85a801b23814ac00225bf4d00092080d711001f94809a080ece70001c8811c067a0000dc01ab6800e4080033b236b8080fe04b704005a08008db004090807652fb540032088aef900008080a008003f5d56e4080440801ca508c348802a0420ac0030081576d000f148004081456f000204805684391000460a4ed40080039acc013601de38029408072f5017cd080c008004ff00f2d081ec01b5e800622e2a34000c080489b001244800c080bb910004dc806408005b306aa9480b4d182e4027e08012712f6498804e0801c55099c6480284b4f74003208001f3a83ba8801208028df028664801e08063670074a8805a131584005e0db2580002088d6c0094080f341000114840803a374006e0800923003380800a,
  0x93876d00001880322985a40004080013d726f54806298d028000a08003050dc17c807202a0f0001e545cdc001e481b4800566901f400ea08002ab006d28837eda2144002a02b868003a0abd5c001808002f900b6048006260208000c080035b06b760801808af1d70000308014080149915b03880821cba8c0086080f93700272880de268e64012a3a1f58000c05ebf0003608009710025d4801e7446d800720d77fc010402203c00ae0802e930176e080dc08002e3008e388110b035a801c60d7ff4002a081498003c080ba170020d080121a754c004803e97c0066060ed004220808cab0006a481081926a400100de15c0014512444000a0801297002d0080140800035080010fa2f7d9003c048b20019204295c003a080004908000c52a7d590018023cb80026074e1c001c023334003c,
  0x1cfa980030081b1f3001d78801008011810015a8812c08002e3061b90814008004490e0ff082381000035655200c032023c74007608226f10000f0800818956000340800a9f01a568802c081aed300052081300ab480002008313190006408016083669d0003cc801208005510543308032081b47500017c80ca08036b90407e8801a080a99300021480220802a6b007680800c08000c703d93880060804e190010a48008041174003408774a90001a4802c08060ad000c7c8046152100008c09e438000408040f90127e0801805115000f60ea9b40006115188007e0800bcf60ce1c829616d350002e087596700009c81580806983000344816825168402220803f41005470811a080065310093c800403f60c001201b75000a2080c0ef0001d48056080545f008020800437672800380801fff0012e880045932e0005a08020b10af20c801208008dd0605288030273a08000c08050e300db30809c,
  0x8003df878c04808c080139f008ac48010cc965400180f0d7400860838c7b0004b88034080017b08fb80804206336c004a3ec28800c616d4f4006c268f7c00f008061090030ac807c08002bd080036d00ab6d005444d0e4000c0800fad002724803e231a70000a0967dd300000c806e032800001e08003d7080041b00e7450094085431f00003c81ce080c3d100090087861c8b04001a038440004e20dcd4000c3f5f74001008000b5105054800e0800cb50054d0809050aad000963d1f7400360800565004988801c080019909f4208014080033b0b30d880226f0b3400600c2844002631188800100790c8002c143ab00004057f18000208088190005548040088ec03000054807251e580005608023bf0025fc80b4dab3ac0004080023900fbdc8014080760300c9148030080038f3b28ec80a0a73d8400f8080094341f47c82f41d1df4007e,
  0x80e70d004920800c0800841053268807a0807aed004814809c10bbfc0004094b2fb00000c80e0082d86500005c805208011a700933080080a4260011a080bc770013248012080446500218880060807ef7000274808266817800148da970002208016e100215482cc082438f000524800408045f5006c24801a355b0802042b7c300148080015d04a82082b40844ce90002088016100001d3cabe480380800db700601480ac08006490266c480080804df90048dc806a0800139080022301e2a100080801253103f70803406ed18001e76cbfc006e0804243030c708040a7a2700002080158f000ba48012082a3df000748801808018d90026d880824007dc004850e31401fe3a447800cc0803f8b001050800e080c56b007fcc801e0a0b9cd000008800a0937a19000024809e0255580054355f4000601bd000021408020650015d88278083012b0000988094080249b01014080120f2f1c00c208099310019a8805e,
  0x80006508000ad14bdb90030081309f00154880207a8d6800049ba4e00060080cdd30019e0811ccf6848000408021850029a0808c0f91a8002a059adc003608023e3007ef8801e08006ad0064e480280bd84c0092103258006a080aefd0095c4802ac4719000148df32800160807f61008ae4807211269800ba0800a210cc2ac81761f3828001608002dd11d92480e6080864100c2608028080083f06f810805c05e0b800ee080009d5d1ac4822a0a45d250000088162083b3d70000f4814408016f72901f480120803cdd000a2880400800a3d08bae8804a080061f1acf2c8010a516ec001808015410bcf948014026c6c007008bf29f00003c801e08011e710e870801208003fb28e7ec812e08001510815b0805ea91bd401be0ab24801560814cfb00287c804c9916a4007e278208002408125ad0002d080080545c00022080076102676c807a60bb2800b226d2f402e2,
  0x1f6fa0001668fd2400a801d5bc006008000fb080017b0e045500380376240042041410004808000a3080039701696100281519b000080485800022093d61500000c8006080170906ecd0803612f03c00543700bc005408006ad00258c8002092d5000ea08008db03939482760800f5b0027d084500a0fe15000010814a08004e1010b5c8028080121f02a5ac80024c45e8004008434230000a8800208c36d9000064803c091d44f0000148052831d6800240800a8500a7408006087a89700006c80560802e370012e880fa0802681002d3c80320ee7f00058080f583001980800208591a100017c8070081bceb00009c80020cf1b8004c080006b08000b3d91701003c03e058005030e968003a0815fd70008dc801419a9bc000a16c2780018026a7800080853ef900020880a008001510324d880f00805e2100ade8830213a254002a080904f000380802e08005c9448704803e9c86c804f0,
  0x80078b059e9c825208007270736c081080800337040c30801601dcac001e72be680044100007f080009701cf41002a477754003a07321802be1bcb04001820f04c001433563c00640511ec009208361db0005188004080033d1551f08054080668900acc880260805eb700841c83060800dab0099b080dc08044fb0008b8828a2a545c00109b4e3400320803037019fa080760806f7d001764802408003df004e6c801a0812491003bd8800c0800a613043608048021c100004081b7130014b8809608009350796748038052acc004c080023b0086c48036051df80074080358f035fc0804e08000b30425ec802208005656b9e20800608002a12e4ebc802401eabc003208006ad002b888030183fb802100800be90110a8865208091450005c4800eb92e28003c061270002850c2e000060766d40042277650003808000df012520801c080009506193880360803c430630b4806e,
  0x8000b5080014b2455e100e60813d9300134c80360804e4f00099880964b6344000a080b6e3002748802416c5600012610764001e080085902cdc080a20800a8528e7a4810e0c26a0002c7526f800042a3c0000500800bcf22bda081180802b99000d5081140801877193668807402ed60001e0802ed30011448018080011b04712c801e023c3800d0080431f000f1882ae032864011847f5ec02582981f4000c0801345001c5c80800f4324000cb1b494002a080041b617b58806605cfd4002208001fd01282880546904e000960800025080002979fa350048080657d00069c8044079a44002a0830383000068801073ab6800440800443019ae0800408000c108001f705ffe90096081735700213c805c13dcfc00d8080e89300503c81ba08002e337f5308002080061f00731c801e0804bf1002290800a080015b7a0e44805070efc400760803d91008370803e07b6ac002808046d5007cbc8140,
  0x801f49000d34801e0e2b58000c08014bd037480800a08006f100c9b480e6080af570039a0800a280464002a080004f0800053141af900060804d51000c6c80a20801915000c78803cb7ee50000808001c90091a0803a4dce2c00840804bdd00486c800e3773d80046524d84008a0800923914e08801e4da894012c2656d402fabca4e00024080a6c10001688014080009712f070803408000bf0248b88026080028d04584480840802e570018bc8024066604000a08001c9016ba880840800515004fb0800c02737801340aed30005e040af400f80801a2d0126a4829a08010a3044f5080d6080235105c19c803e0800851006118800608015910ca544807608018ad0024f0801e080009d13a964809808735c005a678ef0001c28477800320800377020f0c800c0801d890ed814841808054c5007bb4807445fc1c004606bf28002c08032170121c08022080e7d7002fc4802a080302304e4388024,
  0x570804015c71b7f4004807b30c002a080222b07f7a0801435cd58000a7370dc0018777c540014080189b0009d4804208004eb009b1880100801bf7002c88804e01bb64000ec8075000060801877002d94802e0fdf680008080009d1608088006080cb170028348042080085d00f818806c05e0f00084080119b00b318804208001a356afa480300811237000b9c800a0800851006f30801aa95f3400180412fc001008025930038ac804408e2f40396080042d3733b881da1c4fcc003a175a1000ec05b62802ee0c1e4c90000048034080199901eb7c802a0874a2b0000c0801aca74a400ca080524300043880025e0a5400165077f8000e048fdc002208a0769000048800c08005931078b080180800745006f60803203db8c006478e4b4001e02752800422ef77c009c082bde700047480787fb69c0020080005308000e90b107d033c,
  0xa560000aa130acc0072080003b1b4f88801c080ede30004b08044080cb9f000638801e080062300640c809c12b42c00ba694060000a08001fd014ba48020195c7c004664bfc00008080269b0603b0802aa190cc0088024ef4000e049330002a3850640012d1964800240800ffd00d0f0803608016d3054a6c80100805ddd00162c805a083ddb100057083020cf25c01240d3464021208001151f9dc080d008726ad000060804805d1b0002c08059bd00c388801893dfb8007c080050b20cfd080422edbd4005a080045500ec2880560809c2300cf7c800606fc20004e82ad1c00182fab6c00120807f87000230805a08006cd10875480a80809b9500203c80340818ba700012c807a0802100060219050002201b834007808005fbbcf4cc838a0804b1f017508807836442803d808068b1004728806213c25c001608009890ed678801e,
  0x82fe3f000850801808000a308001250b1b8102760804a8f007b64820a247d80002208018c7040e54805c0811a95000fdc802857ecac000c08001390130a480660423300042391f5c005426f5a400060fddb800a8d28dd8002a08001b700a35c803208017c9023e10827008003b322fff081800805a67002b1080240800d1f0d6258801c0824a2d0003308006080421f0004a4803c08001a3033744802a0800b9b008688808a080771d00051c804a0807195001150800a08136e5000c3c80c801b22c006c080afab001f7c810c16acdc01b20ddfd8003a91ad84002a2d3ff0023c08059450006588022d307040014355d8c00460801f7b03150080d20800ceb04a8ec805408098fb000324804e0801e8900c0a88032080179b056194801e0800f95002eb880400800d81075708818c0389a0005a080065301253481ce02bef0005008005d525f310803c03b668001c0802db5026ac080140890ae1000028810c,
  0xc8e49c002e080d29d0037e08002231dc4002208077350030d880620801d1b012364800a08002cf33600080440ed5a80052098f4c00420800ac10055b0820c55d70800de08006d980613480109ac2fc004ebdedc000381c15f001120801d4100e3c480f6081fbaf000540812287479c0030080553d000d64807e046b20026408be88500002880d008051a10032b880d8080010f29e8188024080472301644080120254dc0006080025708002b3059311008608a4dbf00001c8004080abfd00b2ec80ce080006508000e3057021016c080018d02923880ec138bf000220d433400020d28a8003c058fd0027a1d3c3400d425786c0054081895b000cec80c60412600034063a08000607b1ec001808011c3050574807808002e33b21f480ba0802d4d0009d8803611ec74004a07bcb80034080be070008708030080009d01d61080360800ffd0a1a0c800c08007ed00acec800e,
  0x80d91b000224819608020e700e6b8807e731424027e26666000487aeb70002e66d97400080800935cd06dc802a0255d0004603b394001e0818fb9000438803c0801cf9005eb081ac0688780040080ad65001a888050023b2800280819bb900013881dc080017b08003df03d5b100ba02381c003c3c1f3c00040800b8900cbf48084344f04006679e6d800140933aed000020808e08008cb001d34806e2637580006a2d604000a080026b1c28e880801999d800460821b0f00036c800c08000f114fd0c801e316c0800720809a8b0008c48042080001f6c480080f209a4a403d208092c30033b8823412263000460800b1b1b9a44801831782c00026955f000223976440042080026958a4a8806623d42c000604f35000484093e00084098e44100001880c8081368002a1c36cc00ba8870c00046080001f1f845c805c,
  0x801b410009f0807e46598400ce0801fa503ea588016080bf7b000264808408000c108003970289bd005608e59c3000028803a0ad1cc008c02584c00240e9cbc02222a9f4000700ea720047c235898000a080083f051c84800808090c50002fc80520800c77014be080da08028c109be0c80700802ce302691c804e609750003e080078b14d91c802a0900907000020803c8d84b8005862da68002c100002b311fe0800605b9b4002a032d40001e08012c11b6ea4805a78e7b0005a0d42fc000c08005570087348022cdbe40002a797afc0036080037308b20080262a725c007805ff74001608000e303b478804e26d2c4001208006470d8b58802661a654013053accc00600800cbb046524800602aa20008a08066c500543c8030087251d00003c80140801ec113531c80d201e3200028080b6470096f080840802f090051d8806608039af00702c80bc,
  0x8a16c5000078802a081c26700009c80a208031990466808024080452b00511881200804553011298800e68164c0048080035f2151d4808808001b700a3d480fe0800d3f3416c080a006390000c20801d390029fc813c08002b3187f5c82a6d5a15801b60402540066080071f00798080060809e470068f480561d6c98007c072030007e0f8e5c0008080067f0a7ec480240800c7712d73c8022080026928a4a880080815589001568806c080a673000cb0805e0800107080048101fbcd002027082c001808009a39b78ec80c01447f402340801115001724802e080023316d0a0806865689004b00800bdd16b3d08168080d0990024208030928180006c3571b8001c4ed6500090023b5000240806be10004088006160944000604cd100084080107b46c578800c28779000742771a8005201de44000c08116f3000f6c8036023f40001408024d7004fe88046a643c4001e,
  0x38ea100014092f7801140805a0d00028085d409f20a90000188012080009534b62480141609f4003608063f50068e080460358ec0132080035b006bd08078080003b2dce40813808005770e9b508060080038b119fd0802a08035bf016d648078043b8400143689cc0054084f0eb0000ac801e08002cf1671408030080618b01012080280801bd90473d0801a0412c4001e4eb2a00006178e7c003c0802e3703602c801008003370daa0c80e00801d9f0570a4801e107000001e0803cd1003364800408c1fc003808034bb061f4c80300801c19000b5c80d255794800d2080021d04525c81ec081b149001a4485400800599008dd480ea080062f099a18802862e4e8004408009058359a0803480c3580008082b98b0005788034080587b0243c080060801d35013944802017ab9c00280800bdd00909c800227a1e000762b436400660823d71000828800c031cb000600801ea11a0c70803c,
  0xe5fb8001c0803b2302cfd0806e08004090053b4801e080028701c168804c08060e9002700805a080136d000cb48038080da9f00163c822e08000df280b808030080025732c8a0801c0811ed90003a880180800407004db8800c08027730007e0803603bf34009208005bf028850801c080267b031368804e08004550e4bc48014080ac370006f4802282eed0006c0f019800240802231015e70800c082ddf9000078800c080283d0415808096ca7d240014d2945400300806a7b0099348030080016104cb04807209ca12500000880a0b315e8012208022b7003bd4803491c764003c0892d3500005483789d583401860805afb0085c88092081eb7d000a34815a08042530007508074080078d02c49880048449200006026fac004408e829500002c80700481d4005a080112d035598802008052c7008ca8807e095a36d00001c805a161128004008001e7008538800c08026ef0344708038080074b01f040803c943658007c,
  0x831bf1000054809e15c5900034080214f0028088036a6407c002008007c93868b4807207d0d80076080040f84291c801e080023b080038f0234f1000c02b2a8000608049ab009d44801e08002ef0130b0800808003290068c08052080159b11eb6c801e0800d8d19bae080120803daf0033e48018080170f000aa4807e182fd002a808002bd8bad40836a096e65f00000c801a04f078002a0318bc0004081561f00174c806e08ba80004c0803d7500070880a8171cd8015008011d100793880b01540780004080f773001cb0804e100d64003001e5dc0008047e04001e096f58005409b9d13000020801002028000d2080221b024b04803e08190bb0000a0800a0564b4000e080280d001df0804008057c5000b108056080099b28e0a4817208004b11018e080081651100124080ac57001578803808013df001b08812c164e00036608012310019dc807649c188005a0af0bc0056,
  0x8002a5008fd4802a08000c51d4c10800c0ecbe80028a162080026085b9810001c4807e0801f5116c0c0802a924c94002208007270081a880620c744401f20805d5b000500803c08001a3080028300ea8900165a0c54006e488a8001060800d552bc11c803c7ff884004e080049d046ce0802066b4e00082080161b05040c802c08a734005a047470001e0803899008ddc80aeb58148000c0800bc32f30e080b80807e2b00021081f4111b4802d6080538f00fb3c801c08000c10db7ec800659a4f8005c1342a000220808f5300438c801a0800d8500c7d880700dd4d8001e0803f3b0116048012092298001208001a500a0748018106d7c0012080ed41000690800e08004690eb1848004081bf290005ac8072080797300f0188006080155f018b4c800608010a30023d08006080012504f704803c08000ef71b8e4806208005db5a03c88498416528001824d8980024250be0000a,
  0x3a6f80042080a8b500246c806201fa3000660804ee9003c2c80304e87a40010029a84005608008db02166880040800cb3001530801808004c16c7740807a08075b5004174802e08000432580f0808c08000df405d5880ae070154068a02eef800060806b23000e0c80040810e7f000cb4801ed41f78002412627000362b797c006e1143280052080519700120c800e0803bd1000ff880640bbe00003c934188005a64865400629b1a100006024c7c001808033ad00047c804808794400460256f80024080fb0f000c30807235d8f40012049c3800620e162c002a2337700010080715900021080481915e0000c0804e19010b788140081aebd00009881c0080aa5d001f68808a080032900dc2c815e0c8e18016c0801b230017a0824036cba0009c0804d33000858806c08d57001e008099bf002550801a166e04000c,
  0x2cdf4001c0809b2f003b1c80480d971c0072080044f011e50808675fa64000a0800223069c908008118d20005eb63b74003c083b1130002f480743e1a8400ae080963d00dc58805e0805f33000d2c8110080939700026c8052080092f002a78802a08001b7015e3484d4080011b01674c814408002f5036c84804e0818ebf00091880661705740050bac824001c080098f0022bc802008012291a80dc800a080296f000b10800e2bf7bc0016058bd8001408009f737c4e080ae0a80f4001e0800f47003338803008026cb0cea28802a084e2ed0002d4807601f308003c0800269006e70803e080003b167fb4801288b19000962849a4003c08646f300009481140816b4900010c80a60b572802e809c4e19000018805c06a130006c27da9800f0d42be801f6080017b00c42c80ea0975d8009c0800959237a808014080018d020b48804608037030186b4806208012970026788028,
  0x804b4302671880ae0802c7700a95c80b60819d590016d08046092acc00800801ba7000eb48018080015102014c804ca5636c001a04a33804b606e564002208113ab00037880785ff7d800060851ded00003c802008003130211fc803a0800c730061f8805c020bd0009408008ef032e3880360800b1102ebfc802608047bf0012d0810c18c79800a20804ed700060c81ca08000c70fb720809008006ad0a9fc0801008019c70079e0801e08007f7670854800208000d30800107019ba1009c01c238009a0806b95002d84800c0805b19000f54800e08000b3017740800c024d880072d4651c004008001074c1c3480f0080cb03003a44810a0c44b0018c989c48004008035a1030888802408000a70d485083ba13515c0062074278004e8a9e2c00302ec9240066753050008e023574025a0809e81008620804e0802735009104802a07c0700004089736d00001880540801b4f008b808002,
  0x80035584aa04800c08001bb66a5e4805008000ad080025f056235003a97012800240800089029d30809008038e1000b708068317d80003a085742d000294803e08356710001d080242aa6280040080539f000a38801e080013305a36c8006080001f13458080b414c4d8000e081810d001b5c806008063b300ef848052080098f183cd880a4a64fb0029414c498006a08000490afbcc804e080006508003a9053f590020100fb8002a8190a400641dcc7c003008027550583a4800c0a002c002a2fd33000ba11d29402ba0802b690015c882b20802581096be48004026a3c008422623c001a080ecdd000500801608565790002c4802408038e30285cc8002140668001c08000c5080035b0146d1000c0800049786f18803c3834c0004aafd4c4006c1fee0c00e2081d1fb0016b0802a0338c400140826c53000424800a080004708000951c98014018080023b06c51080183dd9a00098080029303e710816c,
  0x7147680224080163d047fc0824a13152c0006061320000809ea10002e0805b49023e8c8042200430003008008c39178b0803c08003e50098b880200800101021ff8800a0801541080364801a08352610005f0802208790b700008481ee080134907ddd080b8137dc00020236500000a095965500000c804a706f28038a080433700b044801806e35400ac080f265005eec809608000534780b0803c7018680044080161500c7f0800c1ccd980162022acc00960b0fa80040080018d07ebe8803674f04c0008080680900d44480460bf40000681937b0001c53dcd8009c66bc40004a4bc0ec00c60804b650154a081440801ab9163d68800a080167500a914801e7ea96800060800713002094800c085980f0000848066080016108003f5020269003008038570005b88078031db8002a08015b50045b48042080703300a230848808002a108002bd016b2101a408000c1027da8803a,
  0xc26d48000e0812d0d0012ec801e0801cc9039ec0808808001cd34c0b0800e33536c004cc6672c000e080139d000ce0801e087a21900010c803021b534001646474800140880d0001c081a65f00013880781412880024080011907770080b615b06c002a08010c903004080c0080531500034080041e2cb80048080de7d000bb880c802df2800ee039b7c020c087888d000044814208098bf00dda081e80818e7100013082880a3840003008b076d000020803408000bf059f88801ed8ac5c0050080b6b1000fdc805e084ad3b000120800807cdf000640476b80030080011908002cf0518890014080100300d48080a0080a58b007440808401fb18003c0809400030080010700fd208044021ce800f04301c8000c5aece0003407baf80012042324007808002bd008fac802c080da1d000ecc802803111c000608018e5005910804a080330700572c800a,
  0x80154900a578801e08016ed0a9f74803608116c30044d0800e6371ec0042a535500010087c30003e34e7e4001608001bb2ada8880fe08030b902f62481e608e1e9b00002084921a3144012003b3140028019f740020abd5d400420802ea5000b68807801ba5800180ae1d8009a080118d24ab84807a34dd20001608020e305baac8006080023b08d58880240269a000061344e4005a080002f08002d71b792100440275a80034206610001e08018f50077c4801802d45c00540800985006984805c5e7a04000a08002595eecf0802aa79d3c0096080599f002d90810e29f4840042084b94f000330800e0801feb000a24803a0311a00104080120d001bf8808a0643f4005e080039700ee38818e0257240202c25878001a0802dc5000a64801c0800053080060704ba75001a086e08300017880c6080933d0018d4813603d170008008024190cd2d080dc,
  0x8034570492dc801208008dd026b00807e5917cc0024220de4001c0801f9900395480207405f400700252540026080d96d00296887060800a6383a294801816c47c033e08044ab00d220800a24b28c002608002cf007d00801c0adfb80006b3b7c400080802a2f000a4c803402a90c00060839e930002588044073f9000240801ecb007d08804c08006070674d08008032740002a032c440018080016f169aec803608000e908003ad017ab100160765fc006c034c8c000208000e55fba18800a02259c003c02ec5c0260299504004032e79402640805d050014ac851c080433300147c80300800529080059f00927d00080efa1c0036081f8910001a0807057b04000240807dad000ca8800203fc94001c0806c6700c684803e0800d69021c40806049af8000180845b9f000070807e08145df0001348004061ac4003819b09400060800137c902b0804c,
  0x78d3c0078037d9c00ae67f88002c48c7b4801bc46c78001a808078bf00399080aa136b4c001608024a100069080260805d6500424c8004081314d003d5c81d408008a500542480ae3ff3a800062e962c003684e3a000360807bb301058480ba0c33000014055dd8007e08102ad003e6c801c0faee40024225744006e4f01800042054d94002203c79800060f6fcc00026efa08003c251450006004a9f00136080232f0086ac80ea0807e29004b9082d80805ebb00a280820808000c108002b306ff9100500800977005f5080122ae3d400180803bf5065c54803c0800aed00f5fc803c066464002483522c002208000590800427035a0100500800d4f00e2a0802e50b77c000e080aa71000b4880e83a4bf8007838d5280024b2c6e0002c0800b93003a1880be0a0e7f900000c8024080dbcb002cc4802677bd38002a,
  0x80055703578c810808ace17000034801809b20c0046534b88005a0e7b04002a08007e120bb608032080328d000a6480346758c4003008003712211cc802a08104090001208062085cdc00160800de7027cf0802408002bd00b2688042080472300039c802c08002a10818a480181ab75c009c2cf5dc0066080434f0103d88016080b5af000a5c802401b4d4002a38b350004401ad98002241f6340024098f7ed00000c812805e24402f8139af404c206ff48009c210180000e08021a105274480160805fa10003d8808a2f022c001a080312102929080244240d8006c9eb850000a080044f0b03348098482adc00100800259239e5c80180800a21007254801a08002772f39d8804ead26fc00460a7be000320878e6b00007c80700815eef001dc4801408011fb02cd1c80c00800fd902e99c803ac0af80001269a3ec007e7f4fa0004a,
  0x800ffb3b6d248062161108001e01e6d40028025074001a0c1e380130082b3d500010880080800925b2356880486e1a88001c4f722000c00808243005b208038075e3000161994ac0014037ba401f651a11001829c3cd4016008047c3024d748168084b3b500003c8012080092f001d28802008002bd0c131881060801511000ffc807416363c03940bdbf400320803e6300b578804e08003d700496c802408634910000d480160805999001608806c08008bd002190800e080042506c8ec800c026eac000a08003fd00f40880181057c8005c0800071080031d0ef421000c080033700f418803c080026b080038f00bbf100240802f27005918805421fda0003408043af0014e8808c0ea76000a008bb60004e19de5c003e080283f0d1db88030d84bc800780811f05000328804656d2c4005a02ff88006e080a4630001b4836408f2b8500003c80f81e94540318,
  0x12cfe80082042354000803190c00160fee38004e9cc71400e608069b501397080a807b4a00034bb2588000c65442000480800ddb11c910803c02980800680801c0900a79880162adc44002c0800d3f04fe14801209e56000240301b800280ecd78005608009fd004b2c8018080089b002584800404695c00260814515003368803402a39001a60311e4003008009d9157e2c81b008015cd004dd4838208015050915608084058848002c040b4000600831b3b00008080240801aab00138880a8080653900140880960800bb705129c802a08000b5120ae880040281a00006d6aa9c00120c9b700054145c98008a08001e700d0d4809808009050f2f24844803cedc0018080d88f000234802408008c310503c80e0058834004808004d50da5f480dc09e1df300000c80c824928c01d2080016f3b2e008050080095f05c4e08022,
  0x804c0d000a688044080103d0b6cb0803a08000610703ec802a080039700e08880b40808eab001a40801e7c40ac00506a877c001e081c9f7000e3880360801e170b1a2480b8088a0b3000054800208048190113788016080a11b001fbc80067cd310004208273b90001148006080035b07a58080c00800d3f002a00805ab76abc004208063f50033a880322c5a3c000608015b50098c880729a963c001008004812214b4805403f74400140803bb701ab4c8250082bfd500012c805c0800f170d6304822c0fb1240084080060d01bb34815e08004e100d9d080ee08015970071f4809c080001f2cd6cc80060802a89004290800c080089b0068e880560801a51234a64801810ae6c003408006f105c9c48080080102b11503480700807fc30019ec80ae08083a7008628801a29e0ac001025a27400a40850bcf0000bc80cc04ae54003c0802d8900190c806001ad44010801fe2c00ea0800ffb043ec883b2080006d02e68c8266,
  0x30ff2c002a6316900046080027711790c80a8080f5b7000c8481c808021b507656c81500801bc504077c80260cd088005e3df674029a5b144801e608033eb080f04800e55d9e0001808040db0191f0804e0800989081b8c800408001a30800445026f1d006208020270096b8802e75c30c01581bb0740046080224b001a708002080146f00269c801e059d10002e23f2bc00442ac5d4001e0800b9307c030800a08039bf011cdc80c0080001708001b10e59d500e008166c100079c80f00978bc01bcb14e7c009c08167cb000c2c802e080009d250cb0810e08028ed024b9480500804a8900049c835a08006f70166a0802e0aa0c40042392c40002a13224c0014911404002806a59c004208001b106cd5080180800af3347dc08032080217d00078480460800b8939d1d080062c241c00600800aab0d41248036080045d84bc588036b0d2c400268e1f2000300392000004,
  0x8009d9152de4803c08006d90a7c64804202983800c674a024000208009c700a2f880340811c71002a608008080d74d004d30805e0801cf9006e94801e0801b59000ee880260818de7000554803a09ad58002c149c80001008005fb47c16080182f0cd000060800409008cdc80a2080050b08005d10051610060080417b0293a080380808335016e70825c281868000e080121f03251c805808015b5000d5c80020801e4d00d088801c0885d150000f082d008014a1000c30804e082e8af00057c80200800397009fec808409b1ec0016712bc00054047598003213272400180810f33000b0c802a08d922f000070815a080013718a9d4824208005b31a7758813044aa3800840800a8b3147308042080591700684c8008080393d004c94805424641c00166d59a80014080022d08002e300b481007c05722800140807bfd0157a080160809ff50078b48014b5becc007208000b508000bf5f4969001c080370300327080c8c0e560007e,
  0x800dfd002dbc8066082589d000c088070080464502d7c8806e08024670006348012080dcbd00039880ac0804600026d84424000c75d124006c5e70540048485014001608071f5000a088024d56f600012080230300081c800208011050a0d48801c080028701290080b00768200018080804b011750807e274dec00f008095b90001c480780809d010069ec800a0800aa90073b08012d0935c001208004ff009d08801ec3c15c008402de6400080810b130000dc83541ea19c0082080042d0c70c8800c080694300705080061bf864001e08013af2de9e8800e02095c004e08001eb080025108aa91002808039250202e08048080015b750db080061f0b6c00120801a6903f12080ea67ae8c000809b6a4000a66cb2800d4080037108003d700778100ac091b2ef00001880121d4b7c00780800c0b054d74803c150e34003008010fd054114801208470bf0001f8802a080010db9553c8018,
  0x60dad000240849675000078800208029f3017434800a08078ad001050803c08001070800469046ea900061da30c0036040e000084080039700cfd8804208021dd00099c81681112dc01920220800032168c2c0016080013d31c9b0801a080268100503c80165fc8b000980845efb000260801c028428001a080155f0537c48024083c52f0000ec82b809220a700001482762df5f000760800cb300321c802408000c70f398480680239d400be05f8b0006811e100000c0762e8000a1b890400c21a1d300052081ffab0000b48026087da0007e021eec00220801319030960800e08007b51058fc801617e458022e08085a30056c4801408f298f00004c806406060c001e113d9000200800a1f2905f0801208016af00d3dc80520800b0301ffc8801a080335b01be2c819c01cadc0488024f6400580da6c40086080079d0800949001f710022039a2c0014,
  0xff1e80006080518f0083a4800a08109f7002aa880180800853008b98806c08003f5153de080420879657000114801a22b17801786b05080384aec9f0017c0743d800dc0800ce3004ec080300836689000060801a081116d0000d4800a08001eb08002ef016ed9001408017b900eff0800a1b71f400c608018670072f0801a0801d53131cd480102c3664007804a4e4001e081d49b0003f080540805e31000738800208e6eeb00006480661019c8002408007d3003a30804213b8e4004097ef8400ec281624047a08005ab00dac08052087f0c000608d71a1000030803808058270024208114367a6801f8081dbfd00176880e42dbe400024086672700021880161230540012399fa8001e0b1384000c082ccbf0000b480d408017e900424c801604c8000042080276b00111c803c06edfc003cd054440012aee2080006080141b00162c8026031a500160,
  0x814477000a5c806e7263e0001808769270000708028bb146003e608000e90256ac82500875c61000084802a08000970350a080ce0807b71004dbc81e00db1b400301d254c002812c054000e027a7800241fbb50002a317b1c01b003da24000c066344000a02889000065158ec0012645ea00014dc6118006093bcd8002208113ad00051c8018080003d041ae4800c08014e307f68c801408005ab0033d48168068054009a08018d70032408072036fb4003e4f2e60000a08029230356f485b202fbf800c6080001f0800095377c4d00262d62f0006a0705fc000e2882e00072022d8c00486b8534001c0801e1700843c808a0802ecd005fa0803031c500000c2efc9800540826cdd000240801a340a6c002a080a87d009aa8804202ec1c019e0809b3500071882b872bdf8003c0800377073bb08024,
  0x2b11c00560800287030e088018bedd280058082f10d0000a88690080e0b90005e881aa16866c00ba0825a2d000120800e08000e908001154a5d15001e1c632800280af5d800021552ac002ac70c6000708ce2c000f010b960000608005290f1914804a080023300c640800608001252e732c8012080538f035330800a03acec002c1bbddc006408002d7a84dac8014028c4c000c2d541c00b2040db80032020c3c026451b0a4006a03973801400c22b8015c05860001c201deb4010e08122390003a08222098aa40004d153d4003e08083ed000758800a08196370000b4803e18086800169e87c400360800be958b1b08014084bda90000f8802a04757c000a0800821063ba080540800445989ad880060800e71013ac4802ab07198002408010af00d1d0805a0800fa30faefc800608002410263d080780891c910001208072,
  0x69f278007875b2d8001039bef80020083bac700009880ee6e922c001208d34db0000188014055400092e080b9890010bc801427b74c00060800b890d98d0802e08024f50168b4801208015c1002130803608015290c170480080800a21771ba48016b233f800382fd1280042082122f0002b480b414939c0006080085f0028a0805a4fe73c00161cdd00002a0800925018d74800608000ad0187e080020c7384006408472e7000204804e028fc80086038adc0202080008b38c0b88534082737f0003c0824c08124450006d88002081205b0000dc800a080010708001d30861f10026087304004c0800b1b1289c4800e080069d4c43b08052080013302e3ec80180853b3900014480504e87bc000a08030e50008b8801a4377f4002a0802a9d001c0080100800fa717aba08056080904f0061c48036a9c44800a603522c002c08038350022648016080b15b0027d8803e03e6cc0034,
  0x8005f3008c10822a153974053ea1dcc0000808000bf030af0803a08051a30004ec807a080003508000b3328b990012050d5c003429f73c00a2997b48006c08020ed038460801a08013370026148036082277d000880801e965efc009c01a56c0006080035b16bb008024040df8000a08026c3005ba4800201a42000481ac2d0000614300c008a0800883001c3080420806e7b01cccc80040ed72c00480800ac100b7fc80301df78400020800469013d30808a08000c506d94c802e08020fb00180084fe0bf45402ba328ed0000a13a7cc0026080467b004d90803c0801181102698800c08005273e49a0805408026530015e880a63dcaac00da08239d70001a8807e080a5a70003bc80100567840014071624001c051e9400140a13a4000a0800fd3000fc0806809f8859000010801c081779d000258800c0808d7100c060804e0c3d5c00360803cd1005e988050,
  0x801c8d01972c805e0801d9f004d70802ad611cc000c0c63b40002021320004c08005812af19880201643c8003c78f6b00006433054007087927c003e0801fd300db58803c08ed115000010808a080002f2160ecc004b6469c00082820c4004c03d104000c08133e70021fc800208015f7147f7080300800c950068b08078080008908000ad049ac100720ef824004e080022d01d6c080060d147402680809e8700de9c84be0803857001c78800c278990003c05e2b8000c080594d0199408088090270003e0808f53000794800a0800269080ca0804a03469c00600818365000f6481b61ec8200016078b04001ed0252800120b4714001417eb04001e276310003408000fb019668804aa5e74c001cb59284004804ece4004408062db0006ac803a082c7710000f08048087d7250000608026c6bf9c003c0800647030f5c8166,
  0x837e310007d0803a61f7dc007e080028101a0a08032038b4c0022080908b000a38801e080011b0f7e0c80020801619006b08803c080004308000c13c0c8100660800595002854801607312801b20803ec900603481c60800313011da880842bacd001e80d60c0000608001bb04241c84b4095f7d500000c803008008150057e48008b0f08c0052080095908c5c8805c0819b2f0012808010080187d05efe080200e8120000a08408470001a4806e08008f528ca30800408eea800320a79ec007603a8d80024080dc9f000f3080ae32ce5c021809eddc0016080952d002418801e07cb3c0008080280300b4d4800608002c5296680802e08ca53100003c806808053f301361c804c0853f1700003c80440802fe7000cac801008000e303e22c801a080037300ffa080640243d800cc08001cf010c80808a867f3c0026c0076006c406ae18007a080b63900019480d208000c5024d00801008000ef080020b0d61a1004a,
  0x1545e400c602113800200800cb50804e8806608670df000074804c086832f00003c8020048944005808012410090248014080009701bf1c802ab4f608001c0800761060810804e03dd7c00a40800af17111e48094080e46d0001a482160896f6b000018837a08001c902710c805e080831b0013f8801a98d65c01a26467d001dc0800b7b004e08802e02a38400260800c0700abd080a8080d3eb002f80802893fd500014080048b89fbe8802a06625400061235a80028080041b007638802471ded0005a081b4190001ec800808009711395648028080062300825c801e0c84c0002a0800c2f00261c80fe0266f0005419082800780800a85002e28878cc1edc0003a03501c00d2082e4800240d9fe00014030e68002408032c905ef90802e08004071713e4806c08709c000e080006d08000ef35f121000a0a0b3ff00000c803c080460104dfc4802aaaa9c00038,
  0x81be15000150800657a1340014081012f0024f48052365d4801380aaaa800c8080138b09c368814808e6d4100001880d805c65800560801c81059c74815a087258005008001f38b21a88048270e180028080107302713880d80812cdf002448807e08001f701e39c800e0800fbb3ffcb080360806703000e54802a08002ab2b30f0805e08008dd03d47c803e080dcd300386880a20873d6f00010c809608010f1001208804c5be5100048080006b11f1c080fe2b77ac0088033cfc003e0e27a800a00803707004ff88128080007f08000a3020529001008002bd01813880260834b2b0000448010038e5c002c19a8f400069545c801c63da19c007e0800599067cb080020800d0f08cdac8058099daeb00000c80b0080174105c69c825e040f60016008003058467e080a2085511100015c808c0801a51004d9c81a80b27f4005065cb84007813867c000411e41c00020800869002d58803a,
  0x804c4b036430803c58b2a800400808ba30005b880da08014712066ec80160934e51000018800c9438c000902d89a0000c082112b00043880da05d52c005a06a5a0002e080277f002f34801a08007c9025df08058080002b182160800c082d4c7000078814a1391c4013e20b398001a08024d9075d9c80302dcd6c0082b79de00152080c39d0037b4810e08001750626608234080ad0500653881a80802fcf0026b8804808005cb01984880320800167015acc801e0dcd4800160801d530060b4810a080410b000d78806a08068630006e480186a9b9c00e027754400ee3630a8001e080058f09c6e4802c0301e4001c080014b3b39ac80563675a0007c080134932c8f880140fad80006a08007db0126fc80180801b6500f984803227fe78006408000fb08007130135f10008080004908000a7162ec100700715e0009808003fd024910805401bea8029a0808af10002cc82560ddb68000c,
  0x97688100001481440364540018080033d027bfc800402b404001a,
]

theorem S0 : RSFrame.seg 52999997000000 52999997997974 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510451550514515550115514115514414555555515555514514555514551414555504515555554555554514555504554554515155555514555555555550555554515155555555555555555555555555554555554555555555555555555455555555555555554555554515555555555515555555455555550555555555555555555555555555555555555551555555555555555555551555555555555551555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999996991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52999997000000 52999998000000 52999997997974 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510451550514515550115514115514414555555515555514514555514551414555504515555554555554514555504554554515155555514555555555550555554515155555555555555555555555555554555554555555555555555555455555555555555554555554515555555555515555555455555550555555555555555555555555555555555555551555555555555555555551555555555555551555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999997 * 1000000 ≤ n → n < 52999998 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999997000000 52999996991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999997 <= b) (hhi : b < 52999998) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999997 52999998 RSData.cov b hb hlo hhi
