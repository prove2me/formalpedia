-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999873
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:45.482646+00:00
-- url     : https://prove2.me/submissions/b9ef3868-0834-417d-9055-fd4a74a0a535

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999873. Every even n in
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
  0x80312700db3c803213690000282c2530005403ef8800140802ae30035e0802a8903fc0004cd0b240036084b49f0001388006080035fa154f4809298b20800062b078c000408278b3000114804401be9c001c6c96fc006201d9f000540800ad90021f8801c080006708002510c9db1002606a6dc00820801ead0038a0808c080e4cd0033f8801e0800665014bb4809a023dd800b0cd5808087aa77c6c004a029b10001e081fd8700010c8006080abfd0005a8802e8ee68400320801e010012c88006080689f0097f480348a4164001e01dd18001e080aee300840c8038080aa71000554801e08059f5000830805208011d10012848048380f4c000c0800773159d748044b46124001ed744000034081bc910001988030080066511bd58801a0809e47001594801616dd48007a0ac36c000c2481ec000a36e1a800a40811dad000ad095fc,
  0x8006bb015200800c1f6988000a08029a100867c80320806e1501361080b22772cc01a00807e73000c8c80840801fb503cdac8028619f2c004a2630200012080163d038cb4804c045a140074080443f002b0480040821cbb00006c805a0800fe9047280802408007510035b88008062d98001608003b904acc480125cecc8002a2cb1ac002c080251900439c800a6a1ad8002a6e8b2400681000049528b44805a0801229005fc0814e037be40458080244d025b5c82bc0803ea1001dc480e408501400200803aeb02a38c80301fecc4006636a9e8001cd89450003802b2e0004e35b48c0010080085f00c0cc807e1055580012026a9c000c035f64000808910f100007c801c08052190105548002185360003008002f90e420080280804133000a508018048d8000140800b47003d8881c8080ece7000e3880fa842c040144586d0405f4,
  0x4683a800502a83a8007e08323d70000a4801c0800e27009324803c14def4002a087af80006080302304895480080ee3ac00180801499005e3c805808001c10173f481b8080181300689c807008148a900011480560800e1d04ef8080060223540100080041b42131481200800e0900a4ac806065d3b40242080eb01003df082684357e000420801c1304cd04803208001390e29888010b9e4e8000e0800bcf234a64802444a8cc0076134388003602792400742fbccc00040802ff5089fac80a2080321d019ff88062661f54010c39849c002008a1afb0000ec802a08054370009e880cc080128f000fe0849608000c11b60548164080d97300020c802808108a7002664801e0801db3006c60803c080051b00d338802408000a30800151496da1000e0807e9d0008a480061d6d38005808000e50cde48800201d71c00040861a6f000234801a080375d006a8880541b51e0004208011ab01d1c4804e,
  0x8045ad04aa8c80f60488b0001c5250d8000692091c000c046d34006c080006b04f58483e0080238f0006a480f02074ac007c0800985008bbc808608037f10052488042032f0c00120801d3f000970806067e3d0001608005cb0032648084080abc10006fc802a080062f00e6e880440875b17000040804e022f2401425d80a00042169b9c000c2e278c0036080051701b768803223bc9400b80898d406b40f5904002408000354424c48030080cf610003e48014522fdc0016522420005c357928001c08001a322c9508020d0d2100010024870000e080bd9b00046c802808018c722d49c803208020c30011c080300b04a000f40a83d8001408164930002f08054081110b0024e8800c2a5b70000a2ef55401e009a86c008c0800fd301516c82b2022c40006c26459801180800611004a28815e01c1a40172,
  0x675d000cc022388002808003c7025f38810e0802ac5022b54802a0b1be800440800af30095308066085774b000334804608001c112af9880bc8c20400016080010f044d54802c08001d303572c8040541be4002a13c068008a08306b3000114801e08007bb05f1d8802a1e2db4006e0f4588009a096a740008074294001c12e4cc004e046cb0003c080044589dfd88002080121d002ddc8148080026925ee94802c02e45c033c3334ac01b61f38b8002213df04008a0801849000a5080180802209002280800608000d308001b701e1a5000e021aa8003a080094f007efc8074081199900020c808ea04e20006c048f4802a20800aab373b4481200800125080090701061d00a253fcc0005808000bf3ec01080124513a40018185c9400240a3614007808040db0034ec800c087b0400180b346c00500ea05c006a08000c70133f88026,
  0x95578006a06753c001a1806a00048080e585000350806a3e237401403834f40232424488017016635800c40800821006c908032087992500019c8018b790a40034086497f0000b4801e080359b00052880300277c800020800f5b00e45c80b4080b263000f14800a08105e90009d880b408000710800151235d710086080429701d444822c518a9c002a088848000c08000470384608018045bd0000e914edc00960226d8003020ec480022161904001a0d2730000c08000e908002dd0393e901f60800c7311301c811c081caf900046c8052d61370002602e9840042096e125000020805808002b300e490806c08001cd09b0288086080ced70012ec8010064014001201edc8000c080d2fb002670808403bf280006080152b00180c806e0859b090001c0813013a5e001d6080006b095e6483ea08011690158e080283eac30004208001bb080028d02a60d000e,
  0x89d439000070800a080733d000e648012080c109007578808008007eb004ad8801c0814b850003008066203f6400320809b8d00023080486fbcc0002e08001d34dbe9c8086bd4c58033c080445102a760801c20e00800020801b47145924803021cff4000a0800d8b13b5d0800e0a6e0400ac1dfae4006206432800340839fc5000210808a0803a0300096c80aab13b38001c09d530002a08001990a97c4803e080037700cce080941f84c80006082ab450006b480600808c2700458480080805123002e84840e0803103000c8080a202a16c003c83f4d40006080518f01a188800a05edc40006865728001e091614000e080050300fa40804c04fff800360800059080011904902d003601ee7000960212ac002408098290087cc80b6080023b0318d080300474b0004c06256800180800101a8b1d8838a052dac00500803ed70121cc802e08000430800059112d590008,
  0x20b7c0010e023b6404b008529f70001b4832a082a24b0000708028120f60001e080161514a51c80123ee2c000440800ae700c938800c911c20000a088305f0000b480140800503010054805808038a70051248038080460900302c802818150c003824c3040036813cb800609c66e8000a08173d500047480121e86a00072080290505fa84803c7bdd64003c082bc0d00009c8030080236b000654801e2f2dd000268da9cc0004080068302703c8006084ac5700003080540801367004458801208013d900989480180806f1f0013bc803c0841423000444807e0800097080017b04f92100900816ff90000c08006041c94003008002a100da7c8018846f6c005c08747c00c4080266f07236c81f22b2600002c080028720eb38805208006a12c26ec80388d467c00300d388c00047b75cc00aa0800653003208800c12bb40002e08002dd102e9482640800dd3699f6c8296,
  0x800649060b6c800c0800425006494801c029f7c0018080421f008d6c8072080476f000330801808000b30bdea08008c62d700004080020901723880068f613c001e048e4000c2080025908003fd01213d0024081316300404c803a05cb80003889fbf00024080240b0052a8800c08c470001c080760f017a48800808066b9005878801e461a5c0066082c7d90000a080de080b1310001fc807e11963806cc0806809008090804610f9a4006e074b880048156d7800280263b800440575c0000c0d6718005e0800d130011ac80141dc56c0012080832d012b208088080159700def080020850d770000648052080017b013fc880120a5e4c000e08006ad11cd888042080e17100035c80be080023b66e7488026080057701d96c80180baa4c00160804bf700f4808018082ffd1000090801a3068a4005e08372250002a080060804f75008574810e080549d005268804e507234006e,
  0x8004bdb2d03880420b9f8c006c05301400d6654330001e05fdcc0140ae59a4008a23a28000220981de900000c808c04bf2c00c608009a3001eb8804223e61c00160800959003c78800e4f6bdc00040802e0d015984804a14dd3000289658e0006609528c012c044c7c033208159010009c880d2081f69d000094819608039e50089b880180800fe9002fe88042080322900405c806608012b5021d6881e208512690000448016bb2198005401eed0001808000e90f1bc0800296ff4c007e0818875000140801e02236c005a08028bd00cdf080280800305724200800c037db8005c339590002e01e3fc00500f664400900cd90400360802065004898802e425364002608004ff05ce0080a00802dd3000e408050080005908000df08e061044e791ff4009e124438015a3d275c027c08012231dbb248056088dd69000050801e,
  0x80103f00a8608008303790001c04e31800680801a0300bcf88046a906bc00180aebf401fa08135f5001b68805408001b1164b908060059b7000d237e8ec003a89191800560800a930070dc800a080010d00ece8800e09a7b2d00001c800a42f94800060c4ee4000e080da7100110080ba08008f902659c81c6ca2c0000383d5710025c08000a70a2618818c4578c000f04d8b600024472a28001a411cd402082bb36c003c08009350cd1f4801e03cd20005008000bf044c0080b40d838800640811117001950800208017e90a48dc801e080244d013f90800c08071f5000358801e06fe54001810cf4c01320800e570038a8801208089ef00b594808e53cf58013216164c01ce45dc68003e02ddc4000608020890012208048080049d00a2b0806a081762f000c0c800e09f76000240c7be80006126694005a,
  0x42be180016080044500aaac80020813fed0000e88006162c7c00a23835e80058027858003208002f92f1674826a0882397000040802808008c3699ff0807a080ef4500071c855e031940017a0817d4d00185c803a08019fd05c6e880260f2e34000601aa80000433c4c8003c0800dc919ec0080180806d3f0004508020080a41d005ef08006086d1c00520806e89000de0800207883c006008006fd0abcd4801c084be230002dc8018082d62900039c8048081387d0035c4804e0800a1fdb92e880a80801273058f9880ea08000ad143ae4808c12b21c000408001df015174802403dc14001a4bc2d800406403c801a0168898018001e7480022080031d03a9a4803606856800e408012c116a850812e08184df000214802803b3dc005a08e55cd0000308042080060d00342c801e67f650015808000711d854082b0080004f33f72080f22f9704001208acc8007c,
  0x80127d00eed080ba05fdd4019808001b100b4bc80105ce7dc001a08956e3000028801e08007d30063ec8018096ebc00b408007eb0a49a4801c080205f0ca44c802617cb4000040801e4f0c1e1880120801253001314806c0c4fa4001e37de80001e07209c008a08096a1001410806008001e70291908030541b3000261bc8bc005e08002a50678d88074080013702d460805201f50c00620800c2501ca48805208000e90b5f14808408037f7004c448042177e88002c063c5000f6080397d02bfac8064047cac023408050b70004a480720802867031c5080544f2b28012c08c09a7000030842e1d18cc000c0322b40006027650005a0911b0900001480480800ac1004d5480420822a050000e8800a02fbec00de080121d3e7fd880080800e5d131c688124286a40001e73be6400120800097094da0802008058f1015d6080160812be30000fc801a080006d070040800c,
  0x8073c10009ec807031122c00960207f0006208009ef01912c80d6027300000608005b301aacc80720801ab1000930822e080028108005cf01148500380800a3d7db564806408299270002f4802a0803df3013e4880020803cdf008bf48012028000000a0802ba50585fc838c33260c02dc0825c4300017c809402c424000e35b288004808002a10bbc18802e099ffc00ae080247f001d7080060801c5505afb4800808005ad009fac8006080dc6f0007488054080010f0416c0819008002dd06d62081d00d1800002808009fd001a10808008065570011308016080015d0280ec80e404b834000e0804ffd028a60807608001c908003ad00ab3d0008080010d016c24805ea06548007405aa0000b206266400920ca048004c0803d9d0367e0806c08000c70c20b880020235b400405d41dc00385102d4004808064390075ac8048080006d1e0f4c8090080ad5f00168481500800371020f0c80a60801bbf0073c883ec,
  0x800ce31e3b7c800c08010c100198c8048082860f00039c8020073184003608033a105e1808070080001d08005510943e10026081490f000164808208054910025508038080154104c8e081ae08006fb22647c801a86e39000401861b000180800da30436e0800c0845845000078812c211dd000320934f3500001480d6080254b004b6080501ee68000040b20f80056080080f004bbc808a080550d0004a8807e131e1c00040362c4009204223001a808001750258c083ae3b2c2c00a808009ad01313480320803f91001030807e03982c00ea4cb1a000821a80a4001442145c00120802b3300e47080640800a85037ed88048100003d114e58802a2117dc005008001c1061a2c807e056c98019227344c005811e02c004a080048b103ee08288080082900f350809c0808ee70010e8800c045b0000ee080039706ca8c805a080ca690025b0803e0809b59000a3c803608185ef0003b88006,
  0x8000c505da14801208006c50121b0800c0812ec90024788002080d9a900852480461da91801dc08002bd0072b08016117954001a0802c8701ecb0800402e368004208001b71191cc803612e47801040801b41003050810608004a3124614800e0c8d38008808003c7028698800e109aec000408000a737191c80064142e8008c08017cb16b2b0811887d08004bc080f305001d8880eaaa54040042023370000808000470800095451661001808029c30217308048100007f18f3a0801243454c0010081053d000cb4803e08052db0006e0803a080279b000b1c82005b372c007090a17c00ba0ad328001408c1b0007c07de08003e0820665000934803008023ad001d0c8048092c2c001208009350019e8802408ac1f300002080660800c61009bb4807825162402a05ef51c002a08003d702aa90828e086656300023c8088080019908003cb00a2fd00cc100005361de14802a080191b0831a88012,
  0x800cb30097c8802a0801fd30107dc80c808006070093f481a20801951002e2081dc08004fd1baad880a22c4c140016080456100a4e8805008033c100555881ae08009770065ac82f408017230a3224800c08d57c00e4080006d08000b50fed9d008408032d100b43c800808014590057d4801005e4c400440803067000b4480120801e0b002710803a082cfe300006c801408096a700a994805a02c980004208009f7002354818c08002f50903bc806408b105500003c80540295140026084ffc30000b88070089ac6100001881400b4518004c0800581064410c1260800b3f0092dc80ba080069d7c0650801408001e702f0f8804008019b10013c880080b9248000608010af0045d480420ae671d00000883067076ec006a0801ac900e028802ca43e100046115fec00c2151be00178080043f0066f0807802340000780801021005b5081be0804819009ea480f0b59a24004208453b5000230801e0800e3500139c806c0805c2f0002cc8004,
  0x802b69000528801408001cf00d9d080180800409020660803a4aace4004404f984001601ad48000c02d3600036082754500026480020822d1b0001908018080187709c4c080a008533c900030080780a329000547c8a9802b809d24801b20b7d2bd00000480700807cd50033cc803e032608001c080004708002d7275101006e081ab4b000604800a1675b0002a1d316c003c96036c001a1cb1d0005208047e10026ac80140825937000f64802808007bb0bfd9c811c335c54004c1632e40048080127920fc34804e1f52e800e60800641c9b06c811a091a30100003881b00adeb790000088076c05304007e159c900194080574700dce88114080038b005ea08036080dd0f003434808807a6c4000e7ddc68006a088eb3d00005480202662040048537d9c00a601fe480006d124040030c2aabc00a80804177000d5c802608006a1062c908004,
  0x80042d024c88801e08024050eba9c80240c63c4004c0800fd1055a64801419b0f4003c68d1ac001c08016750c33b480cc0532ec00a812708c00ae054e4000620ca02cf0000048052ddafd80074080501b02c830802a080568d00068c803a231f18002a1e2f64003808004cd04d164875a24f9f0015e0ce2ac001285135000103d995000bc0823a83000cc8801c6dce00003c08000114dc9e880c2747a540046080bfdd0021d8804e2a020400302950a40032080279b00084880160818bf300044480140a1c3c008402702c00400a1b6ab00000c800e0801d41008fe0805208556c003002c4cc001e1a4c60035c08112690001a8808a080242909716c801c0684e4008608630c500013080a0457110004e080307d00210c81880800af168eedc82e0080b9a700023480380800233840b2c804c1cb9fc000e76060000c4,
  0x800133080035b01ed99006208068c5004d0c8028901704007a2a0170002a08334210002748042157ee8009a08e3dd100002481820818d8b0005e0807207004c0070080064dddfe5c83320801dd712e8e881480804a802760827d390005648012080046900bc58804a02987c003419f82400060800c5b02a030804401f9580042080043f879a6c80d00802309000b6480560804e8b0021088010088f980008211dd80016b62c8c00f008045130022148030a0fddc00020801aad044518800608003730049ac802208003f15263088014080012500d6a080c40800e5924ca98809607496402c00fcb54007801ba84002e08089810001e0802608411b90000bc802a080015d0463c0803a080085d0e628c801408208400780800eb731024c849c1fbb4c0132980da8004e13f0bc0024080003d352b6c807a0215c00048080181d0136908034795438000e34e6dc005a,
  0x80259300079c80fc08007e100751c8144080cc1d00979c806c080876b0026cc8480080161301d78c824a0800125011aa880541418700006080051100dee4801808040f704d3c4806208001a308002f90133f10046082aedd0000cc804e0800059c5113880360749ac0012026718002a180002511288480320802abb0042a0804008002410303608014080253d0013488048084166f0002088004080024b07c62080446320f8002a11633c000629f79800d201f784002808001a30800281009d45001e08000e9029ec8800c080092b504f9080420217d400020802fab0578c88028080028702d528803e034cfc0412080019908003f5014b09000e08001b107fad4801e080058f0043608010080118d00600082ae7efaf4016002f7cc005c081ce73000cec80f4275b44000623f08800080807b4f000218806a07ff7400489c60e40030080067928fb0c80982b7b7c008a0815ee9001ee08016daf9940002447890001c,
  0x65185800186c9768001e080029500ebd4801208093a70017e8805c0805e69007690803a080029304194c80d402878c01fe0b0d8e3000008829a08233fb0000bc801005492400180511ec001808002f957237c809c2609c4000e08011e701267081000802113023010815e0812b3f004634800ccbe954003a08004e14842a8802a0883ec0068085864006409d7f400e4080758900561c8066080016702c1a8802408000bf2738a08044080142f011b28804808003f5080061f004da9005a08006650051f4830007537c0324133c6c020808001b71a2af4801208001c12a47e8800e513e240036783710000408013d90013f8802a0804a0303c864806001f20c00a4084ce850000948060081ace10000dc804608147050005a0800205633c006a082d86f00055880680374f80046080397d0071f4803ca39914000c153234001233cfd800080800517626e48801c0233d000e6,
  0x81a8b70001f4804608001fd00c6c080720867625000024816230cbe8027802a788001e08013d9002f448084080141b0038e48076056478001e080b74002008060bb02914c801608007570214b0801a092e7cd00001480122c4338002208013eb001794802a0801583000ae0805a0ca71c000608005ab060ae08072ba69b4003c0819883001cec80b4083f145000054801408b47a900002c80a0082665d00009c804a1ef5e0001e0800b650025fc80960801f0d00948882be080440b017f84813808001cf01de24813e3baf100048080753d000800811a080bc8300050c81f8b46c64000c3b8cc400281f566c003c08000438bcb6c8012082d6c1000138801803562800421e5cac000e0800a6f0066c8807006151800b408009ef01fd4080180800617005610805408017c9001698801208003733ab90c80300e693400420849e9b000360800e0b609c002e08008bf09784880b414a6000054,
  0x80033b022f0081720812bd10037ec8072080013d080046301afe9000608c029b0000248062123c8800060800cb3665944805e08000c51ce96082ee84c74400e6085e3e1000148802e0860f7d00006c802c082824f00089c811a52d1700018080120d0249e080a60804a81002afc802c08004e100520c80165e1cd000308cb4d00020440c5000121d773c00460800fbb018cc081460800ad901906c82560c2a4801aa080183512312c802c8f5ae400060815e210000b0804208001a31482f4803608004c1101660801e0800653022e04804001bf3c00620aae60004608001c101d04c802a270180012808087170004f0802a0803d330008fc8058082702300017480840808db500021c80a8061a64003808014e70096ec81ea309a50018c0280c80044dc2110000c08d948d0000288004080af57000c90804a08018df00187c80a237e7b800480803dc1005a88800c95e130001e082b4410000d48024,
  0x803a670209188078081763b00075880160a5264005067039c002408055fd000ae4801e03c8a8000403d8f000206e6fb0006c028928003a0801271088194806e080393d0063388106080146b06162c804e080020901ffe080140800301345e68800c0729e00048062ab000060b7aac00640800c61126ccc800e0802867000620815c056a8802a678da8403ba995198001c080b609000f30801403a9480012080016148487480161c05a8005002ddd8012a2307e4002c08000c5080028708e155002e0803aeb0004b080367cd85c00421658a00012084cc7b0000fc801e080003b03cd8080481da33000ae0e7aec0054041d6c007405850400100800b8905445c802a080025f02c0708032080044f02d55480480b80540036080024100fdd0803408002d7146ce88044cc2bc0003402ce980068024028006a080004308000a70af71d031a,
  0x7573a4002408044ab010aac8048084371b00012c80861a4d60001807bc700070125f7000180800469003d20809c0802ba90010688002103eec0012042e00003c0801003050ac88234c23f2000280533d0000e0a7ee40010133cd400a8080010786e62cc09e0884d8100002882c40800959014a8082e0082e20d0000c0804208087cb00972c800808011a50032ec8004080013301038c805a080010f080015107be71000808007eb0c1520802808005bf9c3510801e0802527002c4c806608011ab00bd18801e46aa0c006e0801297002090801e3a61d4004e08063e90014c8805208002a501e81c8008080b72900067c80460800f4322f7b8817608014b1003d34811820d774000808005b3028d8c8046080195b0247e080420800955011b8c801a083afc3000178801e0570640040080e8db000f6c8002080564b004498801c080059300bb508456080060d009a5c81bc08003e56f2b5c807e05f31000f00b4db0005c,
  0x80e8ed0004ac802e080001d1ce3f08194107cd8002e08038b70008ac8002080074b01ad9880480800f0b0108c880544af7100052545574002c08003a10069d4811405567c000a08002f9084eb880300801381003be8813266054c008608002ab0062c882fe62b3a400440800f0d0428bc803005ad840034083b2c0012627e880012080a09900492c802c8af49c000c0318dc005404c17401000801c55002004804e0644a0002a08004a314b884800621f480003602da5c01860804ed10005e8808c0720d00030b113f0006c080008379bff880460807ef700029480120801f3900235881ce0806da5000384817a080019104eb28800e0804f19005d7c80061729f0001e0add1400102456640042346890017c0810d35000e3882d0080c6eb0001b880be080006b6cb93480300355ec005ab417b800c25b19740016080099b039048808a,
  0x10883c00ac081c6bb0004bc804e08000df07d040806c0becf806920877e9f0000a4800c614f3c001208013190b0df880107eba78005408000c12748c080120812037001284802a080227301789880060c3114000e683020003a100001118e91c80020800377504c38802a0802ed30008ec80fa08002a10128a080120498b40056080241706e510806612efbc00768e03f8001808328a5000048801e056f940062080141b133468812c08000bfc0d7308360080044900e810801008009f501c2f0804e0800223b2e45c80202238dc002a1317400064285eb80024100a7000920811c5d0032e4800a10000677646b88344376db000840a1878000c3b2d50003a080d1030001d4800203924800760801feb01059c800608275f3000c60802a084007f00003c8078080728f00a53c80fc061fd4009c0800f4700336c80e6787e2000640208080038191df8010e,
  0x16adc0001a080061f029054815c09458c000a08008e10026408048b99790003209144cf000014807c08007b50e589c805a0242a000128f39ac003c0800bcb00a734802699c758003a69471c00027cd440004e4b33bc0022115320000c0808a0b005598806c0a7130001e08017e91e3054800c0802ee700f2f48014ce53fc005e080118d00979880060800b030c4a1c817045c77c001208008ad008228800408006f71661a08026107edc00c4080132d23e32c82184a33cc02b024f87c00201b9c6400c40991ec00c8080008b08000970c1d5501d4d38824003408011a53f57b4800c02f64c0012056748001e080110521c4ec800e0805e2d000a4080a6057c24000208121cd004730802e080178d009d8c801437ef3401360816c39000480800e0cb0ec0016080259700457880e008205390001e8807833ca58002e0817cf300009c80bc,
  0x3d63f801f2080052909b8d482580802987009ccc812009b1e4000c08004e1072e34803e0800a57047b00803008000b502dfa08018080cd9f000c708012080e243000304802e0800139080033d069511002a1fcd7c0044080010d00d5a480060801b7f002ae8800a080ed1f000504807808b83c03b60800293007bb8801e0810bd700182c801801fb4c000666736000180808e1500029080c40801d890840d88056558ee40048101b4c04b00667540028948d2c002608039290016d0801c08005e7195a6880360801a51001f1480c0180fe4000e080160f004210804808006830636a0800a08001f7009f9c803090956400180476dc0006308f70002033fb300012080023353462c8010048144004a080098f00bb28805218d9a4005c0801d95062cbc80940809bcf009024822a080010f01394082a605c88401e62024780112081d0710000e480660b8db8000605beb40036,
  0x800e5d0e9e44803608015670066908068080862f013a808054080161b222d1880700ac9c8000608015650206ac800208a68df000088802a26158401080800683004f6c807004563c009ea5959800703241c800e4088bba10000c080181fe270008a0857a5700003c806208030c70004b8801008468df0001f8801406a690003008000e51610f0808a0800acf001d74803c029dec05b21035e0014e0804d0502dc0c800c01e4bc001208073bd005808807e1dd4ec00a20800305020418803209865c00304ed1a400660801549037d9880540ebc9001144f6ac8000a08ab46d00003c8036080303b00f2e8802c083c655000250812c0a1571300000880d80811de5000548801c080c811007e30802a080289f00267c80360801867000ed080420ef91c00300fe5d4001e080716900cdb080140804f8700f8f88010080357b00073880140dea40000a2146bc0048080013900b7fc811a,
  0x8003f502758c802e084409f00024080201aba8000dc080217d011aa8801208004271a9ae4806e1d53d8002e07f3bc00daa9205800a83593c8001c08064c900b85080720801f9d00273c81ec080102b00b8bc82600801fb5004cb480e815d83c0290080faed000244803603d3e8004c080275f0012c08002080a3e500029c804e1136e00028019f5000480886c2d0000c0801208010870096b4808c062da4000408028bd0041048006080163d000ff08002037bbc006004445c00640b9694007408035bf00f7ac80be080015d0800287029d0101c8080353b0424508044080188f048658801e79159c000a087799f000048804a0801a230269b482ec08000350800071045115001e0801079004830805008008ef4448f0805a0803c0103e6d4806c0800b9908a07480100810f57003abc810a09d5d0000c08014d52a3308801c080004f0b9dc0807208284890006e48036080114700d53080c202131c001c0801181002184803c,
  0x41cc30001208007370046dc800a08001eb18ee08800c149d00005608003e502c2e4817809332c1000024825e109758025a080bee5000314801204b7d00016031d040026080065b007cd8801604ac3400140f0784002a0203b0009006c170027cb8b2c8004c08004c71b8a0080720b91fc0026084cc630000b080c6080009d04f394807808004459367dc800a080cd1f0056408044082b3d500026880360805d1900034c801e3f635000280801f7b05cac0801e0800ddb033a8c801a080bb2d0002b08022080092f1319f480240862d250001d4805a09ecd000ea070a6401160810a7b0023f0847e08000171b240c83200800ef90030d4801220e3300004080a37b0003a8802a11ffc4000804bacc001c08000e5080016f012175001e08009050807f0807a1e52fc003408006a3db671480441128140016037a40003808032f900b09080160854dc0044083948500049c80c0,
  0x80c3b50001648040080094d0042fc801e08029d5023cb8801a21ebc400465ad5a800e4080f0cb002ca080200813a8f000fe08024080052f02bfe8802808ab52d000078809608015b500191480bc08008bfcdc004803676afa8013c13794002ae0cfd6c013608025190e80c8835c0803e57000ac0800408003cb0204a88054089b72f00003080420800a39027cfc802008004c10033a48160025f74001a08108c1001ef880040423f000500802e01000590800c0800d2d050a68801808006cd0837088010b6a7680078063198005a082b53b00036c80ba0d4670000c40b9a800020444d40042080d415002e9081207945d0023408178c90003c880a2174d2400240968d4001e4ad62000b8080028d33cf9080783d40400006881bd401bc726504009c0487ec008408030950279cc803008000250800607069d5d0036080622101d4f080d26b825400680910ac0036,
  0x50d5400900800fa10c47f4800e08030a30009f880700800053080035f02b9390008080055d00383880460804faf014484804208010e70037f880200800bfb1fb4b880580800cf1002778801817c9580002084dafb0002248078b43604002408001b100e434831608087c500a6e0825a0801ca5002df480c0080cc0d00012480240802c17001e14803608022910007d880a80802e6f00086882940800043058280802e687fe4005402472c000802588c007c08003710ec82c809208002a5052c10800a6a406400120800e5d03dd28803c32fee000060ee6d4001209d5f00024080e1d1000198802018e54800040833a0006e0808ef700023c800a0818a9d00039080360d0b0c000606775800aac1291400dc0800cfb034704804464bfbc00160811a73003078806e08458e30003f48040081cb3b00045c80d8080d94f00161480264986200154080011b0c493880f8080943f0026488058081ac5d0002e8801a,
  0x5cef0003c4f99e801483130080320029f68000a0818cdf000b7c80c202ce900004080003b080016f0b3a49003281673c000408000c504b33c8042084268900013883ec52598000ac0804d2f00a9c8800e7fca8c008e080decd001b30802a083c94004e080003d1c2000805a0554c40036080312701116080120800185080076d0094a5008a080011929cb388008084fcaf0000888022081ad05001f1480020a5bb00036081fce700010c80063abba800100807dcb0073c88032080125300517c807c1a154c0060be9074000ed6988000540389480042080248501024c806a0241800194080235906acd880a8019ee800661c699c06a00803bb7005ab48026024b90003c0800f43001b98804c97ede00068968590000c08004099274a880280ad5980072081dbbd000444802608028490033c8806608002a113cebc8036080033d1457008022080157f001674800c,
  0x801bd10012fc80720a8120000634ff4400800282f4001e08046f9000a48806002f6c8000408562730001b0800e04189c00160802eb1013ea88008d4709800100300d8002a08000c5080023b0553d500081d7cbc00ac145794000e08017090cd94080640a030800bc049a80001c9ae13800c215f214014414c14403302eeae4000a083a55f00013880601451b8002c4e0790006a53ba4c005c21b2840034082f7050006b48008080417b00a994808e134e5002ae0806ee9013484818408045bb03435c80240b8464007208002c5419700803608001cd00912c80622e3e70003a08094c30025a4808665701001f60800d8701161c8032040000010c08335800f80800af105ad4880cc0800233024760807208bc73100004480160800ce381bcd08002085dfc000a02b8780080080020902541880580464e8002c,
  0x8000fb067d9c807e0847d800700800a5700e4a880248a26100056030334002ecb88d800541a80e0011408001c10172c8802008045050092a88048081985f0000e880a811f9480028081222f000c4880260802ccb012b248018080076d002944801c080305b01c40480200ba9d4004c0801d8700c51c80360800067114510802c034ef800fa084cb40248084361f00013481cc26a99c02f61077500036080058f00fc64801208001070414a0802808001e7566250802608050b7001b94800a0b0a90004e08002bd438bdc802008011c3001234801e148d1800400c4ea800120806731007e0c80506dcfac000608020a101e6c880be08001335b254c802a08000170a7f5880140c76f0005a03325c00640507e40020081b17900014c819803686c009a080098924efd080f6080334100819c809e081187f0002788016085e97900003c82a602aff0040a080b173001514801c,
  0x8005514475f880220944dc007a0841f95000050810205d2bc00720800d698021c8802808015f7004698803c268ce0002441ddf8001e080009723c484802cd4c4a4002a083f5f900007080ea7000ac025202444803de080044500cf64801208012b5001e2880b808010af03949880180800529008298803c4a6b800002080022d022dbc800ad0cc08004e08005d5289a7c803c080006b06144c800608000490fa87880322022dc0004260a5400920f768800400804045001bd880061861bc0050080179f00146c800a423a68009008005930644e8800c0800e4b1e5dc080140821c95001388800a04b99c00662ca16800060800bf50a470c80560800b3f002180801008162b30001e080440802bf9002078800a157134003608051230006a8800c08026f5001ec081c8713310058412fe48004e08008bf08b1b48064098724002a08028d50012f0800c08a21a50000488032,
  0x8000a702f8808038490ed0003c2b71680040645a38007e080006706faa48030080048179b264838a1fbb58006208010af0235f480a25af620002e0800355410ab48044080032b03af3c81c6080235100129082640229380036194d54006808001cf0138a48024223b2c000c08000e9080011500f44d00720811a55000728804c0800683002fd0802a0ba54c005c0830bff000194801e206ab80028081d9330001988170080e6ab000868806c0d4800000c28aa68000a07e92400060805b1f001398809c0814dcb0003f080506238f000e270c86c0014267ab4001e080016f096f2880300806b23004958812c8714b0007008000bf01851081ce59954403320800b5144c87081180801fe700b400806802aa7000044756680014080510b037d008006903464002849c3bc001a08002e7096410807078975000ba8961cc002a080884300070880e0,
  0x80085d04a040801411e2c8000c08000970884808018988610006402d76800920973340046096b5f300001880302714580084080045d020790809c054d08025802140800de08001c104ce248152080142f0031888054080074514138080280801afb01afd0800e324bbc00100470ac005001a704004c08a294100003c80a408950400180801b370013ac800a08000c5074d9080b408003e50141a8800203b59c00cc0807b5f0001dc809601fd00025e1e17d4001208009e300ab2080060f1024001e08034e10021b881cc08011390750c0811c0862b61000038806408000c7021540800c08000a73720a8802608316a900092c8072080bb1f00266881ec08002953030a08196080070903ac14813a080177714dc80804608091db00a5fc800e099aa80004052a10001e086694001412b3cc007651f1800030085b52f000060809c083b7610000d88078104448003c,
  0x800f5b0011e480180213ac00120277e800100eaac8006608000e3080010d01e47500780800c2f008a0c80c02cf8ec015290f4e8014a26625400700823e5500009c80507557a4004c08c5df700009c802a08010a300160880081511080016080011b08002950459fd0002080acaf0003388058085c4e900025881760b5684007e3dbfd0001608116c3001494802a08003ad011bb0803c080016702548880260831f2b000124803a0800827ab7f98804808001df02e39880660800f471660a4801e0800283080033500768100060908940032024130000c2a0a2800281b14e80008727a68000a01b51c003c0dfb9c0096081309f0014a0811601d284050e07ea9800aa080055d012014802802073c0074dc645400880800a670d7034804e0801f3907e9608050080004f0800065042d4100ca927384004218a0380002080be2100203c8120180844004608005fb654ca8800c,
  0x259ab800024db984001c080821f00021c801404658c0022080010704afd080fe082baa5000074814208001510ac1708098057c20006c17cb1800fc0800c5f00d27080120800d2d37922c803a1a3748009008048f7002fb88096080357b008c7c801a69e90800100804789001ff8801a0631b40052080006b129600802002df40006c080014b04cf4881ba04ec84025e0a3db802240800d03001fd08018080299b00f74080120800239013aec804008036e30047c4806234f028001003ece800022c28740070c7cc7400840800a8155c4dc800608000490cb3408066080010d18ccb4800808040250004c4801610a868014a081984f000aec810a08010bb002330811e080028d0276e4801e080044fb87988803648b8ec001a130028004e0cab2f5000004804208016690418b88112081c267000984808c1247d400de080014b0162e0847e4c78ec00421525200032,
  0x7350c00d208007730484f8808a0802d4901c8e480b6080207708e9488012080405d00291480481b2c8c0088110094002a45621002580800aa9009e4083260812907003344801608001bb07fc388036947ea4001e0dcfe0001a086ac4000408271310000cc80080800d4f01727c803008042d300044c800a7f5c6001d41925b800560251e40004607d1c001403336400240806da5007304800a06a98000382b8770001808e5ecb000020808254408c004e0801d89002f40810a080ec4d00509c80840800b1b0ab7fc803008276df000074818008001f3060dfc80060800e7501b9888046c8c8a4002408003fb09e694801e045a980384080540d000c60835c02bbf8001c089dd35000030806c1e6018002008002a500f238802a4f9acc00105ea5740002d9ac20001c081854d000168808a08000df052eb481b8080446f02b10c8004083a8d70000548012,
  0x800ac1463388806608001f708002bd011e7d00043be95c00120ed09000140883e8003408001eb0f6480801a01c0ac00040b6e8c00140807bf10001e480303bde6c00060809373003af0804832f960001c0800f6b634b48804a03b3cc005a680120033676840400402479a4012e203e8804561815dc0034080033d00510c803e08003f16679588042217f64003c0803e2900530c8004493dac002408001eb2e2f0c800c38a53400200adedc00180806401016f2480704083b40018080091d03929480ae08001390c5b38802a0800515136104800c18291c000246b3c8002206024c0002080064d105e508082115cec0098089376d00001c803a0c14580048080017f00cd98809c8bd9a0009608213af00072c807408008f504e0dc801861a23c0004082f8790001d4800c08665f5000114806e08003b97b5ea080d052ba80002a,
  0x80170910fe24808008001a308005650130e500100d464c004a080165514314080ee080712100137480a2080204d0026a080ec08006ad0022e880180a1f58700000880102def58002008008333835888022080e9030006b480560800269ad8658802808052730048a880680751b8010c080001f083250821c08003f12007a8832619d6d4010608009eb44ef80802605e82c000c08001e70c95cc803c08194f5000fdc8036d0fa78005a08f346d00004c80280955857000024806005ea4c0068042214019e08055b70010d8804c0805eaf0124508036080f59500015c802c0800bc316495c801608006cd8c9ca0803c1ae9080006080102504b384801408017400285dd7ac000e0805c470291c88064080015b020400836c08001df0cd39883500804f19000bc8807c080226300ecd0802438000035ce00880d208226450000848078080acbd0001bc80a416f6240046080493d0335a080429971c4002c8ea354006a08f9100014,
  0x2a1040082080824f01552880ae0c900c00c0080545300ffb4805440f3ec002c0838b4006008019150109fc8028080006705badc80080815247000dc4800602cb60000408006531047d880d80800cc72f4708867e98b2b4015c08001cd01de14805608012370118b88010d00cc8000808004eb089df880060846dab0003a4805a080116f022b38805a01c8bc007871671c00400820a0100042c8002c5dd700054c25168004e0800469004ce4800a0802e5b01c2488014086bd0d0001d0803461b198005601c214002201c5d800069e15c4005c67183c00240806857001bac800602b58000fa080a4270074348054d28db4003e080c623001888810208004fd002f9c816e09c4e3900000881da12fdac039c065f6c0052080121d0ae078808a05996400780819fc100087c800c0800727002c1c801401f40c002e0801a6b00313880540800049080004f672631001e,
  0x1a47c007c01c4f401dc03475c0036080028300b600807e08000430b456cc034080026b022ca481ec1072ec00120cb160002c080cbd700078880540804d2f008720803608021410019ac804208845bd0000d0805204115400fe088fd6b0000b081c001a67002a008005810294908008ca54c0000aa5045c000208002d712bf78800608004a9093b5c80189d6f9400280801fbb000ffc801a0800463007cd8800a080041903a494803208000c508000c708b791000a08002872e1094815e0801a03000fa080945d382800d4082be6d0009b0817e077874002a1d2b0003ba080262700276c802c08002f50d7cfc8016a8b9b800681116e80018034318003c0366b0003001d6f00004d3621800260838557000094801e219be0008208060df004df4803869ebc4000c080134f008f0c80180b941c00900800bb90a93fc80d20800aed0219e08060085ace30000e0805a,
  0x115790000a08006b9232e9c80b60caf10007e066454022624a60800de080015b00d86c8104082ab530000d4800c080b39300025c800423ec5c003808077ad002e0c800a080099b022bc080240805c8700e8088032080095f03901c83040ed024010e7fc7d000300800709004dd0807a0805ced0031b4804208005d1043a48800a080025700ca8c8074080157f014b3c808a082d6b50006c880061330640006027ef000c6080010f9fabf480d8080092f0182248082080019900a350800604efe4003679b228007408010394e0050800a0cb604004408074e10160ac807034331400ba080006b08000ad12c96103c202728c00100804ee900174c803e08006fb1b56c0806c11ae3801320aa35400120994f030000208034327258005006cab8000a080013900c3fc81021a1cc0001208002b300632480180c354c001e080001d080013d0c98d10014072f68002803c498000e,
  0x8008ad0b33ac80424fe7b0003c02fe0800540800209215a90c01a56df8c003c14ff9c006a080887b001950802cb82778001e02401c001e0b96000024044a980052080a9eb00417c8030063894003208003f5031510802a0801e01092164807e03ad0005b00c6120003008072710009c0800c0800c73182a78801406e30001b63c5a4402e2bcb5b0002808006a31ed98080145f5618005e1ddbdc00242d542400200803b2d004064801046155c003608006df0030a880080801f9d0394188030087d0150000b8805e091374008c0831f7b0001dc800a69063000126849e4001208007eb00cbb8800202be1c0052086ccd10000c0810a7eb10402b8461e84004c08174d10000b480360800d8100418880c6080026907f3d480060898e000240811e87000198803608019b50026dc800c53396400860810e2b000238806c,
  0x801675001c8c801a02cdf8000c472e2000100cba00007e08032b7000f9c80121ca82000601430a0000208b7779000014801c547bfc000e03b46800120449e40078080207d00652c80ca08020890008a080d80801c4b0009f080f00813e6d0003f080b426fb08010a0805d1300077c804e384e78001c08001250380408020081c06f0011008006b4badc003681444800ba08033f1000b148018080017b08001c1149e1d0052080008b08001c909bac101082ad6b0013805d84001260800cf72594f4826c189a6c00360801d950033d080360800427137774800a1a40900002025fac005403326c003608045f50085d8801208004cf04a114800a08001675d11a080667637f40026ac74e8041e0800f071d268c800612b100001808040db0044d08024036df80018080010f2916788038080003d09c8d881a40801583008de0809608c92401ae0800943019cf88012,
  0x26ef800140a22b000701ba770007a0804121039c8c801239e0f8041a080012507684c83900808eaf00d604801c080e5a30059f4809208026dd0012f8804c08007e100c9f080300920d00014082c8c90006388058187c98000c19dbe000a8479730000c08017f5007e78801a02cdd400ca0800035598cb080083131e0003408250970000788008080085902c61880400802acd0337f88032115dcc000a75dcb00062abdfc4001c8f1324000c08244f700120c802c05c5f400d6080125301666880500c3538000a0800e5d47dd14805653eac8002208000df64830c8038080b48b00619c807c0832891000234802412bd9c001e08003a9080045d0048d900a827c708002a0800ed1048dd4810a080015100cfd081ae08017cb00279c80e4159d2c00560806caf00838080721c00dc0040082736d000084825a191d98035808010e72f27b8806208044bd00dfe480c4,
  0x8015cd000af8802404d0700128087880b000020809c079a6801120800599011514827e08006d9010d6883ca080491f0025a48012080198104065080180808c47001320803c08520ed0000a8801e6f67bc00720674b8002408002a1d95b40803008001b1063c60800808016b500203080120b021c002e02df30004a01b43c00100805e13001c448086cd98b000785bd120000a07e7440020209e3c0012080149f0021888042b5f804000608006fd01f978801c080163d000ea080361bdb3c00fc08043a50236dc80da26c67805bc08000e5307f50819208000ef080013905c85d00ce0800aab128350800ab643cc00020890a0900011880581c7d18003808008a5014228806a080074f021cb4800e0840f2d0000888004080017b080036d0211e1006e081c90100016c8022aea5c000080800c9d02b9d0803c0875055000028807c20d2400042080ac4f00056480026ead28001c080044301d88080b4,
  0x803071027a7480020496180016064bfc00360800335238440803e080132700346c805e2cc3580198a5bf280056081873700082c83e4080ec7b00091c802403280c0030029264000a0856b010000a88002082ce8d00076c802a389c90000a0f246c00080801b310008d4800c68e90c004c08000df084eac80020800053b2e5a88004039cf000080805a850108a08006080029302942c800a0bb8c0002c0815db7000b98807e08d1fef00001c82f2080926b000558815c08070870004b080960806d3101368c80184ba3ec0050103f1c000408009fd15cc9c800e657ad0001e036fd400160800b1b1de4e880064e38c400800801dc0006080011b03f0508058082f2210009008032080496d000df4801e08010f10032e0801e64a984008a080876b002d508048080222b003b80806c034738005a1131a4005e080280d001098801a028eec0040080a3a90009fc80c6,
  0x12044000285b68900006363c3c00260bf9980046114c3c003c364974001201fef0001408b1a7300002880180ae5a80010870168003621890400300804061000f84802a083923b000048803208015d70a30e4802e080013d202e48806c072fc001460e042c0012081d0030000d0801208003130c5fe482440802a250d26cc802c08a004004e08a790005209675c00961414e0000640e534003041559c000c2e84d4003c0828b97000744800c080042500462c80b4d308e4004e01cdb8022a24fa6c0096080a28900b168831e08000e30242ec809c77f9cc000c0800805009ac4800a0800053042c48801e0800907005154803095c7cc0014080085f0257bc82aa08003fb089a308020080065b04991080be080051b553be4802a08acb370000c0804408058f1003788803a78fdd400540f9f6c001e0802fed0790208042,
  0x8004c70fb1ec800601d7e00022038244001209265a5000018800808008e919b51880120ac3f4005e7b1f08000c082153500009080080980600060080144d00e720810602153400260800b23002f18804008001d300d8d8816a885aac001802f074001e03af7802c80857c9d00007880cc02d7e0004e119c1c008a43f35003fe0cb0a4001608001a308008ef00970900061a895c001407114c000a100000d0800083113a010054080120d00280880e601f12c00be080110b16029080180800053039660803c08001750594a880020800fa3034864802a08030fd002e3080101aae70000e5ccfb4002a0851961000080800661411c01201c63fc012c081b6cb0006dc80a0080024bd249ec85ea0805b19014cc8802801fcf8008c0800481003ee08016168e9400240803e770017ac8044259bd4001608095b70081d8806808004fd0237e88040080106900f6788014,
  0x800fd3008c888024643f20002a09582c002a1374d80030080009508000bf86ff2900600387780024080011b08ff10801807a160002a080076d0438b48068484cb40046080010d42ed9080141163f80046028464008008113e300014c80c498ebcc010408001cd29f59c81720802897005448800e08000c50bf1ec802e08004e1021270812633881404160331280066033b440040080009708000e30abb4d00180800469080051b00c1ed021216e12800040802db5082a1080120800209080044500a795004a08047ed000ae8804e080249b000f04803023486c0004ba0b0400560801aff06eed8806408001bb039e40804e0dbcb4002c08032090460fc820a0800fbb033f888010080122936d96880b40add90002608002570621dc80042e0d7c00800803f0d00484481fe1faea00382080009d0800185057b65001e0800161adbfe0801e0802605057324803608006a1009558808a047e1400ea08006a30614108032,
  0x3c09c000860e8a54001e0800a9fc92ba8800c081a281000f20801202949400820802cff008628815e0805c75005e9480062caeb000480822711000460801808001c10267d0801008017d5001ef08032080041b006824826208020ef00241883f003df98000e029174003c05c02400280846a3f00018c80f808199370001048004080004f0f4f1480f60369c0008608055d900c124801c08008ef274314801e08036310009c0803e043d24002e138dc8006c317610005c022f88000a080094f00210c80182703fc0008377f54002a3e9050004208010f1045ac48072c0a318004e047d7c001e0803d6f01c3108042181a8400420800683016ad881b60d4b3c01c808005d5022ba4805208000650318a880180a9db80060d31f58018e0801777001f4c82460862581000050810e08000bf20a5e480720925905000010801008208510002d08048080033b706500800c,
  0x1ec38400ae080c8800240289500018080006b080020b042481001a08049370029148024057914005808001b100906c803c10c04400124e62b800301103b8008408017ff0066308108147cc003600804c21000d8082dc0a5168022e080b03f0076bc8020155b6c000c081101d00197c800a0800191546600801417cd080012085747f000064800a025da0000c08004810605888014920120006006f3e0005a0840cff00028c80ba084298300003880422f26dc0016080032b01d898803e0818efb00079c80540805b25005bb4804c080242900072c80c8a1e70c009a1e9b88003205192c0066072718000c0b500000460e69f4007e89449800022494c400962105980022080011508009a900ec65015c0c4f5c007a078ae8003a085d1bd0000cc802a01d0d001da608ab4001408072a30093d480f620c9380004,
  0x777654002608055270021e880040800f17006420802c06bcf8006a0800acf1074cc803804a68c008e87010800c0084c56500004880bc0800d0108a650816639957c00320800139032b4082c488acd801e0684f8800700802e85096ca881f2080003508001856ea68500140802351002614800a1154e80042bd7c140030080654d000f54805c0808a6d010f6c808262d70800bc902de0004608186970005f480080800af37974948090782c1400061e8ea80046056ff40020080e5210001dc80760a1d6000360818e8700036c81d654a9d800b41131a000420800e17002fe480340a0044000c080009708006650206c500f00830deb0008f4801a0d8a18020a0248e40030080c9df00341c82100800ffd002644813001e84c001a09d8e0006608000f12914cc802a0804783002780803408017770c775880300801d69002e388014080763d00b7b0801c30cf780102,
  0x80047f087f40803008b24b90000a0805808003290ac23080d40876f4f000028802208038470065ac805008026dd006d7c803001fdd400300800d81008bc4803a080009d0336f080aa6cf9c403a608001b103aef08288085035f0003c08258080132d00cb708084a17c180074080e90f0003e080220800355013b84801a08000610b50e88004d375e000441e24b8001c0841e63000060801a080993d0017bc800608020b10033e080188bf0f0001e08026150ca37c80060228f800d2080021d0123048046308b08001437e7900012080191b00529c808208044ad00f0488048081edfd0000788126abf30c00c83ff904021c0800d3d072e74821008029bf00164c8282080020bd9ae6081c808004a30ae290801c08019450014b8802a08028c100be8c80aa08006a3051e508004253cc8002c080223900193080466360e4000c0807ea7005f64805a080086900b1a88014c1d450003a0d6b5400360a7cd0001e,
  0x56f1400840800cbb2e55cc800a0800043052e18802c08001b10e7d908028080045d005e20801a0bcdf4006408dcdf900003c809e0802405008668807e080f209000124800a08004cd0212b88054022ef0001e080026900d104805408165950000fc80020811d310017c880040f4a4000a208098a70056f480ea352818016e0805dd701e7bc80660805111000300800808012b90014508004081ae990005e8801216a58c0026080010d080011505147900304e5978003c08016d90441a080060241ac00180800fd1023114802e1ce6780044080175d013e80803c0802485040dc8800a06eed401dc080021d01a92485fa9056d8009c0e2af0001c31cb480012080328d05c88c814c0808425005fd4801608001bb08003e5008f1100421a958c008c0832ae900006480ca0a5cc000200801f39008a8080420c10ac00341017b40012576cf0004a080c9af008594800a080b25b000558803c0c02d00008,
  0x80068300a80c802c01b28c0018083f87100004c80420800a9f0063a080060dd64400041351a400180801ec500392480140800409039794802450294c00640802c77000ad4800e0805189006b6880180800a8b0036b880ba6e3dec0006082138000a0800a6f0024e4802c081ca7100164c802201e55800148cb4c00016067dc4002620aa880556081023d00266482120e03680342082ff6500019c805224a2f0000685de8c00840e9b5c000203189800103787c8004a0c2b6d700000480060816da70006b880180800ad905591880100802267001068802c111fd000280800f2901e300801208017b900ab8480500805411000674801024747c001a0800233010808803a3db924007e08040eb007cc8803c080279b0ae000820006040000b8080002b681930800805df8006a621e91c000e1ab028000a06da7c001409044c003c,
  0x80035b00747c8030081f5c100048c804a74a6a0002e0802b6f0016a4800e076238004608000e30250ec801208036d102d6188008098038004608002cf02418c800608011470193b0800608000fb81423c800819471c00a2080015102e270800c081da6d000c28806a0abaae900000c8018083adb70002f48080080023300fbcc8072086f90019008039cd02bbf086720816399000e9480142c6aec00360802db500b0f880040813f07001890805610ff6c002a18f970001608493550000fc801a03b2d00004082552f000588804408019ed007ee0807c17c238001208058ff00042c8002080028700da80802408011c5001bf88090913dd8004608017d5005fac808a0806839003d088026274714008408ffb4002427bf9c00ca08001b701f9c8800c07f6500098050300013c02767807e6388df400027382d8000a092867d00000c8026c3d44800060801b830014548070,
  0xc2844000e0801d39006a88800608006230efe34804e080022d080024b00bad100481c6880000c84314800280327480020d02478006c0ef3000076080047f024414823c63966400480805071002a1485be08002a5065cf08024080037300c0f8804008006bb056f5880320800047035a448022886560011002440000040cd8a8001e0800119013944800e08027b9041ea08048080247901793080223d7b140024080112d00272480780801885052bfc803c090bdb700003c8026037430002a080139305b4b4800a0cbb38001e080014b02d21c80121028e8007202e5b40084080248510ec5480080813753002ffc802808036590828548024080259d00cf9c80145786b4000408017ff0091ec8012193b600066347d0c0038129d9400041d3fc4006c05463c01620800151080022d08dfc107b202ef840006080033b194fb080360802309000704807c01fc14000c,
  0x8169870015cc805002e25c001c292cd40002080280d02e47880180306c8004238b88c00300801a2112d024806008015430029b48088216a7400080800167044a7480182e96b4002408300c000c08122c0072041fe0003009ddc000d867889000b408b82f1000038807c082356f000090812e0805d17013cc480e41e6b54004e02f3500018080002b109e408030076ea000b413c678000a080006707794c801406757c001609e910003c080083f100188802408053410002d08324083756d0005b8816e08001b7ad67cc8014035ffc001c0805713033a44803c08000d302886c800e080c7390001e880f0080230b0d2c3880fa10131c033e119728001208dab21000014804e028148007008011390027d8806e0a230eb000014801e0801df900091080160a2c68b00000c8002080010d0103008064080232f0211f8800e5a592c00c408023510009fc8060,
  0x8051a70007ac805443c73c000408034f10069cc816a0806b11000fb8804c0803c2900519080180f7860003859ecf0000a02cb14000e19f700001e02234c00222d2e8000500802a65014ce0802ebe78ec00c60363d8023c0802ff5008c8080ae382b8c0108082864900047c801208020e700361080d22130a4024c0f2d4401a41bb22400160fbf40000c080125f01ff088012080025700fb0480660ad388005008025d90099588052938bec00360812f770001c8804808001b1009498800c051d20010e08016131943ac80022837c000121c418c00520802089013b4880380807a930006b880640800305012840800c113cb8005a0803401007f2c801402dc5c00240800f0b03865480420800191080044f022701012a082ce01000504831807431c0030027ef4021c39a7f4003e080002b063db8804e2e7e2400c406306c01b0,
  0x840e800600801051004df88022080103d00168c84f474cefc0010080833500135c80420aa5f8001808000f1059e3880500802507001b98803614e3ac0010080044900447c81f40bb4a1f0000048036080794b0121b8801c2a15c00050081401100122080a210e9d4001208002ef01902880c00945fed00003881ea028bfc000c0801d23000a7480145a69ac002408013df00535c8052080138b21dcf8806c10000474b4ce08324022f98002c080d9a90001c080e20fcaa4000e080fad900326080040802ba90014e8806003b0b800320bfeab900000480f41827e40080030674012608025b101f2808094b0e72800602ee948006008025bd006498800e0320ec0046080007f1cdbb0808437c96800080802d1f079628802a09c25c004618bd48005c081f963000080813cbffd480156080366d00551481201317b4011a136488008008003f1720928807e,
  0x82c66f00015082cc0805f270004e880bebb7f64002c065bf4043e0855a150000988078080051520e3e8807e2e0a5c0006050050004002fd30003008000a31af0d080300800c610042908068347620004e08000fb08001b718c0d5002808000350bf9c4801208000170c61b0803e080c17300064480523250b000600800d21094a7080202888b00418080391d04e840800e08001bb04087c80965e3958000a04f494001208001d33576c0802a02562c0074080446504f13c80460801247003d68800c080011502d2a083ae08005f38669dc8114080570500119481200800d03026814801408146c500145c807e0800107029038800a08016cf0c8724806208011ef0012a08012080189d01780480c606493000d217671c00540801565047ad48034199f8c0030033d8c00b00564a4004c1f4f7c00e408076db0007a4805009265c0030080665b00058c801e080016700cda0801207d0440042,
  0x1f7c4001406be8405821b335801a4080008b08006df02c3b10022080569b0072e4801208005cf0036d8808a0804417036e6480180800bfb00258c800208006530037c0804c0803f67001428802a08008bf06e754804208341f300015080aa0801945015fd4800ab22ee8003e111f5c01b02d8e84000a080dae70004688006082f90300015c80363b4300006e38cfb400340800d3f04395c808c0802069136b1c804683b8d80024080018d08005d100c5d1003e08024df0f727c85f8080016f013ac480140738d40030080321d005a948142080238300e628804e03a224000e4800a0002a0800841054a3c802204f5a8008408001070800119032a010098242ad0002e08016bd00ef7c80360804f91003b5880de0800f950064bc8014080219505fe04802e140e380012080099b828894800e0800b2d0099c8804c0800fad08a450801a080943f008dc480220812659002fb88056413e9c005402fd1c018605d7580004,
  0x800fa300498081280bcff000640804325027a08805010000179b4e7880ac0800377005eb080140695c8006608aaa1700001c800c080201b0008e480360828280064264a50002c03b0c8034e01a21c0028084a14002c0a6f8400c40800761103e9c801a08004c10b52b880940c38d000a806bb20005a133314000c0fa74c001e0d4778006e1000137018104842c0802ecd036cf4802a0803b5f0008908028082ea8f00048080080800287005b90801e0812b990024a480580e5dc400421e1b0000063e0544003008016d9002b8c8048080de77000834801208016450010208018082ad0003008003a9037410807a2b964c0088080010f13b3cc8002080003d053bd8826409a18000160800287043eb48054b1422400144d9ad400a2083658900064080281171500066080060710b8c4800c032f4c000ed50a9000400808ce90009908006,
  0x8001e7078cfc801e08018df0475c8801e0811975000b1c80562dcf5000300a3d8f500001081ba26742c008c0801e6d06fab4800adbba30006c080031d08003730285d9004e08c892f00003c804e0800f0b11cfa08164082508d000418821c0a066000d80801e4d021a70820a0804b6d029ce48016056bb00030030b70006608029230036cc803c08002a501266c8018154e6c0050082a7550000ec811e3ad940008608175f30000ac80060820a4d0000f880c403a020015e0801639007bd480460807019000618804e07c0bc006810e8cc00344ea3ec002c41435c0070080002f08000c509bf65006c4d949c00ae08036230402a880c07c8ca804880802273007fb880100800eb90c28f8800841c16800241de37000460d3d340054080043f008f6480380e915c00e408451e7000034801e0800ed10018f8806a080024b00d1ac80b40803b2301176c805c17c71c0142a3bf300078,
  0x8001eb0800241009709000606ff0c004a1299f8004c08003ad007a40805408023630022f8802a0ee344002408006a10a4fc48020080139100460c800a60b8f8002a18d95c00380801c2700a38480f4045d8c0030044d9c001e577f20001a0800259007da4800623dda00078095822d00001083d8718280005e080bd6b000204802a08071210059708024132d380008080002bac6f88804608000250b7bac80ae0800dfd00e610801a08002cf0520348040083ada500006c8308079bf401600801181040e0c800e6643d000180ecc60009008054b30176c08052080082915234c80420813fcd001d8880301981f800180800397276b88802008d548004c080040f01ca70804e12dbfc00060800e210079988014080017f04d6e080100808c170003c080180806b9f00345080c8080107b04b20080300ce1a00028081f97b00009080e4326298006e082671100067c80de01bfb0002e,
  0x800f47285ff0809e5582ec00720867ce50000b080fa08029ed00138c80260800e870066d08052073b2400b4080fc9500228c807e0800755048d08806890ccc802aa08071fb000cb4801a160030003008008ad00a3f080280801a9300c240801a080266f108d9c80b803e28c041c0801a7d0202c4800a0244500036080141b22571480383581bc0064080009508001250da03500140800c61001c84802a080d0990001308034ddfe98005008005151e81f88046080006d02b26c8056126010003601d264018408008dd089934802430f21c000c09214f900003c800e0801d63002e0081f01ca16000260ef3cc00f008000df03d7a480342889e4000c9d53240074147374000608051cb012080805808008f9c5f610801401b638000a1df1840044080b3e300017c82ca080059f01f8e881d40ff5b002e60800af30fefac803c08268ed000aa48018080019900d4ac8002080df690002a88070,
  0x3a8740016273be80050080c83f0004d88040081394f000c4880f63978e40080146d8c013607ec00002c3233d80034023c400240080013d0495c0817008001510153a0805e080acd900015c8050d34d94004c0829f8d00006c800222f94800400fc49800c804c718012c08002e7211e8081e0080ae2b0001c0812a080092313aafc80240800419006534800c0890c8500003c800e2d8a5000420851361000064800c0800c110250c48034080ab0100063c801804a1fc00380812761000d4c8022080aa4d00be98c06e09cb1e700001c8202080074f005f8880a208111170004d4811625f5e802aa0687fc02122c2640001c0393a80008080003b08000c1054ad9004e62641c00463d1d3000200800b570192d0801e080015b00c9f4801c049f4400600ef5d40018ccf1a400720800277010f0880800801bf7024bf881360233ac00021bec080094,
  0x81fb00052c3732c002a12cfd8001a08002654ca324813e13bc6800400a87f80002531c44004c57dadc0014080028100bc84801802d3bc01080209b4004c0800f5b00a3a4801802d0e40018080183b001bb48006080d4dd0007208048080009d2ca6f08048080016f0a32c0806c9e4dc8000208ce64009c01a1740004080033b02b1f480060800871002898816e080179f1cc85481a00c0f1c035a081686d0000f880221b882c008c080cf4d007ab48096080031301cb4080160804e0500b814824c785f34007a080055700b1888012194fb4003a2be7b000082e38e0001e08007d36e4cac806408000ad080010f37bbdd001417185c004c0817bd90000cc800608002950800355006811003008016150237f0809c074028006e0354f4004608032b3002d30801408a0853000058801808059b30003888064080077901cf50805408000490a4058806008672dd0001988032,
  0x710c00094080008308000df1ac29900d4052a3000180807b010007c0807206175c0028080544902affc800c083486700021c81380800c5f01857c802a08000c181981080f00801021153810805608045610427fc804602e33800080808e79001898802a7df1f4001e08000710326188118056568000e44e694003a08026cb0a19588024080385f02fbb080cc0800737005778815e9194e400060a171006e408024c507f588801208012df09d774807008044ad001a9480020800b03003bc080120801dc506e0fc802808248270007ec80300801faf0120fc804ac19448002836d6f800720fd20c003c0803ebd05cd24804208343790000a880740beb400016080063d003b04802a08000830939c08060080040905fa00804e0805fcf0020dc801aa61870004e0800fd10372ec81ba0238e0000e08050450366ac80602fe0fc00d206a6a0047808043270027f080680836fcb000260807601b51c0032,
  0x2179fc0046166c20004a08038d500e2648040080c9cb005cac802a0800a1f179e38800608003d702dce480e0094ba400a608002dd08004d5009061003008005cf08005f30033c1003c02d108005a080094d2693c480aa08005bf004e408286080044f06e0948236080a2f7000208805a08004cd0411a4804608018b30506b880860ba74c1000004804c14da5c012e7259d800e4db4ac0020225bce400140911bb300002c805408007c900d0b4802427a90400120f87800016080251900bbec80120802a97001110800cc85b78001e08013f900771c803638e71000200264d00048080184d13bb2080100800119717a8080de080134f1d469c804812e5ec005c080119b00d41480ee08001eb28c7a080c838c0500292062a84021e08029a100077080840baf58000408000b30ae1e0803c70fae8005a0800a817f68b4801407cd3c006a02f4d800d859995800e00840cb70005988024,
  0x808db500183880c008010730015e88138081833d0014f8807230a0cc023208023b1000690801808000ad23ef20809c5e189800a21fef9c001a064ab0013ca6e1c8003608299c90000cc80920802c87003148801e04886c0010387cb400300220a401b208032b70014388058081d869000168803c10cb60003661d07c024e694ec800180881d970000588004080354103b9a0809e08c794001c080ddfb00138c807a080003b08000610be6b901e0080012508006cd00f93900dc0804c67030fc081b208024cd0200d480428627980036020f84000408002e307b77480360896067000018801a08014a100798480b8098ffbb00000c801204cef00018080340100cc0080380428b0005e044d3c01fa08000250800161096aa1003008153fd000680802426085800109d8e88008008095b9000a1880240d0150007e0801a03004fc480160801d7100c1c8800618006c002c082ad8b000bb4800c,
  0xccade8000615d68c005c080008308000c714e21d0012100001f25cba082b61132ec001208002a1005fd0808025db90000a0c489c009808010910015d4801e03077000280adb8001020806bef000384800208057b500123880c00a93e800100800fb5002d7880083b50b80040043c080050055e6800820247ec0102046e6004e203d5a400223dcb7800440d42f0001608007e10c2cac804e0806221000b5880ec080238f000f708036d26c04000a080217d05031080320800e5901058c80781199ec0142025728000e0832ca5000214802808009771b19ec8006080067fc814e0806214f38c000a1d5968001a2275640022421bf0000210751c005808003473015548084080e609000174801208004930355b08030081aadf0002d08020960ef0010c0808021000d988050080319f00129881084aa188003001bf980030,
  0x8086090041a080c008002570ac560807e09e5ec0038082f2450005fc81ae08064c1007e48813a0804813000a6c801007e834005602af5800e808002f500e0b880e402418001102fbc600006037c04001001e15c001e08007450aa268804289cb8c006e080052900b06883c02643c8000c080125f001100802e80847c0024080003d04aff4804208008bd059cb8801e0d0fd4001e080006d08004250c26a1001208014591fdea480182a2124001e03c39000aa08004a300a7d4800c0800d1f08fb548028304194011401f0a4012e0800089281a70801008028bb002190800e051d94011e2374c800381f58f8002e0818215000ce4823c0822765000134804808017c90d82b4811819182c00120803217021db08042080051b363c8480200800c2f0018c480120800ab50ed18881ae046a1c00b6080042d00ba40832ad5f7dc0016080006708000e514994100ec6219f80010,
  0x8157490015f8801c67d9a00008201eb0008e0802e6f015d74808ccc417400121c1a5800361d1f5c004608b50000b00d4fe000040802851038a48807a0800e9b1559bc801e080249b02df6881200810349004a1881ea06170400bc0801cb70054ec8190692cc400181f491c00320a8579f00000880120800c89063c8c80ba08009ef0063d0800a08003d7019c74803e08012af1ecd0080042c32c800083bc318001e080028701990c8076080116900ce40803c0881cd3000078803c0800623014910804a5379d400222065380056080121d0032548022080720701c6f881c40bf6800198080cef500013083120831a7b000094804c08014e3034bfc80180315b400145174b4004608019a906e430832608005cf080085d0034e500e40269140004080026505de7c802608071c90002f88022a5c54c003601bd98005626e85c006c08000e3080029506b5350010080263b001c8c802a,
  0x8049e500787880480872c170001388030080001f083b0880a4080006507c94080ae081b69700020c802e232d880030740808000c08000c52305b080260294ac000a08007eb05ff70804208007510836ac80560803571002600810803b3b000be080010f031d4c8014071b54001608007731e9f60804802c7300020080be750004908036080b11f003cec807008006fd14319c803c0801981080cdc802c0802ea3024844802e080159b08905880c608691c02ca08151330003788390070818001211bf44002a644d6000320800f6b157c34801c08006d90c533480320801b9d022ae08096080005907217c802403905c00221fc84800440804f1902f4e080122b7aa4002a111d180048081170d000808815a0800bcf031eb4817c6c4f4c002262d138006c08003130f3ed08020080061100dc308048087f075000040809a22071c000608034e100090080a8081073f002bb080241f6ab80068,
  0x8053470012e8801802b4c8007e0800c6d008714801c6444e40066080026901b0a8802c0cbf30012070b130022c070ed8012e0803e1d010f7c80fc0803ab700082c800a08005272c4ff080c6050d0c000e080120d004e68800a2ce98c001201e270001205283c000c087423100018c802418e6f400d20809a91000408800220425c00120800815356c60803408000bf08003b903e8c900c60540b4001e0887e93000030805a025554012e0800da3302aa08018080036d1fd71085281dc6e00064056a78003608004cd002f7c801410bdcc0004080046303efac8006080e4f5002d908018500e80004408009594277788004085293d00003080724e6954000c084709300003c8030080152900215480741bd37c004c823b9c001808116f30003cc801202cdc0003008000e908001250749a10030085154b000300802c23a38800280310f8000608002230770ac802a,
  0x800f0d1c4fe881401b4e080024023a7000104ffdd00014325078004620385c006c08000bf013df4801a0804fcf001970801cca22e8005608018550ce65c809a08003053f1068c0022a637400360800be1044978808203e6f400a4080035f1ced048066185530022e0881a4025608450cb00007880440800acf3b00c08006089a8a900004c802403433c002208241970006d8804e083fe0500006c804e0800ad90098d08002067e3400de0821049000ad08060372e9000b40804d2f006e7880d00255480252304c5c00b4be45a400da0277b8001c12bdf0003c0d3308003c03fd80000208014b1017944800a08013eb35ca78803c0800d3d002a30801816bb40005008003c705ed208010080005950640080301ba920004a03d65402380800133080030502a0e50026080060700f65080180818eb70001a0807008018df0015c080aa0801343001bf481aa,
  0x8008cb057c0c8020080121f3822bc804208003c708004bd005cf9000408006077cfbc08036d4a27c00420802a1d076170810226ee0c000604be40001e080025903402c800e49e128022e08111670007e480d2059b280018080031334ea58806a5b61ac00360807f6d0037f8807e080975b0038f483f644eef00042080003d080007121f8f5003c9ec1cc00543ec43c005a0801a510533288050a5e488004e046c2400fa0bc838007e20edac00147aea5c000a080001721699080560cb4d40018c9f77c00a20801edd0618508004080017f0221888054082889b000180816e455cc40032b75440005a0802f4d00b6a4801e3767500006cc01b40012080c2530002e0804008019990a602080f87de010008a093f2c01a422e52c00600800859011cfc828097a934006008014a101334480780400ec001e08000c7080015d015f19003603fbdc0252,
  0x1aa9380066080061f00dcb480640873d8700012c80360e13d800962c5d640030080a60d00027c800c08002a108008ef0066cd000e068f68000a08000b50cc7bc8006401da800c20801c81043cb4800a7aad8000060824ea10010ec803014df540060081415b002c64803c084b98500039c80182399c40104035a1402e6084e37900022880c6081e4f9000c54833008a137d00002480060844cf9000420801e9220ec00360800071080009511f749000e0805e31000c4c80608e753c000c09b1f400781e436c0012080025700e9908022080259300501c809e44011000180800a67006f8080a60800419106cec802c08009850021dc801e08013ff00e120801c08384470001c88008bbea18003c30a5200118650130005008020270014f080cc0800805005d08835a080096b00fdb480c60203c800b80800d2b00d938803808000590d0b3880843c7b1001740800d85001d188090080348b000448805e,
  0x822d80006154eb402f645acf0004c1e8ce803c20800b570d375c81bc0826840028d7f4cc0006080253101e960807808199910006908018140100006c0800d2d001c68805a184734000821efbc0054080016707663c807c080071330fe7c804810bd8c002014f944001c08001e72f8cbc8012080493701dfb8800e08f3bc001c100001f1593fc803c1526c4001e08001f7009330800808068d100ab8080600871e7300004080b40808c5300044880400800bcb0d0fc8801e08000fb08001a5012c6d01140800fef030c5480f8086971f00007c8064089d5402c6082fc4b0001d084fe0800529019ce4800a0295e0004a077134001819a68400643257640024112df40024080021d0800427009205000e07ba2800580800989016ba88038ac56c80078c06268004606509400140bdb9eb000004800c2a3e9c0034080620900306c803208477d30002c08024,
  0x92b3ec002c080812f0057c4800605d35000420343f40010080048b031b3c800c080b65900525c802a080004308001750c462100380800301861cd08064b5eca8004408000b502ab60801e69352400d60829719000828801a08000592119b48070b21574015808098b900034480542fbdb4002e08000ad6462f080c80800a57624920807801caf005940800581064aa880640802b1306fc0080080800f7f04759080840802e25000928803408000b553c88080128c9ea4001208001d30195788054080043f080044300beb1000628ef9c006e08032170282f880169e45f400da08013c3004c1880160800bb70054cc801a0809c2b009a78808e2809ec00bc080463d0003ec801640279800300831645000588830e3edc1c0072082655b00009880901363780054080026900b480800a080125f06bcdc8048080b821000444803c058b0c00680f0f7400040800bcf8993f4802a08000a7080058f01a9e9001208001330128348006,
  0x8000b30fbd30808c6b501800180811ddd000278800a1472f400780808f1d008a6c80420244800018dd961000020803379008c8c800408087cb002b4480542b57ec01220801741006fc880060379f400280811cdb00096c816e45f420048808074fb01b8f0802208003f1003a2c800e080585d000ad08070080021d0318308008047840007c09a5a8001e02e314002615b44000e42a5bb8002203828c000608046330214988054058c80002a0808ab3003b9480f80802e0d00a90c80060815dff0016908034081ed0300106880540fc2a0011c0467d8003608c0a4000c08012c11c79bc800408002a5008724800c080062b02385c804a0973cd100001080d85000002bdea20c17408002e3009d88804224286c00960800871002ca88010080229101201880e408004a904f980816808000892fd99082c61cb94400243fc9ac006a08009e300d03880060dccbc01d4,
  0x80c8b70002e8805008005cb01bb18800a097b49500000c803c059f34000edccf90002807d580002c082f5450000f8801e0433c4004c080042715549c83424ea650012e53f17c00f0080e7d7005ca4805a0800ac1002d208046080139f1500e480b4025be402a608019db007ce08038280df0008808027770cf06080421232ac004a0801855001a488040080021d00d2a8804a0d9b8c004608169a5000e5880449336e0000c094686700003880340800f43002460800801fd50000c08009050aaba8801001d8f800620800335034c3c81ae536c580144080632f004950824e82e4940102188030001810b520002e080022300738c80302c808c0024080055701cb54800e080207705b280837237b694024608072770007f0804e08180a30003ac8012080036d01dbd080340d48c8002026016800580f07f8003275e7ac001c0804f63002afc8006,
  0x800ce30054ec800c0bceb0700000480a608034a50015008066080684d00038483fe08001df042b38803006bd28000408003fd03eeb08036082f4cd0000e4800208001850800595018561000c081268f0000e880640802a1302568080202d4040010c16e768002a15cd8c0062081ac330016f08012a2ffbc006c0801d4b011ccc800608038d502439882ec08001e7008910806c0844339000348800e0c979c004c08134270022ec80080807fb5000b0c80840800b9900772480cc28c24400c60803be1019798802e035d9c003e0803d3f000eb0809a6fcc24001a0219f8005e08025ab0012548042c83778014008025130b3fd880ee039cfc01bc91794c0066239bf800e00806ddb00305880100810f0d003eb880440804d65002e6080420857f410000ac80dc080040704cf5c80d20b1600001a034804006abbb31802000560780016080060d040944800e021470000c080254b001ce88040,
  0xebe740384036ca4000a3397f8003c021390003e0800e1d0016cc802e0803fcd02002880240800c890374d08068861340000a0803cb5002fdc80c2b45ee8006a093f2d9000024800c44802c002027800c001e031b4000640800cfb00ca68801e08016e1000eac80320812157002f78802e080033b02d984802c08003a97aad1c807608027ef03b178801224ca4400200802f05092b94800c0dcdbc00100868389000024808cb3418400d213346000ea1fbfec00340803419001704809e087303100012880a64f55f4035408008a556520c84760666c800120800509017ad48004080052710053c805001cf24000408002e3042a148050080b2c300b9fc80cc081473d000194806c0801a2d00215c80660800cf112ec688028566298005606694c000608006850064d08078557a20005408137e700038880100802acd0059288006080092307f83c800e080d2c70006b08006,
  0x801ba7002200800a3b12340086081523b00016080460801837020d0c80426c243000240822d77000498804a3a3fc400060832c4b0004188064080095501146080c8080130700c79080641aa0a8001873c8d800de08000ef080026b03843d000206a7d8001e083788f0000948012080031d06f74880120801bbf00c14c800aaa9f400006110fc401d0079afc03ee08000ad054b588054080296f0005d08002084671b00008c800a086034f00007880d40801565000b308024085ced500009880ae08016cf011a64801c01b6fc000c1509cc003e52dda00210d744400142196e0c0012497ce8001a08021fb09c77c80640800251014d54800c0816f1f0001a4801848be5c00722d39f0001e06549c00020803fad00bef0805e0800581a2fcfc802c0800ec30016348084080321d03a78c804059d69c0018056604002c0800da3002b4c806408b344100005480440800241080045500b02d03fc,
  0x27330001e0d2ec4001e08069a3004038803c02b020007a14f2640010c1325400aa0801a9300b0c8808866ec280024080045501c020815e030fd401b608b2b77000038830603b9ec00100800053077ff4800642c18000c6486b640006080049306421880360dda9c00ec441b54014403c13c00425977580052080366b000654801408016bd002224805a08015f70e1f28800408011fb000e70801a03dcac001c02fc7c000c0a2e7c00180847051000114802416452c006c08003fb0099cc8006181ad000180f1500003615dd0400123d7250001e08013490a56cc802001f2bc00d8082e75900025c80fc05cecc005a02d7a8014e080019900a19480127576f80060080010f080025904c5a9005c036920040610b8dc02e20ddd300060105990000608070630002948026080227f000b38803c,
  0x8085fd0035288020080a931007828801c408e7000180a8a8000560802a6d001d3c80be081159d00031880e608482c03526c3d0800d88ecc9801401884e8012a08043e70008c4803c08008531fb804801e08996c700003080080474a0000c08631bb00005880420800ad94f3b7c807c08003a92907b4801a10184800060800eb10b270c80c6080160900a0c0801e081c4db0013e481a20800071080010d0b6941000c6765180012084e04004a2186f00094035c88001e11c784003e08c9900006a77bb400640800133080043f01b24d0036119d30006808000e3080013d033101011808025930021308398080154100b7a0803434a148002c0efda0002408007b5003638801e1aabbc0046080006110d7908026080c0d90002b4800a08a82f900003080680800137565ba080c4081b77b00118880ccc5ec80004408016450359f880c00b23d80096144f2c01980bf84c0046,
  0x8000a30676d08288080015d01a680820207956c0008080236b0067948012080028100e128802a080e1970021048046a490280056038f74000a080017f03274880425c4ec4009001ddfc004a0d0ff0002e29190c01e008000c7018ffc8066d3a568001808018f5003288802c081b181000b0080040813adb000558809208af0f700009480160811147001ba8816a08040b7007c848526b7aae8001208303f50005ac8074093894d00001c80360801f0d00581080062dd45c0018042fc400720867627000110805803a5c0000c0805deb013ed8800c0802683019950801e08034d3000fe48024130efc003c04d724004402e99c0006d24e80000a08220ed000f0c8078aa45dc0062080139103a2f88006080062b2ffc2c80240d9e44001e1bf9c8007e0802af1000d84805a072268001808000430ef458802e08004193c60cc80963a584000e00800b8d062e00816c,
  0x1c548005001b23801c208006490045c480480f0e6c001608001f79d8a68802c0804bf10012d080420802afb0a7084800a0c5cb80008026fa800dc0802d49049d10801202d03c00260802d3b001ca08084080302307faf880540801d1b0025f0810808dce0009c0435b80046080164f004194815e0803afd01c060804e10073c001c0d9a9400480886095000024800608016d9008fd0807e080444b0467348008080023b008464813602c2c8017c0800301010f0080ba20b48403c41f7964000c08622850000e480560800269489f40803408009eb0026b88020080087144c60880300a88ccb000008801c0803f6500f000801808075d1009570811408002090f6e288080cbdea800b417ecc0000a080052700c444800204a4e8006697bfc40094080021d20cb8c818802b424001c0754a4000808026650fbc8c80540802b31002adc80060800dfd001be880c4063d200008,
  0x800b1b0057e8800a080260f048a148012080092b01c980803635c9f4001e8dca38004e08006d90173c4805a0807a9b0010f88014ad9c2002fa080b15b0001c4829e08b3cb9000030800e080059f01b604802a0800c25019dc0801608001b701ce9c80803a843c00280800fb523df84801208232bd0007e0806e0853e400d621cdc800f62c7fb400ae08163f70002708008080015b02cec080645ea3580008080230b0305a88006050ac40006022330000a0a530c00e608017b30041f080b4566558001c04c17000381e8ae0001c08006490a2d388198080162504aad881d413d4f000f04da09000840800c6100ecb881200752e8003ccf9ff0000608007bb002a0c805608011ab020878801608b565700002480501f71d4000c08000f10b93bc80066661d80012644594004808c35c004e0800a9f00335880788760c800960800c41005aec81ba,
  0x80d1d50001bc807408033f1014bcc800424006c0018051bc40006080017b009c00801e0800305560c048054c5bb8403b0752b6c001c0809e3b0017348008080023b0b10ec80ac08306350000b480140808ec7000334801208012af006350801e19af9c0042080085f002ef08028124d4000f608005279f70a480d40af6fc01aa829258003645962c00661adca0000a080824300f44480c80d01b40012080164f013738813c08005e70185a0817c0801147000ff880e208011c3001c2c80f8103da400286d161c001e08003f53b194880f0080006d080009702827900fc08001b10192f080680e6d80001604fe0c000e08009f7005ba8801e11b784000a070758006e01e4f4003a06a4e800780803e7702ca4880440804c930019a080ea01da94016e08421750000508144083e58002408614890000a080160cd6ec00b408011270e6c048042080007f08000ef04e4c90068,
  0x2517001f410c0e8009a084cb310001bc825424769c01ccb95d3400142d9e0c0028080015105a7448002080cee70009e880640805dd3001a70807e08049e5004d7c8024bf49b4001a080006d0bace880780e7f68002a08000bf080012508bd550028040e6c00500810d3f0042d4801c0f594c00bc0442c40004134b8c024e0803b3901cf1080a008005a7005610803808000bf01b40082860800d870456cc81763b600801c2a8c274000c080038b74516c8018080b56f003d6c80100801051096a14802c08071ef002fec801e64a04800960800aab025894800408786910000848018965964006c03f00c003c0800097080046905f0dd0084081477900267c800608127bb000840803208040670056ec802808003d7080075500518500320e9d5800d60857e5700011480505078fc03d20c1d680106106554000608017bf001560807e08515ab00006c801297ff80001e9c8c1c000c,
  0x30b9800e20801e01181e3c8066080da77002e6880300e8f3800de03bfc4003c08008710f3cb481100834c0700061c82800549cc02760244380038080b8550036b880540408b000300800481202d30801e0802b4b004e3480184b5dec00820ca20000ba05616c004e08036af003ff0805c01ce08000c95ffe00042080ecb90024dc800c8fecc400120807d3b011ea08016080486b0006cc800e06cf08006407833000540c0168025208097c3000204818208002bd01390080840803995022268828008001bb06a6f880fe089626b000074804237c82800de0805a2f0018f480240b6434001608141a30038b8802a081de850015b480560804109002728800408005cb25bcc080d80802209002cd08006080004907761c8026082dc790001588046087dab500018c80c608003d7564960802c0812f490007e880040802a6b00aa40808408000e51959d88036058eb4004a080022d2fdf088034,
  0xaa07a400fc0800259097574801c049cec001208003f50b9f28806e0800e9b0d9274803678f25000c408025bd0702d881c20734c4023008001190589948352989040002a880c74000604c7a0003e9eb27c002a08083410012b0802a0804a41002e64803a0800c6d1fdc58805609ce10900001c801e01bce0003654b5ac001208024190118f08064cdc2d8004e0800dfd0445a48042080062b0099a8800e084a1e9000374800a0801e4908d46880e0041d680096040d14006c081be7b000974801208047050038508072c6924400a0094ead70000248444080a3e700042c80ba7f1f70000e080110b001bac800a01ec00001e3707ac004408257c00ba0802a8b002098801e0812d19000a54800c0801d99002b3480184da6dc0114030dcc01a24e8238001a0554140024348b54004e080c9110011c0801008009d902f2e080240430f80020,
  0x80065b0b58c080980805b490002f08040080fe0500225080b613f9fc0364080c42d000a5c80a208002e31dbde8813817278800b0080018d08002e7074d2901300809e53000468814c044410009c3f71680018090df5f000038800a1e9d5c001e080006b08000df0510d900c2080356f00083c801632f898001408000a308000b58f23c10030020aa0007c087ba510000a88044035a2000a008000c120fee08044080d6af0006e8803c0800259259d20800408b0033000018802608002b3005e4c800a080026500bbf880b605d7f405c86d154401ec080047f05925c80e478a074006e03dfc0004e0993f400040498fc001e394aa000265c596c00240804903021c2c803c0a1534002e08013eb01294880440805cdd0008f0808a5f9d4400045741c40038080010712c67c80360a7419b0000088022080116f4e0e04802a0fe2e0005a08006794dcc04801808010e700759c80060805c770066308002,
  0x100006db01d08801408040df000a4080661cfe1c003008002b337de3c802408002d7041aec8064a17d8c001ada39f0007808001fdaf3de0800c0801697003748800c080b11d007310800a1c7304001474acbc004e0e2d18001208aeb7700008c8034080006d080010d22d8d5002a0800a8101aad880c847cd58001208024170019c4802a0802c41003b30802408006d303095880540816c4f0001008010080004996fd20806e0c083c001e0d9dc800640802a9d02670080360808819002514806808027550082cc8142080085d00a14080e00d2e8000ae08022b7000e5c81c214396000de0482ec0472080076d00c600809c021d080008a5ef680012080165500e36c801208004d5027230802a080050900dcdc800a080097700fe888008034298005e01a394004e0803d970113a0808a23adec001e0524700018022320003c0800e9b169a28805a0800265196a948020080d069000824803a,
  0x80b56700084085480801f85001490810804ee2000e25083d400260b935000162d79d4001403ed34003a3f5a78000608002d734638c8014060e54000a0802b970033008020084b51b000140807608057ef00e9dc800c022f74001408018df0188e480041766c4005608005170248608046080024102fcc4810408000e508af3481745272dc026e0801e4d00c4c8807e0641f4002008005e700fa54807e38623000400f54f0000615f72c00240367bc007816c6d4000808126a700011c801c02e914000e383848001212abf4003002e9b4014208047bf004da082be080862f00bf1c83005ed7cc002402403c000208979150000288028080048b08004e10055c900781a3bc800260800469005b1c802a080069da0dcc880360803e3300f254804ecaf4f0001c027a38005c605f80001006312003360222cc00c6,
  0xcde7c0066032aa00022088ef73000024803808402290000dc8016077a0000620580ac000a0800167033798804411f1e0005a06f31c0006083f6f50002e08012029d44000a0803a2b00730880e60802221001034802e0801a7b1b6d8080a408001c9033bd881360802e25003fcc825a08002ef0ef07880a809ccf804e015fe7800469f0aec004e5431e0000c08016c309ca688002139b8c002808082490017c4800c0314940024080157f11d21c800253f630000606808c004c0800a6300420c805008005773de50c8088080c3170005dc80323af688000a08004fd0056f4803c080012509f63c801806ec3400421dca18002a01ead4001e080e0b90016c8804e0a8534003202a508000c3ca630003008000d3080079d018dd100e8c288c00128369fd0010027921000143dbdb8004e1dfad400fa0800c77002358803c,
  0x8039a105f29c8010155f0400b687b2300034080bcb90004c8811c218470001008007c9003f30801e1a9a84000e08026ef000bc880183023c800460a0bb4000c9f8cac008c093bec01022f0d38007608039b3000dd4851c0802303019df480b4082fd850001ec802c1e8b6400a60800aed00496880500801445004ca880ae0351440006080177b03e390802a08004b1023b54803a0a7e380002080631d00094c8022104940003c0376f8000e08008a512e11c804008001e7080061700a0d5001a10b368007018c97800021967ec0016080042dd92bb8808601b0a40066032c30001e08010c1000d84805210c230014c02333800780802f110009688054193d0000d8084790000a084f90d00011484160801181124670809a934f44044a08134470000d8804208012b300acec8002169cc0001c08001070800595010cc90050134c98001e,
  0x29b47c002c8dca6400301fc23400660800449003ef08076414d1400f211cf80002e7aaa44002608012d1000f98803408000a308001c10197d1003ca674a8016208030d108e37480144cb164007ea77b500018315fa00030035a80008808180bb001650833e0eaacc00a20804285001e50803a02ef1403da088636900006880040801741004c808066080377f001be4802008043250007cc806a080002f5e40a080060888fc3000084800608001a508003df013f3900180823efd000768800608005b33c4254804e081f5dd000750803221c404000a5347c8001808687a30001088026024374000a08009350064c880aa0864ac00360b15545000008801e0f57c4004c025fbc006c1a12f4004808001eb23e434800e08023ad0895f0801c0800623032ad8806c01d88000180808eaf001890801206ba54006001ff14005407c1f400d2019f200002,
  0x8087c50005a480882fae1c003608000490763b0805c0800607158078801008013f3001d8880263b611c002a0800257bb6c78803a0800251089e5c801a09fa7002c40211a80538026088000e08004a903996480300800c830040c4800a08000df08001bb02bcc9003608002a524ebbc809e0801003366760801c0802db302ce98800c08119a70008d0802a08104bd00153c801a01bc3800c071d128007009a66800140801ca500b240801e1b4cf4001c48dd94005608025e1015f2080cc021b78001c01b21000a2080ac6300a98c805a08011ab102ca8804208003d7005e14803eb944e8049c08003e52279a08162c34314006834895c0048273ea4004888f96c0046106ce000aa021934000a020868000c0800abd010aa0808c5858a8001008006fb2f3b68801408000e3013600801804cdf000040802b13000a38800e038fec00be0800329008730822e,
  0x8005170f1704800c08010a53c7914809208d6f81000050804608004e1011a6c80300807255005a2482000801393030304837c080052f03db54806202285800ee10535400140804ee90028f4813c081a02d00039c8042081489f000f7880120804bad000ccc80c80801567000b8c8018ca77d4002a080181d0054708102083ded300014c801208005b3002e188016085dbb30000e480420804729000dc880ea080130700435c801452936c0016080004f08000670470710006087deb100003c804e08016db0027a8802c0230300030080769f000370818a0800047080007f1f87bd00900aa6dc002a08006490045d882a001e738001e042f0c005c24909400ae08225050009e8831202507c002208002a10e4bd0805a940d9400020800463014d9880300804b850003c8804208024cb016294800a0801607029be080a8080016f916ad0801a080208901bc8c802a0800a31029ab880ae09f46c00580800be913c8cc808a034d28000c2fac300032,
  0x1c98e4003002199c005c2ebb9c002e04d508000c08040db01b0608038080735b00083080280801aff0158a0800203401c003a08007c90111a880b608030cb03721c80300dd9ec00820800119080024102db89002a05661c005a08024bb00d110800c0800137080015b0bae8900448f9f30000c0800bb70018e880e40807f3900023080460803209005d84805a08000490a45b08084080157f098d188020020368001c0804109000d50806001a550005a2035d400de0800bc33ea8a0808c08888ad00002882b60806785001a34840a0b820800040e7fc000ba08058ab000aec801a080d45f000688800408001392f6310802408001510680e8804a085396300004c80220c513000420800c1132f82c8074080166d0eb804800408bdd75000054800e08002691a73a0800602b54c002208003cb00c090801e7510a400120802eb7007ad0805c0f63b8001608029c300228c805022f0f4007808000bf08000ef33e0750058,
  0x800713006f6081fa4ee324001c08dfb4001e13d118001a082f6dd000844801e0f50180070c2daf8003602007c0018027504000c45494400200cfe8c00280801e4d02298c801a0967f6b0000108006b4e44400c60d6798003c08033a10005e0806c1aaf680034080eb81000de0803808023ef00107085b808001af080051b019c4102220800cfb0e5fac802e0800e0906bca080d2218f4c000e0800fb5000ee0800a07d844001808018c1085ecc80600889b5b000114801a4d6d38001084d488002c02e69000420802ba900100480280801f990060cc809e080575f002fe080100803ca700558080244a67a8004a032a04007608001155046488020153c28005e081da7d000a5c8018080356f026c4c80b0080010d03227c80062d832000f61581640028080033d1d70cc805a03ae30005008000290800061264171023408021d70009b885dc0213d00082,
  0x80018d04f650804a2ff8e4000a0802d65024dc8810808003d7b699588138636078021608008696bebfc83da081589f0001b8801e0800d0362e9f4806c084fff90000348018085a84700029c803408556d30002c4800e080025f0081a080520815c95000b7c800c0802d1f000c5480240a713fd00000c801a09c8c80030084377b000088801005da0800386f1898002e08092ab00173481ac1233ac002a080092b0531b0801c0800905776508801808013c3004c3881e608007e10cbc1c801e01e48000aa08b28790000448096081122500250080640a9a580042080026503e28c80440b1bec00100801079170ff4805a0801d5d00e328821e08003d10b5fcc82800cc63c00481b9ccc003e277150004c080d4830008e880120800ed500108c8018d7febc0032020140001608002577d010c80440803f8b00c5b4801e08006236fa730811e08021af073fec80180ff89400323ca900006a0e14d40186,
  0x801115000d24806608000b3071750805808455e30000608066191d9c006c2065440054081c93d000f0c8014080010102fd5c801c087332d00012c80260800f17044f1880be0801f7b001d94801a0805abb0167f8801e08127df002a14809a08007bb2ce8a8806e0801ec103c91c802203d1e800fc081624f000750812201b7f4013c30e10c006801b64c019e0800251015b9881e0127bf8033a13f50c00080800fd9017ec480100444540006080fff1000b58801a080a9a30011bc801602cc2800061565dc001a080130d436bc88010080006d2e9ed8800c080146f0086a08042d14e6400320800359016f28820a08199cf00017c804e08053fb017af88064080016f08e500800608000b303e1b4807e0804f2d0019c88030474588001a080e55700014c807e1001a8006c080302901285080ac0ee728000208009771216fc80a608018e518bd18803808003550fa0e8803c080039702b60080040837e130000d88084,
  0x800da3006478803a0800dbd00318c802c0804bf1002c3c801e080030503dd00801008da4ef00006080ce08e4091000044825e08000f1579c9884f00800745b57b6881466f037400360fca900030080098f00a0d0806c0214a80022043a34006201c7b000580801c13012fc080845378b8001a0db38c0022106ec000126880bc0018b3e644004e08001cd70e3f0801210c7dc0048b16c6c001450848400520802e6f00cb108090080017b032f10803c2cb54800500800d2b88a87880d60826849000abc8014080550d0028fc8024082a3a90002cc8052080009d0800371019759002a0801efd0f7adc8080085b975000064801e269af8007c6c8a30003208001cf080061701369500ee0223b004ac0806c65001a988016080067f1dabdc80320861c80040087d4d70000a883621e95ec001c070704003c0782dc000e080d169005e28800a080c0050011ac80320800dbd0146208042,
  0x8001070199648010079764001ec43548002408006d9c370208072080008902784c802008016f921765480160800b6f054090803e0800503028c64807c01f6a4031a0801d5300dad880c60fce5400d60803e87028fb08018080035f0207c080b6081fc4010208007e1010b708024080a9850091e880046e6700000e090e74001e080625f000a58802e0451d40078135534002a0aeb28001808000951be4a880380f41c8003c08005bf04957082b608000470ee04480f04a640c007e08001df0165a88062080341b00127c80346c57b4003208004fd0052a8805a08044bd00044c805e08023bf001c088356080b75500128c800603bcf0004e081cdcb0018f4807e722038002408233b7000070802e0564b4000e082afbf00005880362f56c400520801b5919c6988030032aa8006e0b43f400280812c530000cc801825a33400120800469020c88803c080048b339c308014,
  0x80033720ff94803e080005905ed00800c2ed078000a080178d00a65c801a08001390650e0807c7579680068080029308002e70366e9005408001d302edf082f40858e800ba94d9cc0046080017b00cd98805033a088001c08026590c46b080080fdde00040080a1ed0020a080541aff580048163ed8005c0800de520c35083540834753000308809a096358300000c8066080610900061880660800a6f0146ac802608014450086b080460801237001464805456e614001e0669c000180801ee30030908072019fd4002a14e9680074553f70005e08007cd111aa480320800283080049300a5b100100b60d0003608008a517619c8006080008308002ab0e2249007a0a9f3c004c78e0f400384c33fc0166080116302dcf080a22488d4003823d76400121b26f800160800f310b1bac8036085b9390001808050053420013c080022d01d8088242b21224002a0407900066,
  0x80703301ea50800c053b08002a0b5bcc000e0299d801a80e836801ca84b71402c42cbcac006412bb2c00360a4d48002a244f5c0018080085d0216fc80200a30ac001858ac84000408026c30448bc80560826dfb0004a0801c08ad9db000018803e5a2474000a08070a50118388036080e98f00267c8006049260008008000b5ab57e080e4084f4410002f88094080374f001e9081f4080799100cf9880ca180f2400cc0800c5f0d60a48050080029301a744802e080421f01b1208068080500300191080f60800709014794802206b6a000124d84f4003c080c02f00194480420814fef00084080920985ac00cccfbcd401e60803d4301a46880400800f6b1930f880540800175011f708042022bcc003208001f38ccc9880100c9168010208000a3080026b01a8150014080263f0b18bc807608013910123908008080260b036020857a08001a307137c8030100004f032b148048,
  0x1467b4003e4291a8011208335b900026480180802773002cac805a08a323d000030805c08078610054b880240338b000120801ac9004414805a0801e3d001e9884660805f7700126c81e629a360017a081f1dd00033c801a57bee8004c2d88e0004a1202fc006c1651640012081aeb5000eb0804e02c0b400fa080011906b700801e08002a100ff9c804a080f01f0031308006080dbad0059bc800408002bd01f854803002cde4002639a610008e0800199080037104455d0018080025f01e204803808c778f00008c806608004a30268e8809c08032ed01075080de07042c00642acd4403c20cdbc80010080db85000288800e0800eb901b9bc801003180c007e0faa70001a0807c4900768480ee45da40004822e570003e0801723003a3c814a08003e504f960806008e420026412aef800ea106dec001c088696500002480120800b2d24f3d880361527e40006,
  0xc8918000408006112f253080080800f4f006e00804622c0a40020080c1810015c48012080069d0758f0802208004631a39f480da0aac38001c0800335328b608002124dcc00340801f9700147c81621965f004da080127300281480b6c38b90003a08076f10042548096027c90002c223d68001e080b5670057ec800a60df080014080016f009f2080063e58dc008e3363d80014177710003c0a4818001c0800bb9956be08062080259700073c8006080023b00ee90801217210c006c0804eb30008fc803408655c30001748104735224004208012310098e080700800959038b80805466fac8002c07838000e2080021d1c545c82d0080624b003f9c82cc11aa1c002202b74000140800295022e888012080157f10ce4c800a083c0fb000060800608001330f5c4c80a460ce1400120800a1f085ef8801ea4027c0016080025946620080660ab6ba300000c8030,
  0x800035080003b4b25f90018080199900526880080c9778001e83dddc00160802519005fd0800e08014710018d4800608102800a8854f780028080193118c048803e0839113000344801c08005110083c48528080022d0d30bc8038080686300032c802a051c200022d6d22c004eca3a40003e02b7cc005a7f8cb0002e089195d0000b4804a024820006c7f9b88005201f26c00920800107017c00806c0801f67038048800c046690000409a0317000018807e084ff0900003c808c256f840054080772100fa6c8042080059f272608806c538b500010080c013000b70809201bbfc000a080060d005208810e08000e501235480f808cd91300001c85fa081c63700095880720804bbb03f8fc805808001d31f78a4800208017b30a1c0080100800e57001260808c08002bd11b0588022080049d0037d4812c0956fe300000c80200292e400720daa58003623473c001c0831e40026,
  0x800e1701e598804608072c700122480080b228c000408016c3000d74817049a45c00480800493031fac8028080612d0028bc8026066c58002e0800e950c37ec80a40802a8900d0948198082e64b00010480040800dbd001a4c800e08041ef02591080360807d1d00050c804e8c20580022dcc59c002c2006e4013808018f5012df4807008000e9632a9c8012064488004a08000b50333048022081f8b900024080d40c66380016080b1410019bc8012ca21c800480d3cc803cc08873eb00012082d60800b2902bd7c80320805c870216b0806c09e722f00000880280801f75163ea880021d629400ae3faf280064080191b0078c0800e080ef1b002894805a0800b890a3f3080220801871018bac801468d71c006a08000e5776d30803e0884b4000c4ff3640024718fac0048080a7c9002b0c8072080632f0010a08018042490002a5fda8400120810061000508801e080244d00ceec8052,
  0x8009a90290e48016080010104a790807a36fb54007e08001850800295049a01008201c374000604ee700068023fe0002409da55d0000088022080e027006a14812808011ef001abc85ee697d18009408005c911ea40802608115eb00013c814475ddbc00428e755801082b4de8000c08030cb0007c080580803fcd02ed70800c097038001e0800ceb0075cc808a0808ba9000a08803008001612bd74880140c7060000a08002a1005fdc800e5e9c100036024d840010080031d00d80c80060800593a44a98800c080a9bb0075c08030080001f096d20802a95a15c006c0812b870006cc80f202b2b0013e08042190017fc80ac080025748450c815c081cb8b0001a4803c08015430536c482c40800305287d0c81f8091197900002481860803b89003f788024080585b000c0080380802ae3003e50801e0518b4002408020a10e2fcc8004080139d00441c805608046d3000ed8808405e37000064f39c40036,
  0x80413304eab0801a0800ed5072b4480ac035f34001811a804004a080429d000680820a533c84002a0801b59012aa8802408004630c335080100660f000180b3e80001e08149f30010bc803e080030101605881660fb484002c2b8e5401c20710e003a8025ab0007c37a5380002c65dac000a113040000611a3b4001808002e7675ef480560364e800043a05f0000602709c008a080026b0cd1108024044b6800182950c800e66170440244c7fadc0036080b8c1000648801e082ebd100057c800c080b5ab001c1480140806023000544800408096d101017c801408002b31ecc2c80a008ea02500006c812e4c9550019e08001b101d9748226080db230025c8819a1437f4001c8f0e5c001a02de680064081672300054080380800737005ef08090ad34700070080312d009ab0806c043cc8004294e264002c,
  0x641a00024080135700d308805a20ff4c00d81f635c01b20800fa3005a70800a0800481081c0c800c0800989038c348012081cc0d0000c080561f5164006a070bc0000c06946800481350a8006208001c115f64c80160911a9100001882a8080043f1a50d8803a08004ff03f5dc804402975c000c17f90c001608e2187000018804a08a3be5000034804608018d1004ab8803e0800059080056507123d000a05abb8000c07fa7000560800e7d00167c80360861a6f00009883820800239adde64800818fe44000c081fa69000f6480280800b2300af14801e187e00006c08005151846088018080006b991ab88062080ca4b002c9c801c0801e6d01419c801408001fd30b53c8064086e9590001ec8056080783d0012e080540e5fa801544e003004f20800a4928cefc80120800d21002bc880140800ec302f7a0801c1fe618001408001a3080032b021981005410e1880046081a4c100147c802415a734011a,
  0x9d700004c0acf08006c45aad001be0807a69002b648072080bc030002b080900801633001b50801608006a3003ccc806c3e8d7c0092080319f02720880fc0800d8b036790807008027550007508030027ab0007808001611110c080f208001af00c704806c081948900044c80be08006d339898880b60803ae1006c64817265cd78018208000a308000bf033c15000a764520003c08015c500a218803801c1f800100800be1001ba88020054ba8002e171a5c00c808f6b1d00001c8082080004f25a478803e08016eb1d518c809a5cb0c8000e0833fe90004e4805e7dbb60002008038c5060ee0804c45d2d8006ca65b700020080136d0c6250830063d1f000966c1c84000a090c77100003080782df54000360821a9100006c8006679158000618e0dc002608019990024d0817887198000ec0803b7b01703880ba0803a0300251c80120968bcf00001080220800fb305ec5c8096,
  0x24ada0003008002f58ad2c0804a01a074000a054af800b4080023b03fff080080962200010100001308000712e440100201a89c000160912d2f000024804408079f7007ea48018096c8c0054069cac005ac0e980003c0800277080079f00963900100800cf701cc688068080399b004438801e01d0e4009008018d1000d9c803a08000c5028488801408001bb017de0813808000c744ce308006046534020208832000980802897002a70802802f220004e0802fa50070ec801408087f70075f4865a331b38002805cc58001e08060bf00039c8018080183500c18c809e0a9ab0003a081c8bf000504800c080568f00b2d48012076e00002a0803c4f00b0f4802acb7a98003e08241e100037c80420836e650005c88004080035b005c10800e0b4d6c003462e83c00143b40d400fa080004705db1080cc5cfbc80036080313905c2a4800218a71800486be2c8000c,
  0x1d24000a208001e700d3ac80300806caf001d74801c087d9e30000e4811c21106c00121346d800280801ec5002c88805c16da80001c049bd8008c080100f10e41080760bc0c400600800e9b0c06cc807e04ada80066046d6404d60800c6d0018b080160802a4f0016748042080549d00a5608092d7cb9c000a0800167011d4880420818ebd001af4802009334a1000034806a0800025080006d097351027816bb6000161cffec00782084dc00146ba82c003c981b2c000a0800871a488908042127f5c000cc6c0b4002c080010700fc14802408024f500436c80220800251022ef080420807a9b002bd480363d09e000ba8f028c006eab761000540425c8004c8ba3d00018625860001a06985c000c08013370041248012080c81d000af080ea0a170400ba080f4630001188058020bc8031808001c90234d885221ba8cc0012,
  0x2e39800440804ee9025c70803c080138b00522880348832f0008ad8c54c000803427400360918f7500002080420c9be400220805f27015d9880060800c834af484801e0800853002a308036135ffc0096205ae8000808003970554c880ac7ecc900080080006d0800125672531005808084e30009608078080072700de308002080e6ef004cc480be08001d3024030801e062e5c001e0800949045fa8804256cba400a469f4f407500807fed0003ec802409b4740046080580d0003488020062518003a08000f1067854800808011272a23fc807008014bd001f2c8072080043f083250806c080021d016038802a0916ccf000024801a080055704213080161d1f9c002a066f900018057720000c080006b038298802a0829f690003e480600d734c00741a081c007608033f10750608020508ba00046085d4ed00008480122462d000800800641020b708064185cb80014,
  0x81b623001a24805830726c001e080008308001510514510054068e680036080052974441480420c8718005a0fba3c006c08002ab073a348026a5104000220803b11048ccc8150023244000e0928baf000040801c08000430b992880aa572e9c034006d71c0338080d42f000494809c01f46c0028080931f0109d4802604be90004c0800b573cfa68806808ad5a30000588042097f840046080055d058398811408000a71c2d50c00608005d50088a48012080958f000ae0805a8f090400027f68b800f0080592100179880b24a28cc001e080636d002bf88006080258103216c809208bdbdd0000288028d86918000e080179b002e6c80040e990400560351e8001c0801c8100216080de080018d01322480360800823001cf8800e02ae5c00160800be905e890803008059ff002550825a15342402b206581802ee080e129000184801e08166550005e08006035804005e,
  0x854e4000408008590056c4801e84fab0001a082211b000e74801c0eb37400143e6d34007801a024006a08bc46d00001880ce1cbf4c01240406ec02760802803001098804e080015b039fe4802001a5ac007608017f5007440800c080025f028908801a661954000c1763440054671e2400880801cf90ad37c828417b03c0024263824002a01b200001c023e38000c0800da30e91f080e6057ebc001608100b5003fd881440801607001b9080920803ba700b26c80880801aff01908c807208026f50653b880548377b00032091f34001e24b2700066080881f0001f480a001ef3c040808000c702703c805cc6872c002808061cd000d8c801a03d7980012080527300851c800408021c105817c802466f024005c080044f00f424804e080110b005470807c0821a630006a881b8080d867005a88800c0c4eb000360547c40054,
  0x80572300044c81a4080047f01668481480890c230000848128080016f080028702515500240c439c005a080dcc7000140801c298a2800cc0800c83087ed080a808000df1daf60800e4876fc0004080229f0ba714800c0800cbb08e4f4806e41d368000a08000253a794c80500800239015d9c80de5de10800760ec6940008080164501d21c81ae080006518cb40817c08066e300116880167dde94002c0efc240012080dbaf0009e0804e106904000a9f62d0005a0804919000e4c808a0800c4100604881fe5ecd0400fe082287f0011508060080013300c7d08070081861f0000f0802008046cf0010d0805808000490448e080800803fd3001ca0800c02555800580800737613998803e02167400960803a2700a3708016083262f00066c80d4025f9c026a0849efb00026882e60243cc001a13ee080004080010d06138080a8087708900009080080874600034d4f8f8001a082e9570000ec8048,
  0x384a8c0090092d8bb0000248008087f17b00001c80480801c8d0021bc80601be7d403540867abf0000bc84cecc26c0006c561e6800340eaa8000080a9010001608217130001d4803804be440034080003d0422348030088b0c0020542d74006408016150038f4804401fbf4002e08002f5199aa0801808007b514be30804a04b64c000c08073030076c4803a08004810139b0801e08001af0c25bc804208031a9001290805c0800d1304788880280800e6b3af4588072080d085000624833045decc001e0813969000bb8802c08000d308001eb065411006008003b311fad080949757680192080071f0a3df4803cc0489c0014080d9ff003e6c801e08003df003c288028080009d4bf25880de082dd3f0001bc832c08085cd0040fc803a080259f000f30809e0800907b267a480160873f130000488006081f58f000c54801a01b4d80030048a78003c9f6c1000060802a2f00163c800a19ea5000b6,
  0x3b3f8800420881ead00015c80440800653005df482dc080444501be44839608015972174c880c408001cd29ac60805608017270010848060452234002808000ad08003fb0726b5002a036b1000080800a311d1500800a7ef9b4005a08001bb063a3880300822d0f00013880242aadd0000e89366c00040801d5d004d0480ba289ba8000e0800209080033d022d0d001e080392500db208034080089b021cd8801a0800dc70015f48046082f9ff000258802a08005a71c9a64802a08002413cd170803c08ec680042033e6402ca081c579001740806847d91001f608009fd0056f4802008027ef061c7c813c068a0c002408000a708001cd03e66501f20800337005160806e0249bc000c080975b0042ec801859e5dc00a20800a750028788004b499300180080146f0a3710801e1e3504000e3e8fe8002a082e64001e08045af027b08801ea6d404001c08234d10000e4802a08026b300828080541bcca8002a,
  0x67d30003a08005b30223bc804a08064f701ff788006080378d003c14801608002810781b0801408010c1007b68804c080006b08000fb0579310006080021d00d71c806810bbb4000c40d51c01865474f001f8020d2000280818041000390802408006f10035e88068280108004c08000e90b41e0800c08000830800133053629001a08000b50373f4814a4c94c004f8199e70001e099c8c004608000fb080051501f6f9008408005ad0eb8008012081509100056480120f2898003c080046921eac0800608005951a2d94800ed3de78002e080266f01626c8042132888000c1e5ca000140808cad000298802e035d3c00180801c8b0025d48012080007f32aca8804e01a81400423c97c800a8265f68002a1efe6400801677c4001e0800fb5001058802815c0d801344d9ef0007c01ff3800a408000ad0fecf080100800e57095a30808a01eb4c003c507d440006,
  0x80015b08001a318219d001e0800b8d0e54d0806006ae3001220e2b7c054663d7e0002808063e90003f0803632307c00780a0984f00000c805c0806485013b8c8028060a2c001491506400b80801d87100d048096080d013002b68800814a368009408017cb0c2b50801808004250073808026117e740070088cba500002480f8571a74001608182c90001f8800e01eeb4004808028d9025a6c8028080513502f10c800e026fe000600c436000223fbf1c001410f01c000408db7ab000054806608003df0bcca080300800d3f0054c0800208001e707a51c801c080009d080062301d4cd000229e780005a08011fb0010cc823e031170008c1ef928006a216f24001e080009d049f9880d2082438900029482ee084ea5b00016880840801337003ea0804408e41800a808003130df5b880fa13ebdc01c203c210008cb8b068003602953c0010080349705829c800e,
  0x800dc7003a18806a08001b1016ac48272258fa001e44752d80044080d3210007f0801c8063580048080258d042fa8802a1d14d4000e080061100e738800608c5c4500004480a00e34b40030080070900260480f81887c40084080085d1d4a04800c08012b90015d4801c27c294014a080195100123081e2481414001008230d500102c803c02f4cc000e033c38000a08037f300048c80240938dc00120802e970346c88084af8750002a08017f50fbf64807a02ad4800180dff18009c7933a000060840bc036ab8c800008608369d10000d480ac536c04016a0800eb9006c888024044f8000180283f0009c8a2b8800b42b8c5000644eff180086080d6ed001fe480d003215401a60816ef1001af080120823fc5000154800a5214a8002c0216a0000a0b98a4003c08008bf0200dc804202d6900012,
  0x8046df008e6c804008000c7080013702325d0044080c3d10006bc803a080082732028080360800427008d9c805030511c00ae8fcb88061209dcac000602f8e8003c121bd00040cce2b000065b7c1c002008036e300076c800408001cd148314800808077f9000434801c81ebec0072080038f0e7d50803c080007f02095880240aacd0001808000e5080023b029581012c28e9a800900800fa3005088815608006d900585c80503968cc001e0801d6901298080847bd19800282e5bb800240802fcf01dca0803e86b03c002a89b7b00394229e780038a4f6f8003a17211c003e0801bc500b0088108447ce8002e47b8fc00e40800e1d0074c4821e087478006c080011901a6c0801c0442c80018080022300cd388074223fd0004e080ec690003c4808e0802e6f0768188030080005302e2d880780923cd7000018801e080103d03aac4801a08085ff0006088090,
  0x8017bf0806c4801e08000e9080011501b7b1001208033a304f55480540801ad50c332480aa484eb0007e53c4bc006a020a60002692e2a401d20c9e10007a08001b10187cc80820803b030016f880bca255c003a6080002908006df06bfc5009e080065302c4e88040177a980060d2fe88008a080011908006070113c50042db3de000260315a400100800503014994802c0801343003d84800c8baecc00060804bbb03342880c008045f7008578803c080236b00a180801615d5cc00561c2a280016135bac002603061000820bfd9c01e0080040985a19c81e2aaeac800fcad9a5000be7de584007e0da77800720c62f4001862f0c4003208005fb0d454080460800bcf0169d4804208228d90004508006080fccd001194802008122b30008e481a2080022306ebe08020163ae000d21b60ec002808044590046ec807e0805a0100b430800208003710602848078,
  0x8003b9006404801c080cb29000e4c82b44a476c01b00c0254001008000c101890c80082ebe0c00a6080082937cb60809c08435d9000078805c5ba170012428afb8007407684002bc2cf8f8006c110d9000060802ee70a3ca4800e0802da1001268800c24e0f000ac09bf5650000188020cf1858007805cfc8000a0808957005c34802c7af294005e21df80002408002650f12788018080332f00a06880380803f59002758807e3d60dc004271bb280054090aaeb00001080ee23f69400066dfa28001a0588d40064160884078e08000ef080026b00ff71000613f12c01504e4c4c000408650d700002480a80844c75000084800808034c90007948022080509f006c188032080024b06cfdc804008032ed01113c800619cd5800920801d89010cfc8070082588500009c801208000c130a200800808000a7048290800a0f582c00200800ae50608ec8028,
  0x86df0006c08006790c6c7880960f56f40002c4cc8800103b2a28005408004c7080052f003781009808015430049f082c2080035f0b511c804e10b570005605db8400280d037400c61d3fe8018c08003d7003bd081aa0b1ce40086081251d001f3080160349a4002a0800cb915fff0806c05bc9800501495d800ae080010d084bcc80243f7fb4009408002412067fc800e68a490001c08006fd89014880c2055c3400304bd18c002a0800f59001fa0819601a78401da080007107fe00800e03e58400ac080006503267c800e8cafd000040b2b78008608011a70be2c480c08acc8c0006088a90007025ce90005c12d508001c0800d5500540083b4405a38002a61428c007e09d2ec1000018802c1fa5f0004e4def7c003c080429d0045ec80180808aa300ea4480060478600058080018503d230c04a,
  0x80037301d984800aa1cf70000e137ccc001c0806e89010adc805a080089b0111d88008192698000408000e5053a9080c243ef64009a0800b5d00f4c8809208024dd000844800c0803a4b02191c8084080045d0ffa1c803c080048b0fd6dc80526b4a3800f00800cfb012168800e0800593004964805e121320001408006b9002768806c0800b6f2e72a0801c349fc8000e085bac005a02a958000608001cd01c1bc802229b2a800980801b23008c3881aa05da0c044a0811e6f000e30827c9b022800249cef500016080086900711c800c0fd38c00500a7cd4006c03766400461b3a980012186924007a8989d00084080549d001af88040080103f00c888800e0388ac003a08012bf08c8988030080844f001d28800e44728c00760294f00012080220900cfb4803c0804c930024e4802c79de64000a05cb380024080017508001910f40810018,
  0x7c2e5c00d003396c006e03e848015c080000d080006519d93102a60336f400600a80f4003623b648002e0800133055344802645be300082080201102ca3c80c807d704001008001cf01aa84800208006cd0800907002879008e081c9e700069c804808009f5004ee4816e0a09b0005c0800e1d134b28800a0813b49001854803e022798001c038910000c08015252b9398806e0800c736c9ab480066e4970005e02b6a40398426d0c025c080041900872481dc07a9e4001c0873cc00087c6b04003c01f39c0022046170001208009a38bc32c8012080187d008c2880320800607002c7480b40800b8d1690f4804e080098f0037c080160b313c009608008f51450c880f2080420501402c81cc15c6b40008088bd0f0000dc801608008bf0a39508014081f9f70000988088080e8750009188168080221b0068b8824603cb040270080610f0009e4804e17a5a0009e,
  0x89f5bd000024805c1158f4008a0474f805da0804d9501a96480324fdd500004080aed10040688042080076100fd5c80b60800b5701368880520a2504001408002870131a4805808001fd0b5f748096080b7ef000270805603aaec009cc433f4003c2317c400d8037fdc00f4080006508002dd0a77e5000e080623b0015a0806408001a52a2c28806e5b1884000a020bf800240806fa30058e0808a01e6e40048097f27900000c80440805399002aec80240a6d3c001e080830b001ab080641b2988021805582800a6080055d0de1d4800c0c315c02b808014a101439481260800d4f04771880e408008a51f0950800e258bec007c024a5c003608a0a89000030800808003f50ad0c08070080005308001016058e1008408002930800565009d9900e0080673f0004a8801608032cb05e4ac802008025310048a4807808099f100692c80480800ceb06f79c80cc081bcef00075480420dccf00094050fb80002,
  0x59584003c08005fb0046fc80ac084efd100038480da349958002a66da8c00220800137025f50813e249a440240085c74000c080f241000834800e08000ad07bec0803a092b03f00000c801e08001b7897870803008007d302085080320800977009a4c809608002390dc1e082e8087e0bb0000d080e23af5fc00fe6af91000040808bd500691880240800f250780c0806c080768b00f37880509578f800303dd1c8009006bea80162a7983c01ec080b1e500026c80ee08009ad014d30800c2043d8003e080c2030002fc8064080102500759c8024347064000c4234d4003e047588002419d4b000ac02a738019a081205b00010480a2080015b0fec8080fa5838e400e60801c730928c080a60800b89012b94800e0833c3d0003b8800c29a4c000040e578800665e2c0c000e04ae90003c0861405000068803a08010f304d1e4805c0800a3d001ed4801c,
  0xb77e0000e16c29400d208023c901b52080ca0803c35001ee4805a08008bf101c5885b20835a970000848002080014b066550806a0800757002f948044044e3c004c0801ef700252c814a12aa88001a0b69a40090096a5cd00001c801c9fb754001a08005bf02f3d8801608008333a73ac804e080ce2f001260801408428270000f880061f6d0c00360800b1b00fe80807208d798f00002c8186080016f81bf90817a090646f000014801c34de5c000208000a718646080640803e870237a880b408001cd036c9080080803139012e20807c080058f006a38804208116b3001944818808048070259048322080d493006210800203d934007607a820005a064764000208006a10332f8800476302000b00be0c0007603405c002a084163900030080060cd4c4002c1fb2b4005e18012002f40b12580044080029505101080a208aa78900004c801808005a7012d3480240744bc0054,
  0x80d44b000310801c08004fd0124088072080c1ff001764801a7c72c0000408013f301c69880ae01d10c000608015650171f0802c081b57d000158802a49fe94000a081bc85000690802c0809a9d005888807e072e84000c0801da500b344824a08f3d21000030808608033a300fbec8174080013d03423480a608023350130b081d049c67000548c6a880004733380002a0805e1b000aec804401ea6c002a0800067099b908028080002b207c008012080022d007e6c808008055fd004bdc80d00800eb700b55c8144023e5c00b00804fff0374bc80a6080388f0010f8809c7ffe90003e0800dc70ebc4c80e42febbc00a008005510f61bc808008055b701003c80a608070bb00ed0081b20b67a4019208011a50858b8802a06ba1400580803bb9006d74804482583c0090a9840c0046080003d1f3a4080aa08004a30568b4802e022d700018084bea50000608020080002f08000650a59e1402e08087bb00747c8012,
  0x80eed50001b481b0488fec031e080035501da0881b09f7a7800240801b65046be080040800d2b005ad880060804d9b00bd9c802008003fb176a34802ab38718002e080433900146480180801bc5001ca4801208013190041b88024080011508001af0448810018431df0009c097cf8000c4899000066080055704e23481e808016bd1967d4804e0800a9f001988802e0367d4002c080060700c8cc8060266d1401780801b59009eac84fe3aeac8000c0801549043ad080300284d0007e020c34015cd8675c01920812fb30007388050082912300006880a8080050b05cd98802a082dff1000734801208002dd0051d0806c080059f7914b8801e12b074001e08155b90015e0800c080317f009a28802401fc0000420801fbb007cdc800ad58628001408009efa91cc080360805da90006bc802e4664e80024080109d25a85083980801c8100190080180e0c30006a1c23fc00b408d84c0002,
  0x358bd0007202e4d400100800049080026904fe0d000e080049d0eae90801808000970ac0a080162c0934006c0808a5f000ad4800e0811b37000700803c058378000a0869935000054801a0802c17007640807e08005ab01f27c81000809ce9000fb48002205f40004601e87c035c08077a70024c48010b1318c003e2a0da00052ca772401dc2f74e400a6080017f141d988062db998c01ea0ab1e000480800f0d0148b080b006ef50008208028510c948c80142efe64003008091d90034b4802e08002770578b880780803b5902ae2880140801a2f000e90806a08006bbbed64c800e08f2e75000040801008000bf0b23e0801408368570000c88040cb2f680078081c267001698800808001cf0326f88042082fe5100004c804843cdbc004802ac940012021f70009602696c003411e97400660840a3b00015082187fce2000300800989011ec080460808923003bdc8068,
  0x3638c01cc08003ad012aec804404b5bc0046080028d04d77880080803c4f0058e880404c5fa8008a04f734008a080375d0004b0818e0804f090004fc8036745f5800e2857814002c08013ed0044bc803a0801a2100aed8802a080314b02388c805063d5ec000a08029a7002910801e0800e171faeec8044080037303550c80ca680e380006034a7c0014081484f001eac82dca0ee5c003c1a55a4005a0801b31000be0804e08018b3007cb480b808000530c19748024080657d00027c800c143e4400540801fe1005e148018023754001a080071f2a01d881800808b070001a884140802149002e0080486bf470002828d9a000300867361000240801e080006508003d108b92d000608011f506e0e8801e0800f070513b48020080051b005d5c80161d4db000aa080067f06614c81d203b5c801920800ed10ecc3480a833267c003c0800089042354800208004c70c65988004080a0210006608038,
  0x802d9d00074c802e0800bdd03309080b6089f48100003481380465ec004c0826ef10007448014153524000a3310800048082c70b000090805608032cb002104811eb673180018263c58003c08012fd0766e0803e082c19500026c80c60a3bbf100000880180df078001201a57c00220800cf10177c081d67d801c00409f401400a2080078d29883081f40bba08003408001fd2dc000801e4c9bb40012080943f0005a08086418f0400780808eeb0017ec8310956e8c000e080a4750028188028080014b01a028803208006c5003e14809c0804f9100040c80724bf038015a08022630c0fcc802a08007ed0d8630800208c46db00001c802e39e3d0006808001990800377037c610058080094d0b8fb0816208c412f00002480a80800527231f848024899214004a1f0840000c0881e2100003881f8080002b08000e50a1ff900060800aab01c04c8036083b3d70000408064084bffb0000488020459e080252,
  0x57ab000540804b59002478802009aa980046080007f2215a4806e08003a967f7c08004034ea800720379d4004e392da8000e0782ec005e7f1ee0002c08118a3003788801e080183b03cd54802808005655e9ca4801e080e593000fc08014083f78019225a8f404d808014750225cc809cb0c46c00302c43e40002081f97b000488800c65c090007608033fd0007bc800e08002e3351b388004333000002ac0f5940026080189b0c9fa080820811fdd002cf48020220a24029e1c4ee0001805e9b00008095304f000020801c0801073000f7880f80eb1c8000a080136d00ad7c80140800ed1001994805e08003d701ae80801a080f38f00379c80220ab9d80008080a26b0008988028080891b0008e880500808663006d88800402c400008c084039700005880544948c0000408000350800083211399006e10000bf03663480c62fd7d004900c9d500092,
  0x16b71400b402c31c000e08082fd00081880100800e174ca388802008092570082e880160eacb400ba050a7800a40800017080046327dc41028608000ef0152ac80fe02fe58021c9ef08000cc123008021c0800aab001f108022080560f000f0c80140d81b40016032178009008004a908004cf0060a90042080118301da548060080014b080023b076c15001406a8ec0046080002920490080264ae0540024245b0c00ba087c7290000288022092a4bf00000c80240801ead002634800c0800071080027707edbd0048084b4270003b4800624db780030209ef800a4343850012008000d301667081e4c635e8004a0805a4d02dbe4800c68b12c005ea25ca00024080028d00d638802ad153740030bb38fc000c45585c000617c580006e080251301be2482e60804bb30037c88230122de801c2080061797f78480180dc144001c0801565003d8c803061c86c004e,
  0x800a6f0164e880a20332dc01a008003d70048bc80fa18b550005a6697d405961296700004085e5ef00010880a408001af010c6080be25d1fc002c0801afb000a1c802e08017f500423080320808759000284800608016bd007f40800a08880c002c08005d51c999c8064afaae40020086129d0001048058080da770010148002085f91b000028800c064300003a,
]

theorem S0 : RSFrame.seg 52999873000000 52999873997512 0x410400000110500114000114100000414410014410514104004414114504014504104010514404510404514100400404410110404104100014510500104514410110110114414510514104500454554545110455444004105504505514445555514514154015114415555104151501114411554514114515414454511154504504114554555514514544154515415454104515154504455554554114515405554510500504515114155144414514554515505514554154555504515545514110414514154514504554514555514115515514555554514515515515154505404515515504410514511454554555505515415554114414514415514555154514514554555100515514514551545515514514514554515555554510515514150154515505510555514554555515515554455555514415554550154515545544511515515545115555554515544554554155555454514555555555555555554555555555555555515515555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999872991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52999873000000 52999874000000 52999873997512 0x410400000110500114000114100000414410014410514104004414114504014504104010514404510404514100400404410110404104100014510500104514410110110114414510514104500454554545110455444004105504505514445555514514154015114415555104151501114411554514114515414454511154504504114554555514514544154515415454104515154504455554554114515405554510500504515114155144414514554515505514554154555504515545514110414514154514504554514555514115515514555554514515515515154505404515515504410514511454554555505515415554114414514415514555154514514554555100515514514551545515514514514554515555554510515514150154515505510555514554555515515554455555514415554550154515545544511515515545115555554515544554554155555454514555555555555555554555555555555555515515555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999873 * 1000000 ≤ n → n < 52999874 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999873000000 52999872991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999873 <= b) (hhi : b < 52999874) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999873 52999874 RSData.cov b hb hlo hhi
