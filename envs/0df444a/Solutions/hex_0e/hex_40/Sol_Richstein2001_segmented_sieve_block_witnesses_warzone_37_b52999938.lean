-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999938
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:10.272835+00:00
-- url     : https://prove2.me/submissions/b9175e35-b1dc-46a0-87c3-db2dc4c34bfc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999938. Every even n in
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
  0x8003a903c3cc802a100015111389880de6606e4005003b1ec002e12b85000206b50d0002213e30c0038080118d46927c802a034b08003c080326b041030806a08196b70001748060080c3cb0001d480747ff97c026e1d4a6800d20805d4f013d3480147b8ca4002408bb9910000ac801e08000df080028d03bfa9001808003a90350c8803a080003508001df257fc501100800fa703afdc822e80a368000432c4c0003208003a1014644801c1ac6dc002a080187700d0b0800e0808f6500032c802a0806c7d006d60800a08005c901bb3480120800d87081288803c08064db000cf0802a08017230010a480c60800859001c50808c080052f0b372880dc225c00003214245c001608005b31d2ef0801405a6b8002a0819ecb00109c8010088839d00009c80ba0801dd70a4760800e0804d5902dd648018080774b001b2c80060b9038000c059330000c07b5c8000a14ec140030080024b00891c93b6,
  0x3439c003608e555500003880184dba68003a080aee300182480147a0b34001608000b5023670808c15c8c8003a08025190f666c815608011470289f88014104c50000c23ce78001001cdb800120800bb90042b4801a080028722af8080a603e10c02b27165b000080802da9037240801008016750877e080800819fb10000e0800603707c00182f43dc001e3dcbe8006008028f70007e88066092cdf90000148076080052900e4f0802010c7f0001603de6c00080804c07001d74807004559401220439f00136081708f000144810a09155130000108028c15e40002a03e0940018ca59fc002c08024b5000a84802a1c74100030065d70000c0cf23800345d0150003e3decc4028e08d5a80010026c8800ea145644001e080371b0005e8805405c340003ca4a9780062036a4c0094,
  0x80aee50001f48018080532301d554801e080065b002770802e17136c00200496fc001204a830002a080329f0329b4806c19c9f4001c08000bf01314c803caa0ea400020822273000370803a091404000e21aee00030080011905d700c06408000ad3893e8838c08005030bb7e0803c0834ff9000268800608073610031848004080527301eaa4805698c518001010000950c4ab8800e0800eef00fa24802e08002391e7cb0803e0803d91000a1c804c08002ef00b01c80607728cc000e08005db0092208028913ef0001e024ef40084097644004e034410001a0813d1500336480cc080c3a7008b348024a6dfcc004608042430536d080147d3d38018608071ad006304803a0800d1f02e2d8802408001df28f1a0802c0800283064d3882b09088c80072a8e07c0210d589ac006614c86800382b4eb80028c25c6800080802fe70064e8809a0800bf5071fdc8020,
  0x40a94000c2d8c1c00c601c620006008000717d83208068080007f022130c070029bb0009208002e300cb5c80182c1464004202d3e8000c08038d5008180803a0800101024414805089d6a400641abe54028208006a100282081ac0800083d5e1e880ea03c124001c08000830a9d4c800209c7783000008801c08014b7181800802a100001d0eb07480ae080011502e8f0808c08029830a184880040904b0004205d75c00ae0800b65936e108008080017f043940805a080764004e04601000822ba79c0050020be4004c8a2fac00cc080b16500408c802008c1c4500008c80300800a39004054821408001151d5e8480140da3540084080319100271c80528a768001c80800cb5003ed0804808000bf08003d10766e1001a05c374001e05975000e8080247d0018608012080016108001b10358750078081315d0036b480680d37440042080100f0050f8806608f0f170000148078,
  0x1e952c0058533f04004e0800425064ad0802a08003ad1bcbdc80300800503010e9c82840800fe901dce48274080224b10a43c80024c2a8800240800d01032c60802208003fd0534b48128080018d08003a100ef550042080021d4320e8802808006790849a8804229f43c004808522f700006c80ba16047000020802bf9000d348018080010708004e1027735002804f32c000e080037318df90807239f1540030119dc400c0086755300004c80282914bc000c0943cef00000c808c0d9d6c001e08000d3017c308046b4654c01fe080083f0862c88126093730500000c801820814c001ac6047800889bc02800720801a03000a4480381ade14001e08003550d8628803c184f400006080e0e3005c44807608005ad026b08824808009eb002d58801608019fd02424c8032a23ba800a00800aab47359880240801e0b03a3e080260803b9f02537c801e1a6f1801320851d2d0000ac801e082261f000068803a,
  0x8000e508c628837208002c506429c801e080b9470001c880381e6248002a081aad3001364801c08222df0002948002080024108002a5008b59003071879800be95822400448097bc00460802a6d0021a88048080184d0165a8800c080ea110012908032082ee35000094800aad5578000203dcf40054080152526e6dc802828db2c00aa08025ab00071880180711b800580d81f800549752a00008037a300012080040902e7848018080434f000f44801e0c1600000602f6d4001808003b300b3e480280800bb78b1bbc808c080b179000284815416b24c01d60800b8d0510c882c4080006b080016f02bd81018c0849945000098800a03048c002a080001d080009708f701000c0800137019bd88096080003d446514800218f9f8001c760680000203c4ac00060801e07056630803a0803d210003e4807e08010a30d56008086aebb0c0078080033b00bb2480060f83a800460802ee70081e48008,
  0x3b2ac008808008cb020424815e02ea9801381dd238001e75b14c002808164a1001a04801801c47c0006081d15b0000f080120762e4002a227568002c0800f590021e0808a084db5100027481fe4544f001ae08000fb06d9ec800cde10140062049b580016051a74008c080040700b924804c01e654000e237a60005431863800041589d000121a45dc0018058fbc006008008db57d53c80ae08001b71b96008036099d8c0168080023b250bb480fe09cfe80060131c1800060800a67032594802401b97c01260cb438005863e5f800664a214c0086080035f83836082049f065800060802527021b24803a37f458007e08001a3028554801a0800c610201e8803008000ad08000b502873900e8aba248000e05b13c00429cc958003408036b90014108006080033d25f2e480b60cbd6800e8,
  0x20110003a08027c100218480080cb9d31000004800c080da9f000154800408000ad0bf5bc801a0800097019ca8800c38cce0004822f67000540b2bb55000008800c0801d69000cd080040a5d380044096700017482173804240f0f9000ba0815c190012fc800e083bc6b0000408018080082301b070803c080d98b0012c880460eb32c000c08000ad080013704b30d004e08013eb07e228801e1c94dc000e8fc600002a080030528bd3c802e0800283060090801808040b10007e0801a1668f400281af8ec00260741b0005a092e04020e08003550c7f808008080032908003b9005ef10028080022d0455a080140341f80076080040700f744801e08005a70ecc70817c0800d1f003598801c08068090002a0803808001df0807d080f008d5f000280801085098400808c0802e57093ce88072ca470401603be9440036080017f070cc8800e756c040004345c840134080b587000244800c,
  0x80214f0013dc8022068ec8005407dd00002026a2c0000a1602fc004a0800c5b00dcd8804036ddb8001a0805afb002e64810e1697c801da080010701586c80c0025d7400640277bc00060a974000020be55f7000004800c0cc9dc000a0800a1301809080360812f71000234801e08353e70001f88006030144001408021e504d354804c080621d01d5ec801e073e6000306c630000c8080107300a210813c080649f012b5880140804253001010803c08000c1046d78801c0801f0d0065a0800c0803901000468809c0800f31013dd080620800bc300211c802e97e1b000500865d001320800265015f2c82320b1c1800780fd068001a0800dbd0032448052080075706798080ae080125301152c800804dfcc010014f28c00180851c7300033c80060831f87000138807a0800dcd026f5c80be0e8b4800e408001cd015120805a081545d0013a480026f58d8000c,
  0x2acb8000100801e250b202080140800af302960880300807591014ff8806a09182dd0000248060080017b4d862c808a080153735e2308020564410006606d41400a840199c0090168704001003087c0018080010d011de4801e0462d8000609caa40030081131d00252c801a6f4df8006a8fd5f4000ecf1f28001008001b750b158805c0807b17007fc080120952f4004e1df0000048080028100acd08064083ed2900052881b6029364001a080952700035880602127580078298b2800f40801a690037b08074026db800700809215000978802607e07c005e0800d2d02a1e0800604bd5c001e6de9a80008070f88001e08064390002d4804808000c13c6874807806a34c000410e414000e0801e710017388018576488001c3f6600003c080010f038b08830e0475fc00120801ad5005528807261e604003c,
  0x8001af070394801229475800040802f6f0415b0800802eb40002e362c040024080442304695c80560800599541ff08036081b2f3001b7c80060803d1f024bf88076c68394005056629402ac08099cd005edc80640800c950226bc8008080353300652c8064080015104581c800878bddc00242491b400f408038470065dc831a08004c12c22808016dd6b44001e0800f43002b688042d40364000c08016d3000f0c801228a4d80012080541100b4fc80a20800943001950800e080028d080069d006e85001c1a0f9400800803fcd0047a4801e080006d08003050c5c6100520b8974010a95aa48007208011471769b480a808005bf004ccc800412da94006c21e64c001a0807e41005860802224d58400ba32ff58008c0995e350000108150262b7000060801cb5015d4c804e04a648025008135a9003138806c0800e75070650804a087d3e9000134801208000e501c13880b408002d70d25508018,
  0x8004810441308014736b68004853ae18003c080b3cb00b5a0813e082d7e70000f4808e0801a030acb78802c08005a70111b0813c615e2800260448e40316bdfcc00062080658d00ca948004080789700b3dc80260801cb7000c88802e8b3a4c0020060e3c00361fd9e0001c08019a30027a8801472cc40003001f5e0000474eff8002408ff7000021586bc00120802eb701b96880040989a001980800265283ad080da01d43400fa03dc98007a080ab5b0014e4800a02478000560800511014dbc802408000e908002ab084515006a0815cad0009d8803e4a3d7c01f60804be30384308006080a24d00029482245ecc54000408106010000e4805c08a874002e08000c108002ab03d861000e080008b08006fd020dc5000a5c9d3000780261c00056047b940036025088007e2cdf4400405c6fc4008a08002a5acc2d8821e107d440030,
  0x801127039314804608003fdb009a0805c080e257006c88802408d085f000020800a080014b4595dc804a078d28006a080847700f084800c7ecd2c00020800cbb7754a8802808017410014b8805a08000bf0d6464805c080149902e73c8054301634011e080074504ad48803609b61c00fc0802e7f00092480261f87e802344f0270006408000890986b8802a088e6c0042080015106d830800c022d8800200860ed5000178801c09b760001a62ed74002e08021dd001170814060695002920800a7f0051e4802623e0600012080141b0031dc800c08048cd000a6480a81bf1040028081d7910002c4801e0801ebb0036788020a809f80022080004709675c804201d4c0004e0805fb301b21c81bc080085300bf94800608003cbaa8c20803c08d5367000018802a080564d000744804408000df08a094814a0804ed7016718801e05cf9c0006aee9900036744754006a080a0ab0012308030,
  0x8008711f079080300803c97001790801202d5b400220e866800060807b370021fc800c0872f2f000024800808002d70b0054805e4b0fa80042080357d038acc80c808008dd8b6ab4829208001bb00f420802aab32040066258c00003e4d8b5c000a0800f0719de50802616ca54004608114890043c8804408005650066d0801c0802629000738807408001fd0f29b0804208000c103963481cc0800065080013d24f48d002c796cb4000aa32b880024079fe00134080150b03f088806a0e01cc000e08003a9014998806408006ad50100080501564600034081f31300025880a809a5a802c00800cfb0ff658804608047ed0016ec8014960a1c003408025bd01659c808007016c00060801fe717aa008040080007105c88080ba089f34000c29d54c008c08136c9002cec800405c1540078080001d08000655dedfd00fe0870a0f000068807e171974010e02be50006010a3b000d2,
  0xa68c0009c01b798000e07db9400600801dd708abbc802e080016700cb70804408001f30800265008de90024022300002801e810006e60119c007c2e3a7c00020872d2d000028801284ebac000c08013c3003fd4808a1edb68000c081605b000f508034100001761d80880024ef634009a0807c8b000b1080660804223000a8c804445cc44002e080049d0127208018081a19b000e70803e08009c7083b6c801c090ffc005008003d15515dc8036173cb0009c885368005208005fbc4548c802c080008903038c81540800f5900147c80c20800277283f30800a0800101080011b015985001a080db8f000958803009e9139000008801c080004f08000bf09e431006e080028700959c8018087f9b500007c80c60450e8000a231174000836205400280803ec50067d4806c287fac00480800b292c264481e8034dec02b6070ec0000807bbb00054080413f008ca8801c08040b70045908020,
  0x30045c0006518538003c0dd7c00048080047f08007c9003c3100125225c400ea0b75b8001808ce7f100001880cc080007108000ad0d9fb100b40800e2f2e4a4880aa082715d0000d4805a08013f3002c0080d851e7100078081f76f0005e080a608005db00447c803008024b50006b48008334a1400c011af14001c080363b003c3c802609029c7000020804008001eb0f6ba080060d1ebc003827fe74008204f02000900800455003d808330080075101332081e026c9a000a808023c90972308014080038b194b58803c1f4db0000a21d6a4001408012df00dc94800c038ccc007c0823be7000084802c08f8c4001216b4a8001608025e1016eb4800203d208001e5ed8940024081cc750007e480040800e57012d8c800e5e3b500006080205100070c812c080078b067d7480b408065f3001b34800408030cb030f3c800e2b9a60000a49689c01980805e1301e7bc822e,
  0x800097714c1480040353dc0024053d9c0042080007f029d60802008006df7cc820817455e7d80072be8fc4000608023ef04bfe8804c08352430000f08012b6eee4004808001e702b23c801808031ff01491c801802a324001e0830c830008a08032080306702ecdc803c081cd150004dc817e0800067080006b023119000e0fb174004c02da8c005a08000ad04b960800c215ad800f20844df100016c81720800283034b0080ce0c82e40036080e65300042880041d56b0006006db300042080e8a50040748224c9073c00ba080510d00cc70800a0800ab500357c8060080074b01b33c803e080019108006c500bc6100300800347140b4080960800049305b4c801608017090dbb88800608035d5014ae4807e080082903ea608044395a38000c088abb1000040807c0800dd5021eb880b4283aa002900800a7500bbc0803c11310800280802135001698800e08038c50650b480160c927000140346480022,
  0x8035bf00adfc80ae0807771000788800a250f1400721e3e10002c733c580016080415900c6548078080060d16637480060800dbd37df70805c0420080016080611300063c80060c3d2000120800b2d471edc8014080032900f524803608002ef006e08801c04209000720800d8b0069e482c408070790003248050308bcc004e080010f1245f880048598c000f608aa88b0000b480300878c7f000084802a0616200062080023b00fc5c807834aaf4002e02efb0006c08019a90109f880f60800af30195cc818c08005d5663144805008023ad10afd48006080181d0610a8800c26c4d0003c088e469000038802a080004908000a704472d000608001fd008408801c080493d000660801a4af5e400540802329086e64805e0801e17108438807aacd7d400120887d6f000070833c08000590a62988064080038f022470800c08002a1029d4880080808f4b002d28806c080a2f7005d10800a120f3c0066085071f0000f0800e,
  0x155d10001c100368005c080015b014f0080a0080076d13efc0801e08002c586d1d4800e20a718001e082df710002cc8004080124100a92c80200775c4004011ce8c003008030a3004a1c804e082253b000078803e080160905913480241be0b40088080015b282b1c8062650cf0004c18bbc80038d22ba80046080073731e51c80e408001f70c342c817497ac940198080094303b3ac82e20ad0e8005005ba68001208044a10006348048026b4c00c6080587b007a98803601e6ac004828ec8c00b408002f508ec34800a0805399002f408012daad4400320c8f98001c0803dc1035e808030d751a0001a1e3e84003603de80001802bd3000160497c4001e080d4b1000138804e08001b7058c74807e3a0830004a13f46c0196081a0c5000d5081769da584000c510ab400361d49a001a4065d68011a,
  0x80cc0d0005f0807208004a90c94cc805402986c002e483b88007e866c940152087b48002a092559100001480580f996c006e08009230018b8802ad3177400180db4f40024081cf8d0000dc809a0800e4b00f048813204095c008020215c01f802143c001c086269f00003c804e0b51400006080022d5967fc801e08009eb0b2968804a241664001008002dd00f11480540800f6700a47c801a0802db3000b7880d8080235100cff8801813b248007687a68c0008135f4c002208001510e17988014d46ae0000a09f646500000c81683eab1c00088965c400300804bcb0054ec8064080137b00dd04800e08132410000e8809a242a24002a0800f43513060803008000ef08004cd0180010090080a70f0002a080200878a430001a0800a0800c0b0090b4806e474e9002260812341000114806e080025102a7a8803621f1b401380801c8109716c83c46383f4001a,
  0x8085fd00ce38807201c45400840a9ffc04cc02967c002608000c71de59880705d8028002a080018d02748c80140805aa300030480100815bab00012c800808008bf05f61480360800fad010d90801e135274003a080079f00c4e0804840707000ce52468c0010080485b00839480900811f0b0015e48002025850000a0800305151b84804405b364000603615800fa080056584cdec817a080013300d6e081980377d001b0615930008a35d9b4000ec4736000040290580038135208000a3d71e4000e080682d000e788046ceb9ec003208212a10001d8802a01b10c003c08001c90479b4801e0800029080013d28ec410040087847f0000c080a808008c320bb3081e608075250002dc8006b575c8000e08015370117f48006086db350000b08018080091d007540802a03f8a40036081500b0012808064080009708000bf0304690014080034701abf0805e080bfad00093c8002,
  0xceb3c0010080050b023de4800201a2480012087f781000034802e4ef168000e304f0400ca287e6800982c4c3804367955f40068c283ac00300c230eb00000480060800ec3101dd08016dd34fc00080806dc300818c802802435400327accc000640521280056076d8c02080807159004f4480c608014cb000b70803c08001af07c78880260800a132b87fc8052080406d0196c8800203ccdc0018043154002401ad6400760803a0007808038c5004710801e0805a67001dac82460801b0501f548801808aee800aa0822dc5000a548022080019906fde0c04804983000144f7378004e30dc7c000608001519cb00080361491ac0028078c54002a074910002c099d88000c101080008401a7c800520800175a4556c80441c6e640208080903100234c80620800a9f203ac880282bcde80008,
  0x800665c414608012080015d4994048090137514013404a684001e02b348002a56fabc000409fb4df00000c803c0803ebf0121bc824e0b0af8017808009071988e880064c011c002a0800329004b18805cb797c0001008007d30907e0802008013691cbb6080b20800a9902286c802a71e9f8005008102590025b8801c080044f00681081380801bbf03e8e0802609b1267000014802a055c40007e080303b02b1b480b83b0f04036808025e1000944800a0802bbd000bd0800e080819b001244800a147fc0005408e398009e3073ac0034080047f17619c802661d708000c03fc10007e087ada70000a4801e080052722bf38822c08001010bb500802415fa68004a0800b65009cbc809a08040df00b3d0802a0808c6f007134803008028c10339fc808cb8d0ec002208001fd08e4a0803c08012c10a8ac8800853301800b208008db008a3c816a080035f031a60807008008210c57c08032,
  0x1d480000100801bd703e2208006080349d002cc4808c08039a701f41480180b7e8c0004022d4c00563824480024021d9000ae080ca390001c4806a08246290001e0800e080141b001b2c8024080303700eccc81080716e400c408197bd000f3c81201af5d400b06cc92c003c40b64c00d808006d9141acc8016080005308000971d82f100420951cc00b40800f43016fec800208010fd439b8080520801dc501dbec804408046df00314c811a08005d10066a0801047340000660849c9300030c803008ce5c00480800c8904ef8480f20394a0017e0801afb0c8c7c8176080095507af78802a085d5150000dc802820000038baa24806209f2b000d208203db00016c801808006f12ecde4801c0488dc002605d298005e03a9a40066080bb6d0015f080ce202f9c003c07867c000408051c1001ecc800601ccc8005008006a32250888046a5102c003008352b500023480ae,
  0x844e28001c080031d13e870801a08013af0033448010082dd8b0004ec800c081cded000d2c802a08000a703f87080601864b00014b8b2f8009a2def7c004e1f62a8007a0250c400a608044a10181c881f40800e5703da9081ce08000c51baf9c803a19d160001e43e84c00080c399400280800cf11920b480420800815015840804208ae2c300003c8054028a3400ce0ed0f80028081eae500016880125b6794000219550000185788f00040080013306d170806e080289f0033ec800c0801bf7001f04807804516402b63da100006201ef4c000c05485c005e101e98003e080326300c2ec800a01c18800e005235800b24831d400125bb210000c08b43a9000018802a06a0d40006bf5d88001e0804325000564800c0ab3f5500000c805a08000e51cfef08012080115921726c80f201f17801ae48c5f40056,
  0x87537100012c8008081952b0000ec80280313ec003e08016d300109080ca08109d5000324800c08024d7002d9c80540a767c00180a63d4000608011c5035a00801e01dbd400020809e27001cc0813e0800dff380e4c800a08035c302f97080540859f3f0002b8801208003b3064b54805408000d310290c8008083c1b100016480a03e88b40026080164f001ae080ee08065ff00417c802a0806ee3011c1080aa080595d0227cc80e41b96dc02827fad500018080d8a10003e0803a0cac2c001e080127d2a3f30800808052e50033e080180800f17048410802e0811f2d000f3c801804cbfc0030309cb400b4024174004e07b840000c080354104ec18807a01b8a400040466bc00f208009a30deaa880cacd6ecc003c156054000844e1d4019e1da670000603927400400801d711a6b2c801895895c0036576768005a0c8cdc0024082f2b10002ac8002,
  0x80036d008064806812f71c01560a8079f000008803608016250ac55c80340800565aba7ac80ae08634bd00010880260801cb5014254802e08087c70004808054080affd000378800c0800e750243c0801808007c30a01d0806008871000d86a8ba000541a854800180a8588009c0800511c49a7080063dfe3c005c08001d30b57cc80420800f470016288010085e46f00022880ba0819699000384815e08001b10499588034103ef00020156c70001208012bf014d4c806016e1540016080602300294080ae080158f006f9c807e080161504b8e88194019f40000a09ceac009e08005650a99f0802e0801525009084805a325ce0005a0a097a300000c8014c37b94009008022750f214c82261a5878002608041770041148058c24d8c00c0080083f56ff7c80120800925209aa8800e01fcdc00d208000530816b8802a08079070036a4802208000d3081360803808004e1175bd080900801f7b0082d08052,
  0x2bde88002e08001e702f79c801401d95c000408007791a52e4803c083a5650000548074adcf3c005e08009a90ccc008006080058f49758c80260801f0109537880f05a0b98008408007db6fe8c08016c02184003e080280d025e3880580806949001c388236082918b0000a4838e100028700fba0802408033b900049880300801bf701fa288012c0cccc0026a8f1e80018080838f004a68800c08002650800397028e81007e080029508002b300ce2d009a080b8390003f0800608158c3000294803208872000540802065000b98802e09351c000225fee800280819169000228802608023ef0beb04801887ebe4004c04a754002c34903c004e0800f5304dc80801c1033f8000e1e3404001e0362b0007c08088210067c8823c08001df030e8080cc4a7b6800180441280036136bec002e22e510001e49ba2c000c0800d4f007d64808c080c6cd0024f4801c080230b00b9ac803c,
  0x868cc0042c39dc0006a08003d70157d4809e03ab5000ae08005990b69b4805202ce5000360262bc0036080d12f0001f8801a08027ef00734c806408003cb006d4480602597dc01d00803259017cbc81320800e7d03bcf880f40f2610002a2a22a400840a41840032081198d000d1080c608030e5000974801208c9a1b00004080340414d8000e08082b50043848012151c78003c08011c3000ee0805208016ed035394822a062fc8003408052c30003c080020801b83000854800a6f9c780048081596b000b88804e080013700fe348026884690000a0801c09001b6c80200804a7d018c648060080009708000c70452b5000a08015c109277885600241d800063dbea4005a0802a830013d8803a080019100ba24801a6b95600004091379d000018802408001bbd0d610804227d9a40018080096b39d8e4807408267c5000bcc801c04c1c4003208080650004e8806a0801e4d05f04c806e,
  0x800bf514772c8014080e6e30015dc80420671d800960801c8d007ae48016daf490009e124ef4004608003a10aeb2882ee01bd8c008c050654000c0827b40048022504004c0802c770052448002081a5df000110801008000c1015e70806ed3b6bc000c137734006601fcd00030100001708000d326d951000c08564c10000e880160b496c001a080024101c408803c08000c53aafc0800408007c9364ba8808631ff04003608006a1650fc08048080220308113080b808022630fbac080140825a470003c8800408002e301d910805c084d43500009880400808837000468801e290cdc0218080035b080043f00955d001c08047c300464480a20814e6700027081aa08005570069b481e808079d90005ec80be7d8cb0003e0cc1dc003c0802f7d00ad8480520800c95080238800208004d5080051500bb65005408001f301209480400807b8b00c924800202bad80012ac9364007023fb5c003c030d1400a4,
  0x80031d00ac24801008d60f30000248048080006502fae4800e0802a010009a0800a23883c0026023d80000a08000e508002090158ad00240804ffd00fa7480021299e0002808152a10004b0800e06544c0046080006108000a7182e99027008d85ff00001880aa08002c501030c80700802c9f00191480183a51d4025e8824f8001812a0c8008a0a04f4004249c560008408c5b4b000078802c08005990ce20080f408002f900e5988038080050b00978880120f831400342308440026087a7cb000110804204e094001803dd5c000c08009f700914c805e08018490021a8803609eeab300000c80980bba2401c808df57d000014801608379cd000270806e08dab4004e0800ae72411988076b44d4c001a0806cf5004868827a0830be9000534803805be4c002808019ab03a5cc802481d47c001208318b30000a8807a026f0c0072288e20002208001cf0474fc801808002230b559c80fc,
  0x80002908000e3512bb1008c4fd3780084db91f000e818daa0001a147d3c0090080062f004ea4802e1275f000087fc5a0001057bb800006080019100a2e480320802e79000af0803433a27800f00800599080062b0040990024080958f000180806056ed40002c08011d733a6188016080042d0450248036293f7000381113e0003008012530c1400805e2073cc000c277df4010e08010f300ba30807e080015b1ee2a480262808f8064217efe400480816aff00246480240805567003f8c80185eec4c001c786c840048204c9c001e080089b003a6880060842dc002a0205f80018a0a3b8003813c0b80004080330700bd90800604effc000c0800e590d5834801e2d7e3000786a58a0002a03957c004e0807f4b00d0b0807e1a7384002c080e401005fd48016080093500f9f08008080014b08002bd01a1a1004c187a58000e,
  0x80014b02af348012080094d17d310807601bb64005a0857aff00009080981e7d0000309387e0003419eee8004a082f8930002ec80be0912780012037704014a4327b00032916cc4003c0f5764028c0800223011c04805a08024050ddb38802408007511ebb80801e080292303b8bc806801d6d4010e023a6800400800e2f00fa6880f00803aa5001de8807208006d30175148038ce1de4000608d638004008000fb0800427017809004820000037389a8c0320cb8f4001e0a6a1800484171d800340809d9700c15080124fd5ec01680802a4f056db48012080e5930065b880140804c0f003e3080285ac8a0002a03858c0014609a9400820800e1d2ee420800c0b69e80092052c9c00a808000b508000c5a7620d003408059db004344818e124db001da0800ce30441f4801e0800b2d00d22080ac08008bf1dfa7880120825e430002f48026080094f0099e88064,
  0x80026b05cee480720819d8f001df08046080064905c9ac8006080060d076c6880660fd5fc00d20b0298000203cc14000c0806317001c1c8006827e40004008004ff006e40802c0643d8000a01fa64005a34dca00024149028008c69cac0001c034ba8004825cb1800426fd3bc00a8080018d00af2c800215df60002808164fb0015908012407f940054118c5c005a2e8b100006080509f033594801a08051710004f08058080010f0817208026080075700643c837c083ef8100011481c408279f1000484805826a744002a11bbf00042a4efd4002a08000b305959880140805f7b000790800a080004f0cf20480925ba8780010080097174a4f880a41de3f0001e080da8d000404804c01b39c003c08006853767dc80420801f97026ca080029060ac001c0f2ae4005c7da32c004c08362b100068481640864cdb00002c806c,
  0x8020ff01d8ec802a08075a701a958803208002ab054a6481e083773404ba0808b070001b0804e080a1ed000d448026198728000a0802a1d008a84803e0b6520f000008808a0810b610019b480dc0240cc001e3a15b0001e0cd62c0026080a0b500965880227b8b2c00020826533000080806c10000b512714880100c3948000e2e5524003a08006d3006b5880480800e7d00559880260802abb000a3c800a90b02800120806221003a44802c0802b4f000554806c3862c4005408051cb0009f4800464962c00480b2d7c00200800c7700136480101a1f9c0020082f3c003408007130d37dc8098037ed4003c08001d305bde4806c087863500014c80423e1fb800dc08008530fda10813204334402d80b3edc02be0800e4b080320801e08a1a8500002c801e22ae28001c081c6690001b08006622494005403fd1400020801cc90e2f78800606d6dc006c,
  0x3f66c00fc080c91f00042c80560804dcf025ee080821a8efc01a402324401ca0800ce30065c080a04ec4800054080086900799880020afb4401f81b208c003c080163d004e1c804203762800121599a400280a2264002a0803085002fa08056080139d00c4f48016080159b001548801e0800a6f191cf4802016be2c004e873f10003a02394c003005675400240804db1001e8480420802615000c3081b81b95e0032a0804ed70048bc802208004431da6a88006080277f002cc48020026134005208012530091088054080bd8f007f5080ec0804f87000db881260b66bc00b85469fc002008006cd01891c807e080259302d6e0801c08a2011000018800608aeac001e08011a702b6e0800e1ccdec00160800269008958801203f30c003c0805a01000a2c800e0800e7100ae208046080dd2300024c80569a6808003c588dd00028080008304b4208072,
  0x2202c015c0ed69c011a08002570066c0801a0800e7502425c802a0687c8006c5cc56000360e2474004e536af80024097d04d000010800408bd3b30000188024523a40003805a11000180806647015ce08018110090009408018670026e8800e1dff0c001201c348000ca0a8300030080cea7004a508010139290006608034130290f4802c0800133080067f014ccd00122713280016083a5050001d48150094065f00003c80f80876db100005c822209b10802b60800745074a0c80f001ae5c002a080006508001d3390eb90086a26874002e0800035080004974bda1002c08003f10041a88046080271700c75c801293a038001a56a094000c0800b29108664805808015d700611480200d447c00ae0811b1300290080101f4820002a46011c0014080336b00428c80165a4518001e0801073016e9c8008693c7c007e92c8700084080316d0077d88052,
  0x427330003c08046d303fba8800608324d7000184800a1ca9b8007208005c968006480c008003d1004fec80140800301068a4c80166d65c0003e080204703cbd4800a0800b47007c50802453d4c8007a080344502a574803aba9780000e06edc4009a0612900018201300003c080008b17f388800608405710002dc800608012310db030801209c5c8300000c802a080035b145ab880ba0809715003264800e8ddd38003a2671d4001201ee1001b008010911143308320082dbe700013080160912b4000e0803fdd00135881d802df78003cc5c4c0004a40e31c003c0800b9b14058480720e5d90002ec73c2c00140aad1c004077f01c007e0804417001ad080080809917000440801e01db9c0024080124700e08c805e0813b6d000180801208003472c5e0c801417e59400160b38680084080aca900030080140806781003328815402e0b001c2,
  0x3ca374002ac54ac8000608024c502f9f4803e0a58a8b000010801c08005cb1fe7f88224080b6570006d08022080152501c8e480424642f8001801d56800080800295bed31880720811bfd00208c8012355540002e0276e4004a43aa700210088e50020a089a5c1000034801e0500e00174080060d0db1488046080078d0b7594801404cf8400280676a4000e08011a70018c880a0080011519f99880ec08000d308000ef687941006008004a301b8008004816408004202d5dc002aa106a000023435bc000a08014332307d880a809d27800020865fd70001ac801c08015f702322c801e080006108000653c3b41006c0821cdd000168805a080035900837c80b4100000d178d4c8002083866b000178849234037c01ec085f60f000034801c032dcc0084797e8c008608163f9001d008004b1c8b8002416e39000020800f7f039fbc801c71c8bc000608d274f000048802c,
  0x31a34009e0801c45009fb080ac080251300a6c8808408004cf00bd30802402d7f801b8080501d02447883100800e87387d3880c808002c50e5dd8802e53f46c0002195dd8001208003f51c2dac80340801d690050048012081b7af0017e8802004f4f8001e082179f0000a480420804e79019b98811e080538300077481040800115037d748082080446f019cb0802c2246c800180801d63100c58802808e3a01000018807408002dd009c10804604e8c400020862f4b0000a08034080099b502068803c22b600006c0802fe7005f28802a080139f10f76480420803983004950802c391cd801d412499000a8c32b0000961a0314001039668400089140a40012128680000408004c1030888803201a014003c081cd830002ec8058061be400060800359402ba080600800a934edb608062318dac03b8664ddc01020800c5f0a4478801201b9cc0008a491640004,
  0x800251080029300f8c90004ac3e0000144ea9880010082eead00085880b008059db0013a880300c87c8002ad1de3c00fa0804ac30300308060080010d01aa90804a080ccd10045dc800608006656173308066080055700ac0c803a0819fd50002d0800e082e04b0003a48028833bbc003849a00c0028ba3a7400da0438d0018008000b502c4b083480800277014b6080fc0801a7d02e598801e0800751030ecc8046080002f1ecae080c6080160905ed7c800208038e100ccd0804003f4b0001e08023630123b4802a0800233043440801808002590b7330803c08311cf0000a880c6081279f00087c801a0abc280088080045d0258d8800608018ad0220748032080228705c46880160804adb00f804803e080044902a29080220818041000c3c800c2800005a04a54801410d27c0004039e94000601ff6800a807afb8001808003370ae378802a080030501bc6c801a8d775000be086047b00003c801e0800059080009503a9f90066,
  0xa5028001c9bfd60000e080036d0db004804814c7ac000a025c20008662117c0018080bb6d005a048012080a829005b40801808005f30287f08046080020901245c800e306638009c08ed90001c5e65480146a0828400ca0803ebf00f2588014082cca500019080160800a990799bc8012b3f2e0000208000832509e48016083e8a3000510802c02c4f800660802597063ac4805e08000830800599039ff1004a03a06400a6082b9690008d0802c080658d00a0a881ba0817b7f000474802a082df59000090800808016b50d7b408004718d58003c080007f08002cf0381c1003c0790c800260801fe700124480a0080095f07aa9c80300800a133e394c800e08013870019c0803c0801843000a18803c0802f450139d080280802329025380839c6ff3a8017408003b900636080620d30dc002a04c978005a0801de1025f6c80220816d3f0005d0802402b0980036993684003202bd980018,
  0x6f29400081bde1c00be2e25b800120a7814004401e9ac002e0a20f000300806e33000330802a7cf5b4005603bfb0012c0a27880252080085d003434804c6049ec004e08001c12c1900800e08000d3023d7c805810f6bc005408000a301cfa48006080026508002ab00d98100c0b9b200005c2e6c180096109acc002e38d240004e080540d0006fc800c667d1c00c008006f713babc803c54ec34008a080007108000e58d1801005408019fd00130880440801583021370801001b510000e4cf28c002a080e68d006ac0802208000ad08000bf0d03d5005a268cc800020800985028fb48058080100f2d27cc804208003770f489080540807ef10076c8806e0810e77001b5c80160800c892d186080500807b71011440803633014c002208c466100009080546e43d800fc0800e6b6792308090080134900351083ae0800b1b7a5fbc801e08013570327a8800e2175ac0042,
  0x6728480046084e48700003c801e07bc0000300805419010560803208003cb124c548006ac93f0004c08009fd0133f8800e3ef72c0022097ef31000018803c08006cd337ec080480800b930d6fb080120803aeb000b1c800c08c424001e028c080012d50b64007401ee44003c0b558c004c080035f0248c48008087e89b0000d48042080008908000df030e79002e082d3400a406a58c041e080a0f3002868816a642a9400340343d4008a03cac80062080aa39001a84801058ad24003c08000430bea04802c0803be305b6fc80520800059466680800c080033d35014880ec449110006608006df01f70c80180866bf5000034803c050f84001c0802fd1000fcc800c0802875003eac804a0802f7d008ac8807c080254f002040804828bc900026080220f00533c801e080723b00021880ba080003d0fdaa480ae0800f9531f41882944a2b1000ba080c1730013e48034080d6bd0036248018,
  0xb847a002ca080016701d74c8004080493700096c804208012b30f7680802c18b378000c092f900066080732b01504c80faa70f100044188dc80046113eec004407e8cc002a08011ef1f55e0807692ed040006077838003808072110060688004933090001a082a42b000d0c801c0800313009834803e08058ab01a6a8808e080005304395c80500805707002e24801608006f70428a0800612924c0026029e480108b838580034080023901359080b4021798000e0850dc700002c803408001d31c5bc480bc0d8d3400400805cf902928c80060800e094d4120804a0813301002fa4800650f9c0000a08055f3000684805a08001a32df6d8802c080006756386080e8099270005003a730004e33115400dc08001070c408c842e069f80000a080059f005c0480380814f3b000db48070080003d1ebcac80080803517004c1c80060800233056200803c08033cb00fb388060,
  0x80abd30007c8801208015b501898480546eeb8400447cfff40006440d28002e01ec5400862b94800006023e3400c40800167128004820008cfe4001008004a904e99c8086029e4002bc0800751003a6880f0080004f03a6c8808c020150002e7c1b8c00b00809de7009c4c80283be74c005a0de6f0000e299a440034079eb400620803103000968801e0800a1306d63480460802db50022808056080084105d97c800608005d5a19ed8824408001a3080061f014641003602a63c00681aa2b4000408004eb00a2248008b6347400540801d1b001c7c806056b42c00164297c8004808015250131e880b00fedf8004608005770a6eb480f2b8359800160800c6d00c35481520800295016c28813853a5180010040f38001408010f304ae70804e08056d50047b4804c08058d5021a8c80680811f4b0035cc800a0801c190008b8800c080a5850029408050,
  0x8001b7185f40800e060e0c00163603a8000e81134c013008002d7070df480ce080025f01cbe080580801f51002eb0800c083a0d50000a8800e08033fd017ac4802a08001eb02b8b8817e09cce4047a09af8c1000018800c080002f076f2080180800d81002790800e4063f4002465b16c00303c8594004e34d050002208131570008c4800e08020650a3cd0801e391604002e080065b6103f880320800eef00df4c80a808127401ba08015cd00ce70801808007372375408006080436900390c801286bef0002608002939fccd4801808069c100068c8004045e7c000e0818cfb0000d0801c0800f1700115881f4080079dcac15080720805777004dec801e261610001c080015d01cf3880600802867009d98811008cc089000028823202c3f400b601eda8003608000d30b485480700801733000bf480140804f67019294801e080026b03a86880225e3e240012080022d080058f012211000c08010c911977880a8,
  0x2ae6c007028c47c00860b29f0000602d6a4001601a8f800244ec99000cc08002a109bd188122047e7c01d8113cc401aa4f78b0002008070a5001510810c039648002c66584000047c726800140802a55003190803c08310a300092880240800191a25f5080f0aa83d0001c080014b435e88801a0800a1f10c1cc805e08231710002e880b018d6a8000a0801ca3001e84803c060b7c00143fc484000a080002b1cd5208068043610004e0800c6d0038cc80160af428001e0380340048080524302904c806808005bf156064816c0806839004e9c82d8080175d0241e480dc0803173009dbc8030472fa4005c080138700152c812c08d4b40030080121f0a1fbc8018080de4f00147480100802afb02d8dc80204a1adc001c0890acd00011480541b7d040062080058f00b60880220c39b400780816b8300057c8036080151f001a288024,
  0xd0d98004c21858000a201e1a400de080042504ed8080f208000e9354e848054166f4c016803ce8c000c076e94000a0803e2f006d3880485702e800140439c0001008080ab00042080b408001cf008cb8803e27b8fc000a0800dd5001ba883c008024fb01baf8809e08018430184c480640251f400660801ebb0a41788068080ba070032088004047700005a38622c004808031b106534c80503e5cc40034080028d01a1fc806608002810b32388078080d70b00037880723bbdf4000e08005b32669f880d0080023900aed8805017f278001c10b180001a0801d63039d7c8030080041b2b3d5c806463f7ec001a080101f000f7080104f28d000604cd79000260801f0d00851c800428a4b4000c0800ffb052944809c080035908003fb013d95000c91be7c00c06b229c0006073398006c0800065025a70804280f67c00d80800e5919eeac8080,
  0x23c9b0001e080051b054dc48036080006d0f12f88006080e73d000694812cb5315401900802735000cb4806c0804043000bc4810e0810fa30012f0824604368c0222080001f08000470d12e10050646f400012c6f61400180818c9d000eb4804c0800067064e848002081d369000190802808018f5003c00801e0800ce300e04c8026080f2ff002258803c385700002a054574004e08008330360d0802260f354002a4bbe68008c36ece00022605a9c00560fac100108080005908000b332f12100d80c3610007829f8c0024c08022ed00c7e880ee080045d1f45148200d2066400240361fc008208011d70ae300800204a16400163785d0001e08000470446f480440650cc007006771c003c080467f001074804408bdb1b00008c8046080135d000d2080300800fd9003540803601e96c005008008a500667c801003cbac007e02c3880024080007f0b7750805c,
  0x3710800ba02f17c0046080005908000ad08d229001a8858fc0024080025907fe7c8082081386b00061880140800fa7069140842c0806c59000238826e63e91c001e080109d355890802c0800581238a68809408030d10088b0801202bfd400480800a8100699c805008000e306ca6c800659ff9000ea08023510183f48006101930004008003df01bf9080020aaa4c00100801b2301dde480142a48c4005e3b155800080807c93012f68800c329ae0001e08176b30000c48004259524000608008ef003ab0801e08016d300926480e00813ae300295c811e081f1800f00800b93031758821c08006a10564c08240059c400020128600001c168168005c08027550211d0810618657c004e083e33f0003a8800809552c700002880160b31240008065e3c003c0bec94000c77cf6c00340802b6900096c80320802309007ac08018088995f0000b0801608001252613e4804a,
  0x28d14003a080220905910080320801433171434806cab15c4000a08011450511b0806e08002dd122b9c804c0800b99025f8c8210080694f00282c81a008005e70893e4804608041bf031350807208034af0243cc8026a86e20001c08179e10005888048080042700a8488062764b24004623db28000e03115c00ac0803a790007a480b008015c10070e4802a0804937028420806abf3d24000e3bab300060080362302edf0802a080c64f000b5480c608082c70002b0803408e878019a01c1ec0174087f4b700002c810c080023916038c800c7d2a04001e2926200002066eec007e2f486000460806c2901719c800806ec74005451a12c0082084d1670000a8802a08006c518d80c807e080007106ce58805a3687240012071cd00078265500000c080101f222a6880660800b2314df9c800605ac90001a78ccd4004608005bf002f70808c0811fa500023880a8,
  0x802831008684800a08001af071bc880aa0a2c1401b40805e27000f54827208000ad080013d10f0b9000408009590054f080060800f7f38aedc80083aae7c0034247c1400d4080ca6900194c801c080032b45faec80020802a4f000bc8806a084415f00006c802c0801a2f01f4d4800c080cca3000314800408028bb0005ac80aa0800a6f007408801e66f55c00ea08040a9001198802a55060c002e08000ef080055701411900140800407003f20802801c110003c0801dd717e0f8809801a1e800be086bdd300002480240800d55165e1c808408022ed00182486660875455000030803608021b50170f4802608006b90054388004039090001405d658002208008270023ac806e08016eb003b48800c9b9ab0003601eb2400420800a9f026200800c0ad848000a0800bc3003eac805a03d56000420973b33000024801e18db6000380dcdf00018080010108001512a8a41000c08004ff125458802a081b98f000e14803008018e500277480c0,
  0xaaf24000608006d902639080280819f510005a080480802a5f007110800c0800727006dc880a410a2300006022f1c004604cde800060a4f4c0078126204004e097ec0001a6465dc001c6dd5140038193594007802c66c0016080082309db48800210813400dc081d63f000bdc80120281b800541170c0016e0313bc031a647c90000a55263c009e08008051b1ba080fc0802a89000968801e0807d330005ec806c4cc27c0070084cfc00540803bad0640d4801e080652f00f570801e08de1db000024800e08087c7000cb880160800581364dc480080819b25002254804e0800bc32a4ea0800c0812db7000f388012068d44000c080153d04c18c800c1d5ebc001c08003d172abcc80c82d0bbc003a080092b07dd48804e065fac00540617dc00081fd074005e080134906b178817019a7e8003a080017b00aadc8044,
  0x800eb10794a0803008034a5013c808002022e340036566a500018168020000c0818d9d0001b8805201ca7c0074080748d00509c81b427b31c00560800b9326e91880a008021350f53e88174020400000609b91c006808002658610d4802a01c01000781f2da0002e0804d950004ec801e106968030c0801b550fbe5080620800c6d001354802403c9440030183f8c00a00800a570121d4801e19dad800080800035d695988022080152903bd84805408001a500939c80144c077400461051c8000c0800373151080800802bc100048081d9b700032080300c45800022080179b00195c80d42d94cc024405fa540008091968300004480d8080dc7b00787c803c080704002a0800119a9ad80808a03958c032a08fb2800a08bb0a80048021228003c080a76b000a50800ed1a674001e186bc8000408005cf057ed0801a,
  0x80065305ce20803008001a5173b808012080101f004a94802a08004c1053ef88030543048000c0cb430005a080067924f6e4803c083cbed00003c80cc08003590108cc801422bd0400a608253b500025880144f0e70003c08011472ffbe8805e1cb14400e0080f679001c94802a89d668001c08043390075f0805483ccb8001e080028d02150480440802443001004808202f940000e0801e3d000f3480280801efd0067bc806e24ea68009408005953082508032080050b0267a480660807d3b0003a0805e0d4a3c00f2129d00007008000bf265fe0823c08007090032f880ba08c26db000064800ab1f4e0003c0800097080013d5927e900c097c93800200805071000568802408001cf00c9e08004080059f00ebf88054043a10002408a5ae7000018804a0828bbf0000c480e20813a4100021081521e8d44000a0907f800020800cfb00166480ee0e881800423c0aa4000e080891b00d148801c,
  0x8092b900991c805a080f9fd001d30806616c2a40138082901100023c8016080df4b00073880420a3df4002a1000017dc64d0802ab6d3b40042080052f00d908800c0800a9900396080e60800097080010703d8a5028608023090010c8800c08026270011d0801832ae40000608000590800409064dad001401c69c0070100006705f40c800801fbbc0012125be8007c4ac58000bc51830801f23b695c007e080009506c988805e057fcc001e080139f0180f0802c0800b23005f98819808014e700354881b60800f17002ce4802e080008308001d30d8d210024083ffe900007880443fb8100070023eb000481fbae0000608000c701775480f21024300022080c46f000174805a080035599cc1880121221b4009e080238f043c888018332168016c080067f040f50802401aef80012081d00f0010148050080335b0089848138024b3c01aa6cbd80017a037e2c00d2cdaf480004,
  0x80067f0264e4808c08074e10088cc801608014e3257d00800c080004308000971cf7b9003c07d3d00036553fec000c080eab30042cc801ece8a10000e08004c7061bbc804c086204500003c805c080657d00067480340288e40006080009d08002ab01923100483a47c0002410eb880038892ac80012c714ac00100801607050ebc805c52d65401620ec968002408064c700ed80801602b134000c0803bff010e9c80c2081c919000428811a080036d0800823004b15014e08003e50845b8812885b8a8000a1ce60c00720800101031b60800e04735c0028b093c4002a0801a030bc8e080085f46100034085dd97000078801ec833f40086035fe000e40801feb018478817808000d302a888802c080205f0e4290809408071c3006108803c2da7d0011a08095cf00219c8002475d980022080122304443c80202cdcec00300807957000f94813c080002f4e6474815e08002f599f82080ae,
  0x8135bc001e0800a99603448800c724810003c08054df0088e8801e084b740076272130008008107a100413080fc080011b04283883ac080394101176080180801273000f308090080058f23c730800c09ad580066080016740749c800296ad38000608008150026fc8078080076d001e64802a082d94d0000b8802e037b9c00780801dc500258c809808005cb005cbc801816ab7c001208025730d2bd8802e080327b00522c8014081444f001dbc807e080010108005c901f94900220805527000d2c802a169d10000c0801e3d0009a880740805363000790802e53e62c009208005ad26e990801c08000bf02239880429911f4014608052c7006068846e0800859002df480360dbca0000408057d1008508806c0800241071340800c0800407019f08800609771c000c1a0cac00620802bfd08ac40802e08437710000cc804a04a1700064d38258000c2076f0002c845188004c0800329007f80801e,
  0x4c9f2c001e0800ddb3ba99080123033fc00420806ac1018918807208039cd0014f48060080009d0221048006034fc8005a0b3f7c013a32e4f000e80800a810038408012080004f0c363c803203d718006a09fe7c000e0807a69017c1880060800bcf01563482620800ce504a4a880f0080160900148880120801a17005d3c807e177978000208101bd0005b4800c0813c1b0037cc804e08000b5022240800c0811a95002548804e096e26f000014808212022800020c8e84000a03a9b0001e0aa664000c081337300081c809c080446f02b5fc81bc8e82ac022a08016250076b88036080116900ceec807e73b610000a080013d01095c802a08004931083a8801208006470665f4802c08009590a285c8034080063d00d4f4803620d04800140800d3f4aa7f0820486663800040b91c00042080038b78a14c808a080060705b6c8802a08001d3080036d019b2500062ff238001208423050000cc8020,
  0x80754d0064e8812608013c3005cfc8088080033509032480aab9a17800065d283400360800ceb00f560805e080227300414c803809486f900001c811e080118d001608800c08000e90544e08014027958009c0800083690400800408000a33d9c38807e0801675002a0c801a093578002e080025f02a68480bc08001b1028484818a08000df08002dd01d3a1003201a5c400281b56dc000c080c45500153c80c60801a2d03ae78806c080ec51003b10805a080424300945c80da25cbf8009c51599000fa08092d700bab480aa8603d80126025424002e08004c7004b6081160217f4000a0800251013320801e0801e2b03f15c804e02fb9800080801f4905922881904c22b8011c08007c3002b608060080283d001b2080060bfd5010000048018080091d00cf7480820821a670011a0803e0912bc0046080493d0071e8802c0bf840001808004b100391080040830cfb0001f8800c08002f90800565005d91004e7e663c0084,
  0x8006b91e7c2480460808885000708802cbb9070002808383c50001808012082f447000084806e0800175506a8080284224f0006c0803469001248800249a2e400660801381000f0880307a60d801ea0807133000234833008001c903c3b4804a2d7d2000d008025130012c0819aa9a27c001c03e0f4000e0802e570009e88034080b8c70023d0800808045bb007040806420a9a8000808019ed0020a8806c04459000340228a80014020080001c9ee038000608002dd0800373016f7500240932c4000e928658002408431630000508090080045d0128b08036080671300e594802e0801ce1000fa8806c08d2d0001a02266c003608003010388d0805843788000fc02086800380801949019b0880280800e57025f3882d00800035080004f4bbad9005c0800373018b5080040800c25260838801a08001af00a03c801c2642dc004a0800b893079b8805a080582b01065480240228640132,
  0x80009509fd70800c0802813006d58801c0823af10000c080320821979000a04801c0805777014c9480a80807d03000fcc80aa08003e5963a0081da1a8eec043ece9950002408004a3005518802e080051700459c8008b51e3c0070086934000e08d1a0001c080013908002ab0137590066083187f00008480180784bc001e080f0bb000150801e0800cf70329ac803808007ed07be9c80120806317007a2080280800b5d0898b0801e043e840008081228d0003d480520800443079560802408c9c5500001880660800821047f048020082bc9700016c800608005f38df5c08006083afb50001b480040801b55001b9c8042081489f00037880780801795010e488026084456900005c82b80803b8900356c82ee681260002e080010f04ec2480c60801b7304ae6880020807db7002c84804c086458300003c80140800abd01543c80d201f81000640237a80054080f5290002a0801e255bc4000808003a1009df480160802d9d03c648800e08004630b0b4c800c,
  0x80080f04560c80420806371000a38809008079b100184880bc08000c7049a20834608016e1222c5480140856773000034800443d8a400660813811000108801408011a100bfb0802e0800061080038f0ac92d0026080b53f0027f8802218d5cc000808149cf00161c8018092894003c0800e1d0152ec80220800f170f5c288024085a8bf000240801e08002237b6cfc802c080036d051494809a08005a70032888002025b0400a810bb54000c0d59a400280ad1540032080b4670001a88114080032b00d250802808001df20a8a080200805345000860800a080314b010e0c842e0804627029f30802815a62000441101e8003a6834840018080037752b1a48062080006708003051216f100700801aad0cda70806008077f901695080f60362c400c808003472da3f4804608004a92d832880a4080060d0054808016080015b0d4f94809e12b1b800280801f0d0072a8800c0ae510006808025f703a2e0807e0800859002314800a7970700020,
  0x8035bf001a80802408029a101a46880100d65d80086082fd2b00032c8268080132d004344809008038d50008f4813e080064743cf2080021643b400181a1794002a080006b035f488022080da0f000264800e2249680006a71d24001070cf7400140ad6ec0076080063d34819880140ef530002a08006bb060784807c08034970014ac81d008e108900003480883e37fc001408039b3064684800a080043f01255880560800265008354808e0800f4f00baf08030029e50006808a3a0000a080076d0031bc810a0338d8006402625000b603d1b401720ebce0003e3b09bc00301b680c00480276ec012abc5c20009e0875f6b00008c800c08001990107a4803aaa61a8003e08004eb014b64802a07509800960c6574001c93072c000c0811de500024c800608003df003c00805c1afb78000608004554adba48004098f5bd00000c803c,
  0x47634001208180af000618800255bcf4004208000c749ae40803608003fb015d3c80483196340088080034714f7e48020605954004e207a88000a212ab4000c0914e7100002480080801b91002cec803608001913d435080640800151042f48801e1e921c001a0800f0d00c69880221763ac0006080346d000bb880181b6828008c0800d01002560801c080d7bd00190882881035d8007a080238311e1fc806c0cd76c025c1326cc002408005a70031748044080085100c12480220441000026080977f0010cc80520800c2f002e50800808000bf13420080220859465000264809c01bb34006201fdc00022a3bc3c001a037ad80034403620001208065fb001674800208003a17fc3a8800c080307907aba0800c09dc28000a5ee6fc001e080084104f428813a080103f547cf480540a70b4026e06b7c0001201ee7c00620800cb50518d8806c,
  0x232b8000a08016f70031bc8008080017f01070c80b408016cf0251d4801c0804e9103632480141eb1dc002a080109d01ee388054081546d00125080720800dff01e74c80460f2340008c080c7a5001ee880520815511000384808408081bb004014801e08007510d1f40800c0802bfd0020b88038080311900f20880120801db7014cd4800c09755050000148012080011b06c0b8801e047ce400cc080035b0b9a1c80120802861020da0801c080340f0216a8802c021a30026e0ff864009c05f1cc003e080069d002540801007c620003c0802fab002778803c0800727be80908002080138b032564805801d1cc00b61fddd0002a080032b0beb8c81f00809c4d000684806008652f300002480080800acf67838c80060800b8d0d450080108ed2e0002c08717800ac07e810002a08048e500744c80080803a1500a3fc800c08061c90010c4806c08059b10006a4816cb4eebc0324258c24021201c19800d6,
  0x8020ed004ba08046080c3830012fc80205e97ec001c0803f790062ac802009c634003c7ae28c0058bf20d40014080129700535c8016310860001402856800c0511e8800060a09d8b0000148012081d8610000b8803408001b101b8a0800c22b9480020b650b800126b47240088084f463000054803e23e17803422e2bd402b80514dc00c00805c4700c194802e0620280024101ac00054cac7280036080085f12f6cc80620c43d8003a08078fb000c548068161f74009c0820fcf0001ac8022069a9800300817f35000258801208008210ed804800c080689f01179c80120800059033c18800e3f025c00246d3d5c0022080006bb9cf4080660800577048e4c800e08005570093b880040899247000030804e78d8cc000c0288cc0024080f21d0008c482b208000e3022350814671ce0c00d008013ed0018b481b008000f159a4148026,
  0x800427003c3080cc154188001210980c003019f7c400320848b99000490800408005270101e8801e3cf1d4004e046d7000021a17cc007e08010c9342f50804601ee04000e166648001e080510b024244804603dda000f0aa55c0001208005d104e8048012038e980054a1043000240737e800242c3ac00024021e580068086750b00006880ba3107a40004c7c3140060080001326ab4c800c08010a30425ac80444eed640034b4c5ac001e0800dab0a9a5880a856d0d8008c080136901c840804802e670001c0800b7ba6d178800c0a41600030223080007a080006b07b1f4802e033e1000180800b03001500827607365c0336082c26f0002b88056080245f00d124804e158620000c3a8248002a02f4ec00300801541004e5c802208000c70b2b30802401f0680008088408000c,
  0xb41c4002e5ecd400012080b7d10038dc80500838ec90000a4801608061ff0003f08018080030106fc60802a08003ad0689ac800e01d410008208522bb000054805a0802b9701ea0880120805507034e9c8020024fd4003648f928002808005650029888164045710009408ad7f10000188014084096f000040801e02c53400f00982f40012034d000012082ff40022068958004e0800425013fec80b40809521002f1c803208009a9006e5082ee0803e11000fdc808e0819e2300037880481f1c58000888c2f8002a080157f14491c807c08d6337000024800608003e5104f4080240801183007008801e08029a10023dc803e0801b23036d4080303c5d2000300803e330078808010080715d001f208116048af4029a8eea00000a08087350003b4800e08089110002b080ac14749800120431f40014083969700005c805808008ef002ae480aa080e4490003e8801208002dd00877c800a,
  0x800ab501b274809a0809c67006378804e0a1154001a0802e01000c6880180800fd9022138801c08016d3017e80803c9b566800180b88180008067828004808170bd002e588042080082169bb6c801c080a05700090c8014080035fd4097480061ecf88003a080007f08002510d590d00081e83a4003c08012bf001c8480660824feb000380800c0800859571108803052a0480060d04ae800960f6d7c00f4080481900057c8272134cb0028e08012290355f4807652a9b8000208178f100056c801e080010dc67c88804e0809b9300071c80b4630e5c0028080013302879480ae3283c8003808007f700ef38800408000590296a08006080010d0472d48012081c735000210801890f180001208000a3667ca480a2080beb50028f880200210b80006080fc790010548076080468b000f60802408005c9138048807e0251ac008c02f6fc004e0814ea3001df8809c080619d004b7080d045ab9001fa,
  0x442a00016aeba84001e08000e301135880320402340070080002f1484348018080074b002c1c809808001bb009434805a0adf2000368c162c004208003df39fa30808a5cb12c005408002a53eda6c806608001a5075bf8814a0800bcb00211c80a001c98c00aa080a45900020080b8080b0470016b083ce08018d90036948030080f6ad00035c80047931c40030a754c4006c080300109996c8066080949f0001c880080f07580034080022d0123f0806e0806a670010e4809c080c7bb000614802201e3d8000608001eb080033700960d003e0800b2d008750805a01e3ac001e08093430006408096025c4c0004a6efe400a40806a8d000754801e999d88002e0803aa900060c8012d47738001448d12000700800029077a00800e0802419001c6c80a2788de0001808024170a6070803cb705a802680ecb08025208002c500e5a4823408026ad00b7e4806e080191b0025c0802a,
  0x80008b02eb00804a0803d2d00af24801008071d100825c800e0dc2b0000608003df00423480100838a4d0000b4804e1f261800180800bdd072eb8800806f568002a08016a9009a34804208ed2d700007080fa082b67f00069c80aa0800133097168810e25fe4403a6080040f0070e08084080012508001d3047059006cb8e240004422a998010e43b8cc004e0802d43005f80803608016eb00859c801e16a578003008000650428d8800a080223904ccd4800e0800a8b1635f88028080451300181880240b71b0003c08012df0017e8801808016bd123f78801a080be27000d3480640800de5003b4c805c0802a9700119c802e08009f70109388078080efc30001988006021ef4001a9955e801ea02f1fc003c0800a6f0138e4832a03af98011a080c06d0027e4801408cf299000074803c047c1400100800a9f00d1f480b05718bc0024042f7c000a0816d7b0008e880183e9ad8000e0809f8900dacc8066,
  0x9f28fb000008815608003376e83cc80d208002cf00c238801e1d3404004808024fb0007c480340802a400720acb90001a0626b4002208011c300a9c880180859a170001088020082e1ab00024880463a4bec003c023b8c00060803d9d00b298800e6305a4005a025d68011e08005090044ac80020b1ab1f000008803a080312d00f12c8014b0b9cc005208bcf80006322bb4019e036fc00044106cd804cc0806f9d001560801a0882fab0000d48018dbf47c002408020400540801f970029e48006080123103e2c080760800805002694802a0e3e800024d95cd8006e4a15b4003a080029503ade8805022af9800041668c0001a086eb40022080069d02b158804808025cf010278802c083faf10000e0803c0772780034080001708000c11f2c01000c0803cdf009b58803864640800467758fc001a0a646800460aad3c0096,
  0x3916400764e1860002408007090ec9e88020081202b0010b8801e0800779030c8c8004210504007408017770c6afc801c080dd15001404800e145138003a04d544002a08013c305445080080d1b000094082529b000978800208001910ef72c801c08006a332886c802a29ea28002a086b65f00006c802a08043ed00432080080801837002a708088847f8000a20c01d400c6081c585000330801808003cb012a808002080062b00523c800608e35ed000050804e0d2484004025c224009c0804eaf01ec8480686e1254000a08009a3009af882e2144b64014a1168e00008080033d81cd70802208008cb018a4480200800f7f017254800408008db06959480360800dbd03796880781d1be800320801af301bd0c808208046cf001380805a0800b4701b234802608086ef000280800c0849e050000b8803008023b101b5f8801e79417c003a0801069003fa8810a080a1c50006ac81a20378000164,
  0x803c29001254801a080d2bf0001d08070304350002608036b9009d64802818ff3c006835a79c007026450400ae08000df02d5e880240802cb7001e60801e0800305006654806e0332a80028080603700031882e408001f300c1d080a86d62a0005208006bb00d7048012345e580056258094000c21226c007c01b75c003803e2c40064080005908000971b19bd001e0868db90000788080c1b548001817b5c8002e0970aa100000c803e0bb3a0000c0800d4f26817882e601dc94004e903ae0003008000f105b6808002080169700564481001d0724010a238118018a05570400180808b0900039c801408005f3d404d4804c1fc89c003e0867a950000c880282c54e800aaaf2634004610e25800720695ac00140895e6900002c800608000ad08000c502e72100221b7cd400120800593014e08802608b37d9000014803c1f45b40054,
  0x80009d0880b0809808100fd004c008286a9b03c008a01b1e0007808047ed029cd0803c084f241000228801e08394c00b00800db7263bc4809a0865aa100010880c22a1414005a08001cd27ff50803c0698c80034a348b00012213c6c0006bc892000060b1e1c001808000b3060f0c80367ec9d800b0085c621000278801608030e5000b7c800c081d18b00045c807e0829a290000d8802008002ab080046301b969007c080051527b160809008042b5012cc0803808015c5009a3080360f1bf400820800517016920805c08008bd093ff88220080112d00544882542f2c40005e0b80bc000e08029ab07c5e8808e0daafc0054080010704f4948038049c64007c1516740018d238dc00ae0d4bb00024080133700c1c8801a08358eb000784801e0805ea501fbe880400802ae3013d28803c08000e50c0600805a19a36400b001abcc00cc08003fd07195c801e085f1c10001d8809a,
  0x8039eb00263480200808df700c76c802808000592509d480020802c7707b608805408dfa6900004080de0801b47004e3481309afdac00084337540016080061f00406880d80805cd1000f7880187b2c28006008445df00007880081a909800960800151015904807008005e702358c80320238e800120820a65001714804603dcf8004206851400080801307003404801c0db3e400bc6b6aec00d6043a280014080006705d5808016080403f002ba4809c0805a5b007bfc80080800a1f0b1914807e081c6450000b080100800b11016350802a08037ab02337c80380806b9300988c80360ca7c0005808090850013b08108080011b08004a9011a0100860241340106080425b00f43880501e3278000c080279d003fd080060a3e04002a08000f10800191011d510028080038b116e80800c0802333004fc8801e080062b417504800602c9a0001a08071ef0085cc817a03df780010081241b002b38800608001758b33a4804e,
  0x80230302575480b80804067050e5c827c0801a0509cfb481280800a630016f48010c11cf4001e033f18002a43887c005608047c300a3288006080513500f7fc807233cc0800cc080c917002500804e15028400460800829007968801422f3d0014e0802051052344818e63dd48014884ab48001254fbc4000e049148001c082f3650000f0803c100006d9dbf488050080074525c0d8801205186c0066d983e800580801169010c0880c00800853048cd8808a08027c1000cfc81442269d400600807aa100027c80240aacfcd00000c804a0800329439e8080180801b4102c5d0807808002ef6b06e08096080cde700050c8042158db00024080007107295881b60b263400a20821de70000f880580805dd70200b8809c4ede9000060800059262a7c800e0811d8002e0800377144dd4802c08041cb00124c80a6022938005608080410006f4823201ec78004208016c3006804800c,
  0x351c840062081181f0006c88034080139d0616e0808608019990011ec800a08018670c87c080020800047cc29b481980800be1023f9c802a0800f9510808880940802ea3000cf0800e077044025e0802911007c28802e083946700006c801808000a7080046303d855002a228828000208521bd00002c806c080422300d91c80a00806ff70007448062080c85700588882282ebd780048080e545000268803c08009f500602080a20800acf001f24804008014e71f53848084053a0c0068147e14007801f45c0010080c9530001a480180801115006384801e1bec28001208126f7002e74802004cf34004c081c18700012c8012089bee1000018800c08000e5023af0803c0800d3d0083b8805c0809bdd001660802e080068509d9d4800c0d2ec400f00812ea700065480e4082af5b0002dc803803ae4c0088080006d1bbebc80020800617010000804e029e3c004808008e900277c801008002e704f734800c5068ec002a08009ad0042488056,
  0xe1f30001ec548dc0032080040f00a03080123544040040033abc00240295a4001220dcc0003208004a32e82b4802208166e1001398801e0b4abc002482fca40002080122316fa3080042da4b8001a08d3cf3000014800c0800e1d00388c805208003591e7938800804a00800280ae2580048081764b0000d880ba08640b100003c8026028ce8001608001014ab80c826a0514380024080218500ed608030080051101b840819a0803f5900e084814808002519e8cd481a6083e4790004d0804c06fcd8001a0804b1f00146c8042080017b7cfa60803c5a6428013e16516c00340800209080052f014ab500260a662a5000008800c0824a430000a0800c021ec800420ee5bc006a080060d73da30808a082074100057c813229d9a800980a48a8001c0801d6310a850804201f8e40038042bbc012a080074f003a68800c08003d78bb690801e08045f70143348054,
  0x5e4ec003c080195100a2c4801052202400320800161080021d0201e9000402f5b001580800e0015001f3c00022080b8390001bc80021d297800220896cdd00009c8078082ca3700011481140805d130025bc81e208001a3012568800603a48c00400e99dc00ce0806295003310803616b52c01560801c8b000f98800a0f243c00560728f8004ec2d6dc002e05592000360e29740014045e8c002242226800023fac7c001c0800469015e1c800603d740006801d59002280804165000860824c0841f8f0000e8830047f15800407b4de8001e01bf0c001e08000971614f080360800dff0068f480323d5ac0002a08070a5003ebc8028080042d0c858c801e0802be707aee0801408004fd021fe8801608123370002ac8012028578003c2b3ef000360804751009bc480080282f4002808000c535c63480300806f9b00666c802a,
  0x8000c710ed50803e12562400be08029bf06f4c881c4081ec4f0008f0803c08001fd027ea8804c1b63c000140802527002c488046dd256c000c080cdc0008080f17b0002b480160819021001608805c08000c11cc600802e03e2d4009808000ef10084c828e42cd48016e080ff9d0002448048764974001208003a9005fc8801627b01c00480806803011154802621cd40002a034bc4002e88dd30003608215170001ec805a82653000320801e6d0114bc801c21a17c00121ef2d0000c472398001227b1540014de108401603dccec007434508c00fc080645d01c73c812a08247850004f8804206efac004208008c3043cb08066080811900a55484400802417012f3480125fbca00078c7f730004601c0ec001e080bedb000a6880060825cd90007d48038080048b6af48c803490a29c001e080089b001b48805c08000c108006070251f1001e,
  0x8006d319ac9080042f29680086b26a44000c137f6c00ae080078b09d0e880880805527010788804e4824e4002608015bb34355080362d9fd400962c59a804d8115fc8005008000fb080014b02dc99008a01ad8c00489a08dc001001c3a40078085416100012c8026024188000408020ff004f8080500875200060080305b01b8e080103cf9000018941bb000186827a0004e02925c00bc0805273000d2480ca08000c7012e5880500801a030095d8800c088840004e14008c001c0800d1f06ddf4806e0812e23000430800a08027b300d44c806808063b3000664804e08004eb0bd5b08012082f5a500023c80483f0d7c00ac6fac2c04b8021764001e0804f4901a068803a080019900c36c8024080078d036f6c803c238254001208000970800185246001000c080077909d6c8802c76ddd000062dd03c003a0802033002610805008005bf0027508010,
  0x80011b0bf2dc807840a6bc000c081e0e9000e9c803c2ede840036888a48007211017c01c20246a00132274b34001c4731cc002608075bb0006b880400bff580062085342300007c800c08b34df000044805e08000c50764a080c0080485b0023a0807a02cb5400160801f75002a0080120800f3100228c802a08013df007b188018451d280036080954b0043a4806208002e3308248804619530c0008080f0cb002494809a08dee80074080008b02339080047e391800260808e010001f4801c0800419005f4c803e0801fbb076d188066ba17fc004e08002ab5f4b0080040803be300de188224030410024602386c00600cd334005408008bd06432480d035a63c013801c1dc001a0800b51002558805805b5d800361165a40014080a7650030dc802e08995800145e3b1000241c25f80004080003504eea0800c080035557d488802c,
  0x15a4c40014085f1b90000448028702384000607dbb00050857a700312476ddc0172080051b0424c880c2af163c005e08055a90094f8808408000c72aa4408036021f54004e080df69002718801a08449ed0000ac8022b3e8c0002a0802b7b0080dc8024114aa4002c080039723d524809a0800e0906d608811001ecf800d20800b1b07f954802208006bb39afb080240800293011c8880140800b293102e0802a080599f00072480780809e17000394801c0800ffd4caff4800817434c00ca080005309150080cc082ed2f000558818c08003c7080057700d2f102820800a5706e1b48038080023904fa8c800c19baf4000c02151400120f94e8000c0800071206210801008008e902457080d4081f03900165880820ad7b400440b25a40046080524b000b70801802e6e0007eccdfd4003e025af80070161088000c03b85000b008000b3022c90803c0804429001b088012,
  0x802267003edc801845705c0008080be9300175c8004080009708000fb0341c5004a93f7280016b790e4004e08008710faa7080cc0830eb30001f88272162af402260803277002bf8800c4641f0005a0801ddb0b276480620806a930003388006080229f0054bc80180f917c002a0806f2f00a6b880180808eab00a92880b40d24d0000a0802f8105a114800608001cd07c650801e08000b5014c1c80360800fd12afc4880a40805d6d000da0801635b0ec002a0800611c9192080e602f26c0150080120d001d2c801e080e6ab0008f880220804e1900ce4c801a080023b291c408060082195f000080801e08498d300029c80182421bc010608000e946417880fe0801c810009dc81c8080009508001b70264bd00344a87f4002408006230046a480b6085da550000a080700802987046980803e4ad0ec007208068710003e08010082b8830006008042376914003c080899500047480121bf720003c049f380054080098f718d408006,
  0x4ac068001e02ecac003a139d5800185cba5800080814ca70003e8800c01c18000285fa450004208018eb0510fc802a080006b03fa98812c0800425065400817608002f50053748082080138b00369083ec0801445006008805e0803cd100096c80065cbcb0001e7b7ca40024056ab40092080003b0800053082f290048085f0b1000128806618623c00062f5120005e03720c00780800c610037448006080038b1e36d8803e0800815024f148024082f59100014c8066080741500cb48803444b41000847ea1e80026584ca4005a08003710ad7f8801208018b90105a480a20c6940034804ecb0000a0872ac0002080178d18dd98804207ac24001c08069d3007794800e0805c050004408060026b0000d6082d09d00063c80840829ad70000cc8096080074b13f020803608042550010bc80ec08043a502b15480ba0809a0f007468804008011a70626288074ae74000076,
  0x8014e3007104803c080344501140c80144f5404000608007f7026438801603c1a4000203f578002814da68005c08022f701cff080fa08014cb1bc084803095262c007a0824d910005f8804608175a3001e0c80cc080cd5b00024c800e080065b00df5880763e22cc006e08013ed12890080700801a9307b5a08032057a5401423894a8009e080045d01636c80ba0ed308001831727801aebead3c004808030d703021c8038080062301f234800408018d700b2a480a4452524003461883400a408000f1027fa4814e02c460005029954000e206153c003830f73c0012139a1800a008003ad066438805a10000177cc044c01e0800edb0064f880c002956800441c1810000608016b50a6db48024d1aa2400580818125000c9c807a080043f038428801c080006d080028d033301008408029ed0045d8805437c83000500801d7d0041b080e201a6940032,
  0x345e0c005408254990003a480b4185014006c08000b3080016f352d5d006c080008b080024106dc9d0034080a2af001e3c81040803feb002d6481240ac4b0300000c81dc0808a770083d4807c535ecc002601dc680058080074501d0e880680816a750001d8804e0808c3b0002e4800a0405d8002a7ee5ec002408000a30672cc805a26caa800a20800e09008ebc809621793800f008021a10008e8800c25e6600032083e9e900014c804208266590003b880040800049080010f913831001a05c9bc003601d030003c1b83380010080e7f1003a08803608004a9016c44806208000ef080013d0ab0b9002217eca4000872235c003008092d700376480d6080e879000dc88044080024b02fb60800c081ad11000128866c08049d3003230802a0800277080044501b54500160968adb00003080320801a1100a72c805212f76800600800049070968803056ebd80024681e4000180800ad90041d0807e27cc6c001808002f50632948018,
  0x82785900026881ea0d335c000c080480b00623480441236a4000a080014b067c80800e083479b0001e4802a08df201000010801cac42f8001402e870000c08023330a4068801cd6f0e000840801de100952880ec08005f307b980809602edec01560ad0380094080009d080063d01ab81005c08266f9000068805a11063c000602789800a60800977021d14804408f17f300004480a60210a800240cebe0000e1a891c00400803b5301ab148008080078b00bfa483c0921db4000a0801ee3104fa0800808109e70006b080164ebf4c000c9a8b640024080a4630006fc8018080028100d98c800cb79714001e0800065080026916fd41003666a6ec002408002d70088ec807e01a130000c0547f800489a8b28003808008bf0078c88028080038f03b35880260390f400d208002ef01a9088028bd8b08007e081a94d00086481029199f80050080002f080006b0c5ca90006,
  0x803b5f005dd481ae08000653919f8802c080102b1be510802e04833c00ae080059502ba288146080017500afb480b20800f4f001cc8803208021e9001f34802808020ef00372c805a08002f90116a0803e3c229c008a851030007008000b501c4d0802c3002d80064069c90000e08001674381e480100803a31002dcc80960d7fb8016e080009d080062b03438d002c0800e6b015b8c80040802f2900165c801e0c72300056a82f24001209b4e0005a41928400420652b800709f913801da080366b00399c8050021fec000a08002c51647608008061d90009c05cb28000c0800c890028008030080d5fb002ba08018080006b03317080420374fc010e08011c3067a30828c3eff5800bca4b4c000160800371c6f87c800c059e14001450960c000c08020e7025874800a08007b5003e2880380f4b28001c0bd30000600806be10006c080c8c15dd00054,
  0x82b8f1000834804822c14c0182081b6a3000bc880e209ff6c001a053c00001208054110006ac80360800257009bb080520801c450e4ccc80e408005d5016554806208000d3080027704c04100b8088ef6d000030802c1fc928004811faf80028072948000c080580d0067808008081357d00145080b8080279d015c0080da0808d0b000d7c80de0a517000ea08129dd00016c80669b85700028080004f0a37a080120801633074e74802a08008cb1142e8807806e208003c6e7e4000680801849278e70802e08001a50a80fc80180807e43002784800846142c000cb6ccec0088069924004e8a1e30030808002f5056480804608003730645cc80560804cf3005668801208368e700073c8016080b269007a5880020a258c000a08119ad0028208030080006d080023302148100540806f850070c8802c0836eb700068080220803d73002acc8066082bc7f000bd0802c0800653012e3880520800c950a044c80c608004450212b88002,
  0x8003df003fd8809202713c0120d6a15c00283ad064002a0802921007440808001ba40004609428c500000c80320801f0d08cd50807c080003d080052f069e59018808002cfd4e288830a0804e79009474802408048590011ac803608006f7601b00806c075eb8000208151c30009ac80d2089c689000080804608012b500960c80440dc49c00540810523002894802e0816121000f7880020222ac004211a5e001500800b7b0028c080280800161200c70801208bd733000084805c11cb7c001208002b3009950801c080b92f0029b8800c08006bb13c7a08014080002f08001851b7fe9001c0800b2d37e9c08036080f67f0002dc801e072828000882bb38003a080377f03e88c8032080071f0021708030941e300016080044500c06c806c0231b4005c08001e705d8cc82d45a48fc00bc034d4400460800acf15a2d880120801b910016bc8086080044f141bd880a608c514005c0d520c0028081e44500108c806c,
  0x8001af36547c80240801f910025f4806403383401580cf7b400b2080032bc43ce0808636d5f402048b027c010e0806719000370808e2e1574002a2dd7400116080157f0d0634808a60a900003008ae319000020803c0800779797f1880047469a000ce1be1c40004080337f00135c8006927db000380807861000400802e193854007a09271000a0080041b29af30804814e320001207b5f402f607eef0005408000b50349d88004081e313001560807e08009590945e4803c0803e5700044480a80801e6d0023c4802ad69608000e08003a90e7a6480040804553014664801a0800b990025f0807859e7c000780d4b90002208023ad00299481aa0806c55001398800208020c3093314806c26f984002e0801b370048008006080072700ed6c80320fcc100034032148008a0f1c5c006808123bf0011b480369a78e800600800a6301aac88028,
  0x80e0f300024c800e019e5000b401cc18002855537800060801fb5010a34807e0dda90001e0811b63004d948036401b080078080c7d5000858800e08001b1080026500ade5002a080017f00a078800a08659c90000b480440f3e3c003408001bb1be8ec802632d8380004081d86f0003f0803067b510002608629bd00002c800a0808a490062d0807e17f61c00540800059028e5480142ead5c00420800151075b0080d2080cf6d0036948036080043f086590811e08009e328020c802608014a100987881e608015cd095b0c829a08000f109a10880f40800c11003a80802a2ed1b400300800305007b9c80c001a4b4000891ac8c002a0473d800040802719009d20802408001374c5b588002085f6990000bc8012081e92300073080e80b8f20008a084595f00003c801808042f100132c8032673258007c080062302fa00801e082550500033c800e02cfa8003c098a10009401de980002,
  0x3b62400a008004cd1134cc820001d164002a11ecf002220374bc003c44387c00541276ac003a08220e50007f8808a0800af16fc1bc802a0801915003930802c0801a11000e6880821163c400509472cc006c04d5c400160802eb10035108078080a0e5000300804e902d540044019eec005808002a18d7ac480060800035080024b19f4a1007e0804045000564804a041d5000460801a930017dc8090419f0400181c23cc00020b48b00040317190010e080357b00e0f4801e27a2d80006984e4c004408005090b2c84801c0800cb504077c8036080017b01c0e0805008000b50800515021501002e0800b9b012c3c806605f688000c0800a4900cfc080963421a400ae7f15380086083abcb00043c8156725180005a24e444009408075bb000264808a0339f001040801edd01bd7883cc27eef00024057fe8001608005990982748018,
  0x69e8f80036d80f240008080564b00031c8016080059313b3f080184e4980000e0801c2712bf5480420800833936be080d28f741c01b0080002b080018d069015007c02cf7c007e08005ad009d0880860800ae7c3306480120800aa9550568801203e0440070080187d000b1c8024064fa400560807a150127c08022080036d008f1c8024080637d0123b4803c086492b0001d4801808080e1000984837210ace8000c1799d000240813ee5001bd88014314ce0004c6b31a800541d4c600014214ad8005a563fb400c003ea94006403a584002a700038009608037c90217ec801209ba780012080003d11a27c8050052c6c000c154b040048082ef9700047c80600914a4000c0802bfd00f794806c0801c8d00176c805a080110b005f08804604451400146e4dc4000c57888400180803a0300651480942ce464001a083db9d0001308096,
  0x80044f29d60080482feb90004402ab98001e0395bc00660800dc90070a0808205ef140066080163d002b50806008008bf1d5fb0801203e70c002c379564003a080013700e6a0800808003f108005ad006431000a881964003ca2237c006e08001a30913b881c2046ccc00d808060bf0143b4802808008f9033d5c80720802861014880800c052788006c080574d0210f080185e7ca0000608032c901706480ba0835045000060803009978000c60dc5b401221cfbb0005a08005930cf724812408001af0ab624807408422410000a4801842a7ec00d00801cf300524480d4097452900001c80120d3450002a08156d700056c802a69b498001c10d8b0006002d7b0006601b8dc01200805b2b025b6c80c008038b7034fbc80fe0802ddf000bc88198081c6d5001378808e093ec0700000c8062a694c8000c081b9eb0000e0800a08011450059dc802409d5e40096,
  0xb1364000a08026650111c0804e532d4c002008023290034e4802a08002f904eef0804808004c101f280804608003b300b934803008006171b08ac804e08ed28000208d677500001c8012080420500ca30805221840c0242022ad80028948d38002a080e639000354801401a8dc007017c0ac00240803c89000b0480da081ba130001008250080003b1492e081ac08038c5005b288022a2d614004298f04000020f0eec001e080064d080200803a31c50c00320805245001408802408f1a0000408012410710b8801e080f70900087c800e7e7b80004c27646800e008004ff005d8881ec0800e95003af0806003d310001608006c5004cec801e08007e1106de880060800761004b848024080235105829c807e080006108003cb0af579002a08020ab00cc6c80480be6d400720801b310167d08042081a3b9000c2480a4918c1c029a91427000220b73b4001e08129610005108048,
  0x80bafd0018f88060b3c06800220807b9b00105c806c0800aed03273c8014080063d006fc4800a30000034b40e08026080139f0e881480660803497033d4880ba08e3f0b000034800c057d64000c0643c400a808007cd07fef480586eccdc003608001b1080027702eae9008c0836e002b8037b5003b80801ea1074b80800817d8f0007e4ca1ac00280800d0f0081e48096063ca80018040d2800660808f150004ec803e08013af009980801cc7a8f8003008005815e64e8803e08005ad0789c4802a081adeb001268804c08cb80000e049894002a2b6fd0000408000c50f4fc88018080094d3b87e88042080275500084c800c077e5c005c0808bd900899c8024106414000a08064270004f8803283f0fc0112088017d00006080d4d30d7800fa01f04404a0022c3400520800557007da0800e07c774002208268250006c080200800017359f80805a0a9bdc003c,
  0x800269080044f0175f500043bcb14004805a27c001214305800388a6a18002a7a5f94004e592088000c080300d0011308028424aa000503fef80004e0802dc503718c8016ab1008001e08e044000c080238f0196bc804808014b100b4cc801208016e50016b080440800b1b384fc88048169258002808006f164a71880260804aed0132f48040084c6c0054080bf5f001044805adde3e0003608022730d9bcc80d80b745c006608004497acbc8804a081ef290002ec80be125148001a01d8e4001c080b7c100060c80a2080259d007d28812c08008ad08a660803208407e900049c819c34884c0132080005908001f7314a610150c53e800050087b5d5000020808208acf91000054807408023ad007c4c805a080092f008d4080185825b00046c7fd64000e0825e5f0005f8800c542630000a08002e7006dec805008bf40d00001480300455e4000a080187f0962288038,
  0x8aa813000018801e08003d103449480181bd29c001e0801639011820803c0317e800540219c0000c080166d005868804e08002090dbe9484b20808d9100053880ae2d376c00280802d9d0117e48066080217d005370800e080068301117c80a61768f80048081ba150017288024080394d026190805416a838004e0ceb44005008003970046b4800a0801723002508803622977c0008816c5c004608a6ec1000030801a166a9c0064099c0c00240816aff00243c80060800083080027706a861000807b650001608a675100003c80120800133012540803e0800ab505f44c802a0805aa900043080121f381c003008001390186348006080529700bce080a608003ad00a9ec81ac1c733c002a0823b490001b8846805f6780022080605f0025ec80080816da1000f8c801c5211fc0006b2c680000602630400669baa6800120801549078c6c804e08032b700094880240800a310020a080fe,
  0x56f7c017c49e1ac0226472098004408008710ca2408018082d5890009d080b40808243012f5880420c4d140022080018d40bde0801a71ef340048081c2a100116c802203148800801ccf18001608001070eaf54811c0279a4000a080594b02c760805408078fb0011b8800206bc8c0018024b14002a2477f0001608004a901dbbc802489bd4c001e0800f7f02dc00802406fa98006c062760005a4c04040002b5adf8001c080008b01d9d0801e2d423c004e085e80b00007880720800277cbb5b480144c3a54009c08006cd0228bc802204a7300068080060701724080220804735004d7c8066080401b01809080300c8970000608cacc0074574c6400100800e2701809c80a408041330008a4800a0800b5d00216080420804b250013ec800c08015f700447c80260801997001b58801e1bca9c001e08019a90c2d8080220ba594005a,
  0x80138700123480288c26d40020029444000a08114d3000498803003a368000c080057701bb408048080015b080026901c9510036080052f1803fc805401df7c0024080152900f2ac801a0806b39002ce080420804a0300431c809a24d39800180f0c78000c100001108000535f1ae1015c47e248004a023c8c01b428725c003e23aaf001620344d400640801ddb015a8c8012080035f012e40802a0801915000b648012026e6800320811713000634806a08004cd033b1082a8080170f02d440813c1347a8006005ff28000808af897000058802a4cf9dc0018080092f008e7c801093e0040026080165501bcb8803408001f30538e0803008007e12d26408054093f1c50000188048cf2868004e01fd3400800815f8500071c8052080050306d3c880a80810f0d000ca8805a0815db10000b4801408003770066bc81204b3b44000a01b1c8007a0ae1dc0004792d440060,
  0x99aa94000608001c10bd768805c080099b3ec8008076b504dc019e9af45800267885e4001c080e56d006234800e3d9c78005408000d3080010f0128b100be3e043c002a08002ab0c42c08008081f9d90000b08078365fc0000c034f5800520a37abd00000c808a043ad0006c01e768004208010f10016d480140812eb10006448022078c48002c081ae51000170812001a1d002a0080020b24dd50804811fb40001208079cf00550c803008101f9004a74807613a370005008fdb000600800463007870801c0801e2b000af8807e0801999000da4800c7d9a24005a075d50001823d9c00024080064100aa28803c080008908002870582014072027fcc006812c12400b408003130355c4804008247af00006c80d42852140186080595d000a30801c08029e3025ab8806602b1640012087f331000138801e604cec00261f0400005809a530007a,
  0x1bdc8000e026f6c001e0800b150320e080600588e00016cf6d8c001e08001b708001bb01a9e900060800e35041a0c804a080129700356880060802615001cdc80520800af10093a8805a0762b4008608060730005088042096b4f700001480760804adb0028f8802acda67c009825895c0042080038f005e308004c33b58001a08013af0025c4801604d6e80084080265900768080e608723fb000044832a0c8120003408009d91431a88024190f50001201ca9400e6029fc0001017d8a0000e6fd57c00340af71c01163c26300154441978001808002cf00cd98800208000670800517050ead000a080047f02e8008062a65f44003004081c001c04f314003c0280ec003e36623000160800eb700432c80060804369003558806e0801d39024e74802a081bc370012e880cc08096fb0001d083de1903cc00721cb0d0007c026ec8002a,
  0xa1678001c08003a9055aa0800808019ed01bb5080721c3544000618de2000180800833045e908060080002f2c4c70800a01e9cc00380800c73049a6c802e3f6510006201f6cc00365beca0000608073bd013cfc80240801b3716da2c800403b61c003208093190022a082e60801c9902abac80a20802e570006f0806e75cae400a2080eccf004fd0818c6b3578001c31992000540867d8000ca2f060006e0803eef0100dc8058080032b02aec480020652900012084450f00007c803003389c0052028f080006a16304010811760c000c08080e700117c804e08005811229e8801a08001af00a1b480163f18a8001408176f50009b0803a080d9d30024fc805a08016d9005bf8809008003f51fa44880a808007450fd9f8805c08050fb000bc080246b59a80072080349d0250cc838e58f84802d8814048000a0c31a4000888eac40016,
  0x8989c400de0b0c60000a27b10c001a1bb1c800220806d7b00057c800c0e9c94001835412c000234cfd80058189cd8001810b8b80012080051b005ba4802a0e0a300032197e9c002e08005d11cdb508002080de0b000c1c803a0805a290003788014080591b009e308016080050b00684c8008080062fd55a7c805e05a19800240812f49001ad080b4083c8270005b88020080138102654880dc08000ad091f5080900819c5b0007b0803808012cd0443e080f40800fb50088f882ca080ae9b0004bc81c80231840012d0a0d000ce82dd1c0024080a7950072bc80180cd9da9000004804802894c004e046090003c024f0800900847e8002e01b89400960cd530002a0800985001f2c800e080061fba9e20801c231768001a0802383001c3c801ec627e8005447e0d000062ee34c000a3f05d0001a0800859006d7c8012,
  0x804ffd012fec800408001250cb1fc80b02c47ac005a1a23f00072080028301693c80240807a4b00664c805a0800e9b0baf5080280800d4f0133e0801a0800d691d54b481b6080005908001b13cbd4104ec079448004e08107a5001d2480400800bb7008d0c8018857cf400026a8e98000c136a80001c5aebc800120809f8f00762c803ea0412800400800de743bd38800637afdc002c03f40c004608001b1009cd8801e0802a1d01812c800e0800047080079d05d5e100fa0804f7b00039c8036080a561001c80801a05e10c0006080403f0010c0803c0801e4f0029d8801c080926b003a50802a03f684000608036cd029a90802c04f028001221b8b400760805047010c98803c080eb6100483080f009c630004e0868d4d000024815831e58c042008042d300c854807e064d0800220810a7b0001bc80201744cc000a080096b01491080120602dc005c080031301976c805208001a501ecf080da,
  0x800f6703459c8048080069d03a2b4801293d96800421912a400140803d850014d4804608003590051c0804e04d304001208000e30f1680802a08013af2b2ef480660801349000ba0800608120e9000384802a080026524de00809e08000ef01e71c800403feac0062080005308000fb21ccb9001208008a50046dc801e08023c5000898803a0807cdb0023c4800e0236c800420801cc905a6bc808e08012b50fd368805c080ba7f0001d0802808c5ea30000608038036d70005a08040a900496c8034291f6c00323d0090001ed4301400de0603c8026e1058f4005a02c328001a082430500044c80300800c4149d60c807e080060d0c7d98808808000fb0800167017689032408000d301560080260800c9d002fcc802e080004908002d70bd139002c08010a32b0100800a082e19b0002c4801e0243300026c73e7c007c08002ef013d3480380801475046244803a0800a67004398802c0824e65000110800c080ac9d001378801c0800355019c20801a,
  0x803497000b40802008073df00080080880367b00036028ac400081555f4002a081ac5d0001608048080773500b75080040800d130adbf8801a5bb154000a85fbc0000673f4c400140804d05000f1480540800a6f05820480f62368d80180080010d08001c904539900047c0950001801a4c00006081964300132c80de080083f011058801e0804261000474800202bc58004818f2780012055ccc0016081af8d0001c8805a242b1404fe08000a7a5745880260af3fc0018082c6f9000ae480180808af5000764801608000431ff1d0807887f5a0006c87eb08000c080005908000e51d0f11005c07dd3800060803e6300c53c80780800d8583621c81aa08001a5070b5880120804417000c3480460801e13000a088020d26418000489d27000200800335288bb0801202a0dc00180c65bc0064080021dd7697c81dc01d6bc039a081db6f0009d881346e6840000a,
  0x917f2f00002c8010114ce4010eb1cc48013a2f02ac01da05312000061bfd34002e051f48003208020c50aeb0c80400801d3500150c8002080015d08001c90424f100460ff384004a2aec5000280341a0003611568c00661a0478006e082a90100076c83420800a314203b8806a08002930f1914800c06582c002670cf10001e7b410c002240d3d0006e05a6740088032c1c001208259d9000480800203e65c002208023450404888060080159b001e7880185f05f800180802273013ea8800e0804fbb0018bc801608004b1977010801e174f54003c080152b002a9c804e99888000ce08025e107ef1c80520800685371f4080a8080028174bfb08084080468b000f78809e08d3bc700001c80f008004d5019da4833a080014b0113e880420800301079e3c80204ed73c003c08059ff0020a4807808000359cc3c4802a080051500da188004080009792e9508048,
  0x1026a8001e1e498c005a17ff88002408008db11ed40807a080044300409c804e0803f7d01ceb08046080c3710005f483ea0a9dd00014503d6800300804eaf0008c88034098ee0000e03149c00540296a4000c0815659001c0c801808b0e2500005c800a0aa94001c2023c7c001a444f58002808000e90800209022a8940200b35a801560800b930502848090049a14002e156870005a080028d20060480084cadbc00a60800af1001bc0800c08002a108002d70072d9003c1dbb9000d44778d800340801e95001da0801820d1b00048049020000c080121f0668b8800216888c00e2080183b00ca80806608006d33b2b84819a08002ef07028081ce01ae0c0088080016f08006fd014ab5006605a588003c0800a39020910802a0800a13013df480180807a59000624805c0800859003c6480540804fff0004f480242b3054000453d4d4001e080164506d9e0800e,
  0x81258d000d64806a080003d58488080020f48bc00b4080c41f00175c8030080024b01369c809a080d1e3000180813e0482c400620801edd18064080a20805c0500071c803611aa9001cc0800dd305af18801e087e5ed000024800e042f200010549d8000066824640086b57518006c08021af04dd10805824a860006c08004fd0058c88032465b24007e0709780054100002b1ea40080fc0803bcb000c58809a10581c008008000c70163f480be080098901e648804404e7f0008a0812e1b002444801608001671632308050080002b0ea79080c6038d8c00281d0274001e08001eb0232c880200802af10225388036080c499001ae4828608032b3000960809e64a14c002217f3a00008104410004827860000100800043bb39e08002080042d02310480780822bef0002e4801e03a430004698f01c00f2080006b0417408034080cc9b000918801e211e6c0012,
  0x8019970139d48014032bcc010e080035908003f5010b8102ec1234f800563ba51401da08023590012f88040c03a980032080010d080a8c80820801a4d00b2e080a21ad564004a089bb8000a109d04003e086d68b000028800c075f20000c08067310002688072080531d00037480106994bc004e07eb88000818b48800464019c4002605c540007008007bb9e9b20800c0800335020b088014019e20000a21a7f4000c37239c001e08a761700001881be2daa8c013e08e640026e080019185bb648258036a7400020815fa3001d90800a08006df4adf848020080a2910005ec800a01bd6800243c4380000e0809f950015bc80606bcb6400722797c0005808001df0e2710803822b560001e0803a31003e2c800408011f540920c80080208640090080f35f000364801c0802f810043ec801e0f9eb8001ec7f9ec0014,
  0x8017d501198880360a7c1c001eb880f0000c0824b80006088eec500003c8036080015108003c701c08100727a160c01820800335080033b00945900124277bc00122c105000460801369002b5c80080800b65180c648010023124002c080431f00640c805a080037301b958804603513c001808a36eb00009c81200826fdb0001a4809e0809b93002ef080a06ab810017c0800a93013a4880ca0580d4000c0804b77003aec803c0ba15c002644f138009a0801bef00339c808c080014b0fcd34804e0800dc70d49c082945fcb7800485c86e8000a086d5a30001bc804e063cd8005c4d83a00024028ca800180800b890017c8806408006532b1ca0806e1c9004006002e50400b802e71c001e0805a3b008478802408004a90d917080300a82d000062165dc00b0031b8c001808223f9000134800608009f7020a08800a120ad4003c02655c003c,
  0x801b4f001d708008080035f0caba0803003fac00028114810000208006470116a4807e03341000a2037d0c005a08084230004d880ee08105e9003d4480ec04d8fc000a03dc5000549577f800f208b40c01061b9b28018e02766401080800c419fad5c801c0810aa50053f480080802c77002bfc802a096600300001080468797d400140814fef00072480b20806e8900106880a446caf0003c0800d55179ee8801c0800529093540805a08004cd35e86c804409670410000148034b37a5c002a08008ad023b98801e03e1b40060b5cb9c0054368ab4001e041cb8001e328a940008080267b0a816480de01b22000ba0800f43311d34807610e180005c51cbd8038408003fb0ffdc08022210c540006080002b30ea308062080151700e3a4806a0806065000288801212a34400020800eb9033c50800a39441c006002aef40012,
  0xc89e800320802ea505389c805208773450000308006080030506fcfc808605cf6802a6080467f006d04814a080e73d00012880f0ba2a2800161f2f9c0062069d5800ca0802a6d000e0480ce0800e1d15c548801e1fa3ec002219f068000e6105c4006a081886b0003a880180800c95247f0880562d4db40004313a04000c0916a4007208000b308c0e8800e1056c400420802c93094738800a080619d008db4801420c50c0076080125f000ea0801e658b6c002a832950003208003d1007cfc808a0527180010136d28007808001df00ea48800608016d300267c80cc7cd85c00a4081693300083c802e0801c45043980800c08003b9097c9880a239e454001208000111ae50084e20800067051964801c082926f0000fc80560804283006de8809008449e7000098804008005e700b5c8800c01eba0002414b6f80012080303b01e504802c08006a10e07d48016,
  0x8025f701f2a48042080064708d040800a194de4000c023814004408012b5002d14803c0800b9b10c304800a08017f30a7d00804408000ef1f72a880060804a870097948042674e1800e808008dd003ac8805c39202000400800c5f001620800e0803ee7008d4c803a080007f17ddb08018c646e0001201e54c006235f098000c08b16000300804369001cc0805e08005db01f70481980804c010168848336022f98016e0f8a8400b4080014bc673d4801408030fb0328fc802a082bbaf0000b880300800727003188801c080c455000b70803c1419a8003c080004f075ea080020800d8b013f4c807c144da400260800a49001df8802e91680c006e03dee0000c0800191016148800408011053dcc8080140e81c8003c080006d08002cf022d61009c0bc458002a4f6fcc000c02eb5c002e080004368b6e0808c0b46b8002a087888d00002c80300515cc001c02511c0072,
  0x80269f000778800c0832e4b0000b0801e08041b7000784801c042c24009208023f30067d8809c0609e0021608030230024dc80460807d6300049880540806295001500805a11e7dc00380800377023fec80220a5978000608040c0014080dc3100199c8016080023b0800407027a3900a2a3218c005a080b04b00024080a2080f6ad00045c801e08003b90044408012089355f000084803ec02da00088080045da8bf1080e06556f0018c080a141000a78805a08009ad3375d4802855c134001801c7ac00120d6c20007408027550700d8807c0800377315c0080960f1fec0008080e32300184c8030044404002e02335800080d1f48010e080223900556c800a15d4280006080005303a89c80780203ac005a27ded8001e020ed40036080178d00939080260805efd00206c80405bcc5c002608005fb0029388034080354103e61081f208016bd0056c480140811b130034f48390,
  0x80064d81897c801e08004cd01b4e08072080043f0117fc8012081c217000af8803008000131d1ac880260800ae5389864800c080179f00283c801250bcd00022022e9c000608183f50004e08006080002908000e512713500180803b8900c72c801a080082127d810811ea80f0c00780800f6b00666c80deb04678005a081e15100104480420402f0008c082008d000088802a17dff4000c32437c00060804eb500f0808048043fd0000c08009eb019c2880b20812ef500021c801e080283f0016f88098081755d00012882ce90818400320af98800700801d7100082880240800107080012500eb210018080016f0b48d08044c948e8000c4f8b30005a1546840034080044f5ba4cc802435703c004a067918001093f738002c022660001c0800e7530f1c88026707ac4001c080c27b001e5480ae08000b508009050170b900c8080d97900060880a608009250052a4807232de8801380afcc80008,
  0x800aab05d2cc801008001bb0229ec80260800191080030503cce9000a040f4400060808285000288807a1af1bc0090c1e194017a08ea48100004083640fbce8003202ed9c0004080071f0110f4801a02d98800220d0794004a08000ef0800335051f81000a4bafbc003608008ad071a00802608002a103382480180447f400827cf9800012080398b002c7c8062718e280016080007f07347c80ba0edd38008602003c0058080044300b61c808002107c004809dfe4005e080158f10e9f080e008001c111027080180800565004c008154080f4210001f880143311f000120801a0310d86c80660800061100009502ac41007608018c7047e8c800e053a2800540807ef7002810808824eb8000c208005e700406c82408c8aa400d208014b70039b880640838431000570805608011ab00175c832a08000a304dad080280842ba10003c080180d86f0002c0800db7010178802e58f9140060,
  0x39684003008000590281ac80140885ac00dc082707f0000e4803e08043a90200088294021c5000300807669004090808802c46000423a45bc00e00808837001b8c819e080768b000220806608000b327ee9481020d3cf0000a5e7bd400140a6a84006a0800083080080501e6c10044080c3bf0009c8801c081d341000f008012082d301000054800c02a6fc00c6080036d8bdb088002080103f002e0480b2080701f012270800c08019db0050288012085a71f0000fc803c08009a3da9d6c804808005ad124404805a97777800320800a670024048054080bc5d0005d4813002a69c018608010a304d9a081d008000530db2c081140809e2d004cd880160807a1101179c800c080019901080c801a080071300376080421e2a7400a009acbc000e0811bfd001fc08042605014009a0808bdb00f378808408076f10007808008080349d0082d080048b4628002a080a0c90018cc807e0343c800540e0df0000e,
  0x8001c96b72b880c2080028703eccc804608025810310f8804a02c4ec00480801a5100869c85080800f4700654c80060f0b280026284cbc0094080011510110c806801ba540022080004f6fa2f080cc0800b47009ac8804e08024d903ea6c8018080100300876c8042080b7d1005c58800e4aca5c00580802a83086eec80060a4310002a3957240044080351d041e7c805a08302110001008016268c5c000233cdd0004ec8aadc00a80b7c94003c380efc01060800e270695a080a40800e5d16eed8821a01eb4c003e102b18022c0926d0001e080015d136f8c804408014330f4f3c800a08005272e2ca88056389f2c001008004cf02da14802c967e8c006c2a9de4008e08006ad2ed9a0800e08a609300001c804c08001150236dc800808008dd023d04805890917400ea9e443800b412bcd0001e0d5abc000e080011501dae88036327164001c,
  0x8002bd6adfec801c08004cdcdbad4804a0932e0001c0800a9f02bcc8802a102dbc0092097d0f100001080060bb12c002208003c706b5e0800e083c73300007c804e08d430b000028801e080219710615c805a6eae38000c08b683f00002081ae2662440006080088304bc488014080125f002590807002a5d0001e0802dc701110c801808053f500053480900517bc00362432580110022738041e0800581006fe4802c01d24c00162269f800320808a79001c648024088f03f000064803c0800449004024803408000b30314648014062384004e03243800040800409055ec080780801609008a90810e080d891001ddc8006080170900f8e880bc140e90001694c53c005c08128e10008a4802e01f4d00024327f480024085ecff0001e08018155490000801f82000161c878c00540802a8900caa4806802cc74000a08a2cc50000188032080071300293c80ee,
  0x808003006544802a081522d00019080640809a4f0007088012057e1c0042080c3e9000420803c0800581508cf8801a0844b5700008c8022a9fd7000cc0804b4300280880140800757003730822005619001dc068e8803880802db50007c88006080424005a0820ec90002888066080001708004070e00c5000e0818125001dc0802e08008f50038f4808408013ed001a1c80062c80b0001e05370c005c3c4ccc000c58c4b40012080007f42bc60801c02962800500807b35000e4880961e47b4005e080d85500042080260801d3f000cbc802a08115d90005c0803c0800a67d8afa8800c27bb700010081231f00195080361bb27400aac40a5001785ddfe004a6080001d08001fd087ba5001c02205c001a6f3c28003a0413c4000608011ef0032e8806608002b300fa14805c0b248c004e08002e700a0288004080a805000300804e08001e7149f6480560882280010080098f047e688056,
  0x8bb3e001fe19040c002801e2dc00145e175c01e60817591000aa081260800b519e34f4828808039af01fa2480160e5578007806c8880006080160f02e2fc8014a51e64003c0800347120ebc800cc8176c00a6080023308003550342a900020e941c005208039b301b750802024d2d0003a0805413000414804e080026501c02080120800089080014b04094500062e12500024a67c28006c1560f000020d2014003c08004a900413c8054364a6c006ccaf424004c0a9b9c03da080002b0b8838803a521f04006017831400d208151c30015f080b6080887b00196480f4100002f1af9c480187df214002a080af5d000528800205deec002a08000670c5500801e081076300013c801208d3a00156080036dad0ec4800457a554003822ec7c0028080091dd4ba9480380800f2920d2bc802208000950658c88006051324003c02dc6c0008,
  0x811d3100086c8046080122b077e38803804bc8802a40802c870021c081ca080075524def480a667266000060807e9100adac802a080005912a08080440800065344e28800c08030a90255a0807608352c006811e63c00063999280034081f75900015080d80800e590a3800812c037098001e0f015c000c06d524000e1ac8880010080001d10ba08802a080038b0454148014082b54f00030480121d792800ae12a88c002e08012df0245408050080099b00262080ea05920c01084155ac02b2427cb802020988ab300000c80060800025080003d06a8a90002080095f0018c4801e0816ed9000398800c11ee70001e25246c003411bbcc001e05ab100044081f1f90017f880120213f400280892c0500003c803008147a10008c4802a08533bf0001e080f0080000565400080a20383dc00300202ec00660419d0003c0931da900001880385eb2780024,
  0x85cced00021c801408009eb03882480340801a5100239480fc080136d01260c806e0802e97011a988262080529d001854802408005db00c42c80540800c9d042e1c80f808002cf0247948010080281b00117c802c08009a911864c802408028db00cc3480b41a39b4001e287fe0000608004fd13e2ec80060868441000028805208e59c0024080020900f8f480565e5710006a0804ab1000834806e080035bc808c0802808004d50f11d0802c0807a57000da883fc08060bb023de0807e080927d0007e4808e1510c80048080774b0004988012080170f00798c804208016190972f080184ee82000309522c0003615ad9400ce08005b3133fa8800a50b20c000808000ef141d7c8006024cc800a8084658000c4f5b60004008004fdd81aa0808408070570052f8804835cc88006293529c000a03219000120803bff0028a4803e08020b1008cf0804097f05000180803c6503b0a080540800f47001b48801a,
  0x80417b000b7c801263d7e8007a080024b00f9ec80d09812040108d5a554003208002e777bc0081f00800313884220800634a48400f01b0cb4002c33fdfc009001fae40030081a9ab00026c804e0805029001c4080163fc03c0002080263f00ac90803007e4f0001608020330239ac8062080107b001f4080044a128800741c4f30004831eec000d0080028d12b6a0806c1aa438015808004d500365880760803f5900074480f2080440b0060088060082b72f000ba88276065ca4001608849170000f0802a08005570433d4807e0804e8b00c420802a11448c009e026690003408000ef08002e3086cb900140800095034580802a073274001c08006cd002d3c804808027190740dc8020080509302e55c808a039830002a080042705d0c4802885d67c0096080b0fb0002408090080009d08001a5025e6101920367a400080800dbd13fafc804c08008ad053a5480148231d40010,
  0x6dd90001008250b100021080560800071456ab4807008074fb0027b4811008009890fd11482bc0741b4003008038b70084fc8014ad3aec004e805e08000c08001010175f0801608014b701b204806c080045d03561c802a08098dd00199880540800175430e30808c50bd08002a09c1940054080260b039b3c805e264180020c0832b8000a0439bc004408019791a908c8046025440008008003df184540800c501bf800040456600062108bfc00580812e41003804800c08cd489000024803208337db0000d0842c080132d00336880cab5488c00081bacc4001c223e84006809e6e40024080075145c5448052390e40006628032c001a046fc00060080443b03e680801085f7a00068085715d0000d080ae19e37c0046080226300103880367d6a9c0026080575f0016d0801c08015bb00ba788074080bfd5001fd0813c08018a70371b88096,
  0x42d2801300802777000a0880f2080075500519482680808acd001a7c800808b97c001e044168004008001a5015eb880b61446bc00a070eb4c00920806b050005c8805a04397c00580800bdd00c5dc804810ca34004e985218003c168330006e03b1ac00ca1c2b40002c020258001c08008050026d080b0080063d00a25080c0673c70003408000a3080044502f5c9000c08014b106be5080260801231032c54806604f9b8001c08000fb013e008060025a40023008020290039e080e80c5df00014080b22d0024b880960800c11001bbc82da080035919291880202be1a8001608023351091948024080033d05ee84800e080062f010468805e022974003608032b70257d080026261ec002433f4b400180800b990110848054080e0d50001e4802e08006cd005790800607e66c001808032cf03ffe4809ea57c58000c39e300000408014cb0042d88014,
  0x8023b10074948080084cf2d0002bc801c0801bd101cc5c803c027b7c001a0800e3b0032d88060080025107d0788054079840013e01c76c0010080006b024ccc8068080467900345480d21dce300148080006b080052f033361005a087657700003c800e032c90001204792400343b7d5c001821f024000608015650013f8800e9c947c00220c7d28003e1ebb84002e081e1bb0000f080bc4f07d8004606b214003e0800c7710e37080342aa21800840dbc60019e2efac40392080015d70e100801e09ab94004208001b708001fd057ac10070080bd710010e080a20801381000f9c80140415cc000c06b8cc00100803ae1055e24802608008a528ff908006080052f004804806a0800047080022d044bb1000e052ebc00400802353005db48032282a90009666b134008e11dca800680801feb001fd88096080346d00ddec800add7738005440f5900014,
  0x8052b1004134803e06e69000825fa65400b404914c00780455c4003208006d91616b0806c0803d0d00a148804c087deb1000060804256b6d400fc01ad3c03c84f531c00127dbeb0006a08040450030cc800808529ff00028c80d00800c8901458c805c0800d8707ffb480300804f07022fc4801c069e7c001a0800ce3004378808a08002d717180c80c613fb28000a0800043275f4c80480800aa93956048012080025f010e008072080655f01185c80120811923001938804213c344004a091dbc5000020804e02dc1c0022080760f00f90080380800b5d0056908004082bc570000a8802c0a0f35d0000108004080487902d6a880a8080003b0a4358815608491450000e4809808025e1061d6c8100080002b0800209478d950018080bb1f000d8c80f0080109d0029c480683823dc00360801951069f10803c2602b8022e0801a6b003f5c8034167f9400605da4f4001e080545f003918800c08002f900b5e0802a,
  0x8015290e34f0803808009251f5980803ada77a4007e09eeb000780a5f600006021864008c080510d003c748010080a943000294802c0801609038474802e080003b2fd7f8806608016e50032348002103558002409f3d00012090c8b500001c80280808a0b00432c806e238c40001624dac40018080028d044f7c80440d8164001008400b100039c8002080217d013808805e39cabc00560802b2700299080840806fe9000338852089ea2800180801af30a65a880200801bef1204a8800a08004c7432d44800c08136c90000cc80420800223008478805c316a500028b3d1200012080079d01d0ac806608070cf0002d0802608572f50000ac803c7032f4000c0b07ac005e355fc8009e203f5c001c5860ec00a43f2e0c001c08007db009354800c0eb2240014080014b013834804e08010510021b8807008001f708004930139f9001a0803a87007db4804803bf14004c,
  0x8a46bd000018801a080109101401480220db8a000240ed198000230b50c004c08068590002ac806e08008bf013960800a0802e790392f480320b58e71000008804214fbfc003a08001df14e7d0805a12cc24002a1d91a800300800115a5a4b8806c080015106e730802c0800af105b5e8803618037c001617e800000c08038650004f8801e08525d10003548012090b2800a4221bc0007611d444004408031db039ae483600806b2d0005a4807e08001010bf63082384ffda0000e01a4c4002805c37c0056081ca690003b8802e036d74007e0804c2d011df08018056a00000e0242ec003c0808fef0058cc805208030910033188048080189d00c6a8803e01d834001c0800509006654803e2349080054080017b019420805e080120d42f69c801208000ad01518080540819259000108807e08019ab00abcc81ac24972400d8080015b0687d4828ea70a880064,
  0xa551900026573034000408038d700098480421222c8000e03eb24010c0800fd954fccc80020b0f80002a0800599024ebc807608003132fdfc081500800f070151e084dc0a68645000008800a2ba25c00022752d0005e0801fbb00183c8048081c24f0001a480360d8fa800440a1339100001080661ebd34000a249450001408000e5080033d026d39004e0801583001274801c08021af00099c805404481400060800161050a00801e4ec5dc004e06b4a8003803e4c80024080033b8b21d0802808039dd01e9608008080103f00247080ba026024005808002ef01bb0480388e85cc0180c8930c00ba10a9f80042080fceb0009dc8378080051501abac813e066328001c08027c1001ce08048dc9fb0004e027084005a85fb00004809add00018080abd700444080122a4d94001e0806f7900036080660807b77001c1480183c57840006,
  0x8003a9458b8c800808004817d93448028080007f03492c806e08020510015e080220994d400142397bc000408002e70a7fc4800208046c7000848802228166405600804a5d015e8c803c0b0a7c001608001393a650080060801e89000f848054080040f0d494c80485ed874000e041660001608003dfc9f84c8030da94e40074299b6c0046b06d60003202615c005a0800d87026b18804c080011b0294f08008090594f000020805e01f05c0066080002b08007270792790068080615700213880780800bdd02b498800608e1fb300005c804208108ad000a2880ee080939500c474800e08006df0eb8d081360800e87006b4c80421f76a00516d134540078080026926a3cc8036479388003607d094002cbb516c001027483c006808099d70018f480426b9c60000c080c011000ed8803019154800160e5164000808449c90003a480360667400012c9cc8c0046,
  0x802b6f003ea0808466f438003c080004926b020801e080be9f0009fc802607e2c80058192198004a080011b080012503829d002404c414009a2fa9a800120804f81008c4c804e082a45500016880300803f3700cee8800c080044903d4a0802c0536a800226799ec005c7a17b400400800bdd03264c800e0689f000102440b0000602d834000c0801433000dec80981a51a400a6075b7000720800617003edc8012080051707e0d880303a66c8000cab99f0013e080e095003a5c85be08026c3000bb88026d35d9400242026340046081855f000108802608031a9000a0c800a060e580050080195b0034d8804e8bbab4004e41ede0000a081d855000f5480240801ec5001a4c80b40800dc701cadc801a8905a8001208010fd021f04802a0800c6d004790800c058448001e3ca75c001e06b6e0000a6e550c000804bbcc0070,
  0x50c1780014080161b02a6808010080103907e2a0804808566810000f0801808001f3080020908a721003008a6c0002a02edac00ea08001a3131088803c13da6000840806d7b004c6880480800c9d003468801aac7b1c0006531c28000408001e704c8c0804a1ad9dc023a08001012b125881fc080004934b84080186da550006e08016d3000a4c80240800b9307b8548004706bb40012096fc00008619bd00028080597b0005a0803c08003b31d4a9880480800823280d58800286f58401021f48d0002a049ba4009408036bb000aec802a08001bb7be10080180800b3f05d9f0800c080074f0523c88018087a8cf00004880260f65e4003c0800f530970fc8024c2dde4007c045ffc00080820b401800801bf701ad94813008002f901289480b609a718037e0800b9b00d864806c95354c00160a9ed800680804280052080064d0051cc8026019ef80004,
  0x792c400340da55c003c57579c002a0d71f000124acf04002a30823800120803f91022b3c8036099e6070000188284736a8000c004100000160811d8300114c80ba080102505f5e08002097965300001480943b1e0400360d5948004497a2c001f8080005308002a504ba31015a080165507416c8012d475b8004844cf2800d440dd40000c080051108c798806c7c92b0000a080043f004d048092059c48001608023d5015504801208017a5003d08802c4a07b0000a4364040024080058100ffcc80360802d1d0037f88024230760000c43348800300801f0f00379880320800313080040901636d029a079cf00198081fac50003e0804e0807577000a648058060bdc00360c88c800380800b7bac76d880346ab03000a808000c1080010f01b9c1000628a1b400140400b4000408004eb085efc802a0801ad50168f08002049f640082,
  0x5445c000808b741500001c800c0800e17113834805a08002e701484881720807b17005dfc800e080295d001eb8803c080ad45000ee080420800be903d414803add28d80002080065345c0048070080008b09d3bc80444e8a7c0030080f319005624807808014e3023f5c81803870740048073264006009865c000a07ce48000c031e90002a099014d000024803607a610006808025b10012a0805208674b900024c80d2080065501684880260210a400c60846fcf00014080fc080013d06a6488010046ff80038080dbb9000ea8801c5d7980000c03c1c800301f77480044080f743002f808016cfa854002a073200005a080128f10529481f43384ec016e08008bf00b2488144080097700a400801e02a644006a080003d08000b503bf1100140800bfb115508801608308b9000a748008083de350001cc807042a31400124478e8000e98cad4000a080033b005688804a,
  0x80002b080020b19c9910012092aec00960d54000004082bdd7000408801a0800fb505aecc804201ae40006a080031d0148d4801e08039290004b08032080018d2b70b480460bff4000141850d8003008061b5000cb8801007e738003801eb1800342a2640029c1890e801d8080b69b00271881c8033048002c0800779002650800608044a500432480240845b1d00005c80286dfe3c000608004a900564080320803c430027c480220800cf7004518800808039a700347880660815265000134801208008db022b5880300800151010a68801602fcac005c081d4ef00013c80100801223004d1c811c08381b50001ac80b8205b9c00ea08bc08300001880f001c8a800141a50f000420802f4102ed5c805a0825859000088800c082a94d0000a08004d9b01801860d0e8400ae0800dff0182d0823a0803571012b94800e08007090240a0801e0800e6b00bd94801c16ec0c00200c3c04001c,
  0x230108000601d42c007e1f9780001808001a5080025f0164310010100001f3db3f0800e02f95c00305573d40034080259f0056ac801808058ff0002ac800c080d1d50044ac800e080d6c3005e288030b64a58000c08011f50583d08088080000b7270e08026080201b00911c811e31d3b8004e080068500c32483ae08003770c9960809c080240b016b4880440802ce302bc60807e0e4bbc008277a72000560835ab50001548018085a6fb00007c81620800dd30b5d8080280b7ff0000e0800cbb0e7bb4804c07a334003e08002e300b9008030080929900c9a0803605d8d40016080280300a638809c0800e6b000ff080480817e7f000540801405c168008408020b90009d0811808cbe33000060839c08011a1005148802402c1600030094b0000980802605022db0802408022210805488036b597a40036081405d00031080960800dc900c8fc80220800be95f5bc080aa5cdbec00480800f5b0014cc8006,
  0x7f434001a0f6da0000ccd7be8001e080012506f0048046080045d01194080029936d4007001b5ac0056081244f00497080222f580c009c08001e7044cdc8020081e031000f7480280d164c004e080020b66ece8800808003130072288432080217d05deb4800a0801f4b018180803c08003c7004cc880bc138490006c1764f8000c08005291ca020801c0810efb000b28803c08013f90513f0810a0803d2d000b248010401eec0084083d7b70004a4807e0800af11252f880660806d3100b52c800e23e9f0000a01c77c00d8080074b00864c8018193fbc000e091940000408003e50c8ec8803e0812f01000a7c80300800ffd001c3c80520201d80126080040905ac9c80562b01c0000402e54800360810a71000e04806e099e17f00001082269e7e6400da0826ab9000230810608001bb4ff08c80c608001850800241017ef901800818c5b0000d8801e08d4bc000e081131d001d00803c,
  0x1bf04003c08daae900004c80100bf3f400ae080002f15cae0801a0800eed0173148040080628d0005c480540800cf1307c748008080da5f00139c80280347c40086bed2a8026a080023903ac6c80de0857b2900015881e60801bd911687c80280801f990070bc800c29b9d40008066db40052080008908000d301b2a1001a87665c0028080022d09852c803c24c3fc00368dded8006c362d60001e0800c9100972c803024722400b00b287400ae02796800ca08005f300e93480620800665039070817e08003e508008150053ad007a0803aa902a28080160813091000bac809c080139303c8ac8032080002f08001b18d2a990046080762d00083480c208427ff0003f8834e0802ea50aa5dc808a0800259dbe3c88028080082905bea8805a04fd4c005a08073f3000240805c0800c5f003fe880342ea1600012080044900b07c802609aa50018619b2cc014e08028ed007218800c080275f00a2908042062cdc000c,
  0x1d35680012080afab005c34801a4468c00078080089f0065308204080172700b0a880761e12b4012c080321504b9e481c204500002600802dc705cbc0800a08011271f46f4800c080316d002e748002080386500a1b080060804ad5022b6480401853c4000609b98800680801079002ae880640866211000120805497ac28004a62aa1c001623af480014100001f2d51708030080082909f590801008004690927908042080207d04ce24801e080002f09d650800808005770232008048097c1000e402b8c8008a08000830a274c809a118b6001f4082cc0300005881f208003c71305a481962bc9f800720c9a8c002a313d10000e0802bbd00079c809a0361e0001a02058400160800049080004f3ed781001208006df161d6c80324a8598005a01ac540064cc588c001408929810000a48004080db230023c48020081887500022c80940800ae700341480200627a40108,
  0x81c6db0014408006080049d10dc04802608090af0004b8804c08006df7ff110802404c51800303661c8000204eafc002a09dc04b00001080341a908800180801ef70007988074081663f000ad081180803ad50015608146083601100042481f62456e8013e4bae24006e04fab000666818140060a17c5c01e00809a750078ec805a01a0b000240639f800306b1f08000a080fe5f000324803069a3d4000c07dc34000604719000780800aab100b6080240806155000ee8801435c9900030c4435000eeb61174021e0802fdd0089788276081b99b0000a4804c080349d041f4c80540801ad7095bd48014c0f3f4002a02d970005e05109c003802cedc00240875e2d00008c800a080028303dab880d20bd8940008ae50cc00160801a2f0542b88020626f7800100bca78003e0831d650008fc801c0803fcd00eacc807e,
  0x801b830e9758800c19a9c0004008561f50000c0800c09d1e8002c056bf000285f4a80010408093e50021b880d601de1400140800e71584234800408056b101e80480ce080018500b500802a0bc0d4003608006ad0074c08028080002b08e950801a08930cd00008c8022090f41100004880540fdd1000060801cb7025464800e17c8b8001617712c00620d5bc80034080d0bd00177080260db67c0010080078d13f29c8068b79f5c002e0833541000108800e0eecc4003c080479904273c80700816a9f002c4c80300780e4003208001eb0be880817208e5e9b000024800e080539901ef80808a587d5c0280081cf4b00189c80f2347be8006408002bd008940802008000c503c380802e0260ac000e080042d0b93d881260802b310176d4816c196524002a0fb430006c08004d5579e88804805a0d8001a080fef300017c80460805cbd025ff8802c0364100028,
  0x37d40c00069a309800140806c83002c90801e080acaf000254800a0800d551bfd808048033090013a082b57d00087481b60825a0f00007081aa0bf8ac002e1056600006080b23f0005dc8044045d0c0054080173303cfbc802e080092b00d668803202167c00160270d8003c09b640005a08199cf0000b4809020280c004e6d81b000141956c8006a083f28f00039c81220842f0007e0805cc9011df48018080086900b86c800a2ac930002c0815ba50000f8801c08000a70272408018060e10009222c1bc005e0810979000990800e031804000a168c00001e0825c630000fc8006085ba800307fa86800120869a490000b4809608052bb026b38801e0800e7500fb04805a08000e5080013d044fe900664c5e34016e08ad50002c0805071001f488006aebaec009003034c00240800fd9001bc4801e084e9d100015880e808000b3080038b0351d903e0,
  0x806179000c74804268bfe8002208005993eeb3c8018027bc4005c61831c003c0801835024a94809604a2a8006c885b9000ca080860900bdb483b60801d3f1356b08054987ed8002e080f8f90000fc801e27d9b0000805d0a0001c3cacf8000802f2b80064080d6030051f0800c080035900b388800e08002090bc99c806055ff3c005239160800d808007f7642b88814c0320f000b80813ef10000c08044c30098001c9d0f80002a081801100042c8020087777f0000d480046b8c740024086e8c001a08211030000c88082080006b08000a702252502309511cc012a08003f51cea50803e039e2c0072080006d04397080400816900006beaa0c00aa1990f000120802b97001e34804e08001b1018830811808003ad005280805408430eb000228818e0804717000f2c804c024f84002a080048b08e8f080360804ac300fcfc8014080e84001c,
  0x4d5fc01f20800a9931ef70800a080034700998480660800b510e649080840809841005958802c0800b4701b11080180800061080014b02e521001c0800a816779888044080ef9f0007a0801008005bf033d80801805ed10002a74e8fc0080a7b6cc000408002e303ec94810459834c007008c066700008480320814e730008a8806c072530006c080008908005cb020919001c08020fb01fbc0812c08010c1000d68809608008db013f8c812c0823f9300032480d815b844034e0801d69000ac88008080018005408002c50a076080060807d1b000a0c8042093b397000010802208001b101104c8018081e407000d74807a1f83680018438dd8000415a0b0005a0abda4009e5e63c001bc0808617000d888004d755c000140801763001da88048080013308001e700ca59000a080040900909c80200807cf7003b2c800a080119b0016e08020078260003001a48000a608000650a938c800201f8b00040225870004a,
  0x8000df2dde30830659bca4003c07bb1c016204fd28000e5da78400665e35a0001e1222cc019808030ef00934c81500804337036b7480463a3a580024081dc210000c080060800d8100191480081f298c00480801b3b00422c800a08003fd01d10080264b992c00cc080028302d34c800c08013191736ec80100528b4000c4c8a2c003808008cb0e6d2c80a208001c100f0c88102080222102139481ea4f404001be0802231000784801008465e300003c80540800a9f1006d480305504ac0002286708007e0800e5d00157c802801fa04001e0805e130002d08086080202701a33c807601d7a8007a0804db30003a4810eb8c598004e664c6c003408002830781ec803c080ae050066b480c621f90000080802a83000cd080160802239002dfc80260e2e28005e0ac5fc033e0803e410047c080060e0e0c001208006fdb09db0803c03bb480072,
  0x8006df233b5c8020080193100c3ac807e0801ef70050f0801c0804219013cf8803c7278c0007201bb7c00140664ac002408001516c0e2c8004080139f005b44813e08006d301ba08803602820c0006c758d0000e08011a5006614803a33aaa0008008000b308002f50deda10036080a4630004648060080025914f53c8004173364018e29669000940800a7b00313881d4080003508002770984c1008408007b50297488036099676300000c8038081b89300107c80c004f62400341ffc2c005608050fb02ea68808a0b784400360572f8004228690c0016083bc8d000078806808008e1016978801208009250028cc8196087c5af0000a8804a0805383000494801c0801da7006f548008080088300246480220a7718001a080772d000304801e0cab080042a3d42c003c0b7fa63000004801c0ce4fc00620801741002d5080340808ad100a608801a06443c00e2080006708000ad1692f1001e8cdc840042,
  0x2b92000060463bc0036cd3e4800380801a8700351880427774ac00d008024d702166c80240836640426a107c0005c041d88002a46813400948fed940032080090501311880060345340016080006508000ad0e4cf1005c4be158008406d310002e08109630018248044d43284002e179b50001e749cac005a0853d5300018080381568f0004606df74007207302000068afda40014080028700a5dc801e0803ba7000af0801c086c1090000a880420804f7b02421c80e650b688015c0801f390019d080582b8cc0014c085eba9000268806c080016f0275b0804e0800e1d002e84815a080006506078080361acfc4018c08003c751d1ac810a0816579000a78801c29eb3000540800dbd07d8f88008080050b003fe880125e699400280807eb90061148002081fa03001180808208370f700038480303213fc00ae307a40014a,
  0x800ce507b764821c0426bc003a08004ff089910806042c87000081a2d8000ee8bc6bc005c08001cf04794480de04007000c40801ca30035e8804e0801f910011c480ba0800a1347c80881580e4658000c0800989378e3080360800cf11b8fe480040878cfb000024802a087c8b900007880680b1518004608001af165eac803844e2c4000a080080f137ce8805c080051b00395080280831a390001208066080010104dd6c80380478240036080e0050027988004080063d0508b0805c08000490c104881600800acf00d3f8827246582c00e2081102d000630800608004692df38481020edb40003e08001f384353c804802926c004211c750002a08e7ec0046080037703ec10802c11a1b800248b86700030803b70006a3043bc004251493800a80839f430000488050049bc8009049b7e8000a080098f06603c804405d23c01c60d4c400030,
  0x8009350707c4802a080848300bfa0808008027b90046a081bc08023b100150882a408000e5521ca0816808025001083d23c0000813d87000240ceaf8000c08001af01b49080fc074b18004208017f5030dac80244df7f400a60236400030210ba0003205764c0022c6a75800060a60de300000c805c34ed24001c84882c00320806f3d0008388046659f1c005c856bdc00180800359018374800408015170015b4807a028168001e08049730053d4800a08000430d4aa8818084511800ae2fc1fc035c08007450119bc8016080020b12be988008080134f002ed8800408000e90138c0807e08100c100014480a2705300001801f170001213d99400800800737078f8c803053a93400540801d39010d8c801c13877400140728bc000c0ad8ac00100801bd900165c80860800529013f00806005af4000667674c4003c,
  0x6b4778025808054df00081880280803701056d1880305e9c98001a080306701c11480180801c7302428c8010ab9ef4003e2971d8000a08002830800295008f35002c1c3924006c0800b9900461c803c0800ab5223ad4806008105190017cc800404dbbc004e037fc80054080169f000e70801a080079f01d2f480167b4410001a0800c7701a2e480360801835001b10803a2ef6bc003008004d5003b94800e091880005a080067f064d3c80645dfa44001a0801fff00347080ea08263cb0000d481600828b010000fc82420d286801ea0299f401ca08121b1000230800cb9bee8003a0801709006aa4800c081a951000f24802080c9fc000a05d3480062080993d002114800c02c66c00180c0f64f00000480400802d070019ec806204c388009a0802cff0358bc80060ea0d800300800ae5013338800e0995240012116bd80040081cd9b000948809223710c0028,
  0x8014cb0248208024726ed8001e529e64007c62e68c00300800d4f0024e4802a08009776992708032080090705b9548022080059300334880140283600090022ac002880806f1100109080ae0959b400245edcec0046700800000c01c5a800480507d80038082bafb0002a88052080026b0800371008b8d0002501ac0001c08ad63f000018806c080002f080007f1b8eb1002a6c73a400300800a13001914804408004a900ea14837e97f9480010079a28000c04efc0003c08001754215a88008742678002a08077b30003d480580800ae700345c801e01c8780024080079d036630801808011a7028980809008006a109a62080420db084001e0800449005760800288a2ac005208000432adff8c014082625d0000b080066ea13400be08044fb0144a8805a33d494001408039ef0043cc801e019fd000b4080008b42e09880b83dc1280260080510d000c588180,
  0x18258c003055224c003e03389000840251d8009408015110028e0800272f224000a0291480074080003508004a904b321007c08ae4af000018800e082364d0000bc80ac082a19700030c8026080152500bc7880cc0f379004241d146800440800a49157fc080360800b29554c8480ba0800e9b004f60803c3233180004283e60000e080228500082c8042080067f007040809a025d94000611a180000e0800b110483748022080722f000de0806201e17c0016080098501d2b080a24feeac00b40f8dfc002408045f5000b04815210e4e8000a08016db000e04802c21152c002e41c5b000240841f33000198808c0ed4f0011448da7800d006e508004208000a708000e301e15d004401a5e4000c08002ab028c4c804c484d4c00d20808d230002588198082e7800ec064ac0002e58b45c008a08035dd0453f0801e0801f85017bd4801a,
  0x800f7f3ab0b481c20849b7700006080146d9178002407b8b0002ac9d5c40018083452500004480400808ed300ef9480560800599009dc08072043cac000c318ea400720206e0001eabaae400960c97d80046080045d04121480f60800fad001e0081ac080e705005128811e08091ed000f9c80380bfa2c000a6fe7a8003c080035b00cd508068033260000408afee300004880a41168f0000c0820333000d88803c080286100134081080817eff0000b0826808002ab4cb720802c0cd95800040481800002a1a01c0024080038f00f014800a0800281d4b3e080fc0800f6b0b5968819a1356a4022e0ab2480016080127d0026c4803237bd4800c408004b1015a80800208004fd003c14802808059b301cd04802c086cb03000034804e459a8800100879b5f0000488014752350002a080009526f87c800a08002c5421968806626292c015c08000efdc3ee4800c,
  0x2319c40024033d84000c080178d000d84803408009f7036a2c800603844800027a2a240004086759b000174801e0801a2f087090800e01daf400de08011394c385880f4091ebb3000030818c0800a9902d528801e0800fbb02a2c4803243794800707f58b8001208004c7022f7480183c3d740050047f44009408004cf00357c81b62ba9d0012c08020690ea49881ac081e41b000100800a08037c9007bb480023b6938006c03e650000c0800161274c788058296ef8002c046d30004e08008e9006b6c802a080a649000400803c96d978002e08008f500441c805a080891b0005b8805608003d102ffd4806408015c1002afc8198080a87d000954800802cb64001808000976d6e6480540801645209d34806a25ea98002608004a92ce5bc8016c041a0004e0800c41004d4c805a0800617003b708002cf12bc00360802a1d0005e0800647f62c011808130ff0002c48120,
  0x80a373000370801c3a3d28005c08001f7013100800c07b838006604ec1c000a080a061002538800e3d3064001608001bb080024103ad41000808034ff00dc7080a0080083f046350801e0e6c04002008006df16c4848078645b2c00780800e750015a480ae08006f10024c880720800d81092294802201d070025466c338000a08009fd1a83a482460f9768002008080030005088048025ce80072081e76f00133c800a332580003e18e7dc0012080377f00ffe080660800eb95c07ec816c080041900a11c8060080774b006a2c80080319cc006003fbbc007608002a108003cb007ec10008079f90004e0a159c001e080020b006d288010081f09d0006d88024080011501bb70805a083e8c00e499c7140174c433bc0044d37f54000608f1580040080007f0800641037cc9003806a55800286e2158003c0800a930063c080380800293080032900b9f104440800577347698810e,
  0x829983000110806408003a9057438800c07b6900036080169f02cf64801e0800b2d043de88014080031d080059300b48100400803f0d008100800212745c0036091a30006a08055d900cccc801408034af006b24801c0800aa9090bc4812e132700002e080009d08000b502ad15006c021f5400ec0818a91000b9c848c0802e8501be84823e08001150558608006080081500c12c80180821d150008dc805a0802b6903dd708030080281f014550801e10cf5c00120802c390008d080020800b8d117704805e084176500021080080f93e0003c093591f000038800c08055b7000710801c0bba28003e08801f500007c802404040c003c2ba6ec001e567f20003a051564001a08065f30002988040097698006e2b3ffc00ac0800d7925029c828209edc000300800ae5b44560806c030af8047a0800305080038f015a15000e05a368002e62577c001a01bf5800280ad3b8000e02350c0006,
  0x80135d00102880120539bc002808005cb04e4bc801e9db0480020080b249002708803a104c9400321c4350005818b94000900aaca0001201d0c400082f373400e808d721500003c80f2080b6ed002518802e084abab00005480023547d8000c483c40005809f15000780709e002280dd250014091ae90004e3899ec003a0801cf90150c080200800e8f017c00800c224258008a0801b41001b4480b80802a5f0014ac8062267f20001008000bf077280803c080189b08560880c0080008908001af0d8019007220a4d4002c0875a0f0000a48040080085f4857b480fc04f38c008c1810fc001208015c503af188006080d3fd00253c80728e3808004e0269bc050e036a500060080149f001b308002080214f001ad4802e08001f300e0d0801e081a7af0021e480b6071408000c276ef00042083addd0000ec807208004456f9b98803c,
  0x82413100064c802e08005b3096780806608022670062c48012081150002608140210015c4801008129e50013bc8056024c9800365437fc00100802cb70189fc801e080002b0add9080c253227401d40803b8906ccbc804221920000340800cbb1de458800c0800281005e80802a08000fb013b54803c08003a1161184806e0810f19004cd88064080061fcfb970812208140fb0007c481d2080c9d9000d98815208092d5008bfc80ae14f58800161eb48400260809f430009708042080048b00520480100801bf70223a480c20844f1500008880640246c00054085b0cd0000a8806e157bdc00101c5a74001419decc000a080112d04ce60801e080118300350480248f8a9400120800aab029c88803c88a1c0001a0d987c0084081b02500148c803c08019fd003854805e080157d0023d080d2057aec051878637c00067792d0000a080364f04ff5c801e081370b002d6080560f40c400de,
  0xc3f6c00120808bd9000eb8802413adf0001401ea180042279c34004e08005ad0096b88186080240b003844802a2daf1800222535540042080166d0ba0c0801e03eafc00422850000062080127d030ca48022054078020669cecc02820217e80024404aa0005e26ce5c001a08010b1000e9080280314a000603c6d20001e266a0c00622dc5e0006a51e2a4004208007c300e0b8806e08002dd059d7c80280801b25070b9c8024737cc400180803ee70006fc819a08022a30125f08030080130d0278b0805208041f300039c800e020590005208002572e99ec80c62b18e0003808010a300ca90801201d02c00b20814fe70009d880540828189000a808026081de510001ac8070d57284005421defc037a3fa1780016080061702ae7c807808001a362046c802a3baa98000695997c000208004b100b24880ae,
  0x2e7a800123abe8400720802aeb000f1080240819f030002a88084087da7900004080460800f53015a748096080006d0a861881b608024bb02934c814a0800a930434b88068080b0510039e8810c080065b0469e0817a21429c002c0823a670006ec80180800c07001ad4804808136bd0001f480340824709000ad480506697240010044a540038bac4fc0012081be53000778802e08001cd01392c801a023998003a0801b4015008006530031bc80a40564c40096021f40002e7135ec0066080a1fb003f48803208010f304fcf4805e05f268004a49795401260800223056b1880280770b800020803f7d003b2c80e4081eb230006bc8016027db0017c08006ad27f48881bc0808e63013660805a0813589000554802e080128f016f508006080006d14e704806208017c9002600806a0851a2b0000cc809018914400140b2aa4007008001c902bb9c800c08001910bebe480140809e87000e848214,
  0x801b31007af480060424500054089ec80024080e94b0003c08030256e60005c08006b900e998804805b0d8001e08000c708000ef0b92350064150c6c018c6ad07c022808002a10d5f0c826014629400e2093438002608020470008248016080020b01d6d080083da02000280807d39002550802683e3fc001e0806f7d0007a880120b3564000a02f01000387e0b60006c71d7a800300800df3002198801604910400260803d0d0524908084139bc8001c08029d50035708012023e2c001a080ae4f0006c8801e080059900dc34801008005c908006bb003e95000c88401c006e042d78017808002f9080042d007cc903ba080422301452c801248e40000d20800757004a4c801e080011500db608018080392f0092108038080079f4f0d808018081af170019308022080174100f15c802a08004c700a1b8802651433c001801a74c00482401fc004c01a16c003e,
  0x80005305e4e880960800347016a9480447d2c3400061c7c4800400b1df8001a08032f9000c74802e0c3078002c08247a3000a30805e080009d08002c501b7a5066c08054a900852c800608114c5002a90802a08003cb00d32c807a08013c302c668803015fc98002a089d4c000c03de44002208004bd007db8806611a774000808b3db300001c801e08115f1001b40801812ff50000c08a2f8003a08172e700018c80780801669000a5c800808008db522fec8064080293f02169c809608040f70057308002081ea5700016c807e02d6b00018063ee0003a11b8cc001412145c000c080f4750015dc800a364b18004408184c7001a90809006047000c408001850186788206080003d0701a480fc0806689000a648072267b80010e08004bd07cbac80540800bcf0614e4802203886800206dbd7800100833557000438806c032340000208002510444bc801c21687c0024,
  0x802ba301c7f4808608014e305fc2080f40720a800f2197804000a05784000360800427008cf480361397e8000c08002c501d9d0801e081e5bf00026480f80828b8f00065c80760800b5100f9d8801408035510604f0801e03efbc000430f9840050080085f0866748004083b3f900006c801e0524e800186dd7a800120837d810000b480542db3340062454eb800487424680042083e1a900026c801c0803463044d9c8060080017b00acec8030080008b03006c806e02c720002415acb801e00278c8039c023ba00016080099b1135d480aa08185ff0001a080582e8ff0000c080015b095568803c01d760007e080018d01647c802a080048b00cbd0802408003f1095fb88020080336b002fa880460db98400800814a4f00010c800c0887ff10000dc8016080103f005fe8805c0842f7d00010080780800bb70061708010180510000c08005512fa52880120800a9f008034801e,
  0x261090001a08004bd0efb0c8066120e30001cc40ea8001a02192c00d60987cd5000018805407c05000440605180082575454003e0311a80016080215f0132b4803808000890f71fc801e1aea5001a80813823000de08006081385f0039e48044080004307212480100450b400cc08026d50025a4807eb388d8015e1186c403240d219c007008046c7004b3c80625a6250003c163e280036030374000a7832e8002a051114004a025c90001e0800d1f01fb8c800608000e9014228800409ec40004a026efc004e02c6f0000a0800653c90d74807808053ab00585c802a125658000c08036cd00072080420800269080030100639d002a08091db00022880300800425063858806c0800dab2255d0801408018350043d88052b8b8ac004e080406d0004688056468a24002804d6dc00540a5c54004a0ad2300322,
  0x1f3d4001208142b5002508800c0d86600030095100025a0800b1501cfe480520800a3d047e08808c080690d0011508022080020b08006c50070d5003c0800c6101578c8084085f21f00003c8018794724006208005a70389a8808e0815869000534800e0802a13070520807c08028df0009a88096083032f000144806e08003350a5ee081de0800e590033cc8084a9460400620801b7f00fb18803008332d5000278802a174904001c08042b5001d64802ab580d800b608044090023248058080032903b93480f8080392500097c810608078fb0030c080080807b55003170800c080024b12009880367c90b4005a0802ccf0951988040b9cfe8003c917b8000140808d5b00108880420804b650007dc800a0800e2f0060c080303b166000920769340042795de800886330a8011c080b6a5002410817a0800d873205c4811e080020905bec0801a0560bc004608000b5030a8080ce0915b5f000014809a08005952dacb08030,
  0x459c08003608639d300012482280801669002d1c809a08b14370000188038048c28022e08006bb217d2c80123fdbf80058080298f05d2888006080509f0054e480180806a8d005cf48038080096b01addc803070ae94005202ef980012362574002626b1c8000a080c27d0095c4808008011d1001d6c80b85ec32c008a081d7bb0013b08066083dbf10000848002143d800004091c999000048802a5d0714003c08001370800595016405002c02b45400a631ec78008c080043f8316708034080f7bb001758804808007ed006e888216080148d00510c801ea17450002a080041b011904800208001eb018b18804e3e123c00220803127000b88803037eca80224084591d000050801e0e6adc006661344803540205000004086c86f00004880144e8ad0000434fde800200bdb48000408007550361808006250434005692a478000c1cb550000a,
  0x8000a3072c4c8046080eec900015080de085049100003c808a0801a4d060fc0830c024bb80014080160f0011008040148f80003e0bc42c002e0801ec700aed88108082216b0005e88042080279b00300c80020803d790088d080240809e81000bf8803624318400e81ed38c00e408004b19a75bc801e084c5850000d8802694918400480800dc7085424800c5de68c00060597680022048024002c080276b003e3c801e20d430000c42a5680054245230002856f520001ab97404049c131dfc00dea31478007404c1b00028082fd4f000540802c0f2428000a1abac400d40c57bc00128350e8006ace594400481ab13400140dd7d4002894839c0008221f9c00062f4970001e0801979007564805e1741f8000201f2d4001c2873c40006080052f0059d08074145bb800a8,
  0x8008519bf774803608005a705008080ac1251d8002c0800d870e825082da08039b300180c804a080137b00170880480800d1311b3b88078080d2fb003278807c0880837000030806e080016112148c803c08018670143148100080374f002364802008015b50081648012080038b031bc8800a134214000e347d98003c90a37000a604877401080cd194005a0808ec7008be0803639573c001e0e2cc8003605961c00440a8c6401c00802c2f019ac48368080050b2f88ac805403d444000608252f7000a00804822ab90000a09933c00b60801ddb159f70801e7545c4007c080051b00f6e48006080065b00489080540e3748002c3b221000103915300014046a68002208004cf02a9e48038687e0c002aac1f2000c04d5f60014850a870000c0806d31001cf8801e0afd64000c0818757000d8c801a048ad0003608013690035b48054,
  0x80470500cf3c808609818004a82af570006208006f70023fc806c0801cb5001964803a08009fd11c820801e0800cbb18d374801a080b69b00079080720802ec10009bc80640638f4003608003470d5528800614f784002405651400b436884400120814473000b88802608000d30525bc803a0801a2f002e98807e08000e3027d8c80143050bc00040831e6d0001ec8018080bf39002e8c800c0511ec00260806079001228808e08048590043d4803208000e916a8e8802408008f994e6708018d11740000683037400b208007bb58bff083800a169f50000108004060228002ac4e8ac0012073890009008006ad01809080b4080a9930092e8809c0801933044a9081fe01dab4000c0890a450000b48032095d5800369ffd7c0006080ca25000320803408028f704eb28800809e908000a08003b3080059900a6a5007a080229f0098208006080e2ff00025480602431f4006a080166908a480804a,
  0x803d37000ab080b6094308300002c801208000c5080021d01f0a1001208224b9000104800a2ecae8001808a9d590000488032080149f2d1a8c801e2d0328002208039eb000abc800c8d7d7c00361fab50005094d5f0002433a1a8004e0285ec008e0806cf5002df0805a08000b308002ab017ebd000c0800b5d00444c804e0308b8001e01f464002601fd00002a0ee71405d6080013300c700801c0800827006a38803003d15800203c96880048a36558004c0ab900004a885344007e08001c103c05080044fae080060081196f0005288012081f0f3000234800e02fd0800dc08002c5007e308042080c575001794800c200e2c001859c49c0006078bb8002a0800065028f74801e080bd6b002808803c085b54900009080080800e2704934080368e2ee4001208001a50800989008b910034cf2d18009c080562f0002d0804e08001bb0560348066080986f0047b8804e,
  0x86b640004011fac0006c07a958007e08049e70066548060726a5c000e0805c2f001f3080281044c0000c6331980026713da400160800025080015b0b7b11005a943554001e08007573843c0802a080201109189c801401a3840028a328f400601fb384004a08011d10203e083ea0851ec500012480120817add001d98800a1e027c004808005c9137bd4803c080065300324c81f4080150b0015c48108020a34005a1f0ca00034080011b080052902e8d900200801cb70017f8800a0809cd90010bc803c0806db100036c80329a4de8001c03e850003c12ec88003c0815af10001e080080906700064122088007808e3b990000488038038ae8000a0504cc001a12b7e000400802a6d00de6080bc125c0800101ca08800180952ba3000018803cd5d6e00254023968024408035e7001dd08098033b8001e408001d32ed59880e4,
  0x87610001c115788001208004b1004cec804808018852548ec804e080686b0018488020a0bab800ea449f0c01da08000c19c3d00803608008db0055cc801e0590f80010088f38001a08915ad00002c80460801fa50022f880061b123c004804ee3400bc08006652d314c804e14ad78006a08e1827000054820c0ee9ac02261f0a70003c0d5288002c080727100bbc0806a0802737006384803c0800097027504800223177000900800dd50e2910807602c67c004808001af00bf4c80c6080c8290013988026087899500017c801608003a1027c30803008001911aadb08014088d5c9000028803a080e3c900278480060c2988009c50d3900002181864004e08004497ac15080ca3c30e4000813b3ac001608004270b4ba080140441e8011a0800eb905f9e4805a059030009c0a241802580800b7b0118788036080228502362480100801979006054806e,
  0x38254023230000036565f8806202a94c003402978400bc02beec0066035ea800360894865000044802208003970e434880741d30f0001008004e1012570800208075e5000e4480100da79c00060245a00008ad49d0004e0881b6300008c803c08006834e613c803a36a398005408006d32027a0800c082b0db000be880f808ece6f000038805a295474008a081cbd900041080220800a6f0058bc8122160478017a0802aeb002e84810e0820761000088800a080002b07140c801a08007cf00e9f0802a782e7c014a08016c30439188102085a98f000034800a080f88d0009308050080122904f270802234626c000c0419040060080560b00038480080875457000184803608039410011c8806a081d945000c54800ca38cfc001e735a50001e081948f001f2c800c4e22ec035079becc003402190c0152c952700094a95a6800020804d590031c4802a,
  0x501d803ec0be3d0012408017232a7d2880422d1a0400442829640010ab69fc0038c3c224001610d3a0005008000e52cd740800a6a0a64001403649c002eb79c1800c8cf2108002208bd78d0000848024080149f01500c804206c198005008001610707f8803a080f1750002f480d20800bcf007770806e5c45b40006173fc800220800f1746557c80023fc620000612b68c00180397f4004c01ff2c0066080385f00be808134270b78006c04c1c001e408046df00b088816a2552140072080c221006ac08006080015b01577c80040802d4305fde48042bf58480008080042d0b0228803a080044905eb3c800e04d21800361e3e54002208318c50005b880081e5488008a07b524000ccbe6fc004608027c10a113080200800e8f02e4b081f6bdf3b4005a0351f001bc270618006e,
  0x800d3f00b40c80060f8ac0035614c0d400180897fc100010c802213dfa0000808003d708003f500df7100ae0d52fc004008000a3080025101b45d0020775114007cc70b84010803b6f400380806da50012f4807e08002e708390080120800f951857ac801608000c5044f70805007c6f000160800bfb001d3480d208001af014ac0806c080002909a3f8801408003fd009740800a0580d40008080061f0176148016027c9000a4031ec8007e0800347476b34803002d644009c1994ec00d0080058f009cfc83bcadb424006a0433980014080042700ad00807653add4003c025bcc00ce08046c903a400807058d5e0002c0800067484bc88046096b64002607ead0002405fe28000a080c0b30014ac802a0882c0002c845d38001e94e59c01d4080b22d007cf480c6a123b800284072980002283114000c080975b00101c8022,
  0x8091c90091bc802420e194004a0823e2d0001c0807c080018d1435c8803604c4940020089cb1d0000c4800408031ed000684809811911c00580800199080024b00c47500920a1772d000010822e038314003a01dc40004e081b67d00123c806e0818451001208800612ac840022080bd67005388803668805c0006056880000c100001dd5aae8801808649cd0000a880420800fd301296c8014080084100c92c80a803373c00460800209774e70806e080006d08001bb103c9502d4080016f00afd481524001c800906a56880010080d60f006a68804e08036050004d48032135488025e080980b001dbc805e2ac69000180eec20000c031818001a0806443001504800454c174004e085032100003080081000035431a20808e0b7f54003808034d3000574802e080346900d308802c0809f910080e0811e1e3144005a08045610012f080740800aa900d9a880220800209011c34800e08012cd01ce28802e,
  0x3689f8002e7b3ffc001872d61400d40283ac01ea04ffb0002a08895af0000548012080ec1b0005288032080396b003764802a0802b31000d6080300800cb90170c0807c3c31f8002c0fb1100070080098f55a7308032027fec00fc1da3ec009c089e09900001c800a0802a89000a38801e0800137080033d034cd5001e3000003beb970c042085774f00027c803c0b19e4004a0815b23000220801026274000120800773133a4c806c06da4c008460aa1c00380552dc018c0800a31043b2c82883af544003007e874001c08025f901070480380a04d4009a08029d700ba48804a08004cf00433480160240780012080003d686964808a080c457000c308084080db8f002088808a8023d400180931f8d00000c801a2030f00070c02f70000808043e1000500801c08058a302824881b8080d5590019b8806608029ab03ec9c8070085a6400060821e6f000a208042,
  0x656388002408000590800133492c3100b40380b800de9b8f8c034405e28c00340800c5f6497f48054ca8204001a0801fa5000be0803408134b70001f8800c08001b7080023901122100140801a6b0061b88030080040f7d6908803008018eb0060b8800c080079f00dd60802a0809fa30001dc82a40808353000dd480aa11a4900028084de5d0001e080301807800074075f9800100f967800440801df91758b0800a0801b2f02c16c800296b4c80040be6b78005a7bc9cc00140804b3b0048a4800a08000e3080017b04b2e900120801a03003fb48056080170904d6a8818c0847869000080836c08127d30000c8801c0800d4f4ea350809c10000831e82f8801402b8d00028080640002c0800a7b23bb88813802a878000c0800827003560801008012310534c080780800161080910800203d7fc00040802f7d008d8480240804c4b00201c8030080ef71002ff4805c0800b9b0071fc800a08001e7080035f00e011003c10000115a71e88080,
  0x33c180032080130700220c803c0800de70022348016433fb0000e080007103a3e4801808027370bb4d4802a08007b5001e10801202de8c004e08004bd004f10809601d4ac007c04a094001e52d0d0010e08033ad00b04c80680808e730003bc8006b3b0e800880d6e4800022d059c00c60b9ca800522a285c002a080008308000bf4e2a61011c08000ad13862883420820975000cd4822e212528001604a3ac0002082987f0001e8812c0800679536c00801008000a705b0e080185da3b0001e091d1c0074120e6c0012080021d0a277880040802f290605a08006080018d089a9c800c080cb35000834800e08000c73782e0804c10b918000c177990000601edec004852146c003690b2c8008c27adf000d602316c0048064014002027f1f4007e11bce80052a6d4fc000c0a626c000807ca9c009a,
  0x7e67800480802f8302a198801e71a9e4004e0800ae574b5c0803c084d9570001088006080ce2100075c800808001c95fcd74804e213770001c08016330035b8800c05f64000780810f51003750802a50b3d401ac08dfc5b00006482b2080fbe900014082345cae0800400800d5531375880503d4198001008190c10000d880d86f952800180800f4315a0c88006073adc00680800b65087d0480060410f0000a83c4e400480800359016a7c805008093a7009cc4804e06e230002808010f10067208018b281500012080022d0581648026080002b0800283166c01003008f687b00002080340800b5d00e9e8800c08000fb0800133028da1008a8640fc0084026f6400ce0c705800ba0f5f2c003a0800a6300a680822e057ef4039008023ef00948c802ad09d70006e0fd67c002808000e508003d701fdf5001208071db003420801208036cd001914805c080013902c5dc8030a21f840016,
  0x8090af0005cc805e0800dc7027ea08048391a70000e0c2ea71000004801e0802267061cb880e4535b500088080035f674460801a02d044001208062d7000418811408f8f6300002084fc080055702a888801a080195b024734800408032170244bc80080ca5b3b000004803c16f6cc003a0800b653b0b5080080803373000560800408010a31b5ad8803c08013c3000ba0806c42b05800540805b4b006660801e1d108400500800955028f34804e2bd5280042b6f81c0024021134001201c268000635df5c002e77ba10007ebd234c002a5990400012080014b1713e4801e022ce00026035cbc006408025bd000984800e05f9f0001208006ad582dac80460800f4f003c008032080599f01a5cc80480c217c0114089e9a700002c82aa08009fdb2557081ac08021f511031880ae05061400280806f8501abec807a02ace800300805ddd01427880842e7ef00004,
  0x626b8047608013df1848c4800a0800a7b0226f8801e08080650002c480860b7c10000a2cf2bc00020430a8000c08001af08001cf0f8ea100100803a2701a880800e13c2f400280800ceb014afc806603cfa8003808200630002a8803ccffee00054080833f0018c8800402c37000361bb9dc002a081437b000db08038080134f04b280802a7bbd04000c080030100803c803c,
]

theorem S0 : RSFrame.seg 52999938000000 52999938998032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400114514404154554555514455154500105514515514555555514515555515145555555555545555555555555555555555555555555554555545155555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999937991808 0x0 D0 9332 = true := by decide +kernel

theorem F : RSFrame.finOK 52999938000000 52999939000000 52999938998032 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400114514404154554555514455154500105514515514555555514515555515145555555555545555555555555555555555555555555554555545155555555555555555555515555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999938 * 1000000 ≤ n → n < 52999939 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999938000000 52999937991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999938 <= b) (hhi : b < 52999939) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999938 52999939 RSData.cov b hb hlo hhi
