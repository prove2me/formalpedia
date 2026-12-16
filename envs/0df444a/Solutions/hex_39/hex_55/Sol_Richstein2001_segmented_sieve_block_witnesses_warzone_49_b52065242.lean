-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065242
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:10.170808+00:00
-- url     : https://prove2.me/submissions/004efa10-5003-4166-909f-e9d9dd8b4cfd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065242. Every even n in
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
  0x11b804004e0800d3d064cf08004334cc8003008002b3280cf8800e1f86c4006008010f30010f4801e08000430800551065451002ab97c340028cac464003803ded40090080363b034aec8024093d6c003c0800a75001c4c800a09a47ab000018804a3adce4058e0890a7b0000b88042074eb40018080122900137c800ad52430001a0800101080020b00f605006ccfe53400044f40c4003c081aebd0000fc8012080003b08000670902410054068c58024c0800199036a80804201bbf4000e080009503226080480805189000670804008003770bed10802c08feb8001e2d8c240028080004912684c80240d2024006843b554001008009eb003774802c08006b92d2974801c080009d4c4fdc80023b2820001008103e10045008032080015b2282548034031e0c004a0816d170000e0800602e41400400800ed512af14806831d7dc000622d308007808030a3060d189628,
  0x63f738000c228090000e2b5b6c00821115d0006e0800a7b009d0c8124080097700d94480ea08cc88001e0f4b84001a7f7f3801540820315000b40806c0801a6b0019088072080080f3a4394833608077710192788092082085d0010cc800c0817d71000364803c153dfc000c45d754001801e454008208013d903d5a88002081247500080c8016082a4c100013881400801529024db88084080a23100092082e808005d5007f90805208194890006cc800c13980c0026c668080016080591b000f24806c030804004401e254007008013af13ef84803e08001cf01dfe0800acafadc00bc2ddda400700b97fc01920801d87036a5083ce09f3dc0010080553900365480241885bc002076b05c001e136c70003a0813c690001a48186080380500c7b0826a080dc0d00231c801a3a583800300860341000158800608285f70000a48040080229107b3e48008,
  0x2cfc8801b808010af001ac880be0458ac049e081191b000f00803c08000c70f7a58801e080453100e2a480e008076b701585c8060080a993000c448022291168004e18ad7c00383886e40016604d70007a8baddc001e0804f2d00392080160a3f49d00000c801282fd10003808000df042020800a509b2c00020822e5b0005c8806408001391add80802c0b915800400807faf0015788048080025100b0b880440801247004570802a0a29a4010e0812e23001ea0810e14eb64004e06d348044408009234803a0820808003d70ba9f081ca085c86100005c80040d39ec00020921b00024080e34d000898806c08e69b30000108034021f48006608e5091000024800c2dc09c0006080003b7154588008080614b0139a880460eb554005a08068c5007608802c0800a3d187690805a08cd5e900007480281c164c000801e5b4008e28a6a000a20d96bc008a,
  0x1a60ec003660e1f8006a06e75400c008009f70024548026076058000c0291d0001c0812931000108802008010e7003368801c08007e1ce2a40800208014b700790480160800ed5092df0800617fcc4002c080033700515c80300800679006c5c809a081ab81000198808c08000e3014e00832401a9f8042a1eb94c00500821e9300119c801e080247d05a818806a1ad09c0032766010017409c6253000008801008004cf2c33b8804812ff4800a2080cfcd0028bc803e025228000408011ab01aaf080200800fa1018d30800a0800b3f01460480081b6ff4002e219b10006c08012971890d880307880e8007803c7f8008a01b00c00363a3668003208e8e3d000034806c08000c136eee4802820225400120803e3300bc88803c087086b00006080240835c390000a8808a40fdf40060082554d0002dc80ba0801a9308d0308014234c38002e0856b2700003c8012,
  0x218cf0001208016b50653bc80060807b5f004160807c082aa2d0005b8801a08031c700199480180388940012696c200064a133580002862fc4000c0f7f6400183332140004080110b007c2c804e0480a8004a18a48c0024089cec00641ed5fc002a080ded700033082e40231c803fa080133703c3fc80e6080045d004358815c0801727002110801e9d6054001e08999d3000038802a0886d2f00008c802a080036d00e230804802f0c0002e10a8ec003c0801cc900102c800e0800e7132fd108072034fb4001008007cf0045e4806008017330a6734801e08003b9059d30802c3b52e8001c08001a50431408042086917500015c8002189688009a0855f070000548006080007f9be038801203d3d4007225707000a231757402b808001250f5ba486245e3ca40038063d3c00181d5d9c001001be6400069e9778004a,
  0xa321c001008003a1005514801208035410014d0802a0800f95148764800e080028112fe2080120800223048974806c100f7c02280807a4b006eec80e80800fa71e492c807e0866fc7000078807208040f9053dfc800e0476c800220805e8b00081c838a180000b08000b321da710014080052f04a488803c08025cf0008308010080fa21001bf08068735ee000161c4724003c080005919fb54813808012c101056c806c08017b3191cac81920dcdd0005c2798980096080058f1e9bec806c0829569000194808a73fb400070076260009e08000ad2160ec80fc054b44000c0802921000a54800608000255d4fa8804e080269f00310c8060080ed110011fc80720805afb00b1b880ca080bd6b00279c826a0839aaf000120800e086b0fb000044804e01f3d80004080a5d30007208078553bf000062768ac0014097d9c0034631164009608125b9000a08833608244f10002dc81621a6988024608092a1002094800e,
  0x8006cd317ebc8014b6e2c4009c0aa744000c080399502cdac8016081b677000c9080540a4238008c08003fd00e390804c080244106ee98804e8dca7405240805c09000584819e143768009c080006d080041907c4810040080004952d400803e08006df1e3adc800a0800b57437af0803c0800fd30060a88042c97f5c010208005d10051f0802a081723d0003fc80021dd4e800e40813e7d0019f0800a0814495000924801402e694003a0800cb9002220800c08014d50217c8803c08001c91db0508050503110001e9b7d640048161efc0052081f000026cd1ee400b208031b100a05080789a2ae0043808569650000f0838c08004c71e9008829e080013308001eb011cdd000208131cb0001188012080098907474c800a080025f0be7a0800e0237c4001208002a5054920804832c630000c01d368002208112c0002025c10003a024c54004808514c000e081d2430009d0801e,
  0xb7e7c002c080029305c2548034089154d0000b480500818a87000b5480120811a5f000b30802a0800935063d94807203de88003a02520c003861715c000a0833cc7000120800208005090f8b4c80642b122c000e08011a700240880280806fd7008bf8804462492001cc08000610800233025099007a608f5c001213d1b00058151440002a04409400320800a490c16b880660800abd02b9dc8018080118103db34800c098188500001480465d2a780084d465e0006c23962800d2055adc008008002ab2398cc818c08025cd0881cc83a20800083030c688024080b8bd001f40801c054cd8001e0800f4f0023ac811405a78c006008000c19a851c80800802c81000ca48040095f58300000c80265c8028003c0800c0b001360809044860000d60a056c012c0811333003d1480140802fb300077c80103df50c003608023ad00292880869a4dec000a0809287007f38802a,
  0x80e9ef000148800608003290089e4804e041ce000a2591fdc001c0636240020080015d9f25cc8018024b2c006a0802b33001860807a3e34a400d008025cf0b8e0c800c0810b890034ec80fc4cfd6400360800305166710803201abb40042080bb4b002338803c080009704d4508042080349d006cd480362f2b800024080018d08007d3009d590096091ca25000014801208001f3009d8880d808279a10001d8800608007ed02a29c80c6082562d00016080f409821890000188092133fb4004208019cf0fa010803c083030d0006388010080251300160880120873c270000848018caf35c00080841b9100008c802a0801609077fc0802808017a500aa1081c80890ec3000120818208014d501b13c80a6080002508000972436f144a00800329080033b028e710028080101f22020080ce583cac0028086343f00003c80841d31e4001e0800d2d0065708024087e07f0000a8800e13d62c000a048b2800026d8a9c0076a28538002a,
  0x8003d70420a480704975bc00420800815003918800e080038b076fe48012080cfb3007238800c08131dd00101080100c55b000320c71bc0028657e640014c5a0f4002a03d7c00058080185500ec708060220f5002d611e73401e80804e8b0007c4810608030fb0007088284029ec0000a278874002408000430800281036a75009e023048002a08008bf00323c801e0894bfd000028801c04e7e0000c52ec4800020833ecb00049480420b69c0002a55f294001c0802add071cf48024080088308a1a480b00a2a5e5000014805a080003d13c5b8800a0801f4900a014803201ee60002a08028bb0025f4802e0800125191bb0806808003cb6fd3a081420805aa900e73c817608013bb007130826e0815f3d0000b48162080549d0032708216028e6c01320838f0f0000c080086032f000240710180060080292301de28800a0802b69070b5480064ecf78003002c77800b0,
  0x9d578002a1a124c003659bbd801341ac15000780801d87028a808030080205f15b120800c080c29f003d78804211880400240801ad70064e4801cb255640002087585d000100801208001cd03985c801c0883ec00144c08c4003a0817063002628823a0800d1f1f2cfc801404997c005403c02c003008003ad004d44808e0800565003a6880e408009fd01f68081dab6007c03d20800bb906544880380203980018211b98002e080115900303c801e08007c9308850805689f9240054080152b0cc364807206c698000c080013d02bd608018054770001e054cec0010086b5c001402f1740012053858000608942df000074802208008330123488020042f280010080236b010f6881e8081d75f000d1881ae08a748f000024805a08012370999d8801e0814f9500027c802007745c004608058d50004b080140800a390130d8800c13cd500012,
  0x8d82000060801cf9014ef4801e0801d890122d8803c080bd35007f6080b4081fc1f000268807e080079f00ad248378023af4005806b6ac04ee08001bb013a008094158ad8000c2de1c0006c080b4dd00034880ea088190d000114801e285738001a0801697001b1c8004080070902a2f4801a0800e711fec588048138b080006080214900073c802e08000df05cd90803808036af03ac0080160800a6336c6cc80440801b6b00eaec801e08e6fab0000508018cd83200022409d4c000c0838b6f0002948050080033503bd948004080291100105c80720375d800840801cf3015450817a08007ed0d953c851e40edc001ea08b50c001a9191080006080dc930001f4801e1ed570000c0e5b980024082a6ad0000b0801005301000a8030420008414fd78003c906f600032221914004008019b5000c0c8018080035905199c802608005cb0080c0803406f2b80060,
  0x232580028080006b08000b317f4a9001e080a44d004ac481620838ec9000138801a0802f27000d34802a0834ce1000490800a080022d72c9e4806208002a1016a08806c08001850930a08016080a9d900029480a208005c90109b080d4080035903d35880a801b938006446cd70005627eaa4047a080017f01265080180801edd0057a0801028d4c0000608366dd0000b4805a08000a35ca30080020927ce500001c800c05112400a80850b0d00004c806404c44c0006d8e7c0005c0801541072c68821408016f726e4a08012395bd40018080008908001c90fcad50060027a740032080a57700048882bc022fb000620809da900f1dc80280800833003894800602adb0006810f70002f208b05c00921dc3c8002e08000c709201c802608006d90488308012080229101408c808e0966e5b00003080b408016e5002658800608007cf036ce4800c080010db8d544801e0800a7f6d1f28804e47fe4400200802c590030ac8066,
  0x523c8000c08326050001808038080085136ccb080221051ec011405ba640132083c7d90000c0809e080ebd5000bbc80640867b401e60279f0000c08006a1122c588002b339d4004808001d37f93dc801802e1ec031608023d500538880c07cf4e8000e080049d00ac7c8058093149d00000c80260979f0001808017bf01cbe080300619c00066100a9c00b4080d6a500173c801001bd140008080486d0048f480280804393012d44800c03044400204fb04c005a080006d0800251026f81009403d51800c0115ed8030299b6cc00240840b7700004c809c0425fc004e08003ad03a5688046080037304f19480b401d49c002404aba400600833a7300006c821c08001510e751c815e080087101f8e880b80801ab9094ed88056080ea6d0005548082080015d0577f8806208004250738bc801203c1400012066cac003c0814e0d000dc480dcb28ccc0002,
  0x8003710b7eac806c0805093012ffc80a41acc84005a55565000a02c757001641ed048010c08012792dfb70814a08000ef13bd2c802a0227b8006e055ab4006c0800e71003064801608000b501f60880aa08003f578e7f480e40813d33002e3c834e08cef000242b1d5800040800061080015103948100141995e800909320f80052b268e4000c08006f102d15c807e080be27002b80800c0800a990165a880440802c57000520806461b648001a088a4910000d4815008009fd0858f481560813e9100036882a60800b653f898c80040802f45007bb4801a9e0a7000221f3e54001e05e7d00024263bf8001e24c9e40044060d840216080e7dd000788803a174b34024e3a04f800160803e8700303c80206d954c00ee0800c73053400807a08009252f64dc801c080078d003abc803c080ede3001aac8114bc010c00200800a970036ec819e02b2e80010,
  0xebe38000408001f7008d6080188d4ad0003608004cf450e948074080045d019e348130061d040012061d28005a080013303b484801251ec400096080043f2a74dc83ae08009f701f9c8808c052b200012080a7bf0046fc80341d00c4003c11ae7c0002578a0800100676f8003608000ef40484480aa080020b02d0e8802a080259703a67c805a34a4700130309ab000740800de70e622880ee08001f7092a9c823080500400885bc68c000c04e53400800460cc0016080d393002418802c01c3000010459660003202dd0c017a080574d016d9880820811bf10005c480380800bb700f254801045522c008c0802329003bec8442b705e8006c0800b2d273d808054080089b56c838803e030a54001c080028308bc5c804208002b3080038f00ba610018081b9dd000090803e2c4d84001008005991af7848002089ef000244cd0180022,
  0x8000e9427548800c112e00001e02a63c00060609d8018008019b50076388092080064d00925c805a080010f02e060800a1a7bdc000c0806f8500bd24804eb1da88000c065400008c3519e80004031b600006080085300c954804408006551186c4801609d620000208086d100047c801e7162a0003408000b30d60c8800e0b65c4010e1301c000de0440d400eeb06a78012808055b701b2188018d8fc68006408000350c7fe08068081c80b00061085a0080050900c3d080a208004c12fdd3c800408039950078548018080260500069c80480800abd0269348012080f22700012080080804ecd0007d080160c1eb4001408023d50007048010d070ac00e6133070003c126d48000a0a76e2f00000c80c0026034002a083190300033080740800e4b00ba5880520802cb700056480304c6efc008643fe88031e081695b0005b4813e08005d1b04ac0800c,
  0x1714d000d202385400a005967c000c06351c000609a4e8007a0804d27019cf480a602bc3801fa080da7d000b84818c0800b23631d0c8028767514003006339c005c408d3c00f0080015b1ed5ac817a08020c3001000804002fe800020080107b0284c080100806f6100582080360801e1300ed248006080783d017b38800209016f900005c80f6a98cc800288e0d8800540800b570152408014206ba8001e0800b3f00248c803030b63c039c092bee700003481fecf46e8007e08112ed0001f4808e08024a101c8f08024b932f8003c0803d0000e02242c001c0800821014154809608010a312e670803c08000c108f4a88048770d780008080320906a5b8803c0821bff0006e0803a15cf6c001e0800f9500651083381be3c0001c081e769000078805a08027730008ac802c0801c8b00085480460800119080033501e8d100420828d09000294804a09ba6802e0,
  0x1ec87c01e2080062f01168082201385400090080013900b520825e0800125083bec80380821f0d000124805e0826a790001f8800c142260001e10b864006e11faf80012138064000c080094d1181a4805401aaac0060080037701bf94801608182c900013880302b5048002a0808b9100081c80120790e0000808134ff00067080a208008e9094bec806c080775f00febc804808006534848ec808a087082b00007081ec0809041001dd881fc0800b510165c080e008000ad01520082442a205800125d89640002030490006408005fb0028688030080134f15f798806e080694300175c80120f24e8008208000710e8ee4808c2efa4400100801723002934806008014bd0e3e2c800e3edfb000062184dc000408005db08006a1004e6d01162b0a50018c111f6801ae0361d4017408018b900873c800e0807d3b0007488040b05968005008002e70d0108802a082119d0005b4802a,
  0x895a0d00004880ae091d04000e08014bd18dd2080121c8ff4009408001d30090e4802a136c800032314b9c00400808225005574803c12d3bc0008137b5400300807c31005014806cdc0e1400640803a6300a11c800c25c34400021dacf80058080366b04e7c8807a080060700254c803c0807ef7002ec48024080ba0d0077e480520835b1b0000f081b20808851000d9c851a0807e2f00106880900aa5f800441bd250002416f4c800ac0800edb0519f0800201a594004e057cb0009635d34c00761ad468005c08003f500a46080463c0564000c080036d0ceab48006082fa3b0001b0801e22512c00b0080031301018c805440afd4000c0800bdd5924b48018bc2594001e071978006408002bd005ee080300800d0100120080c88e4ff002646b7a58001029fbf8000c0800d0f03c570807808003290bf58080140801145099b78800a,
  0x4b1834002208084910005d0803e69b6840028080033d00c474826c7c3a74024c01f3ac007608009499f1de880080811117001468800601d6bc004c08045f7013704801404897c00160625e00002080006706be4c805eb4cf60007805af3002dc0803ba70010688002080076d00dc54800c04bb8c005802a81c00300801aa70115bc800ec085d00030080139305ab50806a98cd2400fc242c64004e379b1803de30867c00206310dc01bc08a2cc004c08016d30010a48026118c9000240814ca70001e880122ba9cc0006080071f005b88800c49bb0000165dc8dc00120802969033bd0804a03d54c006c08011d1003784806608003fd00c9588252080e01d0044e480d208002d701a750800408b81a100001880421badac00060800655003798800634605c015608034ff01326082b206798c0254319e7c011e,
  0x72bc002760801f850008a480d8072bb401ce0201280034080215b0007208104080009d01e3c8806423dbd0002408a4e13000078800816f5980042081605b0000ac800a0260a00038080280d0019f080340a27080240080158f11c0b880fc071610000c0800b4701be8880c60816bd3000294806c06a4ac000208003a1184390803c085fac1000028801cd739a0002008020690519a0804808010510078708006081193900091c807c080993b000d448026082989d00014081440ebfd800e408007ed005110816035e230009e083693d0000a480701249d402a20240b00180b2cc1000de0801b3b0e25c480100804111000384800c13b4d400125adbd800445867b000460812739000174800c207eac00549b22cc02e408008dd43b45480541195fc0022080277f00729080620d5c640040080003b080040f0d8c9d01a40804df90069fc804a12e270001e,
  0x30a3007240803b71000ac8808c0842b29000050803401ba98000c069db0000e083c91900019c802a0808563000640800c080c04700069880160800dc90a8ef4801229e7b8008cc8b2400030080052f0042e08018080299b01b3d0800a0377dc001e0a3e600042100008b35172c80120837b670000a8803e0800511008c3c8016080070900fab080502162f0001c0801607005c58802014bd48001c1881c00044080059f00ad68801001f4b8005a085cb490002c48018043e2400200800d3d026a3480220387900024715638004a05630c00b2725550033e01bf4c02080802263000b4c80bc08013492b6d44823808065ff0003e4800c25d9c400180b10840054080107902eecc801804f314002a080130d0e38f8800e1c4fb40034080025f017cdc806201f24000fa07266c000e08009490022708084c3500800180808a350015c8809c,
  0xa4c25c00024186b8003a09cc84004a080016100f8b082623b28fc016208094c3002448800e04b59c00e408007550238848030aa82f40016080808f001ba880269120a4001e083a29d000490802808000c5034b60804a24272c00be0b6d90000c1039080074080328d0005f08016989f9400080800bcf00305c8028080003d16902c800208008bf23068080b20284c400548cc25c0056027cb8038408007e101c840830a08c043d000054801e0804729000390802408014751e2358807204044c01040fefbc000408001f3016cd48084080155f29970c803c2445540012080094f09c69080fc2f6838001e0832071000084800e07c0c000522e1e2c00082347ac00344eb484002613fbb800048a1d700060081f0a30000908014a70188004208000ef788d94804208002e3038ea080663946b4003c1e6b5c0186,
  0x3fb9c00160808777001008802a1adc3c0068672274005e03c67801fa08051a100778c81da0913a0006a135054005c040d6c00d013b1ec00660804eb30252d88120080122900b7a880029897340012080398b0539c0800417ab5800140801f0d00ab7080ee08010913206f480f2080062f02d53080dc08c37a50000188020057538001c079320001a080d94f000f34818a08042d300094880120895440014080788b0003348004080009d080016102327500607a27f40044082d20500013c80820b395801381954380078080004309eef8809808103db00033881f603993c00061a6a30004a0d34a400ba08059ff00a618801e080107315e5dc8298080038b00426c81d66616700012081afa5000a9480125a57f8001608002590ce5ec8002082c94100021880240801c4f02ac108070080244102b7d0807e0800067042354805a1c6140009c0800599752bf88006,
  0x800ed15c20b0801e080e25b00021c85340801505004dc480600800a630b5a1c805425c41c008413896c00320819b790000988012080150b004ae480120800d7909a790804008005ad86fcd0800608000bf080038f05feed00120800cc706e9a080021a6d8c00720800151080025702381900420b8c7c004e082f6270000688018033f08000608029d7000fec80ca080062f02929880080815ae10001288016080026b48b19c80020bf19800340c636000440809a1b007dd8801e3ecf0c005a0a26ef5000008801c457d1000ae04dba400560800af101ea78804608016550cdc4480d408002a1080040f0166dd00d808040bd00a0fc81f60b87b804400800f6b0018b881561223fc000a170b38006c0802f45005580802c080077900233880300387e800180252e8001c08008f50083a0807808000e308001190623d100a8413ca000083fd6100028122c40003849fd50002e080059500387c802a7d2f200026,
  0x6d2b2400120d6b400064080025900c7f8802a2b593c002403096c001408064f9017c8c803a0797400024035e38002c89e4200006080422300173c804e446258001008002650fa4588024080f679001230800608010c9022ac4803608080db0005e88108080033b0204d8802408006d9006b40807808001c90ed270802c0569d8000c0801499081560801c0800805035c58803e4afb3c00120805f3b013af8801e0800e751a0c9c80f439099c04860800029057fa880c60800e6b24da6482be08107cb000870806c0800059080015b126f19008c8277a00042082644d000224800649a2f0000408001a301309880443d9ac00010138a200050080785900020080600800989001dc0800408000a3017478803eb2ef9400907f181c00120802d89000568809c08007370031408006080062b33ebac807e0ac73800220808821007b9c802c03deec00c427d62c003c08017330680ac83c6,
  0x80980900048c8056086b5cf0000808042087579d000104800408003b9161d6c80320b543000881f6f8000143ef6480016a5426c00140802f4d002ccc80940800d3f006b9480e0bccbc4005411e35405e008b26c00120be23000860387c4002e08001c907a7d8803e08013f90060c48184080cfd100030c803e447d28004e182c5c005e14b0b0003c08000a3080085901d95900140490f000100802b970a3a7080205226100046125544001e1c7e68005c0800c9502ebb0801c08214e50001f880120350ac002a03d560006e04b4dc009c071e9c000603c680001008003a1007260802c080125f3115a880468b562400060386d0000e08001670d354c8028080051b008c7c8008080a15300095c80f00802027042bd4802ac6974000d80800a6702701082263dfaf4011c05b44400d008587290001d480803913f40504,
  0x1c88b00030456fd000546b279800300809787001dd8801c405750002c0856d890000688102080a86d000154802208000d30425708306080023b068c6483da044ad00006094f0c001c030384000c049c14002c08011a707abe4801c0800dff14be9c802aa093b00008426700003c02ba3800700813caf00013880fe080513500262480160f078000201ea7c0004c085748d0000d8807808015170be428804a05902c0030d8575c000a08000e3174210803208063410008d4800a0c5c880044021dd0007e32007400d208001b701651080f60802c0f00067c801612bec8004e080080f01dd6c8014080478902aa1c802808009eb140ba480a801f53c00140802f0b0027f481a8080048b0a4a848102080554f000d98815cd0e06000b623ad340232082b0e1000390805a0802eeb0033b4807e083898d000060800202e2d4000aba1788004e,
  0x86427900010480160800e6b0033f0802620fe7c008a08009ad00d15080b80806d61004980850c08007373fd4f88220080d217005e68807a15613401240802add00816c80143a0b3400162000003c76088802608009439bf4a480520ce5380026080072700613c801c08003c70ce9dc80440800283006ba4801e02362000541cabb8000a01dc4c0048095ea4000e08009770026d88048021278000a08006a308648480021941b0000617bc9400163e32f8003e022e8c004e9d7600004608004cf08007f700477d032a08066890023a0821607539c000e080023300dca8804c045b40001e080063d3988a480421dda80002073d6c0003408020ef006a38804208095f900b1e4815c080c6f10001ec80320801025002768802a85316c00300800fa144633c8006524198004e01da340034080239500ad7c805021cf74002891abbc000e6fdd38000c,
  0x370e0002608024dd000c4c803008044170009c4808e080089f0a9908800608089d100b30480c807fba400043e25b40050080ab7300395c804208012c111fc50818a98a9fc001409d3fc0028080660700e544805c084b8dd00041c804e080f17b00095080462967e400205f59b400940800061080065503c09d0026032b9000b808098b9000cc080fe5023c400104af7e400080bd5cc002a08654010001c0800a08004070079d480120802a8b009258804204641c002a080786d0004b0804ed1e34405ba08012b91bef60803008b121b000040802a080626500577480fa9824280132081cc970010a4806e0621880084030650000c0801b310063b8801008001cf0800727009499005412beb0001201dd24003e10000a34bfd108012080534b000724803c080be8d0029bc807008003ad1dadd4806c081306d00096c81140801eef01344c800e0815b0b0018c8801e3a477c00281760dc0008,
  0x2e6bd40166144bd0000e0805bb1000344801208046270065908054220d1800360442cc0138080438b00277482bc6cc4ec008608008ddacdcd8803c01a0500018c1e2c0007008012712f4360801e570c9c005446e834003808013f3021aac83cc080035b503774806a23b1a0001e080395b02c0ac801822f71c00120805b2501f590804e0800f6b2f1f248084daf5d401342021e400040800df300f2f480a208004cd0190f880120800ffd01f7c48318173484000e22cf78001047e5d8000e080042d003af48006080004906010080300800f254bfe20806a08004eb202944801403e8f4002a0807d3f0019f0800c0802605001c78801e08148a9001894805a080010108001d315cf69023808004d511faa88422d2ca64001809476c001c080025903b394c02001dad4003434ef8400180805921021c54802c08028030d1bf480644f6494001a0800af117c3008010,
  0x747a14001830a7c401460800185080052f011001001e0802c590005e4800408004c102184c803c0800e950054cc810a083bb8b00017080600800755079f90804608004271572b480fe08007130e6828807e0801f4b00076c801c725a84003c08002ef07b324801407ef64008e080006108000b31146a9005c080095f0089c0804c080ecf30001c8800e05aac40010080440b004c1480069aeae0005a08008ef001c74800e08008bd009130801ed41b5c002e0cd99800120940140300418674040e026d780180095388002a096b8e900000c801a0802e0100c85080b87b7ec0001a34e7840046080010f00f000807a3a427c00060806737001700802a080da59001cac809673348000129873ac002a081102d0002088022d63194002c030f74001808b2ed900002c8030080dac90015a4803a7d27b80002080189d012854805408051a3009e54803c08005fb175d8c801208006170534a08012,
  0x4f554000204e81800b8080856f001308802608022750006ec81720802fcf0023e8800c08009f50085e0800e1c724c0022025a40002a080047f00876c80080803c5303e17480580800cb925d67c8206038f2000c4080037102bd288312080014b013e0c807a08003a9157100805208007c300599480060dbc90004aa6a9ec0006061b70005e196e840270080bf93000204800e082c6c5000ad880a043f8d8001a032c5c006408018eb0eebe4801a080512500abc8809608000d30111a480303e6b840076080005905c670806e083a0a900026c8004c3e0dc009e028ed0001c19ffc8001208006b9022e24800c03ba9c000c080179b0290648026081702d0002f8806c08942710000408034184f98000802790801260801e7102ca6480ba09f4d8019c080031d089df0800c08043eb02d67880b63d11bc00a6080009d98490084ee029f74001008004fd09000c8024,
  0x80021d00c6d4800c776eb4001608002f9006d80800e43e64c005a0800115028330804002151000120800047671cf4800c0ab4d400200809883001fb4802208058f9018b7080740891b5f000038829e0807a1500cd5c834208024a1103f688186226e0c002c088475d0000a48042081a34b0005e08028242910009c080927d0044b8800829f36800a02818c8006c080055101d5b0800e0ece84001008048190387fc80020418d0003c8a34b800060803991001d54801e08074b9002ed0806425957801b00800f07005208804408d9c9900008080168df48c0014161b4c0030080477d001c4c8048080e027001a5480400800907001a94806208263e1000508801e5401f4065a080be75004e588024025fc000d608000531ac7fc805c0ba2fc003c01e974003a0d7e50002c0802afb013a0880640800f31002130804237182c00480800463032604802c080062301a3cc8004,
  0x37dd20003c05dc5801900800095204ac881b0083648b0000488030080bfdd0073f8800c0827c790002108008089cfdf00002080a2179e1c04c21227b8005223fde4001a080022d03020080b2080034704bdec800208037030572d88048080279d04f0288006080849500090480700a968c004e0801d09000a80800c080010d046398800201c7fc000a91cb300012080bfe30001a4802a0800133026058800635121c005c0e900c017a080958f003aa0826808002e30218d08036080b0470028d4802039ec0c00166d58280008080052f013fd8801c99d230000c0f9678000c080011500fc00800622032c007e025de80006080028302dce480b6080016f2e8e80801e0bcc2c01d808000293abec480141c0454001016d604002a402438007808003df041508801aa68f4400ca0804f090003c080c80800a63008390823e10d2bc000801bf040030,
  0x803ab7000474800c02373c001401ad8c000c03dae4001e08004090fa7c0805826b05001dc0835e6f00006880cc78b3c000580802d4d003ed0801808416510002a0801a01e17c00160801337013800813408019c7040358801608000e581ee5c802a0800e870254888014080083f0035908154080015102b938804e080095f24dadc800c080035f080058f008d9d0062050e70002e01f16400180801a3f03590480240826b2b000084806608000971dc31081949e7fe8003c080349700a9908270096eed5000010802a296864003401ce9c00200800293c9b6bc80460800107b38de8803008dfd8700004880203d638800221eb184003c6110040078080130d0093b4801e1fede0000c080b0cf000ca880261314dc00c408003d704f0a4803c780a2c00061e78f0000c083169900049880380801fb509dc288082095acc002a080545f008f70800c0462480060080002508001af940c69002c,
  0x8054f7007944803c08026cb004bcc803601ce18002c0808c6f0003108160080326f000cf0808c54cf38008808012b50250f8807205f61c000e0804a7d00081883600c1a1800c4097da003060a3044001a0902e050000208082543dd400180804603000c9c80023204f800602d4808001608006490030cc802408001d308002ab01341d0038175f2400120381a0003a10c6740036d46400001e08007f700acd48086080a59d0020988054090bb0003008002e308003e50063110016080002b08000b30e58b5007a025e700018080268300bc60802a0809cc100cb0c830008002a100a82c81bc08f18c0010082bed300042c802c080277f000a94805208054c500208880362a94a4030e081da4d000cd081560805bd50030a4808e01eeb800300804133000fa8809c080a83b00015080420802ed300ec1c803012204c001204e1380026311bb4000a031a58001e080c115000ccc800c,
  0x800233020f1c814a08097eb001680829c08002b3011f68804208231cd00037c80f008000832156cc8094a9b774002408007730761f48006140aa80044080023b026360802e08087f700636c8002052580001e082665f0004248018080700f00127c80100803701003a5c8008793e4c004010b2dc00266dc5b8005802f7180042019d1c003009a41c100000c8008370c6c005a080387100a3c0804605ace402060817581000548811803817800181705f800f2080010702f714803008006fb03a81c803008012d1026a5c80dc04f43401a608002ef00d5e0825e080112d003344802a086c7f30000508022082bccf000324801e0837f000e004a9f0000a7dd7440006080011900ec70804e0807fc900057c808402f55c006e0800acf256330802e706d040050080580f0048bc807008023bf042abc8098019ef4006a08085090002d080a8080fc650003008086080694f012c048034,
  0x800c9500e9c080be20bb9c003007bdd400060800745007e78802408007d3005eb080cc4257a800360802b3300093c802c08035d507042480d00805383003ad480900803e63001ddc80540854743000054802006834400dc0800241009bdc800267445000580800503158a6081260249540078080032986f9dc801a080ed8b002030804094e8d00006080001d08007e10b20d50014080160f0028dc80b4081c2c001e08006c5008a988054028d500018080001f080009d116b0140d832927000220805bf300975c800ea8d55000122b43b400d004e864028a21ed98027a080042555536c81fa022550002407379800420800f4f001694808a080015d04e730800c41c5a80022084b0fb00018c8014087150d0000448010082b5490000b4807208006fd00b5c880120816f9300090c80440d15c4001854f7dc0022019ab80038262c480112081794b0001ec83208af5740160,
  0x80042d006b4c801216f428001401bd100156cb626c006408069c50030b4800608002e708949080324cbd3c003a08001010800259025369002a080016100d14c80bc2b1884002e0800727272c1080d2080149f0fe2bc80500b3dac001e0800c2f00c550801208149db001b5c804c0800b5d05376c803c12ef64000e080003508004b1138c21004607d5d40014021104058ed1659002bc085232b0000a880360e1984003608014990c0c0080260801619000f8c800408009356ad124800608006d9032fa0802018a520000671090c000608003f50169e88076081a8f700045c8012c54c48006e0802dd304c9b4807848b8f401a40c4874002a72b830005206d3d400240801ca3001cd4801246e6c0005c0801999043eb8802a0801ead00564480d20802b130099b081fc0800095080010f01c18901e2080348100a04c802a112300001c080070906382880060365f40038080067f03af9c8006,
  0x800eb1107f3480482d2cac006008001a30a56b481dc080296506a924816208023ef033c5881a408024670f47808022baf90c01ce0800115080013d01b7e1017c08021af0038a8801023485800541ef060018c08c79010000788014080030100a82080546be598004c0bdf60000208ae54d00005c80f6b7bf90000a08013df02742c800208008294c443880280b56f8002a9dfe0c0056b8e89800fa0bd35402d002670c0048c0824400446f091c00163d8ab0008c07db1800480800e870021b880120800e8f0011bc8034b605a400f0080b30300bf4c802008057af0004f4803a0814f45000eb8807408bddd3000080801e0462ac0006cc84e800240800871002d50802218500400320a2fb2b000008802408008bd02a80080183ba410005e08009e30016ec800608007555bfb78803872eb88018a34188c04fa2159b0005a2489740010,
  0x80006708000a3093c61402001a2a000d208094970015448096098e59f00001080c0080acab0030d081260828ccf00025c809a075c90008007e6d0008a080028102a824802808011451e8064807e0353d00080b0525001b6382a0c01a4094e3db00001482c4080010d011f8c80100d6944001e3641b8001e081d0030018e480240800fbb1383b4800c025a64006e0800a5700bf6080121d8bd400340805f6500615c805c079814009408031b1022a7c802418ec9400360bb98000840b3d4800960803aa500048c8018085906300006c800c08025e1001f2c802c01bee4003a0871de9000138803e0804289006364808208203570001f8808c01d7a0004623bb2400620801877000a10803a200ea4002008612eb00010c80780819c810004b4800c0801afb0a5724801c080187d0a2b648002100006d653cd8803c0243a00064d474f800320453a400045d45b4000c,
  0x802615027bf0801e3d13b40012080ad3f000470800c01d678008e2e6c440092a09048002e0f6f9c0074020314002208013af015ed080428aca8c010802af3c006e061280003c546f88007c080028108008bf006f3102e8344ac001aa669894000210c958000aa64ab40014966824001e08009774a0150801c40fae8011408001e7080030501737100140803d910161c8805a04c204009c080123701b724818a080475100397880320800dfd44c7dc80307ae084003a080032b6186908078080468d0003c08090081215d0035a080a40800119080026b026dc90022080015d00a47c806e02bfa8013e080202709955c829802b02c01ac0800e1751dcfc8060080036d038f5c80b826d63c002a08c80750000908074480f5800044832400006080044f063894801202e290003c0b50c8001808d8aa30000188060082fc5d0001f88074bb66400010,
  0x259ec0000e470164001e080e1ad0017d8801c080003d08003b3067c5101620809efb00122480086cc05c0048080db43000754801c08029ab006174806e415d6800840ae95003e204067400020800da3719648802259c064001208535190001808020cc16c0001201d8ac008ea0ec0001ac14f60802e24e913400fc080c77300286c804608002dd0eefe080081cf61000340808dc5010d5880660bbd04001402edcc002808013d9287dcc8030080043f0205a4803c08001b1078e1c8026c88480000408001cf015198803c08000172a1500801a08613e700006480120834d65000068805e0806fe3001254804409df6c00840ec88401c209de79300000880c008006831789e881b40800223012b10833811528001da08068c50003f480e2080048107d388801a0803e0f000d0c8022080ae67000210800608140750000b48030043eb4003208dc8dd00004080220d773c0026,
  0x801349001fb8801c08002a503cc9080360859ec001e092f58009e09211db000014800a096bb80012050844006008022e50405b4872608000e305263880900800e2109cfd8800c08011f50020d0801408018e501727880a8080003d08001853820b94022172fec000808005cb00a564801c13326c003608009eb001b00806e15734c001e1b2e7800841bf8e000060800551335644801e0805e7500b97880280804dc9031b78806e080aa6b0019b480ac9b05ec00140806c67000764802a08cbcc90000888018080089b0d36d8802a163b7c00ac081a0fb0000cc80501d68dc002451f7b4003608adbe500008880580ee9f8004e080260b0050f48014161a040034080004308003470358a5003e20f81000280800c9102d6c0827e0804dd700260c810c11f43c00f68e32c000b4029a480008059ab800160801d211603a480440810f40030080319f020cec802a0f34a00010,
  0x2965c8001809721800020830f8b0008d4803c172a8c000408086a500126c80122812e000260e6f8c0036453428022c19c35005a20800f4f0098cc8030080055d00661c819e0461500010024f90006c09581df00001880020879edf00008c800409953470000248026083da0004608008a5075b1c8020ac4f3c0024080184d003cdc80360bdca0000a7d6f6400444045f4001008038a7000f5480360805e0d0012d880420800a61012ce4801808000c108000fb029afd0026062d68005e09f258f00000c801a10000475762788082049c8c01040800de5014f8c83422dcfb8007812e8b802f40802c6909dc60803a08000c1041ea4803808010c90014cc80040819e8900057c80960853d25000108806046c12800060801b9d013074805a08368ed00016880480800061029f58801a080f46300069480040802e0301b2dc806e3e97e0005aa9db5401924845280060,
  0x80094d09edc880780804f19012c58807e08092bf00052483540801b3b0109b480408fbd340018081219300444c800c900f9c002a08001a55adb788060080006508005a7033c19000e86f0540016097200010e080422f026ab480903c72b4005003edac0016080363700a2a88026023e1c00220bf3e8000c0801025544a10803202c1740064081cb73001164809008b884000e025c48000c01ead000101b16b00054086d75f000108802608002932c05048006c810b0004208000bf39661c8042080017b08004c7022e9900720800ce55c165c87260803c17001328813608001d300a134805408017f30ca704800e5388f8001e067144002e08002ab09a170805a08012410091d4807e080025fcf2400803808013bb006ef08018cd15600028095e76d000030808008008e14130b08030084391b0000508064081c30d0009d88054cdf5c00030029be0001454eac800d208008f9ceabfc808e,
  0xe9c3400a83cbe1400300804fc01b27e63d0006c080019100bf688054da2670004c08000a763553882c00800b9b02765880120ccc1c0076132e2800082a56d800100846f4300004880f6080007106165c80122d44b800660801e170008ac80080801b23005f9c8024080179b0030f4807e05e3a80028080004f95b758804e080106900264c80660db8d0000e0398ec010808009858d17e4803414dd2c0032223238003408059750003f080201ec13000b8033c000038080116300ab5080d81bfda002f80609f0019e027abc00e40801d9500342c8096cbba4000c8080017b00bf30803014e790000c0809bb1002d08802810c6680020082e2730006f880e40803c6500322080240800ad909afb880102b61880194080018d009bb0807e0309d4006a639c00003c080032900b8388018b1cf4800300abca80320,
  0x847cd70000a080940843ced0004988006228114004453980400421548a0002e49523400243b7a2c017c025e7c0004080b93b006a5c80260361d0002a080003b080033d058f4d005e08068ed0029a081800800269068ca080ec062428002881a638001a0800469007dbc80100800cf708a624802c865604015408272750002c4800808005cf402e0c803c03715c00a8080003b08001fd0f9a4d0012168bf80082081d2970000e4802a08034af001ef08012080163d21f30c8582171c78000208001f3008534805a089f47b000050802a08009f50019f48006836ab000041c40880014080016f22dae0806a52a7cc005608e93ad0000208018080d393000170804837cc60009a0801a3f00d98c801e0cc210008004c0f000300a3cf002927f7c6400020808cad000b1880306f32f8005e1963d4003020eb6c001408d9d83000014805a0f8cf00016,
  0x8650b700002c801008279f500024c80180b010c01381401b400ba08003d14eca508050080ac6100811080300807bef00f0d081c608000b303c414804e08003a9012b8880f219834401e00987d401d20806857005b208038a49830001807ccc0000c0800119012c28801c9ea270001a238bf4004615f510000e080ef95001f24803c05fb24001e0802ccf0274608186080bc3b000674807c080015b0296ac803c0e376c00aa08092ab002ff0814a4690ac004e083f2330000a080ac01a9b800380af1385000008803403c0f0014c08035c303c06880c65e96c4003001ea4c004c08046d50057cc801a08016330150e080041070280018080269b003678803614bfbc017a080029500dae8811c08e29b10000108178080058147022080180800185030db0801e080038b01311c805a080008907920080620800dfd002d4c800a08027e3008e688006084147f0000e4807e0872c430000608380,
  0x80078d013860803808001e701577080640800859001ab88012b8281c0006080ce51001d288012082970500015c80aa02a4c0004e0801c8d00eac4807c0800841005e5c80da080138709bbe8831c0800aed294fc08048083e5750000f080080765e0001e0801f3906da448006152708003c10c7e000b80668100240080309105f67080c808001b152aae080b2082354f000e1c81a40802afb00078c8002081742f0000b080420800fef151c9c8036080214f000d40800608003e50093448016056f58000208000fb02f2fc803a08027ef0c8670802a0808d37000594800e0b042000f4d05e28003e080059f04219c8046765e10003008015c5156090802609fca4006c33d84c001808844ff00002c840c080015b080018d00b155006808002a108008230057f5004c0800be9001614800c191acc0048749964007e1057f80024235ad000f6c9165c002603e75800c083eac8001e0838c090002bc800c,
  0x80010f44fc3480260801f9d0288f8802e081ea390001d48020080010d08001df03e60d0034080441700051c8006091c68003c53c22001bc0803cbf04bf488002022e7401a46d6b1401c0080085300ba3c804e03f840000808023dd002bf0802201aa8400020803f410013e88054083ad470001c0804816d5f000b831bcc0001a28d2dc008a0331e8003607447400d00fd05c024e0800eef015b308040080064103b19080bc04428800a60597e4000e08016cf00c19081421c2d4400300800dab00e0dc801a08007cf006938802297caf4000c0807d1d0024fc8060260d5400de100000d08000612ba40101be080a0f10003c4818c1111fc003c123fc400180800a7b02f4448108080094300be34804c1c29b4030e0800fd1170c0080840a2d969000008803a02a3b4002a080035f0a56f08006216534001a080010707e0d0800408011c3244a58800e0800fa13d468c8016,
  0x45a44015203f278000a080010f1668cc812208004cd01d38080040800c5b2290c8804216c59c001222a2b000c80801d23000ac08004080a387000fd8812e765f7401960d98f0000c08ac4801dc97f820013c08000b308001d3200da901a0052378000c0801fbb0d1b9080160804f75028c74801e080059f00bef88044080015d023f20801c08013ed0027d8803c029c700078083305f000780800e08018f51c6994809c080028700878c8004080d343000c84801898d3e4001e534798002038204800a008001eb00f16880500800061bd7478804e02bef4002808008f5024d44804a08024410009e8812a080330700df5c8186c66df800f8081ce8b0005088054086a1e30000e0800a0747b4000801bc4c00703233c4001459f7c40016080e357007278813a0912f400824fdcd0020c080007f04c4a882045131d000be63435c00560803229010178800a,
  0x802a97012150809e02014c005808019b114337c802a0838ba500027080060800bfb139e54811a02da500066080014bc7289480b0080bc45000f74801e080189b001fe8809a080052900d8b4802a089e945000060805a080026901ce9c802408005db8b6a6481040800623002f6c805a1314380022043fd4000630c078001e08000890c132c803c0887e390000b4802a08001af7d8d1084da0801dc5015c3c806e080037700cec08040080136d133d4080020800425080069d006dc500189336c400422c0e480054022fa000540800355068cf880280800b47002268800613c38c003608010b1433ad080d408005950975b881440811de50037c081020805afd000404811a01eae800040800b5d02cb808054080793f0057d88012080120d046f14802a0802e85000c60804208044bf0009cc806655d2500030080215b13c050811c0be9b801c263499c014aab74e000100812653000fc08002148c3c00820800db7002f5880de,
  0x8260ad00101080780938c3b00002080340809cbf005898800c08001fd01056080060872c050000248054070b9c0038086c18b000194800a10d838005a080040704d3c480060b5038001e4eff54009e12f130023a457d1401480801319001734817608002d764684081900800f0d01f920810a022a2400b23f81780024080665b00ca208042080122905ca6c80484f3b6c000c01f674004201c6b00030d77150011008009f727335080a8080856f003b208024080160f00de98802418f0100028046500006c080020b0274088042080003508002bd07ff8d00180806a3d00eafc805a11de400056493a8c021020bbbc001208000490aa7d0800ccd3cd8006608022e1003434853a08a414f000088809608032ed00103c80300260840016027cc0003208034d3000bb480280802fa500582c8006080049d00ba0080960801aad0e1ef4802a57fa8000020800eed0065bc8016,
  0x8000670800101087dc1005408053db011d8880180800b990080c8801e09311d300001c80341b0abc00120802e0307e2a0801e08015bb08556c8036080032b05ca7884260800ae5001a4c826a0815df7000f18801a1b8edc001001d8d4000e10d5280004080041b00972080920803ad501d60c801e0ea2000054355268003a08052eb004d1c80e03de7ac02d4080063d5e39d48002177b68000c0800199023260802408018c7009dd880226e6364003e0806ffd0007e88004021510003e051e8c00841353c4004208004b100f7d8804c080328d0065d0805408019450012a8800c0813a570000f0800e1800d4014442f03400780fa4fc045c0810ba900014c809c91369c00520c5478003008001b10235c8800e046d2c0040163554003c085bb4005a028620001801b0f000122c559c002640f00000420807eb9002ce48010110a6c0026,
  0x8008bd005260802e080161b08a87c800c043b540074081568b000c7c80d6555918001a08016cf0e7a0c80223898e0034a08133010040cc80ba0806e150002f8808a080be5b00289480d61f51c80014080c27b008f9081480800b89952c20803c08001190435a880b60855615000044806608040f700be30802e020b5c005001fbbc001e2d9b780058080e45500010880f60803497004764800e455fc0000608003cb18f1e4803a080009703fe40800608054c50004a4800e08098bf002c7880a848519800b2080332b021954804a080087100a5108460760770003c08004a3004a2880d404c5b0009677e5c40046d065a800060800b3f0d5f84803e0800a8b08801080060800af34aacd48024078aac00720a9a3cb00000880b409413000100800a7f001710800e082b9a900014c80360805a11004bb880060802f09006c14807e6ba0a000460801565001854805008029e300b29480ae0a3348000c,
  0x80017f0ede7c80080802605030e8480f4080003d08005cf053245005008008cb16bb8480ee02bae800500800e8f4dd6b8808e08003b90800455009f3d003e01ae7000760804fff01950c80120800a490b9640810208002814364ac803203cb780084081ec73000190803c081494b001748803c13286000124317ac002208223c300097880f8080036d08003c70133a9003001bed800100857b630000a88030233f28012c080092541c31080600807c8100027080842de8f8004a080118301a7bc81c8d1340402820294200076080158f06525c8018982f44000e033e98007c080007f16a61081b60800059080007102c4fd00080803d91000c048010080637101ad54801a080047f013ba080c008028bb010120802808002dd0614108042146a0c001a0800b93020348801c01c320009208011270019c4805407235c00480800bcf0510748076045dc8004808071c3000c7880a85d7f680044080021d0d61508090080006b08002ef03f2910078,
  0x24dbc0038b017b400120801a17141d58803a0800eb9003804816a08018d1057bb08210048e9002a6080f4df0008bc805e0800119293688802001af4800786578a800ba08014cb0018c48034056ed4000c08057b500ed9c80062e42f8000c080001d080003b22bd814002087c6f10000ac80b408000df054914803008076b7001c24800a080b52d0004e0804e0805945001b6c80080c13fc004c083c1670001ec804e080006d0800101ab5c41003008003a90187e080c80d151001c008002330077708138080065b016da0828e1894740060080353b03bd6c80d408306c10009f4802e0800049080005918300100c2083f85300013c80fa0803b23041bf880420858b4004a0802f4b015f5080100801d63001470800e49957400580b5a04000e0804dcf000aa8817a0808d5b00041c802a676d600018092073d000010800c085878d00011880a0cd0578009606ac5c034a53f3c8000633001c009605f4a00052,
  0x80084113108c8076080555b0120a880185a7548004408001e7385540803c0806fe9015ce8806698906c03e8077e14000208007db8b07a8803a0800977b99c1c815c0800239080026b03b04d000e0805395002a208028080156b003d5080bc072c58002e548a9c001a259e3800641a60400012094d1e5000024802408007cd259b54803e0815443000f28813e0b5e4c00220801ad500301881d60c7454005a080042d025688806428f2f0002602a0bc001c20195400420801343000b88803c08001010800265021ab1000801e3a000e2080149f016e3c801a166088046e0819457000484805e02529001e812688000360800745002b54801e0810e49002758807c1deaa0002a2c9e4400260803a790004c0804c0800053b1616880244f48e00054025ab80024080007f080022d02ffd100e0080164f008d50802e0800e5d005ab480020801cb70015d08012081193f0035fc80220803901044148828e,
  0x800a61008d80809c280888001808018b302e408808a0a2541300001481ea0339f0000e082b0f1000854804003f32400600802e1f00bd6c801e080cf7d00166882840805b19004af08370085fddd00021080142470d8000408000ad08000c160eb81006608003a10ba1ec801a0cf080000408007c348acf88024059d30007225a87400620805c0501890880662f581c00589cdc5c0002080813b0001e880540440e00004080906d0015488044080015b0424f0800c08044d7009a78805808010af11d7f8805c071ef00030080016f0126b08070084ee870000308020036d70004e080004903680c800c080078b005a2c803c0822f070006ec81681c192c02f8149bd400c6080013d080020b00b20900de06209400d2080074fcdac8880720800a9717f3dc80fe1bf8d80088338bf800de080042531d7248026348b00013c08250d90000d8803206a9f4001c03fef400380806d4f015a3c800c,
  0x8002e72bd730801808074150114c0803208fe9c0040865e3c000c043b3c00420800a7bb1c9c0806816a8900022080074f258aa4806e0804409005650802aaa3aac004e0805fbd0005e082ee081c1b70004e4823208017770f4560801408009ad0277b8800c08003972100e08034091ea3f00001880c208001670800191011c850022019a7000780827cb50002408092086cfd100019c808801a55c002604d840035257ce7c00080800c61199a748012080b5790004a880220801ba70068f4800273a9e0000a08103e10010bc800603b880003ca4ba28005421ada00074080501b02c5d8801e080030500c1fc814a082a0b50003e881180815dff000ac8801408146c5001130831008013f30032108054abac38001e081f6750008f4802c0800e7d02857480160803ebf038b9880569e2eec002a6523a8006a16dcac003e080246b02cee8803a089694001808001510e820c801e14b458008c,
  0x806493002f28809223351c00222229900014844c28013208ca2c002e0800d1f007a588044ce2f400052081c91f000b7c80020800aed111ed8800a0800ce502fe8c80c608018d10009d880e4080003b06a2f08014082dc800241e14c00042080540d0019b4805e08004c102340080ba08012b30071348108080146b0c272481ee0800b93005020809c6e8aa800109b782800260809fe500214480540803b53015d0c801c082e37b00092480a20218e80020080062f015968801220a00401fe0b436801ba233c040008082913d0000ac80fc0801169141674803a080281f006ee880561ed84c008e3564c000b401afb8006c064f80003808000f100ead0802e0849d3f00003c803c0805beb006cfc80120800347009ca8800608025ab09ba84802608002ab4016c0803071ab600370100001d080005347ce810050080025722dc60806608010c101e3dc8034070ee400080ab0dc0016,
  0x120b30001c0807bc700dea880667378a4007e080003d080013315957100500ed950002208074dd000b94803e0801d7d078710800a080049d77fc1c803008014992a630c80200803b11005e1c807eafb9a000f071f5c001447792580064080018d080035f00e0d10060234c90001e0800acf1cc8fc800808003f1aaaa6c8022084674100012080a2848dcc00540a1f2a100000c82fa08045a30021c0817609883400040800a7f3440648032019a480034859f80000e0bffe4012a9590d0008c1170b8001c04bb40003c08000350c1638803e08009d904a62480062a8540009a0800bcb00f0e48002080098508a3588046080051b90ea2481ca080263b000cb885160800f2500111480104747440008080454900037c80460808d0d000480800e0800ffb00b354810606eec8029c0800c950414a0803a2a3a14003c0848eb70000b4800e0800df32496888022080075500746480140804bdf003404800a,
  0xd7704401bc0800a390e977c81f00800c310ee764803208009770625e8805a0800b3f036bb480120805455023860840c08ce98002c08002231373f080409b2a700006080015108002bd0268ed004851ffcc000e08000b307ffb8803a069a74001e080a0610064088042080580d0068ac805a080033b23ed10815e080095500fa6c80ea0807e4700844080ee0802353002544816a17b9d0003001b8f000520b562c009602e6e000023312bc0004080ace1000264803e08005d515ed9880d2a3dcd400160f5c88005c08020b1003170803c0639b800220802f750007a4812c08008f907fe6c81320804c73000c78812c64128000d20895ec000e0c91c000220801a35002c34804e09a1a0001408003e502f7388048080b639007ce880424a7c2c000616e938001c07ffe0003c07c18800ec08004c12a0190841a082d4e100074c81cc08000d306d794800e065cc8003c,
  0x5bb44001c08004c100318c80f2080006d0c0440803a1349dc001a03a3e8014a08000bf50e66c802e069ca800020efce4000a080079f008490808c0804f63010fe88096a2da44007008001b10800335014afd00f0080020900d31480b4081470700018c8068057b8c001808527f3000044801e0f7258000a08065a500734480ba08069c10002a0828408000c5994f78808285afdc050608acb8006008148f3000a48801808219a70014988010080872b0136988030019f3800020d1bcc005810000350fe49c8014080007108001371cc78d001c553c1400d208001c908002090574e100b411c718001808001fd01540880122db93400500b5fdc001e08001d30ab0988016080072700782480420800da3743268800e054cdc00045941bc000c58f50c001808006110a7c6480422e6a58009604e2dc00140bc714010c080078b24bfac803c12f60c0098044b2400f0,
  0x80052f049a94811408007cd021264801205832000a40800dff620b788064080df87000bd080b602a16c02e82c1b3c00de0800923006a1880ea08001070386848006230fc80028d52a7800681cae780022488f9400060806b8700c8588006080204d000744801e08022db00078082be0800d13037a3481409e206c0006bcd8a8001e08038330023d4800a080244301e678804217772c00cc080020b02eee48014182524003ca48034000c080009508000e5a5b7d5000aa332c0001808026350033f080380402e0002229154c00568dd1f00018845980014a0795d4000a081e26b0000a8800e080036d1df11c802a080049d08004a30042b90022093b33700000c80140809aff0010b4802808027d100219c828a080015b01505882b8080214f0089f8810218496401600667ec002a0519900044a0a938004608156d7002cc4802a08016f700c7f880141796800012,
  0x801039101a08824c2e07b0006a08020ef010bb480320af8680024080025f190a508022081a69f0001bc805a311ce80030080010d00f4f8801e256f44000c08082310010ec80120680a0006608001d3127e6c809c099cb4000e080082913fdc08046080035f07980c800e080983b00201880601280a800460801a690e328c80548fe88400840808cc5009a748032080259f00804880dc08008bf008e8080c00800a85054f00812e0801b73002cd48012a6ac80001c0800043080044f04ef49001436e2a00040028da0004a08206f300128c82220b9008030c058f30007660b1b40038654f440052080e3fb003570827808018c70310408012080a24700152c80121bbb1800a60817581002acc801ed1bfb0000608ce35700003c800c0911f59000024804e080068507ac10805a0d8504008408005950cb394801e08099490001988006081fc87000174802c0815e510000ac8012085cf00022,
  0x800d79001f14805063e63c005820bfd4006228fac0002a8932e4005808003051c4b2c81f42bc06c0064086874005a3bdf7800b659e124001808020fb03eefc802e0800377009420806608066401dc04189402be0801d75000aa080542406e8000a0802ec301329c801247d480004e080da05000924803e0807b4f00203880106209b80024080119b1aa000808a080715100026481b808001e71505fc806cd5ea4402a0086ac8b00004c8048080f3af0044cc80764177c800300807c31000f788084080554f00108080420800b8d0574d4802a080036d052a588134080df67001dc0802a08000b3080042705de4500220800c6133b4a880180801b47000a68801e08003e5c0380480060800923001cb0809008045050003f0804808011d7025f80800c08015c1043f6880c08a2688007208006470048cc807e066a6800321159e40036080a98b00c7288060080563f0012c8830008000e50223188198,
  0x80006703c834802c460c4c009a0807d9f0071a0812202249c024a251c88034e080073701548c82700881ab10000548026080681700a7c080100813faf0004e080200800151025b208090041a40004c08005c97819c8806e3cddcc0048080eab30026e480480800c1101ec4c800a080010708002f90554e9001402ba30003a0800773007af4806e08039cd00b1e0803c0801f7b02ca088096b9836c00100801d89002394800e08e3fd7000040801c2522b8002cd0a17000280801de1005220801401f5080006080187f007724800c119b3c0010026ed4023406eb44000601da0000b608085db000334801e0e7ab800180806f8f01f228801e481334002e080006d080008b0aa55102120a8674001e0800a7f90f83083d807e58001840800d812e9008806c08013eb06d920802a1125cc000281df280012080083f08f594800cb9ae14000a26e6380008b24638000a,
  0x4fd88000e2b00dc00100800cc7016704803e528af000b81bd620001a0834a8d0000dc805a08008a500737880640800bb9085890801e0800251189a5c806e08001393987f8810c0800fb512114080e6038dd40060051c7c059466ec14001c57cc5400784a0b8c00200804c73001ed4801208088d30002808022246e94007e080650b00f3c080300801a510bd7208042080099b00c1ec800e08001a51b25408028080007f0f8f1080980801d5d1ac0c080900810d23000620805a22f58c005e08033a1005c70800c080003508002a10beed9005a0800139078c6c800c42e64c003005baf4002008070c7005aac804c0800d2b004adc800c0800b89001dc4800e08001af0239e08046351bc4005a084dc030001208008080d0ab0029b080b20860cfd0001a48036019d40003c08002ab1013b880180800713007c98800e23e30c006408007bb00473480122915d0002a3336cc00020d0d3800a6,
  0x800da319d220800208001b100bdc4801c0800685202ee4802a5d2eb0000e083eef70005cc800a08004a93df320800639d4c400080806df7001c648162d77b8002dc2e98580130080001f0c6f7880180378d800260800e59002e048070080037108005cf006895000c08005270055bc801e08122ab001878802467be7000a407922800067d3a3400043ad184005a5d56a0005610749400820802f7d004470806c068e08009808044530004d8807659a32400ce080082304bda080ea0a970c011a02514800040801b23018270815c08195e90000a8805a5a37a4002008080e10022b4828816483c02820271d0005808097f700a620801a0800199033904803408000431de14c803c080448f00396c806c08073c10005f480060e0388006c4847d000300800649013fb080960211ec001e0800dd3452b08803608003010095f480440806e4500d01c807608013af0021488030,
  0xaf59000dabb3dd40018080621700847c8090080031d15b0ec807003078c004408003ad0636048028020c1c000208004d5030d90814e0801723037a1c807e2b8f18060608023d50bf184801a1806f8003c0804b0b0005e08022094a640110bfdaac0010080953500021c802008004cd04987480100800829001b9c805c0818553001e648214726e34003002f3dc0002290a5800107dd108002c1fc100005a08214370000ec800610ce40003c8d761800183627f8002a08023590008cc801ea94f68001e080266f0008bc801c79a91c00081902440030207ea40042087dabb00002080180559f0000608004c1002f9c803608002a50391a8800c080016112fca0802a08000c50b06a48012080095fc45bf880180800d872476b8801c0b5200001a0bd065b00000480160800b15002ee080360d592400bc0800a1311ef6c81743bceac045a,
  0x857bb90002a48034080026b12254480561d71300018080607300d1008024080026501da3880780803e630028788004080006b04aac0801a0800a85003a3480120806fcb001b88802402b0a0001814b97000660804e79036fec809a078d5000960803be30292bc80e42c62a40038097962d00001c8006087159700008080060803b1b0266ec80464f4fe8004408174c50007608018081802b0026b08030056b30002a077a14001e213740000c100df801fe65b30400100805d67001644801208254410001088006081bb830003b48026089480d0000b080820800985011214806c08002cf01782c805c080630500023c80120516f806cc080003b1b83c080de525c14001e08e3de5000038800a1cfe2400064a5f0800180805dfd00082880060804963001e24802c0697cc00069f1148005208000974219a4801405ddf4003a0822180006080ab0d001c2c804e03f4200078,
  0x5a8480000c0823c050000888024032c60002a1934bc003c0848d1500017c803c24a23400760827121000210803c0cbf580020080067f0a683881ae080069d0d4814805c2bb00402561162c8005003cc0800342255700024080017500f7988020080018d015ba8803008009eb1d1158802808000a3080035b03d27901080e407803e40806b7501e0608038080f89f0004d0803a0815911001bcc804e080026b016620808449f0f8002a0800e6b0b11a480240800aed448cd48032034198001e080aa4d00017c803607163000240801a93004538803008009777a8c88801e0a678c0066080007f05398080c05ed90000e4029e28001c080ff8b00210080c00800e3509df8081d4080037700cd3880140826b5700017080527abf5c050a02cf8801800592c800080811ef3000bf8801c54b190000803abe00010080022d01ae808080cf5680000a1c581c0014,
  0x283b880004146610004ebf6fac008a08000ef111c008026c85ad4000617b2c8023e080bf39000264814a0dd3580024080c4c900027080322fd46c00364e47800036198fec001e08046090009f880121290440036080029502691882920809ebd00e60480260802e9703f90880400805b19000288801808005cb0259c88056080226700859c820808b478100002480a808b914000c3800003bb649cc0b056930c00d60a35d8003c4e3d8001164c10b40262120a500038209ba00010080548f000300802c48135800180800617015308802e1f1bec000201c408001e503e94002a08015bb0012c88076080380b0007448012d619580180080880300dc0881d6080051b36fc7480d2058b0800a84d8a78000c080003b08001670eb4c1006a0872e7700009c801808001610a1b74800c08123d9001fd48026022d18001c080290506a8608050,
  0x382b30003216c1cc002e080082158b090803808001251bba2080180432d0001c2128c8003011221800086ae278004666048c002042631400be081925f000f008054835a28016208001bba8414c823003290c03100802db302133c80020802b8d0019708042082aa270000dc801e0800da3735050805207afdc00140806c83000554802a080020b024550812608029e90579ec80100afecc001208069430049e08062080384700cd3c803a2659980020080561501f2e8812a024dd40074080b46b0059bc8054421fcc01a80800a9f080274801a080410b021bc08016d36b8400a801edbc00660802fc303b08880266c5d5c0040afabd400d28faa38000c89511000089035e0001208001e753d3c48022081104d0016388036367f8c02c008440a100004c801e0802947005e30803c417808007008002c5014148802403c870017c,
  0x80160900e3a08042028cec00200e92b4001c04839c002007303c002a024b90015a20936400aa0aea2fd0000088046080772d000a44804808002092f01fc80e60800f4d030b6081ce08002e7044ec482dc08044db051134818c080085d0db664802208002d7182670808a08002a10db56481162576500078080162500140080300800287033be080040850f80030080041b01c9f88012080d3750008f4801820bc5c002003a1b4000402319c0018080028d6d196480120774480084ba3840005c1994d80094af0b600030022b000014106be800280800ffb562cc8802a0804dfb03513c806c0802275049b24803e08083650012e083a2080d03d0004fc80f00217540084d93d440022093270000c08001bb0c2f88806e080017f051964837810591c00a608009f79138c0800808ad10007608005c900281480e64fdbe8004615408c004e,
  0x83dec1000560811408002570096c880be080079f205b848242d24708004008023b100c3a88002080b76d00282480289d81d40014673264001e480000299ed6ac05814229000243dce7804b60812f350028d4803206a688003a3647ac001e699ca80014080293f0662e0809c080580300cb0880220fb49c005002b12c00dc0a5fe400620d6808000432acc00096036b4c0042082d1fd0000f08014081d0030002f8806604c72c002a08039fb000ef8801811e8f800ae080074f12bad4806a08006fd0148f88054080029326e8c0802485c1e8004a309b140156080abbb0001d8804e08082930001c48012080187d004fd883ca099a5c03ce0a10295000008805a0dd0ec00461e5ec80054080022d080063d00c061002408000e50800527027889002c08001eb048f40802212f33c0026080899b0005f0800408aca2d000018806808af90f000058800408003f502bef08078,
  0x801885001b5080580803fdd0021c0800e0804eaf0035548028080403101611c803008016930210248026080014b0248d8800c366e50001632d5f4001e79c9c8001a0802aeb000f1480be080076d04756881160804337037abc80400806839001c2c809c08039910182dc8014132f34010012af74008c03a23400d808008f50d3bbc8046080010f41d5e8808a080181d013d4c81a6080dda1000de881ae28a6f4022423119c00180819f5100010c8066080023b0347c8802e080d2170061bc801401bfbc00040809f53000594815e080398b0054708012080078d57532c801c18a614002a048ba0002a10a8bc0078080201d00d89c808008014e7045fac824a0f7248005c046730002a08e311700002c8016080003d080007f06efd100180802f050a2ba0807e01ad6c00e45c3e2c001a0806dcf0179988016080106903afd4800808025cd09b9b481260804553002060801c08100ab0009d88084ad8f200020,
  0x1ed64018a081cabd000948802008000b30841e882a0080017f08002bd00df19011e0a662c011002b91c001c20c6340006080008308000b5029d19000608010c100cd8c80200349e400280800de5003b1c80080369ac0016b04a800006080096b30489c8032080153d1fea1080de02397400cc0837fe700022c82d604c09000be68be24008c080158300d534800a049368000c37c1d0001e08011c527c4bc807a07cd20004e080139d008984803a041cd000361ce75c00183936840050053f8c0330080184d097424805a0801aab007240801210e3dc00347c32cc0032c0575000100c1c5000440800223a71a88800408025bd080820806231121c002225a028024e03952c0028080490d0039fc810256023800240803d030127e08054080c1bd00013880240aa4f000ccb55f48006e19411c002e0263a00518,
  0x3004c002a0593f800c008023c9006778803a080024109d56c805c08314b70006d48078034dec000c857fe40018080016701f2c4802a05bf9000300f24d0005a043e9400480806157000dfc803c08008e957c3948118397efc009e0aaa6803a206aa9c001008047b1047f64803608003cb013cc8800c080011b7add208008080360501ac9080dc4411680014139df0006608706310000648030081e46100154c8082134dc0001808000f1018b708042025dc4022aa3a9c800b20817e39001644806608002411113788044082fef100028080340893fe50000a880422cc2a40020244f3c00360eabd800a008000fb08001a50212b9001a080311900b0cc807c3ea90c005662d1d00216080016108001850127f5000ab71170000608018c7000fb48012067aa0001408047a50004e880b8080229d000828808a03924c002a100004311ade0813408394a30002a88036,
  0x6eca640064180000d180f54804a08073c9001ad8810c08005570050a0828e082975f0000fc804432c05c008e080060700e9a0804a4ed3f40006080924100304080780800cb9001df0801c10d3b8001e02793c0012080275500124880f2080863f0001dc804209a1bdd00001081fe1ae994024a100004f359640807408007d3036cb88184080223102e050800e5bf7bc003a080211309e3408026c6af24009c0801c4b03982c8010080357100099c8078039d14003c232d6400140b197c003408008adb9316c805008c24df000034802a01b9d0001c03ad5800b4542070003c080002f080059905e4b9006e08077cf002654802a08004b1055048801c0801393000c90807e05e4f40540080023903702c815c0fd7dc005067ca8c00825cf328002001cf18003401cd10003008000df02a090803c080785300a4e8818c1965c0001808fc1000060b064c0014,
  0x160bf4003608001bb01d788804608001a300c36c800608013690139508030080008b0801f0806c0800de50034f8804a08008dd00961c801e628208003a0800dab04485c810a0800ce3073a208298165330002008006850218b0859208014990032dc8012032868000608080e700036c80140803d730005a480040802bbd000894807a080003d08000490d9199002807a6e8000203cf4400289c21e400de02e0c8000622815c000801c79c00240804c8d00037c80a8051adc003c4f6bbc004604b72000e40802cff0024188050bfaf68000404b63000366e48ac008608011d1001d7882b8042cb801380800ab512d0b880de095ddc0094070f4400120e04f0001a02102c008208097b7001fc880542635b000ea0800e2f059d8480c60800e7d0dc050806e084c4e700008c802877c3c400fe0e6158003c08001756327b0805e05352c0050,
  0x806871012b488052cb1da4004401bd540006597610008408051e300d7c88034294f6000080fe290003409316800500800d8701085880160806155011d24808a030d0801ec08283002a217467401d208007db00409880bc080520900ac9080b487b43800be062b2c008017ea6c00cc089349300001c801808447130004fc8042081a0a1000160800ad20fe4006c184824000c08003fd9f026480ae0d848001dc080a3e10046d880040802ba90051c0801807d9d0002a08028970c144c806e0806ef3006f208012245294002804e18c004e08001eb0800241007351034a08007d360fcdc816e06c5600004080246b09f798803e080058f002854802e08000d30a4100801e080335b02862c80d4197e94001655461000cc092eac7000018815808026590008f880b4080284901f0c0817e080082900a674804e082402f0005588008080519702c128801c1732e00056,
  0x30604002408603730000dc8076080a3730008108078080103f1a2e008032100003da7854c800403453c000813c5f4005e080019114bdb880183b6e08001408005b3062d10804808021b5005aa0810207ac8c023e0397e0020a080dc9d0075cc81e6080ab4d000780831801b690007a08023a7000f34801c08068990006e4802608c9773000028801680775c003898d37c002ad06948001699fb94004e086e2000500801a2f001b808004045fa8000e08316030001b4802408050530302fc8006c3fde8000a080028d019104804403013c00a6080030511f0a0800e084a8390000f4817e01a298011a0807ced0032ac810464c3cc01180804297000d8c828a0812c6b0006f881961c0ac4001432266c01b432dccc00900800b518763e480380801669054d4c802e080181d0dbba0801408220af0001b8808e080454900656480060920385000030805c0800cbb7911988048,
  0x932c8300002c80400801bf7038d6c803c0835eeb0004d483800800107014cfc80640800a9901ecfc80180802b6d01d19c80841119240006a9b5a0008008027c5037ba080040922d6d000048801eb00c0400080800139139304801c08004cd0036cc8002090c0010000508036081432300016c80060808af50023c8803408020c50216f08062080037300afb4808a04fe28004689ea94001809c18c001e0800d03009a208006b2593c004808107e7000dd4802a30b490001a08006f702ef1c810607413000200867ad50000d0830c08003e50135f880b4067970034808ea60008e0801b9101134c801a2fdd7000220802a010080948072022398005c08003b90085708072080396b0314a480240801bd1001aa480400800ac101071c8042a0c800000c0b53c800787504380026a3f73c005e0805c8900b1908036080fa0700299480420beb000006080048b003264804e06e598001a,
  0x8001a3055af0809a08001c9012bf4802407dfdc000e0801093543578805e10f41c003808017f3007214809c080dae7000f64805e99a248002c050c6001802631e001cc138ca8012208022a30e732c8052c9a6e000300803e8701fbc0806c1000013080003d1c9f09001212d2b4001a080014b08001a500ba51001e02e274001c02fab400840800851002b1480680804dc900079c83c601d8d80040080014b35c748801808006a3056268803001b37800540800a614f4d00809e0801c19024bb4802a0817a3500191080400ce0d00018081152d0048c08006080025908002ab00f4bd000e0800623075a88803a08677a70001a480263a4de800f6045764012c080015d080033d00fc75007e080285b0980f882e8095cf800280559080042b514cc003249d630003a0814ce700048c807208021950085f88026bdf164003c0810321000244803402205c000608007136c69008036080189b0028748038,
  0x8006ad09019c807810ad2c004c02e8cc004e08019c70071d080987a0840003c06fcb8001005e5d800541224000018080570b007dd080240802267007848803209585a300001c83a80800e7d00dd2c81ce47f5d8003c08076c30005c080fca0b08800100800101128a18801826aa3800600988c8001e08001af00ede48036587070002408001cd059268803e080121f0126dc809c0800cb5076564809a1065600002082ab8d0007b48036248db000340c4c98006c18eb5000420c9a440018080018501956c8066027150006c0bec98009001ee58012808115070008a880e2080032b008bd483b4080127100b2ec80020800f95013c788072080293f01706c8016081715f0009d880141081000004043e48002608fefc006c080009d286694809a0c2220000e08059ff000d7c80e881711c01ee080135700b40880d00207480044,
  0x805633009010808408007cd74828880a0093647d00001882f42de16000140802aeb0037488036109dec001201af680018087eed1000038801e11665400240801c2b00213480821d0b5000024db834007e01b4f0002a066f44000401eda40008082c0390005cc802808082490009b4801408000e302a76c800a08003df01201880bc0800ffb0346c080b40800f7f021ef880188069f800121c8d0401243b6184016e080085116f620821e02125c001e087103f000058803a09e9940036080a05b00100880560583f4008408008690020d48048081e38f000e84806408001eb020dfc82060d69f003640801b2f0037c88054080005308000a30777010030021ae0003e0e297c00060800d552782888018080095508e6b8804cb75250002a0aee1c0060cedb04006e9f7fa000240800b3f002608803a1cb744001a01f8500048bc516002a6,
  0x70eab8005e0491f400d826037c006c08000b512e334802408071c90003b480860801eef002a7080721254640034080e8750006b4802408238690005dc80087c631c00c41492bc005401b56400fc080142f0dc26c8012080127300daa0801e0804c6100474c80380800fe900101c800608008210258c8803c086f935000050805803c6c0005c080002b080028d08a4a900b25a65340014087a2cf0000d481da0800d810128d88030cb66c8004608003e592c30480c21188b800460824c790008c480140803c290024d480d608045ad005358832a0800bb907ad6c8092080e95f00088080180857e990000708010072e1000260801fbb0018dc801c02b3a40008080042d08b1bc80c402025c00f628d95803a208788e10000b4809608002b30062e8803608008f9003abc80260809b2f004300804208095e9000dcc800401d5a400620808015000eb080161197cc0002774880005a03de94007e,
  0xb6864800be0800cf7003e34812608015c5001ad0858496fb6800c016dc980034086a6ed0000c0801e09bd5400b40fba9c00360801e4f00c390801a08001cf0c596c808208185d1000a6880380800b51007be88054383360007c080079f0e5cf880023df874003a03e7900018080002f08001c11f26c100020428bc00124a2948002a0802c8102b9fc80281495a400420800191ca2150800e03362c0004080059f0657248050080692900a234805401c754000c095b9c000437122c001a080010104de70801e06b99c008a080cbd7001960803a0801c4b08a0fc809809456b100001c800a080128f003b2880202b39e80010aea038001e08001eb1a9f64800c0802029003a2c804208022bd03a830801e065b2c002a0754e0001808007cd006f30809e0800acf8612a481429e5b300440080025700a2b080120802665000dac804616ddc0000c0806ffd0033488080,
  0x315740226055b1800c617e284002c72478401560808eeb012e4882ac1489f001aa41273c004e081672f000ac0800c0800871001b98800a0802443025be4802c08004c10a0dec8052081af69000d98808a8673e40020149ccc003a0775500036080006d03b15480060828f79000d08801408009491c7e908024543388005e08026cb006a74801e0801c090220508048080004f080006105fbe1001201c31400860819ec50001308166080a6ab00021c801ec280f801bc089478300003081041f6838026263c1d40312080010f777540803c47a798003229ebf4001c605fac003e08005991298f0803a1272cc003208100a30013e8802e02031c00080567bc001208004c74efe088054580c60003608582830002848004080606500036c80aa080a26b0002c88012080275f0137a4805e080296f010278806007eb580050b4ce68001c30e6a00074,
  0x800d81093e2c802a080080f038c8080240dee4800700b29f8001e5082b4000813f67c0018181ed401fc8b8e7c03860805815002318802e0800d21005bbc8024080003b08000e9a4e1ad02340800175866f0480781fb83400200800277080055700fc95002802745c00265d4f000010066d20000802437000420800f7f0331dc8024143254001e02bda8004c08005b30069f08086b2b8d40036038528001e08057e50005ec801008000a708002a5032d6d000e080038f08005170086c1002a9e893c019c08000e50a7ed481820b2870005e0278dc003217e25001961e7d3401a0082941f0002148028020754010a080316d037dc080040800223016ba8803208043b50007f480300807877011b1c81660800d030308b8801e02619c00140810b89000424800a77a330003c084491b000168801808288350000a88026070bbc002a04f7080004020fa0003e,
  0x81d27b0001a4804a0a1851b000008806004f588001208009f703295c8036080120d007c2880f00800c250176f880be08001c902861480120f8b38006e344cd4007c080002b0603e483bc08017f50aa12c808a0800119025d38800a080329f095094805a0800c0b00c450802c6d0d6801ea080689f001524802608039ef0022d88036080081508efcc8004080018d5291348002080242901d600813005ce20001803597000b00801b311234308036081a8a50000a480180801073006c2c807006549c0150080004f08001fd091b55011a0a1dc0005cd2413800580650580228081548d00040880bc083599b000110809c0803145006778802a080017b02650c805a1f5a90009605ab2c01a206882002044e5a1800140243d00024080457d002288805401a8400012080091d0ac4ec800a01ced80012080dbcd00030c8066080119b0094088014080e219004f90803c0629780010080028321b2988002,
  0x8002f5080048b00d159001a0344fc005a0801087188bf08028080005925cc20815e02d83c00ee08b8bef00001884c40822e7900044082e2081088b0002bc80046dd9ac00140806f2f00803c801802b6e4002a0828dd50005c8800a0800175019b54803c080045d03762c801898fb2c0042a903f8003c0801cb718abf0802c08005fb503248801c08000e92ed280800c0803b5300e838807e6c276c000849b89c00181bc5e40028083c04001e18ba6001f4080df33000518806a0800427012dbc80aa64ee300064107da8003e2d7c4c00940800779579f9c827c2b8c3c023408006bb8bbe948144182334007e080eb390002408038082f6950000b08012022f7c001c085717b00003c80120cb670004a080a8d70045bc807e08000fb189c40805e9d8f0c011055610c0024080093500242c80460800cf72ef770800e03b644004008150a300039c806e36a7a8008e,
  0x80003508000650a25c500e0083acd500040c837c08009e30059dc804e082654f00022880260800dc9033a54803a26d348000c080098f46f50080d408b8ab3000058801208006f722abb480160800d21001c3880806072c8009a0800493004f2c806e107e18003cac0d80004019b300007e0804fa50004a480e60801c2b08b4c88010052c38000c08003f500e40080320881d4002404ad5c002205e9b0001208006653d7b7480440a8c940010074cdc004208003c70bf040806219c694013c03c864008a039f9006eac94df4001e03daa00032097fdc00060804717018e308024080b5ab003b68800a4d1d8c002608005db00d73880120801e95113adc80dc080012503ba248048080cf0b0002f4801428883c00300803373002d148028028bcc00320804c33000e60806c01d8480066080165516f79c800a08025f70444a8801e0804fcf0107348086080a1c30008e08004,
  0x41704001c8e95cc001e080836f0078f08014373c28050208007db025a3480420800f4f140d60801a0800cb90089ec8010142a1c005c0843ef500050c8042080375d003f508066ce8e34003a08040f700bd908048080018d08002a501d881004808232690011708050ce39f0001e148a6c000a604800004e0651e4034808058a30005dc801801bdec000608085a3002508800e201284009609b9c35000010801208000fb01f60c800648c860005419428801a21cb81c04b8080059500e5cc80480b1db4003a080c0bb0002408018080009d080046902fd31001408004cf5496c8803006dd08000c234410004c1f5738002408006f70f0b70801e3ccdbc00800801ca5000bec8006041e78016c1ef6f001e2087713d0000448024080232f00975480667ca068004e080276d00c544801c03006c002a0800397b1a35080c0080006b03eeb0801413bec8020e,
  0x2664800b808106c70000d880240800049080008b1aa2a1001a01b95c004c08000ef05b98c80800341bc0048080743f000f64808a439ff000101c91d000500800c6d042c10800a21de2400081de63c001208002cf00da48802a0c3cf9100000480dc08004930f9a14804e0f9600001e16cd1c002a626bb0007a01ad5c01f0080127d002544812001c974008623599001cc07e7080320041d58002801dbf8008a08cd52b00003c800c0804cf302df54800c0a41f8100000c806808001f3060794800c0801723000c44803a08002ef783b58803836086800464d90c4005a080ecbf0041e8803210d1bc001e0782780058080f521003a0880380a942e7000008808408025930009b08028080610f001a40804408272750000688010029f5800740714d000700803d85000450802606b6d4035a080203314dd1080be0804855004794803c08109e70011c4802c,
  0x80276b018084802a0800137080068301638100060803cb5043ecc800e08077b900030880940826ec70005d080440808c7b005848815c0807d1b0044b082c2080fc4000e080e197005ed080360818d57000124801c08004e1225894802608024f70126e08036051cdc002a44b8e0002e0effc40002042340001c08046d5000618800c113c7000240a6e18005a09aa7c0024038f94003808011fb0ae3bc80a8080f5cf00029c8024080beb5000fac81fe080043f20655881960802e2500201c80900809dc30029ac8306081b03b00057082ae021d3c0010080b9e700198c803008003f50917ac80020801d0900a870801e083e63f00017c802a0804307011f20800a949dac0074040d9c001e5b59f80028c7c458001807e408006e0805803010ef4801e583c100016099de7500000c80240800b5d00954c801408013930074a4803c38244402aaba46c800b04c17e802866b9b5c01b2,
  0x3f395000280813729001e008020085f40008a0806c8f00060480361591c000220828ae7000084802a080028102df7880a40800641011aa0807e879e5c00b22ac00000543011e801ca080365900436c81d84a98d4009601eaf800a2ba945c013e9366a80044080065300302080a00801619059a60805a080134308b43481040874d7d00006480540801d710011b4817202d5b80054144ff0001e080214f02283c80141183940018081bdf10004fc807e0a11a0003608b1af70000c4802a329de00042137fcc00160806e770044d081100811d67000830805e0609e400140800e4b007acc80520bc1d8024802db98004c0806db70122a0801e25164c0044027514001e04a8a00010080011b285a80805608029030144ec80841628a40550080a585001344803e080e63f000e30801e0821383000784802408011c503163c8076080424300cb408036,
  0x3e070001a03a9840004080089f0c6aec809808030b900079c80420800b03048bc0800c0801c13000bf8803a080e7470001a48054365c1c003608036530160208090080008bc31080806e080098f28df24800a0801db7005250801e08009ef1b272480a208002ab00e490804a0395740016080637d005910819408006490044c881f801a72800243a76f0002408af1cb000028807c080553900453080600800f4d6562b08018b1234000ba08047170004ec804808056d500080480320802063061ac8805856af180062080b10500016c84480800bb9006b048018325134003c09bd9c000c082709b000294801e04ed68004408004fd5b82508060080093500ef50803002a3d000a0164670011a0802e5701058483ec0802e85041b3c800a09228b50000308054522c78005c87c7d00004765cd8002c0800a930021d0803c0800e5d07d9188006080298f001de4802408050d50215548012080472f02426080a8,
  0x6063f0000e02690c00240d064c000403dd1c001a06db5000122692040016080006705b0e080363afcbc008608021c1001b6883480802605001b2881c80800b9b027e1880b401dae00022080018500dfa480680a7084000a0f3d98004e08000c70800593035d55001208005d1006618809c17e50000424930a4007208000490447a8805008021e5005eb8801008000c508000e90190c900a2080072700be44809ec8e53800a81a22e8001e080023900b0fc80fc0800fd30019dc8094080361100941480c808001c901330480540b76dc001e08604a90001d8801608001a564830c8096080094f20dde080360bb20c000231f01000660804193001204808e08003d10d54c88060036ee8004a3aa6e400ee083d2d70000a880120803bd100099c809608000430423d8805408000c50800101018c61001a0e38b400f0080045d01cbec80d608016af0019e0824e04723c04aa047a100040,
  0x8005655686dc8046080023b2bcc808014080098f8d6f58803a10ff8c0182080017f0741a080040800ac13d468880487e5ce8003c0800223222630801408001eb010b5881f208ed9e3000034805a03a670061c08165b5000408801a06433c002a080006718bf50803008054b3011a50802a4e6574001c15ba9c00981d74dc0012868ed0005294dbbc000808005295173c48022080061f1f92488048411a0800420801fe70de33c8014080438d014b0480786f9a64002808278b3000dd480020ec828002e08370db00035480420801ddb02ee1880ba08018ad001824824820f434022c56dbdc001208000b5197fb8807e08245b90005948050080a0bd00205c802404fe34001e024f6800220a5526300000c801e178128001449619000ba0a1838900001483be6c3a80002c08003b308b34880468ead24002a032b380024080164505af00801e2857bc005a,
  0xb1381400d6080023b0800277028639004201b00c008a08079930003f0817a08081310053ac87a03a1adc001c08001cf08001eb022d9500140e09fc00463bd210001292a174000e02dfd000a61e2874001e08098bf0032b88024080007f6528c08008065570001c02f9b8004ec21dec003e08017330b4e6080360800de50845a4801225b67000340800a1300b53880180802e9700e0e880205bd038003cd66f00000408189a10004c8803c232680007259148c001a14d4780018a8a4380066508444008a0c930802d02cd8180664204ed0002608acfcf00002c802a157df000280801c2d1d58008018080121d04881080200bca70001e0355fc002208000a308005d503d8f100060800595037bcc803e059378001004e2e80036030894006006ecdc000c045b64000203f46000460835e6f00078c8044,
  0x89b74d00001c8004637adc0276080035b01528883c0040ab8020a080092fdaca3c806e080048b041b18800c08019cf0078d08028080001d0dec0080088cb270000a08002331abe54808c4ecdac00120800923013820801808005930227b08064080455500a8d8803cb86c5000080800e7d00e7e0808a0379cc00602ecff40012a1c828000c08015f70159108072052064001808002dd10f24c802e1363e00014082a0d30003c8805208018fd09342c806e080227305615881240800257dafcd081527d191403f4080175d013d7c8038033754004c045bac01b2a3d6c801080801369134ee8801c08000130c23d080800806e3b0006b080404879b00098080063d04f3c08006080150b0088548030041bc4002a0801e3d00730080480f6e9000062d1a44002e08001eb0257288012060aec002a3226500024bbf968000e0529e4002e081196b0002d0800e,
  0x80015101a180809a07956c00080c982c001008000bf080031d02a5ad003608009352ad4d080482af72000121bc8f40078439c7401ac03d70c00fa0800059170ac0835c17a8680004080da3f000300800e080634f0033ec8018080010f08001510575850034080004f080016f0b076d002c0800aed00b92c8028080009d08000fb01716d003663a5a80024080025f033ff080020aeca4003c080b5af00079480720808bf7000b50804008064db014a9080240800b3f0dc36880449a61c0025819b970010c08194e300061883a4a913b000247387a8000a0805f7b0015b480fc524874014408bd63d00008480da08008bf0023208006080376100118480460818a9d0004c880240801c131025408086080952d0001dc80280dea5c000208001751a2160801208002ef00f0ac804c029634004e08002f903ffd8805c01b07000283915000090081f6ab0002a0801449b028003608039830145fc800c080392f000c4c80b4,
  0x803b45059898806c080e29d0001e0820008036310027a083004fbe6002a0bd8f60009c08000c1173be8801008003a1003df880300948ebf000018805a3d03d4001e336b58006c08011050010e0800e022fb4004e08036b90005f880a8371608002a28c154002a0804b5900049080040695e8007e080586f003eac808a92da680024945c900014609f88004c3f8d90001ea5444c00f60b1648001e7e37a400c208159800fad7fb1400da21484005ac0800ac10059a8821c0763d0001c01b49800060801ab914e47c800c0801a0509879c80302eac7c000c18ed5400080de94c00c408004c706ebbc800ecad91800be21a16400320801c190078f8800c0800db7001e50803004901000460b42c400240b7e3400062ccc70000208003290075ac817a1a4a78001c08090170011408020,
  0x1d4d8003c080155f29a96080503a79c00016084feef000264806e0800be10349a88024080009d017390800a080030507fb0c800c09735c00ec30905c0096082ee6700034080100b8e6001160800f6b11344480280a7dd3b00000c83500d5e44004808169f100094480120803d9d0041f080a0080001f76a2508314080d9b500029881d2081bfa7001d64801802567400600800199080031d00c3fd002407d154002a08000df513f488014142270007610db8c00140384dc000c083db910000c4804208001af017aa08082080006108002830450cd001899cf0c00241969d400320802e93004e80800602449c00408c424c001e13f0f80036080090500555c80ba0250680050100059301c2e880c44406d000bc0a04ead000008807e734dec00d208029a70261f88010080188f022cc880062df56400300ec94c0072525d08000808483dd0001188064572790000c,
  0x203494011e080085905e0b08062029074014a080150b0796b881f808000fb04cd9881420803bad02d42c80ce0804879017bd881d408000a3297680809608021b500415c8004abd854000c43f584005a0801a8720e980807e77b3d400200814f150006d481ae0801b2300082880bc08527d1000050803a06159c00480cf864001208003e508006fb0046f900060800e2f014cdc80380197e400a0080001310f2fc80800225f4022c08005a730eb148134080392506f88c80480417ac004e3684a0007008000c50ba24080060c4eb400020800c0b0014b0802408000e5080018d1a70c900280801ead000a3881ee59705c01320801ca3006b688220231d980006028c2c000c06d8e400a4080116349e49c803a08004a935014880500800e87006328803c05f360002e080055704e60c8018080220905631c808c8d54ec009c0812641000844806a080ad53000390812617589c006608000c70800851014b6900c0,
  0x8809b900006480a01d7b1c0008080ce7b00020c80100803469012774803674be3000660803023000b7c80261078580096562fcc00960800be900266080a60df1ac031a15782003ae12640c00462000003b8a268c00e0e2744003c081b91900013c804024de2400860335980034055bf0001a69dc64005255774800301018c80036080028d22604480240800a211dccac805a08005cb80d270803c01e7f8006e33daec000c0807c8b013dec8060080094d01586c81da3e0ab0019608d12b700002480aa05a43000b404c68800040809d5500a740800c0808c0b00b08880540800095080017f1ccb01007e306c3c00bc0800aa9284d14812402c4cc002608005cf4d63f880a0047778010203942c019a0800943051680803408375670002b88062080087120d42480580800a97194acc802c0806a69006ca48060080010f14db44801608001df0848a0804a,
  0x1a1d40040845244002a1deae800200809bb70001d8802e08010c10041f4806e0b8870002809d68000140800337d93dd8814408043e7001c9084a4094494700002880463f413400440801b230cfd1c801813f534001c0801813033e64800e08063eb009f5080880e0e200030af3c80003e08019cf238f34810208f00000401f6c80001e08006f7d65f0c80120804fb7011ee08002157f0400c408b85190000248002181af0003651a8dc0064081d9e900116480900aac3d300000c806091113c0218080014b028b7c81d80820b9f00153c81280e4d0c006008029ed00ffbc81683144d4002208075a70153188018080153704beb8801e0199bc0002080069d002608806a10000115a86c480e608029bf003958802808056b101ff688020236498001c9cdce000440852b8005e082d7bb0006e48074080cdf7000634800a08000e30d7160804a09e6cc0030,
  0x66d07800520ab0b5300000c801e3fbd180008080281f0040d8800c034ab000460801c130d4b14800808005950296bc805208009e30a4df0801401fe880042088d1e500011c808e08000615f8db88012081c6c700165c800610ca28003805a20800161969a400a23f7f080036021594004a085639b000188801007b828001e0802467000a5c8060080064dc37cd480240800c25008c64801808002932a3264803608e395d0000488006267f8400180800779004b54802a3f4c38003005ddf800a2080a8400de1677d8000c0807c73015990800808030df05560080889f681000cc080028301645881680800c95004ba8829c0800c5f615cb0805408000ef1c7f3880226b9f340006043a88003815bf080070047da8002408012af23904080743124e800d00cc4c80222080a81d0095f4800e0803a1f002e28806c080346d000500805a6ccb2c0018,
  0x800dbd1afa0880e26f768c00cc92ef44000c0ac4ffd00000c801a08008cb002b70805e080020b067434803011c724004e080038f0071e880a2b087ac001208018d90791d0800808002d7031120801608011c5060d74805c08008270074ec8006092290008208008e90083dc80500807159002a7480b4082026700019484240800ceb0075cc80a4080051700829c804e0800f4d3aa4f8800a03b2a402be0e7eb8005004e8a800160957f1300000c8012371fe8005654bd7c005215ff18005c0802ce90256d08048080003b080024109dea1001854545000340800fb361a418808c045fb0001e2cc194003a01d580001a0802fd1000754804c08081430006cc80300815e9f00230480020800e71001810801808006230071e0801c080059508b458806206e71c0034080413302670c80842c8f8c02e408d0a4100004484f208bcaeb000028804005365800120800871047394809208005b30133c08084,
  0x1d040000120a7cc400ae080232701de8080561433cc03a009bdad100000c81822c9230004e080227501e8e4804604d1a80032494c0c001c0800fd30256d48068046954006a164a1800aa7f6304006c0f00ac025264dcf800520a77cd500000c80d20c8a300024d959180012a180bc002c08006473a16e480340e205c00120800aa9144540806c08001df00ecb880c232ba9c02a408058d500e0c4822408000fb1db15c802a0807ebb002f80802a7ab2c4000c02761c001e080567501afd880e499a37000280802bbd0006c0800c128718003608089cf00063c8018019a340050080248500076480520653b8004e080bf33005c04800208004070fdca8815a3cc9cc000202f1b000700821d000380805c750024e080640800175080017b02e8d900fc08281570002a08578082d391000070800c0801039448d78801208026ad0064cc801e,
  0x56a554003407c134001e3ed2a0003802da1000be0ab1a4056a0217e0003824c1100004b32548003208003f10800557004c9500060557f800960800af185c1cc805208fa7800207d53d8005a3c874c003c08035710421348006086a3cf0000508054b1ac58002e0800b290032648012042f78004a0808ed30008a4807608003ad00e538800e0817e33000d9c80601c6894001e08014a102adf0800c080259300bca880a8200b4800be06d2cc028805b5e401a031e44c00464155900006081008d000c6c806e72fc68000c0800a810026f080120454fc030409777c007a4ed150008a1b6ea400f0082dabd00007480c00807a9f00079c802208f1585000018801811770800961923540026080132700aff0802808042230009608008080135700d7308006057d84006a731c7000320624bc0106,
  0x2e189401c60803f3b052c08830e077ef401c2080006702e2288244080453100036080aa096a29f00001c80103d2264001e078c30001406a1a8003002f578000a306b3400c203c890000a18960c0008a33b4400280a797c007208074150022c8800e7bf664002a08009c700cc888054080221b001420802201c20c007e1076a00060051ae000080807e9b0014b0802a026df400049ed0e4004e080025f02038885dc967c20005c0afdf8006a080022331403480a89c099c0020080115f00da5c800a08000b3014eb080e608075bb001f54802802cde4000c1003bc001a4d03480018217b58006604115c00228988d8013a08405130004848006082ceeb0000588006269b6c0042080095f003868800a08724bd00003c80b40813d81001f2c807208000710e73a8819a0805f5700316c80462f2968010a,
  0x8029a70011bc800c0737b40016080028701bf18803801b1480022080de830013148018c779c40042019a4000b008274c90000a080dc1a989800688549d8005408001d3217610836a04578c0132081857d000588801809c9a11000018800c255ab0003808001b10afb40804e025d84005408055b100110c803012e3b4005208083dd00022880020823939000cf480b40bf6fc001002d30c00780800f47001824823404fcd4012008085b7005d2480060801f0d168af8801a08079ff00032c80ba080007108001eb0722e100160800b8d0019bc80320842661000470802ec1593c000208027a70009b08004029e68001a080041bcd283c800c0806943019844806a08008f904e918802008094c300273880046c23400044080045505a538801e1334bc0048029bcc0018080e50700198480280e735400423f2bc800ec0800223026e30806c08166af00114880840c6e30004e,
  0x5f2dc006a080002f080017b0d55d1015e778084000a69d440004e0805d7900132c8002082df5900026080280801393010dd082e808001fd06df80845008000df013f2080500800c070326c080840842b23000068812608097390081bc805ad4be28000c08040db001ae080580800d1f3abd50801e0529d400660819559000ac88020292c4800060800e2f0193cc8004086034001a2209a000360294ec00249a3c6c006408013d90013a480722e6380001226730c000e08009491973c080287f9e90006e61ae84000a01f500000e089eb4003c082076700104c800c08047290004c485aa0801fd3073500814a07740c004808011d1006654806cb4030c000202a700001c08001d30e44088014080015b08004bd02a261007008020ed013a40814c02aec8006c08004c100487080a8662b0000360801db702a784802208470b1000090802c0805975001fa8803a08000a708001010345e5008c,
  0x80051b02f508813a0824ecf000434803a0802f2708e950801a71fbe4000641cc5000401df9d0001887e8e0005a080d9330014f4812e026b7000f454c708012e08008db0e5e34801608017a52333a0805a15e4cc0084080df8700015c80546bdaa40092080109144d508808a08031b1004c9c801c080366d0574a480e40800b65002ab48018080191b03e5ec800201a69000300803df3003d1081840228a8002a30b91c00320801d7d0199f0800a05c00400620e2748009009b22801aa9e9a44000a0852c370000f0804808004cd006b40807e01b93c02301be14c0366080005937a248803c605da00006080391d00d8dc80c408017ff00099c8050055a140046577560001e066d8c0018094eec100000c80124efdb0002608172bb0007948004080010d08004eb00f715007e080002b09d80080120faefc000e08006b90d7d4081240854a57000048804a,
  0x5bcbc00260c7748001207419400520800259029eb0802a08dc54000e0800883245fc0803c0fccc800341eb5e00140080049d008b6080d6b7b064000e161308000c0808065001180800c0800a990347a880280802f4d014538801e0805a9d0050f48060080118304164c815808054fd00af7c811a19400800cc080048b689620803402d25802640801c8d00279080920801763002d4480040805419000f9c8012083258d0005a0803e080a7b9001b4c808e08002ab0f75d88012080078d0ee92c8030068fc400c00dd7cc005c0808edb0002848088080096b0285b4803e079640000c10ca38014e08000d301995c800608002410f5e8080800801115002c80800c080013908c788800a081f5e900024c82ba080030108005ad005fe1001c2a127800326bdfdc015c10579c0036087d5f9000020803c0802eeb00fc6880c4080227f001b60805a08001675446a4812c080c635000fe480921fd6b0013c,
  0x8024f50066848026080058f012940801294dfa4003c131a8c00340801a9300782480ce0cc8e0005a0800c5b001c6480640804555012984802008001f302a2ec8144c9e1d4023e0800bcb00b0a08024080927500055882a82d86c80028080148d0159a8801a532924005a08006fb018dd0809414dd9801460205ac00581ab77c001417efb4005a03799000100805ea5000570800213027c005808002e7214b3c8054a41e34003e08059d1015bc8815c08019310891a080e408b9e800ca51285c00120803f4100c4e080265c4e74001608adddd000078800c080204700345080aa02987c00061100f0002e3fbb5c000642ad88008a0dc344002a020ee00554082100d0004b882b60804e0500c39c801a080130701fa98800a0800251133c4480da0800a970348d0807608001b1080021d041065001406da9c002a0a6521d0000088006081d4d100029c804c,
  0xa2408007808001f302c118809058e0d8003e1b3334000a0829a07000168801e0800e2f0016bc80500801d1b09068c8022080064718a398806808005270a0568811e084362b00008480e00800a6717aff4806a02fc28015c22329000021f1e6c002e08002cf01d01080c8080b9dd0003208270080039795ae00801c08005b3015dc880620800049099a34812408044c901905c80380564ac00280804d41011994801e0800bc30026408024c5b7b8001208004630077ac805c080780700dc4c80f40800985003144803c080d687001e84800208017f5041fc8800c082eb430000e08034080159102a318836c04f56000480827100038080065ba062a0805a22abfc01122771e801f208007d3298f7482100804cfd0064a48006081aee70003a88026083c5400480800871001f9c80180be354f00000480480800e7512a4e48012080040f050df8802e08008e900caa480e4027bac006650d828001408001cd462aa0800a,
  0x8006f10199e081281598b00006094240f00001480d60d26d80038080163d010888806c05ccf000240800779049ad88046042624001e080049d06f30080a8080298f029070801e080132d001aac8008080006bb5985c8016091002f000018803832b2580084080386f008fc0802a048a24006015892c0010030a440024080025702a60c805c06c26c01b60808fb7001d6080a0080183700186080860230bc010208003c7984bf080fc0800449014e2880cc33fac004780801a4d1defb0805a06861c00780ec4fc0012120b8800360800eef017b44801808106010026dc80020805209027088801e15c5fc00043396240036078b2800068a234c00120800d85035b08803c08000c5080032901f651002a08203150000cc802c080ea6d000824802808004d500768c807e0802a6d000c188044080210d00c25081b6082e68d00033480120837e25000580803c08005150099c8800408000fb221d00800c,
  0x806283007e84802cd53dac0046080077901af708050083834500035081cc081fff70001f881ec08000ef01398080180801843005c70800e4ad344000633c128002409470b9000020803c085ec730000e8802408038dd0119e0806c08196d30007d8809608030b9000bd4800c0801f1b00143c80580803fdd04791c83265a00f800103b82d8006671e374006e0804a0f000340806617aa94000a063ae000121005b4019a27e97800162f4a140134080cc590032bc80e80c732c015208020a1000e008106741624003c0801ff305d5f480060318300008080002f1eb7a0805224d77c001ec16380005008008ef0510e0801e08093ef0011bc804e0800a21050a58807ebca40c00be3873f000ea1914fc00a4080049d00448c84d41da35c0016082b3d50001e0801866d4d000560801ca50459d4800a08000ef080010100ef1100845263080014081023b000f808010,
  0x7641c00464080038b05e25882c241fba400a819047c004a081485b000430801208019a9004a74805a0598a8000a091ac7f00003c80660800c11001cc8803c74b3e0001a5a605c00700800d4f00111c800e0824cb30001d0809c051e7800520791c400300844df70000b4800248d390002a080151f00eb6c804e08004a30b1200803c06101800160800223080044f008cf500066a9230005408053950002b8810e149c9401e6db18c006bc080095f1a4098809a080037301734c8020080158f036b14800c0800fa3002eb4802808a262b0000848030080015b9149348014116ee400300801b250025248010080ef95000bdc806208000250747e0800a0800a210517a48044080139f10471c801c04764c003e080ca69005b90800c3b039800420804a7d000b14800401b0b400380800ac13bf06c800a080433900d9c8802c0579500006080ca7300651480060805d130146788012080070900397c8010,
  0x8045d900685c80164fa2680072080085100af74802608001af00adf8801e080038b0063dc80341e52ec006202c590005808001cd12b6a08018080031303d170805a1b558c000e080067f123ca08046080148d0050c4802c175064000a537d680002bdf2e4006c0c622c004ca174d4003608001754cf9f8804e08000956f147c802c080d12f0001ac800608020470012e88034080006102f6a0803c08000bf08002590e5069045c080314300b910843801b240002a44300400080c6fe4f00000480963d32100016080045d244e24802608770410000888024095a97900001080240808d9b0001b8805a1cb0ec00180294bc000a0814f3b0029d08006080038b01dfc480080800ae500239c812c089e6b9000044800c080011b30901c8012081442500178080100800151080017b0366610030080022303f90080120813bbf001734801e085e2f70001e0806e080032b01e26c8012080d4b1000520804208001a31dd5cc80242a64e4000a,
  0x83f5ec00381e9e840012148540001608003550f90248050080028308b024801201cb50009a0407dc0032080026504d338802a0815d250004648082080276b080a608042080057784141c8068080b4430016cc804c080023b0122dc8278080128f0028c483821be40000d401c898008a0807f4b00d91c803ad4a750002c0817905000778806a2f3f3400f038691c01220800577009080803c0800923c98408800c7ed3d0002208000e51673ac80060800a85006ae0804a049d24003a01ac2800660807baf00afa48008083cd810005cc80340800685105c548024080006508001a510d31d0054050b5c001a03f2f00064081596b00232880480375a8001409a370005209cc08500000c802408011a5000e4c80aa08001bb03a75080300654d000845ec838029408348670000a085620805ae502bcd4802c080b2c7000284800a08024fb05061080124bbe8c00180356ac00a4,
  0x80fd30009ebc511400060a3bc80064025d40007e08000a308002cf0646150140a1dd04005e14bff8003215541c00221f1fa001640800e570d1b5880ac080001f080002bbe80c1016a0c35d4006036ea7c007020592c002c0617cc000a1571a000500802c93000ec0804608007bb00428481b60803a5b016518829608000b308000e904601d006c08204fb0000bc807608004e10035e880de0800599007efc8060080121f0092c480020de3c8006603531400240870f400060b67b8001c731e8000240b5488000c08005110058208008080acd9002a50804802288001240800469003d3883200d0e38000c08044c9008360807808051a301771080ae080729b00f5448016080075700aa28805a0e2464004e080016f00bfe88020082fdf10004d884c6064464004e08092bf00069080440804b250040788028084c3070002b880061305540012037a58002a,
  0x8018490084d8802a0acd02900000c8024319e6c004807140c00aa08008e904abe8815a01f9ec00c0080085d73943480a20800167015690805a3a18140014089765500004c8030037b2c0018087f2ef0000c480a60808d0d000d9880e008016d30009e8800609a45c0354080046303ccec80882dbc4c001a01b50000400982800002080030100ca1c804608000250d593080a820c220028eb110bc000208026c9000e808042080416b000a64808226e96800b4083e2190004b0811a08036b9033b7c80de0241e000620821e4d0003dc80700809725000a74803208011fb11f76880060cbc14000c0832c330000c48012293150006c0758980018028e68001208002b300701c80d208003050f3e8080540800e5900b558802808009c7005bf8801e3bd5340092083db9d000208804e05f5ac00340ce3c4007a085c6e90001d0816605256c025a08001c903b6b08070,
  0x8023dd0328e08074a4f2a800961bf3ac005a08002e3006ef8800c08002a5109a00805e08000fb0256bc80180802fab00960c802084cbb400a00429b400020800b2903265080a0070a700026080045536aa74801c0809373004d64801a0801a871867b8803a08010510026f4807e0800125257bf8807203d4ac015e08242ab000388801c080009706ced0802c0b6ae800120800251be34cc80ac08000651ecf2480ec11e61c06ae0b27c8001e08080bd00051480160b172000920c8be400100805d05022fbc80060814b7b0000f0803c0800cfb3b062880a8080561500cc1880420800b890296c48024080166d00d23c804e08002dd048d20802c2119b8000a56f5bc01b803f83c001e0436b8000c0800b9b72fcb0804208041f90164a48016080001f08001cd1ba68100320800655025afc801e517460002e080032b252ec4800c080037300ce7c805c080232f000c74817a0800c77008d4080940284580018,
  0x21188000cc132d00046080065b21d70480b45749ec00fc347c1c004e8968c80012155c3400e050801c003c0b8290f00000480760805eaf00eca08038080281f005db080720803cf100076482081c70c400260798100078034300004637d28c008c085131700006483180804e17038eac8132080048b7a4cc88138080033b08005990077390052c72b64001a0801421002180800a0877c7b00002480780b5c2c000c0fa794001e02ce98006c08007cf104f70802421cb88005a024774001408093f7000ddc802e041730004a0800cb3089354805a81fdd800580b36e80084070d1000380d39a0008208022e10822e480900c045c02a808000ef061aa4808211be4800920800dab002314800ab21970001203ebec0086080064d02678080060804a3900220c80640800c070052a48056080009508002bd025a01004603ef04044a,
  0x800bb72196fc800e0ac8e8006a08000df038f04803e0808fb90110d8800a04020c003e045058004c117d800012080b579002ff4802408008f5003dbc807e08001a303c8e880180800ce509a9388024080016108001c900f961005a080065300a35c800c02f19c0032080010102b450801208018e522dd6483d608e7a0012208003f1421444831c064b9c008c0800aed007d0c806490f5f400023f0d4000342e0788000c0ceac0000603b7540020080078d00da4480580808b09000f3c80260800a3d0cb2b8805aba11a4002e0801b41001b18806c4baa10004e0895c5d00003c80bc08005d1080094f002f8d00f406e88c00620802159012c508018080824f0009a0804208007b5002d8c81f207e3e80024080157f000ef0805853b8c0005c01b08802e0219af8008c08000d3074f9081a208202fd000c54804201e6a80012baa65c003c080a229003894804208360230001388020,
  0x35668001208018670124e480820800f31006720803020fdc00054062088002408ac83d0000908020080017b019e10805408000ad0800427045399002e08006ad04dd3c805408002e701c47c800e0279b8000c08150fd000370801e08001b70a783c800c0825753000164802e5f53800048080040788653081b027675000c80f620001d8080206902349082d6bb68cc0260530e4c0046035028001a01ce7c00f605ca58000c080ae9b001ca0806a2dacd4000e0804d65000a90803425c1e8004a080766300022c803633d018001c0c3c30001208000ef08008ef01041d007a89e838006608007372dc69480be01a010009208011c542d2d4823e08016d31766708042024264006e32a2b0010003669001dc0780c8033c0800e7d36580081080800d4f00b030803a23d26400540b454c003216c07000121f6a84001608016c3017a608006,
  0x80028102df608014081782100126880340815f7f000930804a080027700614c800c080917b0006a4808a080018d1795f080463c48b400c2d3be00003c55b508001e08023e3010a3c800608008c300d6c0805a080808f00025482340800c2f00296c84600d6aac0192084b400026080047f0de86c800608021a100095880060574b4004c081d1fb0005dc802608003733e1838806a080c72d000d2c8062080af5d0099a08012080092b1b3dfc80c60312d00016020454008406aca40002bc3308001c123b40003808001fd0282b08064080116f00f10880b408044bf0007e0802a080038b0311dc80840783b400b0080c6410044248010080008908000b3034a0500500800233029bb480be0805e0d00274880ec0800017080008b0e083144b40801e4f004ab8812008009070039d8806e0443b4003032701c006c403b6400060814cdd0001a8802808016cf00f888803637b7ec00360800139011220801e02c85c006e,
  0x34eb3000e40b09d1b0000088172c205bc00c8080132d00c3048034080004308001078ee6e50048081069300234c80200801bbf005494802e71958000120802e5b020bec802a0800101056478803e08009a3003a9c80120801d870af5288016028bfc00141d568400340b59a402406c12cc0068032854001e0803b21003460802408000b5080015d2b97d900be0800f53001be4806e89af80000c080468b000868807887e288003408008e11dd57080ec080183b018808801e081d5210019b480340803a03014de4815014d18c00020801d23013e7083ea68b804001c095c040032049480002808001370de9908048080004f18ed60800208258070001b48018358084007e033a10000402dee8023c080011b11e27080340806e810082688048019f08004e06f27c003c71718c001e08001e7d07d1880202f115800dc08061570093f080720804b0d00dc2c8014080019900fe5c8022,
  0x800a6103d48c803a08002c509630080ea0e172c0294080341b002afc800c07482c00082e52a4001635b9b0000e080bb4f0001dc801806713c002a200a10004c0806b39020d78801828e4f8065c08042cb0003b0801c0879d80044080ba5f000850800608305c004608004eb52390880680801549052b288036039dac002e08005f36c6a2080980803749055690803a08000f1a4a9e4801a1444a801c817180800cc065c600012041374000602603000462db13c00547da3e400120803161039378802608001f700c5ec801e08012bf17785080100d6050001a0800097080010d124545001c597ef400ae0803ebd0003d8806c080003b3da6d08054b445780014080065312b0008040080094d3b838080f251ee24033cd534fc0106033b58002ca49bc0003a114894009e222b30001c080096b001b7880900800ad90089288134,
  0xd299c010e080004f0827588014080015108005ab015131000421da28005608325990008fc80640aadfc00322057b001b00803e2f03f95081ec08000970800287039bc901a20841f33000354808406024c0068580fb400400801d230b5524827e0e5d80001c8597580014023f600054021b18002408016cf002510802208006b90268ec8002080109d0519e880400f9d380054080011b015fc0804208095b10001d48032029038000a0803cdf0069fc80fc32e77c021208006f7b6465880304a289800429b15b4003a0801af30c1a1080560bee9400e22366a000ba0822e850000b4823a0851d67000078800806c4b8007c085c8c10000908014059368001638b08c02e41d8c54009a08000650889e0c0027e1a6c0012080465d00033880180b59f63000008801e08178910020b4807e080010d34ce50807c089a78003082f848000c080276d0033608116,
  0x8038ff0016d8800c01ff900078041320000c24b398002a02f674002e01b46800bc0801e4f0085608024080279b02094881de220644022e080044f00348080e4081903300040880060f76a4001401a5ac002e3f86580020083271f0000b8806a080062b0055ec808608018e51e8338808402480001780826ecd0000f0833808027ef002e60802ed61ab4005001f34c00340fecc400140805bf1002adc8012080079d09655080040820ab500097880180805491001a288006d1ae04004408a94bd0000d4802a08005f308201080f6080bf7100571c80ea1a84b000100809c9d000e1081e8080d187000620816e7486cc003c080667301099c800acc9ee800240884d0d0000f0803008019cf046c5080020800e5d2ec2dc804e66d7f00046172f2c00062e4d78001e0971ca300000c804e080006b08003290ca2010044080275f001478800408000710a4af0801e0812e770002dc8060,
  0x789f30001a107dd40006099e3000360648c4002e33d998005a2edc04001e0a6518001480da90001202151400340eb62c000e1f75a8003c08487250002b080cc0800d01006118802a048c7400300808bf7004874803c08026b3058b5c800c0a706c001c0383ac000e08002cf05054081480800095daab1081040800eb1002008802204fd4c017c55327c002e080994900c3f080080800a6195ea0080280526b0007e08008ad0227c4803223cdb0068a02ee7c00ea08064c7000b98800c09da6e9000010801c080f9e90006d8804408003293ad8108004080aec5003288803c080336701bb108018080014b363ba080542d1ff8005a08020b1017b5c8026132fb8002801cea8000c08258a3000b70801402216800165488a4004e080130d0092a080f608012472e353c80987ac59c00120800cbb00506080284a0c700014,
  0x877e90002008088930010308076100002b36171c805c78f5ec000608011f52701c080c4080385f03b5f8807e28b144009844984c0264047404007608179db0002288006085dce300006c800e3bb010006606ca6400100800071030da484da08003a1018870801a0ba9bc002208016390015d88024083409d000390809c080006508000c50bafd900440802011002e30801c16e4c80062c0197c0036080137b0e1d58800a948f6c0026080245f021cc880ea2bb9740010080801500af8c802c422c74006a08003b30800599008b39023a0818ed70005648014080735b000d0c80cc0d0d9c0018073ef400182e58a400101d3304000e0fac8800100800b1500c3a8801e0800679084eac80020800095069898810e02263c005a0803e330052588018080116f0908188028092da8002c3ff290004008076df006d50808c080047f0965d8802a068ffc016c08000df04ba5c82ee,
  0x439bc0006080051b0204c080081823f00046080008308003050da1e5007e087ad53000048800c080006b0800097037411002c777bc800301039a800882aef2800500800e0908d5c880b802914800020c8738b000004838a08042430244a081da080094d00219481fe03b77000540268e8000408004250084c0802027d700008278135c004e084d7a9000060801e0eec5c00120c2100002a080872f000eac80065effe0001883f850006e053bb4011e0802ea5000558816409690c900001080100800ddb0031b08008080051700616080647af8f8000e1640240010082b2a90001bc8108080017b01db7480620ff0c8003a0800aed025b3c802008554e1000064800a080013704f740802008020270a7780804c4a0658000c15bfd0004e4d92a4039e06cf6800d808054fd002e18815c08000837354d08004080035b329868800208012bf07e95c80580e616c0012,
  0x2dcf000cc080195b052308809c2331000030052f2000380808d710093108006080240500934c8004080042dca32548066081bfb50002d0806210723400660800097080027701d7410154106b4800b6903574008408021e500133481da01d35001c608008516cd70480d4081e2c0118080c4f7000bc4805a08094690044b88026019cac001c080153d038e8c802a0800059080020b0a8001000c01ae9800da103ba4001c0802bf300b5a481ee08000c79255a08082086ce6500005480260802629001970805a080187101dcec801009e424d00000c80360272d0007e087df21000084803c82af94004a0240280030080475d0092688066080119b0122ec8070279dd400ec1d32c40112a2a98002fc080095500ee788016185f4c006c08000d3014fc480240d6ee4002c1d683c0024082c99f00032c80dc36cffc0032088d00b000080801808516fb000070805e2cd7d40024,
  0x82697700037480a20800419004fd8801c1b00f0004a0717a404d8041b4401dc08ca92500007c81c6bcdfa8001e08008ad2c53d480080803509001acc8066530ff00030ac9a900016080219700633c8050081a11d000364803c76c00c0010ce604c00320807895001a7880600800a497f8008807c0818ba7000210801e0eb2b4004a01d0e0001c035d1800184569a80006080023b00b7fc80080825f81000224805258ba3800e006b04802d007ce28026a0801223107f7483ac41286c00740800dff00901c80480956a1300001480040d110c00426a2c7800326162dc001c0b8d7c000e0804be9000430800c8247f8000a5948340060080052f0070bc80300813a990001448036c4fc68005604e1b40010b2d90400240801237002904800c0815ad500062482d20800ef9011588802e3c899400bc08006df00b60c80e2,
  0x80060700296c80f6025408002e090ef9500003c80020876cbd0000688016318894000e0ef2a0001608002e30a5ce4801220abd0004208014b1003384805a01ba98000608001e701020c800208010af00e818805208020890847bc805608010390bd268800417d150003008005510042308020080011922ad50806408079c900d878804e0283ec00060800eed13c920805008009eb005300800608004d502f624806a08000bf08002ab035161004e0800dd5009fb480066c7f9800680dc17800f40b154004b60813ea10005c483ea08006bb018d80800806b450000601e55c002402e1bc001ebc8ea0000408dbcbf000018803c080169f0019208012080094f090ce48092080337f00c098802848b8c8002c08000292838d0805208b74c001408017a5004eec807e080017500a348801808002690092d880181f5488004008078bf000408800201a2e4009c08072cd004aec801208009ad003568801e,
  0x8010910068e8802408004ff11076080480800a6301d91080a81476c00012082b7e700009c8078575d24001e12a8f0000c080a2d700e718805c080e43b0054a080b22bf50c00d410a0ec01422c5110000e0c4b3d9000004803421294c0002041a38006c082f3650001908076080163901248c80720800745002160802a0800a39013584805403090c00aa0807d450001d0810008cdb01000030841013a7b0000402635800540800a7f40f5c08116080df090006f481e4080031d01a154803c0813faf00039c804408047fb00469c802408348ef0004f480c008003f517893c801208007db05e5e080160801d950015548026680d88007208023f30abf94801c9b1aa4001e080009564d250805002a8f000be14256c0032080010d057670801608003970625bc800c08019970060fc803608001e7334920802c0800c9d004738802802b7e8007a2f0df4008a08065fb0008f0862a08040b7005d3481d4,
  0x234cb4003e08bf5bb00005080ac08006cd00ab48806c05cd0000145c20d801e40803e8702aa508012080115f00303c8002080075765ac38807208005b300653c806a0801837001530803806eb40000c0a2e95b0000088016157cec00300225fc005606b77000100804f75008c708068586480007808000df08003ad019751003401eac8005a080018511fcc4800c08005f3009fcc805608002b300be3080600806bef00af708010084ac210000f0803608003a10119dc80ce080a0e5005a288280080177b001158809008005ad7b68e88024080f35b00672080ea0804289038fdc80500e6b1c0312080045500c5a882b284cb14005203eac0005a5391e40014463654001e26fd58001c02d870000e19c36c001008d306900003c809808003c7922594800a025e300006052104000209b320000a080003b10f37480020800b470cf6088028080881f0105d8801a102664002e,
  0x913765000010827c1f74b8039608150a30000ac824c0657d40022080a6cf0014d080781b00c000120801d4b150b048006080bc030001b08018080966500042080020b4bfc001887a6c4002a032078001646436400500802a8b00a77480fa0800a8b009ac8800c080003d156f008012080068301038c809e08039bb053b608172027f9c00141fe3ac00b2080001f08003470b3c7100240907645000018803c08001df19a9708024885888006e84c84400c64b31c0018a05d2c4009604d880023a080246700165c80800641cc002a0804723000ab8800c0802c390049a08040080277706936080600804577000ea0802613c7bc003c080460303b87c8060080d0e700131c801604c1d001440827adf00082880bc021770004e0815edd000104800c03fc44004c0836ac02180800101020284832a072da000760802ce303be1480060804e95003ca880185e58880006,
  0x86370300005080160800d81003edc8012cd0c800356080013d08001990b875d018408001df01527c8110077af40040af87a400860804a3900b7e0809608024d705045c801c130c2c0036406e30005607c36c003a08236570001b0801e11e80c001a080345500b8c080300804c150007a08070080329900af80809c08004cf0d1da8805a7cea5c021e15b8d800420dd41c00340800c2f9464348026064de000d208007090b0cb480880800e8f002ab480541fb21c00d8767c4c023a0805ad30046e0823403fdf800500800f7f002728800c08000c108001cf0b51810004080fb8006208346810000ac8012080268f001a908036038e340046080018d02bf68803891af7800760800cf1089fdc802aa6510800687185e8001e9e522c000601a810001608007cf9d1db4800c080652100372c80440807897003934806408004fd024f0c807a6e439800c40ae9c00008,
  0x1155bc00226364e000380807d8f002b70802ac17984001c08006ad00f65482c615141801540baf9000200df270005a021d34006a08024dd013f98803c0804b3b0068708032080047f00ea7c80100806c350058ec808a08014b100109880243946b00054140e0800328cc41c003008009a308b7a480909e125c005e0815e21000f48805a080169f0787ec800e20f8d8018c0234e001b4080b683008c88806c0800049056ca0801e080033d0062dc80021377e0003a055d9400500800b9b001eec8066080071300cac080d60833b230000e481220804133016190849e0800233046c1c8016080ec510001988024080009710ce60803e09304f3000014805e01a8f8002408002690da5208002080229d002b9c80460800a6f00bfd0801208680030000b480120801d7b003be8801a0834dbd00007c803008022870457dc803c0342a4002e08005ad0159608084080034742b3288020080b08d001a0880e4,
  0x8006fb04ecfc80fc045d4400260800e4b001b288294080060d291400801e0271840034080af430003fc800e080025f00e6c080940805c0b0214c8817c080110501ffa0800a0800f673a4eec802408003f1da5194804a6790f0012a080079f09162c80c684d0b000b0088841d00007080581a5ec001140298c800540943b0009c0804a1d00ba78801a080069d06a8d4806008007610c8384804097fd7c000e0f5ae8001865d5a800120804be5000424804e0315e800f408068c502037080ba082c4d30004d4810e08001370efdc0834e0803340032067940003641f5e400605951840006c86018001e2afd64000a080629b01105880bc0800337007ac080900800b932bbaa08058958710005a08004c710f824808a08000ef5c7708802c0804ed1027cd0812aaef114018e8ef72000160f210c012e080150b00f2d8810c08000e309c540800c0800053080007f0b57590062,
  0x8112f900029c802a0800d4f1169a8804008100e1000dc88030083aa830001c88020039a28009c08002937b1f108070080187101b330800208770c001c02ed1c001e6016080050080d0a3000248817e5f4f5401f20f15d8003802f098004808018430030e8804066c0a800900a41d8005a08483bf0003e48056b90ba8005a520a2c01f004374c002609094b100005881542615d002a8080c71b000b208048d2feb0005a035d7c001ccd2d2c00360329e8001e0822e7d00006c80061753500002aafdac00480f2e6c001e5e7ce000580800c91002490805a0806f83002544806e080067f1e0be080ee0348e400d4080020941a794814208027d10c75a8816a0805219000afc818a0800bcf005bb08014080062385c3d8801666c114000808091d9003b8c8096092578900002080340800c07001ab8802c03baa0000a02be240090,
  0x80052f00cb0480c62371c8047c1d5f600018180eb0005e23d20401f4035f6c007805df94001e050c20002a053fd40018077ce4002e218040002c396038001003dab8002a0800b2304b504802608149530002f8806c08099af000430804c1f50a8002c080ca55000260801808090170003508070080079f006c30806e069524002202a750001808002b3007200807a0820f890002fc80b802b55400fc0542f40428081963d00016c801e01b0c80004272fd0000cd408c8001e421cec004e080038b0109208002080445300503c805e0b95e0001e04074c000e139438003c080640100143082860805bd5000f248006080c15b00133880680800515006998807238ccfc002408209a70000c48012080975b002618802a0e85ac005e0801615001308803c094be85000030801e1f758c002003730c006c,
  0x225458006002d158028e5f44c400120c9a18002808b998004a0395ec000a08ddd5300006080122150940014157bbc004e08002091022788004081b72d000750801e08008dd03570c80060e1f78003008002e308002ef035539000208078bf004c7c80160804681002208803208011f500d0cc802a131de0008a080230302dfec8154067344013208006d30024c08038080017f00b050806408017a500a3088018554aa80186a245fc03684cb5bc02dc0e0014005252fb60000e2e9f840010080075128f2b4802403a6ec000e080025103338080600800ac101e640809a08043cf0004d480080db7dc00520ada180050029c780010080c51d0003488090084dda30001388132080098f4ffefc8012080064d00ec10803808018c1090800802408000a3080019916f059000a0776dc002c08002870253ac8154,
]

theorem S0 : RSFrame.seg 52065242000000 52065242996912 0x410400000110500114000114510400414510514514104114100000514414014414104104504004110004510004504404514114004104510010410504114510014100100014414510514404510510104514114510414004500410104510114410514514514555540114515554515510555551555555555555555555514554555555555555555555555555555551555555555555555555555555555555555555555555554555515555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065241991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065242000000 52065243000000 52065242996912 0x410400000110500114000114510400414510514514104114100000514414014414104104504004110004510004504404514114004104510010410504114510014100100014414510514404510510104514114510414004500410104510114410514514514555540114515554515510555551555555555555555555514554555555555555555555555555555551555555555555555555555555555555555555555555554555515555555555555555515555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065242 * 1000000 ≤ n → n < 52065243 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065242000000 52065241991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065242 <= b) (hhi : b < 52065243) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065242 52065243 RSData.cov b hb hlo hhi
