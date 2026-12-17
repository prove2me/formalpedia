-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065287
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:37.490487+00:00
-- url     : https://prove2.me/submissions/38e818ba-8267-46d8-848f-12cabce6a5e6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065287. Every even n in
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
  0x100bfc00121765200104080909d00050880120bbea4002a0999693000020805a080fc9b0001b48010080021d294864800c0801a2d04c914801808025cf01191c805010ed6c00ee5915e80012a0206c004e08004a95ae4a8802c1ce430000c0807d590145b8804c08000c50209408020082c34500080081e0048140031207a80c0042080834d00036884b6c8fcbc000a08007db004e488014080008301ecd0800a080258102e284802a404e9800120804133000ce4801808008e10038ac803807187c000c0802051014c0c801c03f2dc0012064fb00018080729500486080149c8918004e0811239003124810e1444c000180d3a50004c080010d9725e8803cb45a00000c03d75800061bf99c0018080c2bd001f8c801408071210050a4800c0cb188f00000480580800b9908f6948002080e2c9001bb88028347b6800123152c4005646df681610,
  0x1885580228079778002808113170005b880020eeb14007c08090fd0096cc80320801c81009ab8801e0804f250004fc80821957c8005408004c71a5d70816e080189b01a97c8018080017b152d9c803008001cd0152ac8008080010d08b094802e082bded0007688018054348003e0269e40004080314b0029dc80260689c80034050bb00018080008b03de6082b4095768038e084f02700003c81ca13ac48005a044dec00060806e9f00a318802408009a30044c0801c08016f9018978800e252a3c002e0470700096080b5df0005f4802407c41c003808036af00060480827df118005a080006704142480a208001370800199188a9100143c38f8004cd2f33000ce080507700082c805808038050008f480440812ea50017848030755e2405026010f8001e081f1a70007bc8012036af80018083d8af0001388204080044f7d3b20814c0801b73001798801251df340010,
  0x8006f102fcc0809a08007130143dc80442996cc005208013450079208008062110007648cef4000649d26800260800347077e9c801c0e93f4003601972800060802665012cb4804e0800e3b0018c08024081092b0000d8801ed8d7ac0014080383500366480580800f433343bc802001a5e4002208009eb00eca08200080004f080020b0d7d2102b608000b308002d705718d001a080042d035fc0800409d458000e53dd0c00160937b00014080098f0a6b08808a0811c71000d0481861e9a2802140800d2b09ee8080d4082e2c7000a4881425e6fec006c09e5440020080a11b00032c800414769c00420800469009c30803608073bd006654800e080009508004eb01a549003c0800821002bf08048185a20005e08003f52f463c810808010f1075eac80320580f000340da17800780814855000e28804e08000ad05e0d481340802f09007724807c026bbc013e0802fcf047fa080200812d730023208114,
  0x63c5000400800d69122f1080420800b9360654c808002491c001208021e501b0f8805a080300d0008fc8016083b243000408808a080089b101a6c8018224904006c083d75900008480300803ffd008d54841c0209fc001c024c840008080875b00ecec80780466c400ca085c8cf00025880660209dc002a08053830005b8800e080064702a484801608093110001e0802a080007f06ad1c807820e6ec009c08013d50025d481220800f5902be2080041d8248003c0809a5500b160809e08001610800223084db5002a0800b150411b080a0334b30000808001017e16c0801802eab000240b3c6800467077cc000823d4cc003c0800679011e4c800a451fe0006661092c00440cd07c0010080ed6b0003cc809e85385001f009ca5001dc2a8dc800240801edd0057d0803c0810b8b00075880161dd74400801bbe1c000c08001d307a3d4807e08001eb0800425019829030c,
  0x3b8ec023a18c0d800020815f9700038c807e031a38004e4e8f9c00ae08000a30800515040e8100c42a7b180096080011508d0848248084081300007c80460802627000ed0800208010a50010fc80580822b830000e4801e08138eb0000c08008608dd0001208039790017e4806008008331bda0c8010080425500119480320800a8b0e8f58806c04d270006602150c00040803e65005cdc801a0800ad9007e68802808054c5023b68828a0803fcd006e14836008025f90032fc802e0803a870106f880a20803cdf045cfc802608250f70004d8809a098710500000c80d803df2c004428172c008e0793b0006e11248400640800df300459c802a0804e37001cc8801208c16eb00003c8002268f70003a0803a5b0005dc80260806c55015490809697297c00360a392800240813931001b7080600942457000010800a18d77c0012080166f002688801a4ccbd4004c082d5e700011481760801a4d000fe081c8,
  0x378a80056083874900006484680baea4002238e0080044239420003408010030ba168801e080181d0f80c4800847f9b400a897c42c00401f365c001a7cc04800f60814d410008e4801e081614500034080d20800665870d64801008028d903b5ec800c3d968c002a0814ab3000990801e08040b10160148006080003504e4f8802a08006550034ec807e1ae69800240802635067710803001a9d0000ca033c80126080009d93ad3481da08000e5015c188002080008301c2d4800a08013271016a080c24e404c001002451c001a7e82b800220800ae702eadc80060803517000528806208167350006c480be081e44b00013880500802ba90029c882c208013ff01bda48030080009d01cc7481020801ec7006db081da01db5c00b41c8474002608002e3101a68801208001a3109d0c800a080010102a03080480b4480004408013910f48f880542720f00018024460009a,
  0x30b27c00340d199400080800059080052903b18d0022080c365004a408036bb9314000e327a28000c0800611002d20807208027a702f1c481f83cbf8c003a08008e100acf88036410a2400145e15ac00040803599005ed4809608001750687f082840808fc900191881840843000032093364002838b6d402700809a130005f4812606de6000360802a8900072c801a0844d4300008080660801e3d0c0b8480168d29b8000608012df02cb2c80660810b250000f0800e0800e270012dc80ba080187f02aee080040800685030dc8802679d3140058089fc0d00003c804e081f6f900048080d4c5d3e8000c08003df005d4080120b4c1c00640ecff400aa08001e7094480802a0803b2300a724804e080078d71b510801cc63dc8015608880e100012c80e0080006b03535c802808212db00009c8014080576d00e8b4804614eae8000e3ddf14004813badc005a080134500b3388310,
  0x8000e9080010f0121410016080035b02f6348026080ca0700492881140803e330059e083a6053f1c005cce89340126080102b001ed080429e391401b0508d3c00420b5896f00000880160c5454006c03633c002a0801d8900555080e608058ff022d6c8058079794008620f54800285d7c38001208211570013748008080772d015754800a0800a9f004cb080900802197025d10807e0877581000054804208095ad000390808c0835a8b0000e8810c080440b023160802023c4a0001e09118c00d0080015d01049483c60803ae50039d880240f47d000080816fa9000520802808130450010b08048080222b03564080184d0d90000e4b2ca4007e0801ad70057b8804c91bde000440800665139058800c080534702c0c08078091f72b000010810c38332801a6773f8c004608d420002c080229d05910880660806a0700c7c480340801a5108b35c80c00845bcb0000848062080b5a30009d0808a,
  0x801f4b001700804c01de0800420819be90002f4800e26e5b801140800fa10018e080400801079000de0815e08021c70e16948016021138003690b13c001208005d51c8ca8800c321ab0004408019c7028a68804e081cf990001048124221c4c008c0265e4004201bec800100800139020ef880c81118a802c2080013d01037480125b881000c20803b1102389c8082020b680026502db400120800455013fa880400800305ac2378801288b0e4003c217a64000e4aff0000be08005f31907ac8194058ed400f04a6dbc019e080356504e94080de080e34d00025c8042080007193850080d23d543c0004120ec40006084381300025880620800133080042502485d002e0802cff000888800661083c0018080033d0048fc8056080274d01aa408034080061f009e28803c496fe000c60800d550015cc805a080db250010e08014358dd8005e080089b108d1480fe,
  0x9eff00012080577d00d55c805e03465000440806ac9000a18809608267830000ac832a08001b70162e8844e0c06cc01340807207000d3c802a0801ec1000a10800408098cf002598802a080048101287c808c0800dcd007d8c801e082e5d90008208040080538f00d9e0801802e4d000720e2efc008008000e30888c4803609a9db900002080240805ffb00a1188016082c1bb00044480120800107080025105eb790068084820f000098800a08004c100ca1481080800b9300cd4480a208b4700062052fac000608004690c8080800a08003fb00ef3480500812ed10001e4805a0800ceb23879880b2bc076c005cac45fc00940802b9901fa4c809c22eaa400c0bd6294002a0dbca8015c432ab0000808108af000b00801e08006c502fe6c804208012b939074080f00801633004ee0811406f388012c08008230249a0846e03022c0058080164f00d1dc80120a4790003608d69c00120f58e00050,
  0x21bdc8008808000ad08000fb08ddc900f208041bd03140c80ea1b0070000a0800cb33c2afc800608355210002d08002374c14000ab921580006112a1c00361b492000840807a9300076880064d7f240044983ac400729886a0003a05c97c008a039348001e17ab7c01080800fbb0077ac80380806f65001ec48004419e2c006e0802a13000968800c082266d000d60808209de8f700000c86fc05460c00120800209054d80800208e37c00300328ac001e0a316000164fc2cc0006080102b11bb7880680611f8005a12c8ec001004da84003e08000670363f8801608006a303aaf4808403edfc002608816ad00003880422e52e400ba08004d53c2bf080428d6bfc00128a8e88001e08973090000d4801e05f03000b42c4e980052080090700189c8012540840008c04f9d8000c19da7000c0,
  0x2cf3a8004808558eb000058801608035bf028e5480320433a801c8082ae2f000c0880302d0128000a03c2c400380800335052f3c80580819b40014080085f22febc80283fe034003c211a7c009608018c1053268800808004eb0066f8800c2e6ed0006408001cd01f4e880300bd85800180800119c9940880303356e80024be4e5000b420da68000603dddc07160812f4f000b30814e09aa3af00000c801e0805c6f000e58804e0931d4000e08002a108005db00bf01007602cd3c0116080109301961880041037a00074080a001001e28801269a57c000c080064d029464808e0801511006ba0800208016390efc6c800496bea4003c08025ab003e4c804a08019db017e28806408001b7038940802a22e8dc0026081dc89000c20802408003fd015da881ce08035d506406481da080b005009c08836c036fb0019801f48000066547b4002e08009250267788020,
  0x57909800060cd244001201ab18017e080980500af1480e00d40840006bdede0007608003a9155a9c800c19eb64000208006a388dd8880a808090e900b798814237dbd403a20beb0000d81d42d000383525e0001e08e4d4007e086c01d000028800a0812ca10001a48014651f4400220803acd005cb8801a085d2650001548090b6962c001808018c7000d2480e2083cc13000060806801d410014221e4cc008a0631f80150022ea8000801eea80012c36dc4001204a680001808029f3000d908006083cba10001e4800608001cd08002f9010f5900780804111000cc88024080003b0b9f008018089b900076080bc4500017480442e0cfc008208007ed089f5884d60d60040042c69ed80018115d68005278738c00120801f0f03ff3080020800cfb0085ac80a2085b1ef0000388046100001d630e7c80060805a13002550814c,
  0x83ac430000f8800a08150c10006fc8036081be7b000498800c100001199c0008032080041961338480b20801d87021f18807e1dad8c015e086f76f0000808072081c35b0004fc80461e5250001430f2680042021bbc00b4080a7d700412c804606dc50013408000b3080035f0a31a90474080033b08e42080300809c65001540800a04a7cc001e0811dad000690801404d1980046080049d00ae248066080035b005490803e479af4006a01ad6000668507c40026b253b8001c0800a67003690800201c8f4002a01d738003a786cfc00e68122e802200841e43000408801808542800020805215000f6480720c7ee001020bc3a870000048256330db0002a0801619000d8c8098080ed5b00190480220809c4d00b8f88020640c58010c0809917000b108066080025708da2c811c0800b8996ad2480581492bc0056080042544f870807c080a2af00145880b412e7f0005c,
  0x80060703f9e481e008007b52faef4804a3abaf0003c080c9790014d880060800119080041b04ee6d00ee0805d5b00201080421f346401f20367c8019a1503f40042bd03500028080025700f300801a4f69f4002e0b42d0001208001b199f7ec80323116a800b40800eb71c01808096080015d08003f10106b5007e08022b7039fc880ba08028210396d4802a080234508173080942a4518009e02c93c0082bccd1800fe08131290005bc80a0080002b08930480060205e0001e76338c004a08037df058e70800a29b7dc002608008adb45690800c080045d030238802a0808ec700326c8010080393d005dfc808a2aabf0009626d30c01bc01b62405600c12a0b000004804008001cf50de04800c7db314004229eb90006809c5c000421e634c000c080098914f68c803c0800503007f0c800c080038b05c7bc80120803413003230813601de440042080033700a0808074,
  0x199e78014a1e95340086080881b0010a880120801fe700a2948012d803e0004c0804133033fa88036bc826c004a080c2e3000508802a32e9e400105463fc006219691000460800c0b001b54802408037a300156c801e080058f1f63808068080017f052d9080180b63800030080021d00abe0800a0802acd0586ec805c072694009c080a231006974805a080c2a70092f880fa080296903ad1c80900342b40116542ab8028e065b64031c0801edd00e2a48002080004f0305f0804c08c8ee5000018808c0800d5500362080424230040012085f8e100005880421e050c002808005090100ec809c080018501143c80740807b0101895c80d60803ec901b5e8801e0811449002604800e080ecf3004b808022b8e4ec004e29a720003c21bbc8008a080030100530480c210b9500070135b7000320e1efc008a3e8e58002808082610001c881140800043080005304d04101ce,
  0x8000131c97d0803e1e65cc002807056c00c0090a7b500005480aa1c87f000b208008ef9319bc802c3fbc74002e080260b00d09880960800f5904e71480300813027000dbc800c0800e87001914804838991c003e0811f0b0000f8821605cc8c015608000b301a9f0841e0807ba900053480062ff41800541c9860001a42d1b400040800647d395fc80140800f31069b6c80120801a4d0053c8806c98d640001808011ab422b7080420e2f7c005e080010105793080060800b3f0066e4807801da9c000c01aa0c004e080435700d020805a17891400200800f0d0117ac8052082ae210001c8808a4b41c4002610000178a2de88028080025f0bbe18802c080006503b200800402ef38002a0811f2d00012c801408101f50000dc80783c3944008208002cf018678811c0871b750001d081c2442dcc040c080775f0129e4813808021b5002cdc80241c33d40006081123f003f308054,
  0x80c133000130801c080048b0235c8800c08008f901a2e080500800fd912e18081c26b55dc03ae93592000ae33efcc018665e4f8004608003df16bef4803c6aa304001e080013dae781880cc6dbae000088917f0000a02259c0054be7e4400540800b6f005f7c808408006b904ddb4806c0800f5b0ed4d4800e9c22d00028080011b02e1a08030080916700924080540800fa3012468800608011f514c01c800c06ce4c004808000d3012dbc801a01e23000582dc60000480800d8b0abbd080181607400012159ccc004208001bb1d6838800297a73400300800a930104e4800c080010d8f726c80281a160c00c004b71400a80807e910008ac82a608004eb006f308128450020006a076d7c000208008530b5328800a0a45f2100000c807808a03c011601a3d800fc06e56000240802c090107f88004080ba61002a90803850ff200028,
  0x11b62c0042085e225000078805a09f54c00de08099cb003498821e1477b4008a0800257016e0882465818fc00060800be1002e9080460801a170047f4802a0b0f7000320802bf30105c4804c02c9c40066080003b075eb8824295f834001e08039bb0045688022c7ad5401280800647080076d002745007208373eb000430802808003df0095a0808a20dc6c001208dbe800180800683012af8805c95b100002e0800aab001dc4804e080d2fd006348804208010f11eb394806e2d6088022008017e100136883802526580012088d29b00013480422a4ac0006a06b2d400ea05a8580060023058003208549a1000034805808004931ff6a4805a33051000440802351001fb8805a02eb1c00120d6a900042080058f00c604804e6c0c10002e080377500081c807a0802e3f003d4080a008001cf153d808036080753d0093b48024081763b00099c802c0860bcf0000c48102,
  0x80158300175c8106080011b0407588278081919b0002c882f238469c00c8080493d0049cc81680800a132265c4800a080010d010200801e0cf99c004a506c90001608090070025a4807e088ba80002281b2400640a3f74006e01b4a0000c0800949007d48809c0802f4b0a0eb0807c03ce280024082cc170000f080300801acf000b10800c0803daf01df888054087a2090000308122023c84010e43a690038a08001250168dc80ac4d294400240a3b0c000c49e51c000c0805c33004bcc8048021b04005408034f10025ec800c080199701746c80bc080ddc50008748024035edc003a0800e4b60022880420c7044003808007510079dc80f40800a21005c0481aa16c2a8005608126710001f4800c080eaad000a9480782ef7e4003a08001b1008610803e08007ed00310c806a0800c31084cc0816a0839e110001cc80b412a82c010802c9e4002208000b5014a908042,
  0x801d7b1b6370823409608801a40458000034082f21b000438800c2d6d80007808000ad080016f026df1002a083de40006080acbd0002d0801e085432900012c802a0801c2b0127e080440819f7f000f28800a0801e71004d1c800e0804e35000ce880180580a80040080f65300028880060800c110018fc80200893f5500008c800c0c37c8f000004808e08021950122b8801e08060e900027c801ecdc2c000300800053030360805a6ff5ac00020a89b8000a080203300a1c480180496bc003c0800b9b06addc803c901b0c04b6080844f000b58836c0804f8501ec30815c0707e800204c619800120289f4002208611bd000090803208017e103f8b4805801d40c0032087181f0001b88034087bb17000150803808005d1175a0080040258d8000215d9f400249cf6bc0012080220900f62880180800955008378801e20e8040088080041b0a5054800e9c367000061cd8dc0048,
  0x1bb118007e0800a7b001aac80062bc9e00074457c48002a15b08c00580800097154e9c801808015370c492c8018081f4ed00018c802a080def10003c08032080298300058c80120800fb30035f880160800b11023eec80320980a800402e9f08005030e4c8004008011f5003d3880209cc728005805faa8012e0801a2d0057bc80720800af101469880a05bdc880360080112d19c2188086563cbc000a0df6c800d80801795006a388054080e9830029a0829a01e3e40024029c640006080683f0061f8800e080cb99001bf4806002dd0c002a08002c50084688016080170901a214803608002f900603080240626b800140800bfb008e608004126dc8003e0804f070008d4804e1efe8000420723dc000a0ba0a800440683e0004c0930a2100001880b6081436f000244806c08004a916fbec802408428db0000c4809c1d6cbc009608000a74f13988414,
  0x49ab4009c08170ff002194803006f9f4004608002810c85688174080015b05fd00803c063d38020608226610000ac80280808eb10009fc805c081e38f00095c850a08000df08000f1012fe100100800053080021d060cc100200800b1b01b500806c0804a87000e388022042834007e080224b0034f8807a0806f1f000574802a1b3ee0000417dc18005a09ee2c0002082824f00046080c608009550065848042082b019000a3080220800e1d00240c8006a1538000a43965c8002208002874547f4805a084bceb0000c0801a24385c002e0801693002550800808002a501a4e0802a08011a10085548010080157d0058d48020080952d00037c800a095860b000018802a34c9a40044082de1b0007c480300806901000334800a080035f07a1488026468fbc001002340c0096081e07900039080c8080257300196082bc0801505247c6882de2daa0c03a8053edc00060a48d0001608013810135fc801408001eb05932c800a,
  0x4669cc082208673610000c8804808001190800175011e590060080fceb0002388022812dcc0006ca0398002a76274400187ac46c004208001eb00d3e080180254d0000e5b1ffc0006080070907af68807e08023f90609dc800a080269b008688801208001c90092dc800c0aa244001e080247905a000800c08019fd00c4c880024c0154007c080022300be74803c083babb00041480140800ec3016c34804c08040210035c4801a08001f304bc8080343348d800a207ba14077c080ce99000154801672cb10000c0800301037e1880180230b800140800427029140800408003e5004098803808000e90b9f08804008011c500ad58803c080007f0b48d0800608030a3021324800c04d27400a4ce92b40058020334007a08194bd0016c0802e02cb14005c347cb4001e5d9eb0000a083544005a03a2480026393ab4008483abb4001e0800199043c488006,
  0x8001eb03630880ae0800e170984bc810e0800abd00d7e086040800097019f98801a01d43400180373dc00040804c73004d4c801408015170ad2c4802a075c1000ac08000d302f898801e163fbc00260800b650316f0805808019790020a0801808349c9000270802a1a5ee4002408007c91a1fe480e408dbc40032080353b00c9f8802a080143300788c80640800c89003d2c800c11c694008a0800acf003a208050080015b20b0c081c202722c0004034e240078081ecf70000e480fecb0968015a46e4a401fe08399dd0002b8831e12f4ec005c01b2e4001c0820dbf00075c801208007eb0e5128800c080013308003a9013b910020097ed000d62828340006080031d04a3b88080080d5ef001618801e01a444009c102be4000a08001f300e850806801c06000300849b53000280801622f7dc006e080b01b003ba880a6080008309fc24803608007555fcac0809e0324c4015c,
  0x4a82c007808007b508400c80300800b930097a4800c080097706c6cc812c0800dc701c46483a4080121f0475fc80220806bdb00435080327199d40066298c40005a77c19400be080ba5f00339080a802bbc0008408be4803c008060650007f880260803541037dec801e0800e3b0a49f08018cdfd000012080db5500341c8072036f680006045664000a6b5d28006808008db0732388058a49b980044080098f04fb5080520868447000024801408691d9000034809c086f75100003480360803d3f001660811808c88510000308240083ffbf0002708018080cc1d0001808020085dd3d000040801293c92c0066080033701f5d0803c080d393000c38807c752ee0000c08000130800059b3c389002a03c11400020800a970180508012080b7550006bc80121256d80016ae53640026080179500325080a80647600048161a7000d008009071d37f080aa038c6c005e08000b50c76208044,
  0x8ee373000040808e03a194006c09a31400ba08000971b99d8825e064be400800802ea50111f4827408059db00029481c2bfe230000c081b69700010880080800623d5df18804e043c84006002c26c000a05b2d800300825dcf0002b880382f9ff800220802cdb008bbc8044080276b027c7c8084381374002e2f3bf800200800f29132158804837dc08006a213e7c005a6c0b40001a080248501cc1c8072080e4190000f88160080079f3e9ce881f86a96380536080238f071d64804608005db00408080021ca87c0004080018508005d101104d000e082185700023880701b3168010e080015d4b0d5c8012081023d000108802c08019b100ede080960c9eecf000004800c0800db7071bac805828b114001e2e0170001a14ffa4004808004fd0be1cc8004152e740012023c400020082a2c500008080220800925060ef4803e08008050157c0808e080041b00711c80b4,
  0x443280042080016f010fa4800c0803d9700ca5c80bab11ba80038a60d78001207dd4c003008001b1081cf4809a08089db0011a080080fc1d0005a08174d1002b9c8006a62a100048932240009449bbe8000208026dd01f57c800a07e180001e080006106ad4c803c2da5b4002a08013eb064e78806eabb18c005a0809e5300c8f8843603c21c01c402976401fc0800551203dfc81ca08009230442d88004aa0a600042bf6a2400020802ccb00b338801208383e10000d4800a0801669004260801e859b6c003e37fe8800e8081ffe10001f880960c0dec000220b9d80028038f28002c08002813a694080041ba0c8004408004e100cfd0800a0815c730017ac8012154e18002a08030550004ec80680808fb70028e4800ab373c0004a0822c430002cc804c18c6cc001270641000aa0806929001e1c8192080a8a90003b8815c,
  0x80008b08004c707161101f408005e7002fa8812a080306700267c80320c16f001cc0806b05000228803266827c005e08000c5080028d0160c9003038bc38004a063dfc004608065ad01dfe880241a103000481cec00006e047e9c00a20ac2a0000a08192bb001e84808001a474013e08002a146ed3080e408042d300437881860811827000bb483361f4a50003408010870013c880840800859684ba08014080464500032880100e2ab80014080041931aab080be17c7e400a204dd90007e4a2ee400b409df1a300000c809008472eb0001bc80380d660c00fc0801307009c7c80d63569b800060807a2300378c800e08038dd003310804c20aaf8000e081bb690002d4800a0801f4901a2088014765dc0002208010790038dc808c45942400540b6e84002a3f9b78002e08014b100d5fc811a0925a0100001884260805bb1001efc83b60800089289be080180802735025d90804c,
  0x80d6af00017c803080a254002e08000c1026ce880080805a2f002848808409bb3000f601d36c00b8181fd400383b1bcc019e082f5a500005881c60f71dc007e3372c0000e085b89100002c805a04cb1001a40801727001468807008008c302fd788036d13ff4001a08b62800583871c8005c04844000121ac3fc0040019ee4006c06de0c00fc082cb07000bc4801a085eb4d000098811208013491dcd6c80620214300136080a69900189c808c781d24003008128a10000f4803cd5aa2c0042080006708000d31952f100be080141b00752480440807b1900050c8016503b2000320809caf00f634805a081c0c90001a88018814ce8006a0607ec00260838de90005f883de464a8c003408001610129b48032c519b0000608031430006a480041059cc00624216b800100800eed05ea58800608000c1080036d01824d0006068a600078,
  0x80545f0006b4808a08001b109d788800c71a3600044487718000a082b3cd000b04802a035a300026080050b022dbc80180acdd400b2bdea90007836bd6001f405fd6800dc08002cf11c700863201f1b4003c1df67400462069b80006080017b0800287009f85001e313bf00042080003d080023b072e35000816e4cc00340808c47005d848020084e9c700005c80780804cf10003dc80121e1900007202602c0024080107b582d84801608000531c9398804e08a87c001410255c007808005810054c480220b5710004a0801a7b0040948034b6e464008c08000e30800119014c6d005808b7c4009c0802d1d018bc4802c0800337209b64801808007375cabbc80460920a0021e5cc2b400d023eaf4015c0803581001a04827021a704000e4735f000ac0d92d80026081d7850000ac805e085d2e900003081d408002ef741a088002081b4f700055c8030,
  0x837fbd0003c0803208000470957a4802a0800595077458804c0644d0000e08011470789a4806a08000a302dc0080b604144c002a081557d002ec0802a080098f00655c816604f7a003c0083160015e0801ec70db4dc806078fb3c00100801a51000984806e449bd80004440be001920814ffb002ae481f2080044508005290060d9000c209400003e0847dc0076080b7ef00025880080800a136d379880060bf8e250000048018082d0610000d48024625bdc00040803bc30010ec802a080169f002b98800e080075700fc1480244c2124000c08007610073c4801c0732e4004808001370352a480aa0801f0f001910802a24c76c00ee08058ab002be081ce08004fd04728c80380800e59010dec802216db5007080800371166c8080080c67d000640c4cc8000808111e50039088012081f3a90005cc805a0801ca5003440805208a0ee300003c8002053378001215fd9c0012080637f0012d08022,
  0xb782f3000004801c080083383db0480081e1a2c002232b7b8001a08007514717248028080788b001f2c8072081c67f000720801e08374f90004d480360800ce31c3e48807a083399500006480ac2131a4004e0804e35010b30804e08005ad04abec8014080c22f000e6c8322080031d0093a880b608203450001dc811e448ce001a4181a8800fc08130af0001e0808a0b30ac004809c39c00ae0800dbd3595e0805a081228d0007a4803241d1e8001c0801ba71f7e5080080806253000640805402d7e80018080cbb9003658806407da6000022754ac001251f3280024080026500d910808a080548f0081bc82322d07980176080e2870001dc81a40bccd400ca0800b2d02fdf080c008000bf0800295044191002608000ad01a2fc80280801efd13266c80080801a35032d048010080dfa30001bc801a033c70000a08022e5001be4801401b314009408000ef0fb91c802c97816c00240825ef70004048016,
  0x80380b0333d08004080357d00dc68801ec56d0c002c02f9ec0174080001f35f54c8198080e3c9000374808801fecc034a081321f0005788036082a605000c4c82ac088e3390000348004064eb4003008000a301d22c800c08054eb0003548042080017b018870806611cb8c00260807d3f007888800a03153c000ea380c8001cc50fd0003c031038019a37da5c0052019da00078213930004208d984d0000248054080044900dbfc802a0443d0000e08012d1000c34806a080fb2f000540806e52f2ac008208008ad0020a0806208006a12c3adc820a0803c970067d8804e5d6b9c02b80800e2f1ce2d482be1aa4000004080157f00127880d226471400323eca700018b0c6c0000c46a16800340800017269340802a1e546c0038089533b00008c80d60816c91000c90804e08012df294da48006080864d00031880c097a478001e0827d7f00012c802c,
  0x8006fd184b30801a617a74001208007c9002498800c08115f900032080660800dfd00a8a4804c0800f95067f8c8002080090743bb38800c080022d08004b100e02100060208ac00c46e8914000e3f69b0000c043648004808125030000f880484f8218006c0537e000d02bc8c001a60c96dc00240801bd70045d4801e023fb00036082995700007c804cadf85c000c07d67c00ae0801c4b015198803810b1e8003608016a90a05bc811424a7d405320800035080004f15a951001408005b30fbd38806606713c001004586400ae080038b0aaee080140866f6b0000e8808e080e37d000b1c80b00c65d400d62b95f00054080023bac65d880320828c3700007c80160801a3500f438802c0262c00004044268006008003ad027f78806c5ae9a0003e08040df00038c8024080bb4b00026c804640a5b0006808009710068808028311790004a0487e40006,
  0x97b1800500ccfe800880801c4f000ac88066080fc41000234813403901c005e08035ef0006a8802408000ef246a80802a0800d03006b04811a0801b91000a08805a0817f8300036c80540800293029c4c82780b9f1400125eedd800240911a8b00004080b801a970003e080008b107e1c82087cd5bc001e112e48000220ffb40006198718002277d65400982cd1c4000a080006524a830815808005ab0041c080180dbdf0002a080095504a1f4815c57d634003c0210a400420811435000158804005a498000c0227100006084f6c001202eec00018081b1c900009081020803c01005b2c81880800fbb004bec810008021c7000d2c837e080042513fc80801e082f3d500090c804e51c9a80002a84754007e1bbb4800fa08019150dd4cc81b0080033502900480b4080186700f83480021e08080060043078001024f9d8003c,
  0x7858c002a08017bf032b588006020fd4003435d57c0002a1d32005940801723002dc88294024e500126083857b000484801812b74c00041cf524009608584b10000608024537c4800201373d8005208316570001d4804815ff9c00060800a6119f8488012044184003c1260fc0014aba18c000a0802821009180801e080044573dc7c802402fa0c00800804a57000a9c800c0b9ae55000004803661fec8002e488304001836300c003c08250330000fc800c0802e0704ff74801e08001a30eb6e0820603da7401780839bbd00045c80e407a07c006601bc9002222e8dbc00620b273802ac039eb000b2246ef400bc0801c2b007a14800c0800aed0977d4802849d3c4003610c680001487fcb80004081b7d90002708038080047f1754e080ba080580d0047a480e445242c00ea0850a470000708034,
  0x8029210076e0803c080aa3500031880320800d0303a54c802808003d7040464802a0801a931e88e0803c0804c7f002d7880180801c8100a6c8804408001150178f0801c08001f7008778803e03319c005262d9a800e60805bf1000e14804c044034003c05de1c007a4a4328004c02c25000a20800e2f0ebf8c80d214cb98008408dfc0010a19c1ec01ba0808c7b0101588090080565f007ed880080404080084041600001e0242bc00300df3b400100749f4002c02ef4c004808016bd01a69c838202662801d66104ec001008001911cb99c8056a4abe000182afd70001e08001b108111c80ca779160012e0800c5b110b4c808203cd8000060d0b3c005402813400080811525000104803a0803dab0042a88024080035535a600808a3fac7400020806cf50036088018106ee8000401e6f00002080808d0064948060,
  0xd5b1001700445d000480b1ee00022080064d00957c80561800b0012408011391223b881040800f4d0021a0801c0803d33002328800808056d50304d8801ed30834000a0800f0d2f2d88801ed7868c000608000c150a0c0803608015d70081e480020855700078afa1e000ae339d0406a2080218501cb4080420e371c001808089db0009ac808808b809d000024801a0351980088068808001204524c00240800a6f0040d4802401fc5c00200808f99002fd4806a080031300c81080f02a2af000680808d71003c40803a080004947a504800e338d500094081db610005e8801208006a300443480080820f0b0010e4800c7a62dc00220803a1f028d58806c91e2a000300804e050029408014868f58001c02082001881b9ef0064e41cdd400b20801a5101b0f080260800f310034948016082d0a70001f8803010baf8006608046cf0009cc8006,
  0x26aec006a080160f00cfa88008059c78000a7c3af4005c13603c010c081c5df000084801e08054a900049880c00800047081fd883740826d8f000220817a4cad44003a08014b7001068800e8c5e2c000405433c001460bd5c002429e16c003a0800b1b0d12b0801a080bd5f000d9c81b008058c702506c805e085437d00006081e80804c7900193080580801459000d20802008002cf89a0a0800a0bd054001e082caa9000330808a44631c000c0867505000174804e08007cf4d2998801408fde0005a028dfc04f811848401a2080038b00e268801408000ad05a7d08030140e90000c373b3800160804847002484803016fecc001808002e30f4a7c8008109c64002a3733e8001c0801ca307d040802a08ce963000054806826650c0040080037700897c80060800e59278d90805a5974a40038290d04031c6e436c005408094e7000774825e,
  0x80ca010012cc8084081741d00210c805a23da980008080299b023308800608001b77aafc48010842934003208000ad080018d0a9df9002a226d8c00d0085736d00012c8072a3f7100074069fc800225986a4015e0850c9b0001788334080262704020080568858740016029b68000214e60c000a0d75b00038068ce000b808003d702f010801814e50000060802363001bcc800e08a3d0b00006880160952a4002a021fa8010a9903940096043bc8003422ecf0003c0804c8d0014288018069648006c8a1cb0008c0803f650009c881c80807fed000238804001f0c8008c855010006c0814cfb0001b88046080038f00af14807210a238004e36ba84014008013d900331c804c1adb7c00141fdcec000a08023a7004cf8805c0802b970064008046baea3c008a08005774b732080b4746c58000208025f90095748054,
  0xde504002408000e51317e4802608009eb0039688054190bd0003a0806217001374802a08057130003a88014cbe960005a41550400249d7ef400543d0eec001e080b215000d008012081af9b00044c80660d8830003408064ab000318800e396bb400280802d3b0010bc803e097040000a08028bb002ae4800c1e05ac00560823d3d000908800c2241b000840b0cf17000008801c08025bd009ab080cc080015d0ccb5880e408ac30013e41c90403c2024290012a0800161080048100af8d00480801d1b04413c80380c6931f00000480100ac58f500000c801a06b3c80018027608001208076c30004fc80120800acf03b2908040080048b00a9508266080018d00c6048006081f80d0002488030080af99003508801c081aaf1000960804e0800853019524817c080249b004d3c80a662c0400060aedf80006c14e72800242629200092cb32ac0120aa421402bc,
  0xa503000080804111004a60803a11273400b4080eb810005948018080187f02118c802a03fd80004a17cf24001008053630004a4801a01b00800040800d8b324ff0800e209f3c002808163f9000204801e0966e23000018803e08043570139ac80f40800e4b006ffc8770085c90b0002d4802e323c58000608001858698a4803e083787d000040801e08002e300725c806c52d6a400127aeaa8000cb290d0002a0858bc003a11bea800080801ae300fbc8807e168c7c001e08005cf00a7e08004080f121005c2880420810d63000624804e219a6800a803e7d8004802335800920827fbb0003dc805208231b50000f0800808457ab000080801608017e900738c800caab3a40060080681701785c8038080007f0236e480460b5c80005022dba0006a01caac017608000a7080013903392104ec42b6080184080006d2c7fc080bc0800c9d00cc3880549a6ee0000a,
  0x80f72d004258831622b23400960803ec30048c08090086e4c700006080200801a89021860803a080a87d00081c80800808209000cbc808406605c000616533800340217500152265ea400ae080160f00385080582664c001620826a190005948072080048b21fdc8800e111664000a0806f4d000c188024080141b0083a0803208001a50349dc800608009a9001f3080060800427082d0c808404d374040e08007ed81808080cc0927a2900003880182d630800640800f471395f0803c0801bf70cc3d88090080026b0179b880a20801a1709864c80120800e3b01c290805076b0d0001030c9f000980800025080051509920102e20800dc700435480ba0800e8f02d59880100b6328000c2cf2b0000608026d5016ca4805c2f2844000408001c1080027701394500300800e574b71dc80067a860800020800209048cec80160801aab0060d8801a0802db50012a481180803f8b000864803c127404001a05e7780094,
  0x802f41002820800e08003e50486448006081abcd000838802408001a52bf7f080040804f67002d4880060804b6500ab548090080067f0039b4801208003f10a5558801403aa90005208072ef0197ac808c0803109010dcc8030125504001086225400fe06441800301667c8000c05f5c000760807267008a0c8012080024b07c1d0807e2f9ae400380800d3d57083c80220805c87000300803208002e7042a84858c125c1c013230ab60000c3f06a80002080045d050aac806c7fc594002843014c00300218f40002080096b0045b8800c035d20008a08001b7335684801e28c510002841cdc00026081c513001aa4808e6381a8003e59503c007c39813c0006098034d00001880d8131d48008c08004c7003430801208003fd3b497c80a002c3ac00062fa96000243b48b80048252d9800f297ec340024098d8c0102,
  0x36d7f0012c12ccc8043e0801e17016684809a1d0598004e0800b2304358481200801369001554802608004930615a0800404ca88000c080988700d500804a080316700971c802e08002bd02c6d08008080038f05b000805a08134ef00014c80460802573053c40802001fa8000420801d3506d754804008038cf02cafc8090080040f037284815601ee10003208000493bc66c803408001b7031dac808a09cf9000c208020ef0202e4860c0f0ff4000a08029870080a08012080138b00c4a48026087a7bb000070800415a5a80044080006b0e57e080d008002efaae980800c0809283005118800208004c7035344801c0801ddb05ed94809e09cfa5100001080240dac48000632a9ec0048082ba050001b480240803d7501873c8156040cb8000a08001190f3c3c801e08000e5080043f01768900a80850d5b00004880f00811ca5001188814c080012508002cf024401062e08a90eb0000848042082bd1b000420800e0800bb92cf30c8006080076d0083f8804c,
  0xacc0b0002602b48c00160800481006f18804e0800c4106501c8006081f5af00027080d80800443089940801408f29a700002880040800503739f508014080047f0cd3b8801e02ca1c00760806557001140800c0801537011358800650dda400780c5184004408012293acb748034080e2030040ec801208001392fe698803208003ad08004ff004a550336819db800e408000250f1a8083e4b21af80126044014002880865c005408b8a1700009c80204fbcc4000608153af0001b880340b4e40000801ba3000040bca180012125cac00141c446400101d95ec000c08002a1c7dbd4801e0b0838003008004070094c8807e080485501c8e48078194124006e08001990383c0803a2f8af400300805d6d003ad4815c083e6b30002ac80e048c26c00281c509c005a3cc6f000420eefec0020080281b0035d4802a08630b9000098801c0800097080033b0ebe610068,
  0x8002d72b35908020262d5001ae0941cd700000c803e49b4a8000407f2f000200800d87068fb08012080adf50013cc8042358868000608018c7016814803c77f68c00700805cc900051c80120800283009420801e0805aa100029480720ddd0000381cdf900048081087d0016008028b53b900030080062b7a94f08050028af0003c436fe8006cb9f260000c656828007c03675001400800af1020b3080dc08022bd0f370880440ceed00016083699100006c801e0801697002bf8804a227804013c08003b311bf44802408b5240032aea1f0005a10002bd010f7c83b4080601101388c82b804c71400100800b65020184800e08069010004288082027c6c00300800f472e7a6c8024080028301af9480a40d22140010119814002a080121d013740801277aedc0068080175d03eefc801c080036d01811481988adc14001e2800003d8f3a8800c,
  0x804e1700582c80320800f310a0a48801004e708004a080754d0004048024080015d066e0c804208000a792dda8805e08021dd000b4c803804624400b80814ac100177c801408043eb028a84801008002dd01d0c48008081006f002b6c80ba7b3e80004e10080400280a043400142ab224001c08005d500308484080817d0b00009c801201d100001e0deef40026080074b78e798801808125c9000518803a08043e10509c480e6080183701cd6880f408001a502cee083d40803b7101359880060805c5100b374801e0800a5701775080a207516c004c08d3e4007a42d6a000040800859027c4880260800089061bbc801cbdfc54002608009a907a5d88022080650b001e2480021948c0007c02e57800481911a800960808eeb0001a480f808025f70005e4802e08017e9002f408144080132d053298802008007270120e8800c01b0a000a80a3f700028080149911184081700e9da00598,
  0x2eb50001e080060d005f9c8018174ca4001e074fc800f4533700018808002a5014630846e86864c001e0805e49001088801608001f725cd9480b4082cbc00180800e590251948056145258004edacb94017408000830d648480a23dd7a00052032bbc004a08002e70299a88006085d25700002c8036d099d0007c745cf8006c0804d830014a080480809c7f003090800c09b3880012080569b01347c80120801b411d5fb080980802f830aac00808a080103f0065a480120340d80052504d44003008001eb00b1b4801e081059d00013880244472400012080b49d0001ec8012080005308000c145823900364dc9640068080ab050004f48064080179500143480b4080739300299481080803bd100b48485dc09c535b00000c803e3bc618003008013d5063938800c08001192ab210c01008000971d23b080080f14e0002a08065710007e480ee08000e3041070803e113f140094,
  0x8003a9005c9480486e219401020800259ae0330800e02a3ac005a08000c102086080540800e4b00f83884bc0800cb900cbc0801c080195b1849688066080004908000a703fad5000c09d58400484d931c00a41911dc005e080050b862bf0809e080842500710c806608026ef010fe880061fc484000a2ee048004808004d50b94d8c01e0800b5d31e2dc803c08000e906147c803c080d53100396c801402d76c001c08b92c00180286d40074c28e8c001608021c1002aa8810810000490a37e88044080a4f3000ef0803c08012970ba0f8817a0801ea100bb9481ce0801543026fa880c40800fad01abe0803e0800337009b14801884643c00e24bdc5000480800223017d608060080023b0073208266a3732400120800e8f3c4f108022080d375001a34802479f284016a080141b20f15080c084c41000880825ebf0003c08018080d8f5000510803008045ad0010b08078080079d1158c080422db4240056,
  0x875a570000308014995a58009408000df08000e90f2941008c0800b650fa4d8801c0800eb1288450802484fee800360201cc000e0801c7301bfa085e8448b5000240800985051428803008012fd0386d880600803653024ff881000815c8f0003488012080869900440480cc4bddac005a422b08001e08001f3265cbc801408294a9000074801c080020918aefc8068024184003a4703280006ca143c003c08008f5003f3c801e08000e58401f880720e5cd400061974d800060808c1d0001ec80bc0876beb00002c80161a3c88008605efdc00400807133016e9c8026044b600004089881b000018801203aa0400240801b6b0018b4807e0817ff9000b1080180802d61025140800e04a30c00ac041ae40026080009708000a7923181005202226c002408009f71ba134804a0f9500001c08177a70001c88038081073f0000e8802e09daf4003c08052ff0044f4802427c144003c,
  0x2560800780800191072618811010e058001805acb8001808004e110c928800a0a2e94100000c8060b2b8ac011427cf3c039e080019908001cd053481000c889b58004c0800683399a50800608005a70099cc8024136f8c002004010c006a05c0b80282091adc014a080041b02af30802602e6ac0066080042d003958801c0805e39006a80803808003133f80b08040326af0003208017b904592c8004080ce7b002d84805c0802b3d0056748072080582d01a408805a08075fb00be1c80880804adb001014800e080116300be88801808d5d80030080a5cb0002a8810e08045af004c54805202f6b80062032f1400f00927ac02ca080055d0057e080be0800af10c654c80620800acf009ca08034080006b081d98802616f58c0042080015d18d3e8804015fcd8006c080049d1dd7b0814c073ef8004e081a80900017c80340465fc003e08263e1000688805808000fb024078803c,
  0x8002b31000c880380da0980016082608700006c80140e035c00580802c81000654802c897d0c003a0804a8f000648805008015cd00668880289c9ee80044081d11d0009b08082c654e40008067e5c008805766c00187bd7040050088fb8b00002c82340bf3a8d0000048064088647700002486ced9e9b0001808003b32d7240800c0808b07005e88805e08006f103b1fc800e08001fd026090800c08019810141b880220803f3b00383480a808011a117418c804409640030000148016050bb0001404ad980016080f5830003cc809c05f334001e080020b028cf8800c26c1f0006608b1340018b926ec0066080074f0057a8800e0bceb79000004804608007c302fa6080621cd09c002a0a0d68001002acd8000c080387d000db0800c0800e170032888026081763900196c804e082d3650000508028635100000e0800da30016b480180801a9300520480be0807673000eb88108,
  0x76af3000040804d1b00139880440801ff303fb60805e080042d710e5c809008001d330b46c80200800805065144805a0800a9f003bb0801c080061f0090488002087f73f000064801e08000ef07b868807c08a60bb00006080da3cdd24030008009fd00795480be1990b0020c085390b000158801c08006bb75126080060807b01003fb4800e080a97f00201881000800641235278823c080a135000a0080040800cfb0a0a58807201bc6c0036080e92d001b78801a08030d705ea14802e080047f007cc880442494f000166cdb9c00562518180004030b7000800802ac500b8f08024022ec8002205e71c001a30cd3000180824755000ac0801c0800397c02088858a030eb40160081348d000384821e08008597e78888142080036d0a62cc800e080014b613bc880040800b2d006b708024080042d009828803c0450f0001a45c3f4005a0d0508001c0806377000270803c1cf758003c080125f003f00800c,
  0x10000130c98d080120802bcd0bf1e480320809e5f00354880360801307000f1c80244f2eb4002a24f82000465f1f0c00480802263006d8c800e08026dd0009b8827a0807b7701895481e608005e70085088138080326b001158806608133790002f481560800d21029a00800e023b2400162242c8000e068dec0042470018004e080124700c2848018062b7c000c20a46c0060080050b21ddec802ad17760004e0a96b401c005f2a402280803b0300182480320849ff900005080b86d7be0000608016eb024e6480202e6d8400420800af3001f3080608111b00018080a021004d2080188dc7300024089038004208050d5006cbc801c08004cdd9aff481fe08061cd01161081ce0800a49088d04803205ed900018096c40000a0b445c001a03156800721184cc001e2e4518000c080049300ba408072080b5010056bc8018054f8c001e,
  0x5d9dfc00400871e5500002480660800059028a28801208006170038c4809808000fb012ebc8012080cfb3000760801e0809ca30008ec802406e714000420c58c00c208077c500229080460800b51027264803c0ea26400bc2063cc008e08002dd0197e8837a0805f35006f1c80660b51b2100000880b808001cd159978832c0807019011cb080303e545000be1c29fc00207b9a94004070c5b4001e0802c69002298802408014cb0f5eb0800e29e214002809344e300002480087b5c74000c080062b016874800408009712a84e4801a47f78000220801b410022a4801a030328002e34f6d4010842cfe40132033d3802c40800709308670839e0531f4011e0800f4f0074b88048081ed970000d8803208041bf00a62480060800b7b0f49b880420803a6d004a84803c03854c004e080076d04d2a0804c0776b80078088f7fd0000a8800210859c0028100004965ddbc802a,
  0x8016690d2d8480160805f99000a08802008243e9000968845407551001680b21a0000c0801d4b022578800e08811c100004c804c100001d6b7684800e0800cb50033c880a208009490035fc805a080157f1129c0802808002392f8050803e081843f0003f480160200880036047db4001a02b9d8004e04214c002475608c008408004cf57e84c8016130530001404fb080024133e20001608003f110935c801808001371270d4804a0481900006080146f00289c801c0801d3900ae0c800208003a16ba8188004123f600068100055d020f9080c40829db90001c8809c0800a8100f270808c0801d230009c880240831e95000050803608008db00d6948018222754000a08152950000c080203afe8000660800c5f001b3481182f25e40182051e80055608cb477000024801a080079f00abe08076080037100609c801e0d6098002008002570409488016091644006c080011b02d7448068,
  0x170aec045c05968c0004080085901731c803808004090079f4803a0801697116130800e01d674008a08003ad0b1760801c080114705a9a88018cd6f9800248c9cd0002a09b15400680806b27015224804c080008bb7f3cc80180800101080015104488d00900a2954f00000c804a08059b100047080827f1c94003034937400180805c0901e2f48012095a3a300001880660800443005a548006340bc0009e0dea84001808075d9002b54824c08031db003ebc806604c15000240ae1a800d2022e4c043808118cf001f3c81aa0800ab542a34080300800923004ae0800a081fca300015c800c02c30400320751f00004144f18000c08030a30089d0801e083b07500003c80a202b4100030083fc070000f0808a08002e77183bc8054080009d0f612c81ec080151f016794805608027e30005f0800a080051500882c80960806b23000a50801406d858000c08be1d500007080a6080006d19e5648020,
  0x881d130000608320080094912026082520450a40028080302900f15c800202bd7800360807ead0047748006080e72f0015b08058080003b13b540804208029a70044f4808c083cc2300023c804001b3240098667d9c00ba0815f6b00050080280802ccf00e790801e081e205000fb480200883ac000a27ed60003c25a3e800068857bc0254033224006408042cb0067a480600597cc0020080033500705480e408057ef000eec8364080111501698c80fc080033d00dc1480080280f400280988bc00200800ffb195d0c80586cae24000e08005950725088010021bb8000c080540d017700801854f2d0011c08017950016d880101febe8021297595c007eccd4680030a7f168004c1486e0001a0c4a2c00b2089a633000018802a08014a10f756c80020806dcf006ad080060804dfb03685c80101af72400da0d8dd000a808002e302b3408126,
  0x83152f0003bc802e08116a10007c88048c46c38003c0800f0d010950807822e840000e0e0c44002242daa001d6080be09001a7480ae08039b302f63880700801dc5004e78802408001c118c63080da26837c001008039e5010e6c801a040a38024608005d19fe99c804c9542c40056aee8d8006a0806d27000b7c807a02e5d000ac02a348008a080064d003fe480240801d2100087c803c080010100f87c803e080033d062638808236b67c01202ad59c03681fdaec0034724e84000208986b70000988018658cd8000404aaf00002d6248400f005479c005e38bf50002c085ee770000b8802a0893c07000034805a096b0e9000010805a085833f0002ec801c0801a3f01beac804e0804d51001248824e04e8cc014a080011b033838800a04527c00b4079b6c002a080090502bed8808008004b1003f988036201194007ca87e0c00d2,
  0x8006a10294f08066c8ba1c007a7b27500004274068000e16562c00060812649000b00801e0802897008e0c800c0806791001f04800a080025f15a24880620802033010bec800410004c10b0f4c80440bf2ac002a08003df034090803008005db08006fb0045b1006608206fb0000ec802a08085eb007db08010085b0210002d0808cb9dcc8001e0801bd7029cd48030081c0c30018dc802a080316d002d2880a80821781000278827a221b44017008004ff0512d482320803b7b049bc0801a0855a3f00016c805209355800fe02275c000a05d708007222a154002a0800a6f9520e0800802a370000a080003b03c36c80ce0802dc702b460803633364c00a2080fc9b0025d080cc4bbc6800b808001eb0800397008bc900540802405000a8080c608001850800679015e650032019e1000400c303000260800577008ddc813208001af00a6a084440b1008004e08002ef008aec80040806689000e94803c0800ac101dacc8014,
  0x1b9da00078080052f128690804608026f5006a4480440805c6f0073dc800a080285d0009d8802602f62c00400800be90a7a0c808c0802fed00397c800c0801e0102a584805408061cd005674809c1dbcb4005e08049e500165085ae0fd4b401f0080020b0407c481be034c1800180800161060e08801008000e3031968801208005b3003dbc80421a5f80001e03c69c004a1001a030013d0805208027350367bc805a087085b0000d8809e0800dcd01f2a4801216b278000c08025e10f7960801c0817aeb0004388008080017f02a278802408002e700f610800a14a90c002c770494001608001f304918880e64b7b5c001c08150f7000144801a0800a7f081b808006052fe4002808003b901020c80140801a2f00a85c809025f8440196413d9003600c89d0046808004ff0337e0802608151db001cfc80720817aef0008b08004270138005a0802f1100b58c800c0c957c003208130cf0003e88064,
  0x8000f1026200804e68dfec0004080012525a49c803c0553bc000608256b50007c8807894093800920801807022cb4800608000c5088978813e4055cc06ae090d60004608001d300dd94804a378140002e08005a70526ec801439e024002e6483600054081610b000138803c913a4000680800a630032b080580738c0002001a600001ead0134001626c238004e080020b77c3ac800c0800f1701bc84805a6d5690008a64af7c000805461400040800175144dd48036032f88000c08000970df98080540612180056066314001e08155f300253080703de5d0029c0e81980090080148d20045880100801115014f2880121b1434007a01978000400802f810018008608080097715b75080882731e00012084d5930000fc8006d75770000c0801ea10020588008080f7f10001e8802211112c002a0232b00008,
  0x70749800ea10fa8c000431982400380814e9d002b6c801c08031d503d95c800208013ed0025708028080016701e300801403a9e8005e04ff140018082ca4001a6457e800a23968cc00180525a400120807e790144e0809c04b5980040080007f0438d8801e0235a400563a6780002a08014cb04e584801e08058f90014f0805408007eb01e928804c0b7750000c08004450614288042ca6284002a08000d3044340805a0801d4b02916c802020dfd400dc080021d00690c80b0080128f00d4fc811208002d70107d080565a5fbc069403b8d4005003aa4400160804111001290800e080c133001204800602a488001008009e30039a8808a03a2fc002c08188090000bc8034082a42b0008dc8038323bc4005802823c00f618a008001a0800c91359044801c16a7e400b008608bd0001ac804c080169702790c802a08005290039f08008,
  0x800653159228801208000ad43bf0c8054080044f00a854801e0f3a5000240d2618007845076800360fa1ac009e09d19a300001080b443cd48003a08a8f5300003c800808004a901906c802acbaf700046323cdc00d4080c8b70003ec802a6800f8001e080480100ed4c803a08008dd2fdaf880320818e7d0022e4804c07607400a22a2e98025202859c0086083989f00018882a008001f33be9a8828208024bb0854548060b0e9940016126df8002c080135d00c4a0804c1fc0980008081387f003658807c23c34000080895299000050807005a030000c0806697013158806c0a7a6000060800101467ab4802cbb5acc001008003cb0c6e3480245f10fc00ce0800e7d006658803c0801549350200802a4e74cc001004080c000606e580005408d078004244eb9c0204af2abc03a442aa6c02ec0804bb300425480aa,
  0x154d0c007c03f594005608000b301e8c0800c0804a39003ad881b676c1a4052c080151108ce148134080cbb300052c801608a76a5000030806e053be400600806b590017fc80340e8ca4001208000d313c428800e0bc8fc003a02a43800aa082a67300005c80169b84b800262ca98c001c0800a993997d4802c0800821004994800408002bd005f4c80ba08001cf02a0c0801a03da2c000c16744c00ac3433140018080c55100057c8078086a5890000cc803e08000a708001eb059601000a08000ef039e7c8008080082901eb7480220353e8001e9885e4006e028480030a080253d00119480de1c443002400800463005a30830e0800185057454800a08000590800107441601006203251c00480801021002594800c08086b3000e8c8006096e080018387a78002408458870000d0804c09a6a9500001880320fe05c003a080055d1241a0803c237f48003c0800095019a10803c,
  0x83b89f000054801e0963c63000018804406e780003a0d3224001e08018130adb50802c46ed88002811551800ce24d51c00ae0800be9338a50802403acd8002808004a902b158800e0800b037eeaf4800c0203cc009a08009718161b080540824fcb00013880f20f4c9c00820e2ce00018080215b074910830808001332852e0823875ab30006e023404003c048a24000a3ece08001401bc200046080a135009b7c8002080696b00827080240467a80004080019100cd80801e0301bc003222f82000a00800fb51f1520828e080062b00de8480fc02a15c00026469a8002a86f14c003a08016b51095c08014080100f007fe8801c08000490376e0800201c4ec00ded8b5600022080009d08000e9093c55000208c5e5500002880842305d000240889027000088806a0800a7b00ad94804408d22c003a08000e513990880a40800a3d784e508006,
  0xaff4c009008da19d00001c816e0a5664300000881da08001f3b8cb3482fa21de7003a808004690f7ee0801c080028351feb8801408011a72eb340800408029bf092f58802a0809e5f00246c80300806a75006aec800808009c77adb54800a6b21a0001e080dbf7005b2c800815597400ca080006b08003a106ae0100320808423001b1c800a606198000208006a300d5a4803a4bd2f0000808109b7004d0080d6080059f011334800c080143b00ad04804208000ad2cd558804408073610002b0801652e0540140080037337b64480de01d0680010085c875000228802a50931c0054afbad4004a03c9e803a608050d50112448206035840000a4ba71c002a080c3e3004338807e080130721eed4800c081d15b001374802c02285c00400800af1001c14803236a3180052080006508007bb02d9250020064e8c0028019a7c0092080752501157081ba0808fef004344803e081e6490011c0802408016190096b8809a,
  0x5c874002c0813b49001e7c802a4325d8000c032660008808211000607d5a1000cc080e0b70030d8801e08048ef03c09c800e11a5e00016080060d8760e4804208192590000f08018080e63f004140800e5b09cc007023a5dc0090080467f03387c80ae15e178002c037b7001201f83d0001212c814005408072d7002b04800a0803b89018570808c0800e590299f8836c08105cd002320800a080e1bf00015c8042081569500028881fa01df9c000c705f640028080146b07c49480300805e130008ac801e0808b570112b0801e02dec40036bb9f08015c080123701b390810a081b1790013f482bc080001708002a53b4aed003cd0b714001a02f228001808018eb087178800c0812413000d708040080d1ff0031508032080c685001c1c800408144e9001efc803e0802069002a08801208005d164603c8022080281b0c97e0804e088e3c000cd7b68c006608078a10035a08086,
  0x802fcf000eb8809c08027530192608024080001f4007b8809e080d9f1000224800c080762d002e7c800a0801951004dd0805008002bd00dbb0801c092324500001880066f261c0056080010101a8608046139aac0276080247f01ef78801e0551f4003c08006a3003264801409400c00720263d800044aad20000e39832c002808009f70cd914802a0800305385b60800e025d0c007e0800a130421e88184080011b05664081c40802485001cd8821c04ea00006c0801ff3002ae880340807d03002c40802c0800f2938c6788054080035f004fc080760421bc00662fa0780060080797300172880b008021e90ebec88162a91a1c00780803d1f0057f4804008244210005c48012033270003607b1bc001209e10000601be640003c516ca800963d418400b602aad001e008001e708005cb0106d1017e09440c1000024803e0800907145ef881981565c800344403a0001e,
  0xb552e30000088030080051b178138800608078590012dc807202fa68006ac4b2dc00d206f9c0000c08003b301d628801e05f7e4003008396ad0006fc815e080220f017bf080181c6120058804b130030c08000e316eda880041000277039930804801e120002408000951b8e38803608018b90179648018080bfcf00a38c800608000df080017f01cd71003808007cf019a00801e0801e4f0af94c80300801c09000994802a08003c713ca908016025c1400b6080a9bb0036e8801c080036d026640802608006b900571c801e1a1008005a0800d8556794481420800223007680816a17c5fc001c2bd3dc000c08018b304965c800611ed100014080079d0b169880045983e0001e22d31c003011a1ec00080880cc0246080535d0008c8801008143c3001ed880c8080023300e618823a0253c40046052668003c08001f30f594080846d08a80012080646701ed2c800c0800cb540b3fc8012,
  0x8004191e8944803608002417af380801e08004cd09cfec80362075a800346e21700080080a1fb0004f080f60801c130463548234080035f00d7e481ec0802fab001004815c080083f0050748034100003d43ca4c801208020630a860080200800761002bc0803a040cbc014603c2c001fe08020ff000bfc80060805db90039088016066eac0024115554002a0800cc78a1dd08050080033b006950804808000b3080035901dfc1001c08011390067988048080e1010002b8800607eb6401080812d6f000174836c09d395700000c81500800ddb0efdcc80080e00a400ba708b6000ac33ae78000801e8780096080090702f704801e0801a510012108070084b70007808001d308304080b608001fd015164804c0800761bc7804800c0802da902b58482103508ec003e0800bb702b408801e02de74007202ac28001244e21c002a0803e0502f6f0801808009a9036440805e0804fbb00081c80300af8fc000e,
  0x8d6040006111388000604e0d4000c08010210a664c838a21c790007e064d6c003a08021dd0017408012090a89100003c80182a85ec0036080014b09af80805c811d480040d264080006054dbc00ea67b88800360801c8b0056c4802a08dec190000788054080004f0800071b74e010056080277700b504802208006c5069b108032080038b00efa4801c0824f3d000ad48020447a94004008001a30103a48074080169f00316480280a27bc00260bbff0002e01cb0c00568d41f8023808015c5035f2883c6cffccc0240080013d080027704569d00320a419800120805dfd0091e4802e08000e50b8b1880540800257014d608132080009d096da480320805c0b002d988016077de4000c293d9c001201b030002c080ecdd001328806410000ef11d7b08074307e3800308791e800280801db300bda8800e0801a1702a2848156080e46d003c108030080974900b4708012,
  0x53bd000820863de70001d480120800049080068306f2e900205277f8001c0804643000c30802c47f7280010080a1c5009a38800c0828dd500084080781ec930002a08002c501a8bc8026216410000c43b1280018b783a800780804ce1008de88028019f9801321723a4007e02b45800440804a2300164080100801b550017a081a008012232265a081025c048c003c1782a40004081642f00018c802002110c00120a8add300000881fe086c5fb0000ac80e2427668039ea24d0c00220391c800a2080071310179c80140800a677a7e0c800a08de6ef000078804a043394002208058df01b960801a0803c010025ac803c1c93c4002808007b5011ab4803811fef40028080582b0057e480a208067ab00156080c63682ec004e08009c71e24d880180feb680026080041b00c54480a008b932d00003c82425973580160080040700cfa8805008000671f88f88012,
  0x8010f3001828801615fccc00ce080006b080019915d51100722279ec0042067958003a08011d1028d4c802c4d18ec001c0a12d40020102a1c00a2026c60005808915fb00003080140804417000ec8803c0b519000a80800be1019b408054086e9f3000038804254982c05b6d3ba98004e2e9b54005ca2fd9c00240800125080022d0101fd0028021b7c00c8cb8c54005e52f1100014080010f08001670251f90052080636d0030e4808c1a28ec001208004630066c8801c2f481000180800013ccc000802c5ed7f8007c08003f502a690801e0fd464004408013910c75ec80660801145004ee08088080010d5f01f0803c6eb3c8002408000f108001cf0531f10036085950d0002c4800e05c1f80048088306f00005881724ce894006c426e6400480800f7f001314822404960c001c0800bcb03447c800c08036ad003dd4816a080041b4dea8082200885b3b0000c08428,
  0x89765500002c80660800581008ae8807c2b78e000e002b06005be01d8540270080127d00bb648030099afc0004080489700606c800e07ea00000c03ca28000408023ef06de608042080009d04329c8002042998000c080e4b5001340801e0bd041d00000480120801de1043720804c2330880074197c200010080045d01914080180827be30003f080ae2c71ec003608005290051a8804e08001eb1375a4800c3510e400140ba3807000004803a0800047214e18801e0804a1d00eb1480260a2406f000010809a0804325004134804e262e60004e0800071039edc8036083506f000288809623994c012e301fd0000401d6e803ae0800a9f3a35cc83ae19bff0004208020c30405fc80ba035508000e170434005acb7218003c6d081000181c19e0000a092956f00002480066b6f40004811b6b0004a08175130002d4801e0800a9900982080e4,
  0xb03f84005e0802aeb000768804e0501cc0012accfc800420800d69122d3c80080800a13090044801c08004630bd6b4802a20cb08006c0800059039d5080b60388dc02748118fc0072081d0b70000a8805608017ff0870dc80400800e4b0028bc80240803c170022ec806e7788c8001c08005b3056430801a07636c00120800f6700fc98800a080074b010a1c80060800b650067f8800c080033b2bdf4080362b6134002c264fac001608002873b0790805a0802e0d019cbc807208003550686b8808643ba3c003c08004cd0085b480cc7d5a9c053e3d57e001340801e2b06260882b8080095f12c9e880520804e9501b9cc802a080bbed0095d080021d9f3c001cb176d4000c08d18a900002480186b83740020335a04000a080258d0010688066080217d03b27480060801a2f0a5f60802c08293270000f8805208003c70d452c80420f9060003608041bf0207fc805610b0080012,
  0x22084801460d4bac005a1a01f8007007b378001a04f3f40004c4dd0c001208000ef039be8805c0819c1b0002608028064650001e476c7c005a100920003008001c908001eb024cc10026080064700505c8060080100f00b434812c091d385000044818004d3e4000a0811eab001b7880900663d80002cac5bc011208008dd3e1600815608011c50023dc804808026c900060c801a16ccf0008808000ad080017f0979810042080024100bc3482d2080085d006c888178d73508000c0800095080013905343100484d49c0005c248d680012080cf370086a4803001b454034208001cf036400802808051250356d0800e07ca84000489a9fc001a080ebb70002d8800c0781400070080017b0137a080660801feb0582fc806c0d88640002ce1e380076b48004001a08033fd0011688360077c08004c08008db02d6c080ea080083f0085bc801a38d698005a,
  0x80006b032394806032c97c004a08003e508007e10053b1003a07e6cc001e08000c78ccac0800601a664000202dcd0000408018ad097848804e2349e400144c583c00521e5c40004a084f1400220800035069e58807e0a7152f00000c800c02f2ec001e08000b501c6388008080044503b51880180801d09174db8806a92a6b4003e0bbb98001e08027170007e4865e08038e3040a1080c80800b650023008004313c680006080e329000924806c034fd4003c03f09c00ea080562f0026288024080021d11ec808068098c74b000010805a3d2404004e146fe000282aacb000020801df502a04c803c0c12ac00880802f41044d0c806e113f38001e8051e4005e381bd0004208001c90998648038080099b3833d4803008016d9047834809c090e961000034811e080392501e3d8805a032c3400624639f0013ca0828800e00802987001da88250,
  0x8061e1006268812a52068c006e08055fd001498800a08010e702ad74808c08042cb005fec81967d3f10023c080023900ee488028080001f2f5878846e0b2f44002c080cac9000554806a08006bb75ca208018080e8790007b08032685354000409e574000c158bec001e080037741625080540800ef902f0b880480242e8000208001674f93648094028a64000208001f700dc4880342c6ee000542dd1e8005c0800a8b17d7c08036080fbb7000bd4804208022210043308052644db4002a17f1180014a07ab00060080e8eb001810802a2b62ec00106730d4006e08001b1591a6081260833cef000134830c762a2401500811f630029448004082a2c500005483b6265678002e01a76c000c08016c3000b7c806c06c39c00200801727259aa480760800b292e4d90800c0806ebf011b98804808a38f7000018804e080008907047c8012080006d02e1b8801a08070e50002b48028,
  0x800407178c0c800a08000c5075c60807203894c01fe080028103ee808030080264b0a94a0803202d094021a0968e8003c080a0d90011d0825a08016f701d56480341923e40012080305905df3080420815b47000c9c806608007456fb5808048080004f5b8db080f6080a33100546c808c08004bd0085dc80485bdd44001c08017ff005b8c803608009070fca68803e0815871001ce480240b3d94001e083653f000578803018df180022396e6400925ca6d0004209c481500001c802207678800740801543156f40836602b234029e1df6b8013408002f500847080240802f0900bdc880100802065000d688012080352d000864801255c620003008003e508b1408014080e58b0007b880160875f3700003c803208008530114b88030080d577000dd8803c141010015408004cf144b8880020803af3005104800a0800199319c50803c080ceed000168800c0800e09044be0801a0800fbb00a504807c0360b4003e,
  0x80001310bff0812201efac036a099594300001880cc080007f01eba0803c0800371080062f00925900301c7b68002a19a7840032080048b00f6508012096f6400766a38c0002008000b53a2c80802a105c4c00060803a67014fe0802a0800d550b4bcc800a080b40d0004388062104e1c002a08000670800185046821007208001fd3e642c805a08001cf08002e30191390058080586d0011b8801e1731fc00f20803ae500162882a6d8ec74008e39b6d000180810cd3000120812c33bb68009823b6a8005a28d32c01f804bb9c0168230dbc001c081c385000bdc804476a0840022089f0af00006080d808002e302e770800c081176700349880064deecc009c1d28cc0024080003b086de4807836f2f4003e08031ed000da0803008002e70872808034100006b204c18801ea5bc0400623eaa58005208000e394bf3c801e0bfef800480800989049ab8800e08026c304a2e4800c,
  0x39954008413f9a4002a08002ef2267e880300f766800500833ab700012880a20802a2f002bb480120801183046570804c10af280020080a939000a28804e080124101926480340b393403362b945800ba4e7854011a08005d10140a0805c15b0d8006a13a334015608001eb008b38801208006f118f35480ae49528800b608702cd00002c8040080112d00b724820a86e09800360808b130002dc802c4b494c002a080065300a870800a7446540032080013905a848800c080055d0041c0802404736800060d3214002e0806e750002d0804a1e646c001e082f4fd0002c081625eb754003c080201d0160fc81260a8f7d100000881f2048044007c0801a93000a5c801470a914009c0816f130012ac802208016130404288008020c68000a081c6210013a4806e2a0038018408098cf0002d0801e080061f00a4c48008037ccc005e0805b97001c08800c,
  0x844c9300008c80460810da50009d880120800d5500825c80368cbea8003803836800a208090410055b4801208006ad00b750801008896ff00009080560d0da4001e08028810043588004080052f0f8ee080540802f4d0010c880020808e0100035c83104000003798334810e1a5d28015c02028000624a743c00a0084761d00003c804e10000137a56e0801e4837a4003209ebc0009c14a778003a082d9f7000054807a08008dd00bf608030080476f00034080120802acd013aec800a2ab77800aa081d50d00026c80a20334d00010080041b03b250804a081250500475c80282def7c00c013263c00bc28bee400b2214cb000500805d6d02c330802a080037702d1b4805a08005bf002678800c278a70047a080061100544c800c0801675000b24801608040a3000d3880240240900090080398300561080325dc0d4007608054130116a0805008001af015ac0807003a2600006,
  0x8152650012008126448ecc0170080d7ad0008fc80160800943014838800c08001a3654450802c09fd880006b3e75c0004bff844001e04f8d8001e0805a29011de480560800c2f00bb0080ba974b04002a0800dfd06794881b60b552c01a208002f907f90880f208002e7016544800408035c3002c348008080e6750006ac8030080074f0047548036080096b01c3c0807c03fd98003c03e1f001d62204540004080017f0800449027bad004401fe8c00b408000c504d47c80580806a670009b48038083afc10004e483280800029080010f123ce5001e05670000200801cf30007c0800a0801d5d002424805078e294002e201cf0003608046df0102e4800e080015b08002c500f309001e1e18d4001004ad9c019e0800bb7001bf0806808002f93173c0847e2d852c007a0800c9d001330800408001cf014b98802408002e3ba2b80801a080010f2eaf2c805408078610155ec801208000c7044380821008002333eb2a0801e,
  0x86485b000158803608039a100166480beb7579000549053b8001a075b6c003423382c007a0800119080026503f0b900ba080280300196c8078080109300ab6480540801f850c670c81fe04dcf0005a08027e300880c810c0833f910001a4824e9b0bb800520820411000ad480c06cdac403200b8f61d000004804008033eb008274800683a82800360806971006714802008000b3029aa4805e08002b3058350801e0315b4001a080002f0974008040022f80001a0af76c001c02193c006e98c6f8005a080201b000a1c80ca08063b30002d081880801c4f04a4a081d40800b8d014de880180801999000968809a08007d367623c801a080f763000160802e01aff400181abe0c024e174d180054080026b5f41d0804899b74000e80801b9d0008d080ce085843b00002c8028717e1c00247ad0cc000e143060005209372f900003c80720802543002c58804a18a73c0082,
  0x80045d0032c0803a08003731b4464804a080013308001eb00fc69004e05e694000a0c96780182021af40022080001f1016408030080a0f30001e0803215d394001ebf6e400012080017505156c807025407c008c1a890c003a08000710a8ff0800242c5fc00e8ae91a4003008004cd7f42d4800c53d3e4004e1f6e18003e4d5bec00340801e6d0fcccc808c14bbdc001c089af3f000054804408000ef26a55c8076080035909ca2080140211580034080631700e790800808021d70142008022081650100126c80a208677fb0001f8807408001193fe03080f408096a7004b1880ae0801c2702f67c821e0804ab1000eb0803a06c18c021834b94c031c0800503007c74803608005d500b718803008b30cb0000188008080a213001298801808018430779f88004068820000208bb57d0000648082773238001408018c10ef8d0803608024d70040f4804e0800ce30195f8802816db080020,
  0x800043080023306e1b5000c0a14c6d00000c804a3342880016080030100549c80fe08046e500b2a0801c2990e800442b8220019208000ad0ca90c80a2025d48001060f4c800a208039e500144c801407b614021c212e8400f64e1f28005a0803a6304e3d48064080115f000e9480783f8cf4002a9b8818002a20abf40030080283d07c164805408000e506042c800808010b1003524800605ad1000220cc87c002a0800bcf004758801a09d0940160080605f00054c80a20807885000300813a813e9c00f40800d010424a480a2080041b02ffa0803644b50c0050080079f14501c800c08165410000dc804004845c007237eb88000e0803c0d0038bc803008574c30001f4800406635400b0092b79b000014803c08003b301f57c812a045258005a08109e7002484803c080003b04e12c803eae8f80001206edc40154082d65b00005484e8080611b005be48012,
  0x8019b100c03c80140800841020444802a0a9e20013608005ab05e4ac80320800cfb05393080fc08bf7802f40803ca7005b108142114c84000c01d4b4003208040b7009350806a0800151080016105ae65002a08000c1067728819a27bbf4016c0802849055ee4811c53bb2c002a0807ba1000370800a08070ff00279c804e08002e7aaee00809c09e83800680923980018b5eba8003c6b9150000c0802d3b03465880040821b5d00009080380800647016240801c0ca66800964a82840120080d28b00021c80b6a54d50033008000ad041a70812c029cf801ae08010e70d5054823c019dfc00b808039bf004ee48008080a58b000a0c805808000890ee32c800e0800f950045c8803c046ca0001e4f18e40060080010108001d300f44d000a080025718d710800c02e038005c08048e50071808046c2ae1c00602189dc002a08006071a33a0801a080b6ed0002248028792aa40054,
  0x15e898003208026c90e458480720800599091ab0804c080121d007e1882280825a6500040881ac080006108000bf261971027462fe98000e081f69700162480122b0f480040080013928d6b8807e06ea3c007a081c91f000838801004894800140cc1d00096084031900040c802e08006a100cf48816e1dba64002008004a901457c805a137b28002808000ef0312d8806008db85700001880ec4a347000540e6ab8025e08001f7021374836419d6ac00300800e7503915c801868672401160809073005ba8804808016eb0859e88024080107b00d930803015a370002a0420f40040040284003c4738ec0026080cf0700071880420c621e5000004802e080042d0743e880301d86f80042080059f47768480a208dbd000cc0ebb78008a080099b0228b4802a08002ab059490805a0800101075e9480560800f5b04b1908046080016f153114805404b6b4003c0800527020e748054,
  0xce4da800224c64ac00600e8fa400321637e0004e095ecc016608030fd0332e88012080068301014c801ebe5a680326080c9890002ec81a21b10f8006008017410a2528801808255eb00055880325f8a44000a173ca000b0aac3c000be4f57d4010402b25c002e071be0000e08028c1000644800c08169970020448136d7c1c00098c39d9000526be04400e416ad6c0042080096b035e20805a080016708006fb00c5f5003e0800a7b2b4170801208002f93a1b1c80220945780020080a423007768802208003470de264801e1dec38005c01b53001b605e66c01d208113ef0003008134081ad07001cd880d00800c7700f9d8814009753ff00002881440dd99000ee081bd450000cc80260800949348c0880d0285468003c0801241004950800c0ee18800021be38400a809cb427000014800c08021f100a0e4802e08004cd1d74b0800c,
  0x8006f730ad7c805c082ad40030d6fe5c00460800061080031d0de0a9008c08009d90064f08094080385f05ab58806e2089840072058298001208002a5009934803a1c41f000a247195400e40e1b64002c083b75300005c81aa022888000a06a794007a08013930347b080040dda78006e04b3a4009a59d1c800020800f95002224817a4572a00504c428380096080013907bba4802a030208004c022ec00014022808003aaa7f9c002c080afab000e8c806402dad400124ced20000c0800107011898808401f5c000120805efd004fbc806c0800223012da48012d612200054257328001a921cac009a091110002a12f90c003208198e500123880d801d85800281613b80030080095f2ae358802a0811fb3000384800c0800dc701aae4806c084559900003c8104087e22d0000dc801c0800b3f003ccc8056,
  0x1117e801c808000ad04d528801608003b302ca2480aa02e978014a2fb55c0102071d80000a08013af2a1dac802a08013d5001f68802a2740a400380bcbb5500000480ac5cc04c004e0800305179820800c04cf68002a02e85400840eb1c400060c6de000180800f7f1ba4d080140800b15003578804c0801253000c30821e5dd3f402b808ea0ad00005c81067cbca80084080b5bb0006308020080015d013250806c053528001008487090000a880020800805010bbc801c0800dab7faa2480980800529012494803404eb3400061add6800200a1ba8006c080ca4b007a00806008387d30001c08076080161b12c5ac80f602f35800d208078d9001a94800e415fe8001c0800a3d006f90806c02e93800d4080044f00d7f081600802b6f0045908398080009508000f1064c01002440f23800ae50711c0150019e2c00340800af3142c74804e080010d055d888066,
  0x2b313c00060809e33006a4080940804bf10036a880569dc0dc02165b124000ea07c4a4004ebdc130001c0763980060751128008602377c00222245f80042080040f03f8dc808c080078d016a24809c0800d3f1ec5a48004081856900204c802a04288800300290880110080047f37ade8814e080c9970016748140080167514cb64818c3f05fc000a08057ef02be30801e0850ebb00003c80200bdcbc000a08006f74e498080661aad14019a031180010ccaa958010a2ffe4c00ba080357d00bce0804e0811fcf003d348082097ec000300538e0006c08000610d9728800c2573d000269aba2401aa080138b005e90802e0800a57006f5480326265100058082b20b000120834a26d61c00120802965000698804008089db000648800608010393be20c801864f47c00123403c8001e06c44400ae08299270003308044,
  0x1c2e000280802cad01fbf0801409a378009632bfdc003c11d32c000c17f3b4006008077e1019a3c81420f3d98006c0803b230514508030042f3000240815e1b0001088006080142100c7ec80a81a1a14001a1973f8003c46f7600006080191b03b6b48040080018d2488ec80d8080050b40bb7c80e6080217d0941d8814a0808329000794828c9d0b24000c9334a4000e7fefc800281dab8800740800641134e40804e08faf4017808070c7000aec800e0ee108004c0811cb300018080480801ca500b31080141933180048080332b0018b8803a085436d000294805c45e86c0142080229d0600a880e64f0e64000a1323a80024080006708003cb048121012c01b6480030080064d379cc8808408365890001e0801408003fd004ee881240805cbd0003f0808c0800b1100a6e88274080204701c11080b408474d9000078806204489c0054080023900c5548048,
  0x14fe48028c08001df0ee800800608033f103d11c80780800107046014800e09095800180800a1f0355788018ccf5780094180000b080003dc1c321005a39fef4002abf134800b008b4b1b000058803408004a908005cf007ad100083e3f8000820803aa9007164806ebfeea000b40808fab0003b88022085303f0000cc80060f49f80032081de5100122c8052bc26e0012c0801f390054d8803c05ebf000500802b3304411080160b0544009603ab1800c008006df0058c881b80885e8005808a4d0b000048807e04103401bc080a4ad00171c801aa182d00036081c0510003ec801c080963d000294803e08112a5000110801c0ff438025808038710055c88342080015d01161c800e16bda8001808088190071c8803c1215800024080855d0017f880243cdb70000608f15430000148064080457d01b7ec818e3c3500002a02de24000c03ca3400160800527003d988044,
  0x813a17003e98804e0801f9701141c800c0802cff00059c80124bfc2000060807d3900064c800a08009eb241680800e0800335170c54801c080166d1301dc804a08015670a6e988028080422901c788800608070e5002f1c800e080009708000b3069d61001c0800a31006a3880020800b11098524805a08041cb00043080400800125080031307203100062fd6fc013e084858000c5dcf90004a08039e501a6b482b608001f7024ed083d408248ff0005f8801c080df5b0004b0808c117448004008000d333a368801e01dd9c006208029750056a8811e83c364008408c67c003208024cb00f550801e5c79ac0046038658000e0804ea10016348076716be0006c27de18002c0805aa3006f5080f4080060d0c0438804ac802b400340800be9064a7c80060800049686a00801860a2f0001a08002830a26ac80540ef26c003c1451fc00602a2254005813e6fc009601c1a001b20801fff00169c82b2,
  0x7e5184001472ea94008e48d2300086080e6830016c4820e08711ef00016880eaa1ff4c005608053f3008b88800a0800d0f0056f4801409490cf0000148054080050bd64e34812008005b3034b6480a003d1c4006208001cf34a6c081120c360c002c0801e2b000db4800c18194c0022080413f003f788012080150b0038dc80089faccc00a811f4ac00ca080028db469f0805a083062300074483aad5927800b8121fc8013408e45870000508126076acc0088080046902fae48044958514010004c08c001863fec40002080003508000a316f6e900280807b190016088020054b3800283e5f38009e08100fd002e0480840800e6b60b73480100227dc001e0822cc900049880066521dc00ae0813bdf00027080ae28ec6c005608002bd0a551880060acde400b4086249b0000bc83fab8d280052e080e2c002c08001610130e4800631fac00024,
  0x77ba40012080009708000c5213271006808135890002008094a8da88003c027660007e080313902be9c80cc0bbefc004e5999d006c20821a3100132480960804513000c80801808440a10004908018080099b5aa3608040da47e0002408be4030000488002238c64001608000a30e9bf880c801ad58006c0800ce500fdc080041cb348000808029a1001c58809408011c5008e80803e0800427013e7c801601ba680024080016108003ad00b13100022ed1ac001e0828e05000130801c0800c890018d880180800281d70ad88392074384039a08003010800445016cb1008c080334101aab881a4080097700893080941dd3a80038078cb8001008060f500f8e8800232d6a4001c2f9c3400367ee130000608b86c000c3e9f4c00020803f8b00281880240800eb70a1ea0801c08010510b35f880b0054958007e088054000a926f58000c083295d0002a080f008011f50015c080f6,
  0x8011391b740481820807f6d000d2880ca0800943022434817c03b7a4004008119e100116480720800dd30b854880e0139ec8008808237e50002b8803208032e9001124800a2a810000f00803d7b00f720805c08004c101b328801e08001eb00bdc4801801e98c005e08000e928ecc0805a0800f670013a4803c02e4f4006608018eb0145c880300800977ab9eb880144c2040001e410fcc000c9acf54001c019d64002a026ca00008d27b1000488acdc0007c08037450008b880d808000ad5a0168805403e7300284091418048c6a5bb0002a080036d00dc7c802407786c003408004450091a4c030412b0c008c044084000a08025cf0ae24080204f490001c008004550afc8080020802e9d0005a4800654c230002e085b0510000fc8030080084100bb14801a48f280006a0450e4001a0858235000028802209b9f4007e0806ee3016d2880a2,
  0xe150c001e977ac80028140a18000e1179dc0064056034002a0801b410ad5b0801a0c252400701a62bc0002083334f0004b8800a100002f3c2d24801805d72c000278a6900028081c837001c2080320800d4f051e8c802a394bc8006c0800b0300cfd08090080c8e3001190826a080146b00284c806601b010063c100928002273d3640026080d3a5000628807e08100070038bc800c083cead000154804808017d5036c1c80061589a80034080040f02f2b0802a0801d2300207c80920317d8003408023bf024bd0801e222f54002a0800047039600801a08057ef001de480043d8774000601efd8003c1c8240004a0800025080041b0603d5001c080ba17006e6481100803cdf0092fc807608070f90019c880184809480030094a94f000018802008014d50337d88018080365900194880060b8fb40040080023b0f02f4812608023c50339308302080d9ff00289c8028,
  0x12856800140800223b0e4b0803666ef44001008068390034448014080048b34f3b4809a9da298008a0801df511955c804e080dbcb001ab880aa084a6a7000064800ca66edc006c20a4cc0034080008b080075502190d002427ec7c02520ded2000023a51ac001e08015650bb6a0803006598000304128a00430081be29000cc080a8080006155ec90802a191f4c00ba2d52c8009008021af080808803047b78800320800f59018934809a0805e0d0018f0800e0800e4b00d75c801008078d300075c800808051c100b7c4814ad4a610008408011c500de98800603e6d4009a423af8003208e3d250000348012c5a1600006080f65b000184801804aa1c000ca34b3c00100218040008080016700af84804808035c3003bec8022628218005671ad54013814881402b008001010d587c82e808003a90dd22c811608002bd0057b08010027750024e,
  0x8465350000848032b3a52000305ac440005e0803d210003cc801a081b87500023080520bcc34001e08002e3080032b01a2b100420800097080051103dd7d00420c9498003c0800427004ef0804e0893340056089db8000a080029303cc2480380800c7701b34c803609915800220b20ec0044080383301a57c80300c848c009a086eaa90000d88032178e5c001c0803ad503ff84802c04fcdc01f2080685d0018808028081666d0006f0816e08001e71aae94804808005991af52c8026080125f075098801e034384003606a690012008002692a0ad080dc080009d099b888048081104d0003a880ce6dd83400606f93bc00e4bb935400420806c83001460802208011e70028ec8026080051b60e410808a080010701e13480d20800815997fe880be02dc840084312324012e0806fd3001288800612bdac01420c43380036bfbb6c012206662802d408002e7140e50800c,
  0x8001e7080020b02feb100120800eb70012fc80123e68f800205bbe68006608033f100499c808e158fa0001a0800083023b7c8018188a74002e0800f3146302080b40810f07000258815e080307d055b7c846c082b72f00006c802a0805123000450808c5536b800040800b65003db0804802526000f283c5f4012c58b2d4001e0801d211a5768800a0a9bfc001208e530001e080008301c764800c750f540050080988300188c80120809b5900822880300514a800523ae774001e0804fdb018948804a082119d00121c8046080ac4f003dc880740806085000af0805e08217030001448054561eac001808007130d42d480500801849123e5c81323ff3e80018b90b28005808008ad00b478803c6064e00030059ac0031808001c91ef690845e0801d89000a6c806608001c1121da8801c08001fd0088b080b401bc180018080959f0094f88002080357b000e448042080016f5a0f508016,
  0x80017f0800335037b85005002df94002ebd61c8000e080398b032da48028080973900ea0c801a0352e8001808013070204f8804203280400102350140030080c98f00093c805a1370a00072080035b06ffb4816405271400cc0800ad900214484fc3c3bf4002a0802b7b02b2f0801408002510072388004061560006e0801115434c6c8064112e6c007e080291109f60080180802203032130806228c13c001e08074ab009d10802a189f640018080082900398c80342a17dc002608036e3003d4880640293d0001e01c4dc015e080124104abb8818608023d500232c804c0800dff00b8a48012080097702e830808a0800f290521348012080a5e9001b18800e1617bc001c4bc24c000e314378005e635afc002c08000f106128c817827075c0084733c8c00ae0802069000c008090654720000c08013c3017778805408011fb050b20801204d6f40096,
  0x80065b12462c801805892c006237aff0004608016e501818c800c08b02c0020080184d24eccc80102a0ef400965fc580001204bf84000c080680900459c80980826657000a9c804208145430000d082f40806e4500d5f880b80887880074080035506f730806a08000ef0cda64805a082d3010007f880367f1d24005a08019a300f918800e080595d0003448052080122907474880020801aa70568648016052e48003603510c00c80e640402320800a57004c6880c613a0dc009808028130037b480a00803c530138e4801402acec003a08ae40007a080018d0406dc805a08018350011a8837e0f889c0018102e5c00ac0819fc10004748018711d5c005a0800049159570805088cbd0000a1ddf54003005a5f4002a241a28001401ed600018545050002e080a985008c3480860f3bf8005e085249900005481fa26957800fa,
  0x3a5e7000c80b8720013ccd207800060802e970048e480e00804603000574803008276f7000314802a054d880100080619d000f7882f0028658008a69c044001674b6f8006008005cb15b8088050080085100f3288072093543f00001c83ac0494ac00623641d800040523e000240b8c6800f80c22d8000a03030c00380b61f4003c02690c003a0814c8006274ec94001608003fb010fc8803008008534821788090080e2fd000d38800e081321f00122c803c0204740016080006d08000951fc63900140803761000fa080fa080017b0a008c807a696778004c080bb270011a08092488894001c0f546c00800800d3f31147481560b504d30000088124080015b080036d015511018208786df00017c820a08283a3000068800c080037300fb208006083c4bb0004c480043c8874002643928002fe0c7ddc009808029ab033a54800aab3240004e,
  0x81a5c400644b6d74023c4ce3bc00100554dc00cc0937f8900000c800c08013eb000f24801a0801a2100089880480800ffb1981b8802808002a50059288080b30a8800b20803ea100771c80c005fe7400140800a9900dffc80160800b4703b850803e09988c000a08021f5080e20808608008f5067e8c803c080022308003ad010dfd007ed37ea000780823c5f001210813208002ef02e3c4817a60c03804980800f0b003088803c09fcded000010800a0394ec001e08138cd000420806c3567a80030033c48003035c718000c08000b508002c5016e9100d401fe9800ee08014a120808c80aa0800ceb005438803a636a7400b40800a13011694802a081a4e30003488020080023901467880060bbde8f000004806a02e2a8007808000490b7ac88056080059906278c801c08286c1000c24801e2517d8000c421620002a0572dc003c02d7a400080800f5b002f6c808e08bc09f0000a8809c,
  0x1af54001c08eb3c0006081cdad00024082c41c46b801dc131f8000480804be9000370804803baa00012c02bb40016119fd0004e080179f00c60c800808854400480828a3900015480820805f35001950820a08ec3ef00002481ec0811c03002e5c809008004c103b724805001f21c000c080065502f6d48018062e9c00060f0af0000c08009550026a8804c08000ef0800185010621000c1c3608008060e858002a080d5df0009ec803c08116dd0001048082100006d080009d0205f90072080632f00996c815c07cf2c00260800139027bf08018081246d002ea0801808e310002a08008e1002a44809039251c056e08255f100006080062e6b84003c08036610091148050080266900ba2c801c080931100048c80322980a0000a08025f7000f848066036600003e2e6d0c001c080005303a854802a0800665005c2880740a2c82f000010802a4dd62c000c4abdbc006c,
  0x80013d08004190197e10040088620017601da34002809c20400020805c2f016220802e026d54002614b538001808192b30002388024080002b077a408054082f90b0000b8802408011c305963080d801bfe002ca728f84006a163f9800300800bc30803e8804e674364018e08027d1036820835e13ab14001208001e708002830177c1001a0808c8100065c80402c4d44002c082409d00046c802e0801ee3081be8802a08067bd0033cc81e806b0ec00180801f0d002fa4803a0386d0000208022e50bb3e480346fae0c00720f60c000140da1980130080003508000c11495090002080028308002a5007335000a2f33a000080947a75000010802e09885450000248006055db8003c83b0b0004e08473a70002f4815e22926800b25d90e4013a0807e05000580803c09bc45b00000882100a36e3d00000881600883bf10000d88006080025f0655a4800809522e7000034801001a55c0074,
  0x80017b0499e0802408009eb86c8988008080bbb10001a8801c65865000c647a5dc00182a00b40078084353d00045c812c0806341014cac8242080115f042c98803c0811e150045b0805405a45800be0818f49000a5c804418b2240076080094d01f7e8801803d8a8005608008690fce54801808017e100191c801e07223000060800bc30028b480960855e8000a080017f175674801408000650a01548058080098f0355bc80e00311ec002408003fb00a934815609c158011206a94400260800c5b45a4d881140b3300002208ac15f0000248078080326f015a8c804e5e5c90002a238f2c04020803f5f003618802408043a9000d50807408019490023c8800c06fc10000a09219c0074b051a400060c7b38000409e580005601abb400ba080006d0975e0800c080081500344880dc476790018c06f1c80090083189b00004880260801d6300977c8036,
  0x8f4c9d0000588136080008b1053b48098080001d21bd94803c0810ab700571c82580800047080020b08ad7d00340802a55003abc802a080002f08000537e7429005a080075100f054800e1d23b800520812e8700030c807815ee7402125efe2002289623900034856b48007e11718c002a2c7a3800020828bb90007c48004388c74011a08137cf000e88803c08003471397a080120801ebb00a9a4802c080038b0044ec801e5f8508003408008dd082440801a0970f40064081c9af0001a4801e85d298006c70be1000200800c25018a1080160aa66d100000c80bc0800a850066bc803404cc8c00068fffb8000e02c5ac001e080008b01e1008094080004f08001b12d0d99001e080007f080035b01fd4d00262b04f000ba05efcc000417013c005a0e3520001e05c04c009007278c000203014000040800043080011b14cf29008c0bea600112042984030c0800de701ab8c8042,
  0x53ffc00220800ed1007ed88032a58374002208083dd015e4080028e37bc004608000e30595b080b41e2b980008080280700695880100802b6f00109880380520a8005a088b1c009a08012af0de3c083740801a6b14d478809a0874c710000548020080097137b4c480787d663c003a029580002608026b30023b4806408000df075c9c80680801b3b00671c833a1a173800b40800493005dc080788bffb00020080039700c470801e0a1624001c08004ff588d74808a08027550780d8803c3154b000680800a630370c0802408417110003288048080038b13f3a8803c08000d305e970805e054264038c056ecc00c001da5c000a8552880042c8b28400320800bfb006d60806408003df00bdd8804ebb12ec00d4094c96f000014800c08083d500187c800a4d1a3800980801aa708d2c8801c0802e2d025c80801408003779a2548801c08004e11cf02080140ffb1800a8,
  0x80b8d50006e4804209973800060800161d8d434801e0800b11004a10800c08065ff0003788012080a561007bfc805008058270243ec801808268ab000224801c06ccfc000c0802e6f00051c803023be9c006002c85c006e0a67380052033cfc000208001d31f36d080109ee650000e08f412900001c801c2ef194008415ab0c000c195c0c002608010931d46d0801e08002b3022f7c800c0814f8100223c80222c0748000c11bf2000480ce910003007b390000c404928006c01f680003ecc670c00526be7a0003c080327b0111a8802cbe7b100016080015d2a966c803c05bfa400300802e390362c4802408f9dc004408000c1195764805a092378054c08066d10006d081b429cb0800425aad34005408047290004448014080033d005254800a092e20006001cb60003608143d700017480f60807507001518806e,
  0x4c3a400989061940024036e5c001c0564cc00060368a000380c8e1000283baba0006208002ab080042d016dcd033a7c4aa804c201ac4c018c8485d4000e356bd0000608000f108002590a700d003c033e6c002208010c10dacb880080803ee105c0a88022080078d00939c80240803dbb00e7cc80140802c9f0a3ebc800a1dd3f0001e08001df086a24805a0c6660005c0801af302be6880065b048400666415900016938e8c007a0802ae3000770805a091806d00004c803c0806ca1000d4c804c6abb34000e01aad00028080002b4c5f00801208005a780fcc4807e080c25d003f60807a08000c107059480c00800685c5a2bc80f008f3f8b00005c801c080228503870c801409f77c002a080dbcd00017883b4064c3000ac08c5041000018839e080529701ede480de080078d01bee0800a71bf74000c080135714eee4802a081ca8d000660803cd048380036,
  0x4cc998035c3ce440002a0916e3d00001480160802f5100414080022c4404008208256c10005b8800808043cf00f9c8804e128054000c080267b000df4807668c478000e08005db005c2c802e080155f225330801208001990189cc802c062a74014a08010f3193280801008455bd0000608036080a2830009848002181390001008001b10a27b08044084406300027880b40ab56000b4080263b07f43881c804e60801a4080222b0008e082c40804bbf0006588010080cdbb003768803c0bad800024107c580018081636d0003d880b6926e5400540802b6d0027ac80903c8e7c0052080015d080033505db11005a0825211000384800c08049e5004b0c800c266064003608004270040e08048080042d1b0b7080802b2dd00154080bd5f001578800603caa400b0080050b016f9481b0080619d000e1480e81b6aa400060800017080005333cc01002c0aa5e80096080623b001a0c805e084247b0000c08072,
  0x4c98c00300800fd1005acc802a080015b4760d08062027a8400b416a50c004c08003b90095dc8042080019100b658805406af200024080505300313880200842b050001e8801008015c11df778801805a1f8001e080cd310005f48038080af2b002024802a08033f101443880b25eb42c001a082ae3900047080400801393001050802408008830087d8800e08e77ab00001c81a40800a490080148022080127106dd4080fc083b59300055881320800f9508370c834a0829569000250812a080059900f1a4813a150d1801504f9d68000408489cd000060806e08093c7002cfc8046031fc8001a08030e50012d4801601cde8005a0dd91c014c3e008c00123368180012164d4c0028080032b0800427016a1d0030080427d008b8c801808012fd379494801408002f900ce5c80f60803cb5001370804c682bd8016e08148790001a4800c423c24000208021dd0be18080a8080015b019c9080dc0805e570006a88240,
  0x80881f0008fc803a08038570010f8800e0800a7b0022fc80c6080d99f000d70803639dde4006a0828b2f0000f082a8080033b01414080187db8d000460800e5901695c801e149778001e62670c00f6080078b2a31e081f40812dd30016588030029e48032a080028d00cb548006081b79f00029880960859381000034800408002951de134805a2bee700020481070000a080230b004164800c77d714009e0d7cf8003a080035fbac90c80382e0b2c006a080264b05d750805a626934000c3903fc000c08f303b000024802c080031d02424481b4bc19b4025844bfa4000e080d77b0001c0800a01e804006615fea0019a106d8c00d096b2740090052be4007a0803d1902cea880b20878c910000248024080074f002dfc8014080fbc300397c8036389c4800ba6f32ec001820a52401d4080007f08001c904bcbd04320800ed5001eb88082080179b0022448060,
  0x80227f006c9c800e082bdc9000188802808036350006a8802c080183b01c6908028083a0fd0006c080080801e4d179030801c9ce598005a080189b0411e4805608008f905d418802e0817f510003fc806e0800ab5001d60803a045f540002049e080058080031d00691880840830c83000870805c0d9358000606d32400100704ac00c608003b31f104080c012bac005b2aebd3c0120080006d0862a4803008004bd0d2d8c800e080016f462f208016080259f006594804a0800751008d208082080025f08002b302c88d001a07466800220371340020081045d00238c805408022ed0107b4806c08021a113cbec8016110f88009c08300f50003c08012588bac00144a78e40034024504006e09af100018c72b0000d808006d336f1f0800c0803c650009088048b454b800280a25e8004201a70c0032080189d000af080120800a9917fbe480840800b11009efc80c608000df057ce88066,
  0x80067f003014801608011ab01399880480802fdd04ab0880fccdac4000ec08004cf003ef8813801f8f80034080eaeb001fb081341b0c080228037508003a08092470057fc80421337a0001801a370000c0800335098a18800e5d60f4005e38a0c0017a08015f70b6ae4800808007377c8cac81f80800b03241d5c80840800f25642d9c81aa08011a50048d080842e6628004c0802e7f0005108018024de000140801f1b0025b8806a174a7400de08000e3027c18800803a088003c0800b57024aa0800410a9e80014080275f000fd080760bdc5400260800e570ed62880540525500034020a48006c01a790000c0800e6b39448880063ce0c4001208002f5005c88805a24006c01c80804a5700453c83b608034ff003ff883e8b70858001a4804f400720804b4900851080420800b6f00166c808a080032b081698805a0800977001cb4807cb72db4000c,
  0x83ee5b000114802c64b3dc002e080044502b338802cb881a0004c5fd76801080244f8043408033ad001ff081e0080f47500169080060fd96c000a18c09000e408009eb559ed8800e03af0400581f449c000e08007eb0aa84080100ab360006e082e56700008c800a084b4270000f080c00800c5f0e61f081021a1e7c00cc080335f04227c8026080ad810012c880101f708800144b580000040af6c80044084573d000370803c080098902eec8800a176484015e0804783032de88214080006133c000803002d960006e10372c00160a99c8001204185c003608270eb0000d8806e080302901099c811201bb58033808039bf002f6880420877dd900007c801e0822ae9000268800601c654004605fac000500800e3b00a6a0801c0f040800de080b8a50051b4800e080274d0543108006085eab30000ec800628ef8800b40a04b0004e,
  0x5bed80032080b819001894802e08012af0f4a2880b4080300d000fc0800e08001b7015364801c1a72dc0012080046903d2a88018083f3c10000a88060080017b01ce18801e084d78900005481400806c9b00babc801008296c300024c806e08006f13c22a081200800445006ce0819203af3c000a088f98003c02b050003659631c00060392e80024080006b080055d043ad100260d2f4c00220800175033660800202fc2c00060800e6b10333080640801d230052f8806e080f93b000104800a0800049080008310321900a8080013308001a300f739038008010a34d3968815a08002a5008d54810803219c006e08002cf054ba8802208032c901821c80020e236000a8080fe8f000fd080280384c0002a08018d701cc148062417028000c080044304abf080de0800f7f0c9b8c80820325b0001e08004eb1a5efc801a4fb2e000220811bc9000e94824e0c4300004814a110001c0802b4b0059e880061a7c840060,
  0x72df80098095188012a0f86c4006808011c51ddb2c82ee081f127001918805815c1c800300801f4b0a3bd8821e0fe1f401f60500400074393f2800700802029000738800616f764000e0801fa50136708028080050b0577808030489ae0003208031c300aa8c803ad6144800240b67000038ad0b10000a1922c400cc141e34000e0a8513f00000880d239f5fc00a67e0378014625984c003c08155c3000b2c800a169a40000c080344505c3b8801e6ad07c002a08987d9000048802408000a326fd9080e002df70017a05c714008809438ab00002481881bc31c007208030fd033b38801c08003c70049e080240955c27000018802a082cecd000654803004d34c002c0218440156080061101eda080c40801867023f2882d80802683086db88174068740004608002232b82348018080238f1155cc802417d1bc002a,
  0xc8da4002e0847c8001a3626bc0052080090506def080125cf97c00200c847c00421640a8007e08013f300136480e412580c0268100ddc00ce081d63f000b0880100850597000078801408001e7007df0806c026f7800a20836863000604825289351002d6477aac0078376a5400162b19b8001208aef2f0000b4803c080000b1c09bc80480805dd7001cec800c0800af300cbc480060800c8357b0e8806c04a820000e37d32400160cde78002c08003b3007d808046317154003651e8f8001e0fa3ec004e3b0010010e08034ff003ad4807208004ff02505081a45ee438002c5456300070080012503c4b08156082282f00006c801204db2000500599c00030080c0d3000160807e0800b93001cdc804c042e64000c1eb1240026233d68001c08002dd080042d01daf10014056128004c080009d08001f705c3710024,
  0x5c7e1c007e1dec080032048bbc0006080074b846ae88018baef080024184250002a06caf4003008128bf00123480cc080001f0a6b8c801018000135f9b148044020264008439ef2c00700847965000084842e2b3b6801ea08066b500089482a6019cf800508da2e8001e080025901a11c801c01a12400240807e67000204800e08004093d73208004037a880030080036d026958806808006fb0291e880b808006553cee68806e08023ef0048ac802ead19000074b5817800180e499800360810a4b002bdc80101572cc0038080259f01c9e4808a76797801180ec35802360f290c002201cfc800202ac8f8008a038984001019b114001a4f687003e24874940054080025f3172bc80420808425000ba0801e081bfb90005c48062083e60b0004a0802e08002410d1544801a0800371067e10800a0801885007014802c,
  0x89d8800480817e3100129880820800e95017a0c818603d158053a080289701ddcc803e051658000c08001250237e0804c080034701393880209e9378008e09cc2400e40802cff021444807a0808837000ad0802a045c5c003003562c00640800b7b0035c4801a0811179000100809c0807f61006958801808014a10027c8806687349400120441f80046080245f0d27748002c893a8010c06120000203a91c0000a6b28e4008c1f69cc00362bb11800360a9e2c00e202e878008608032b30008ec80605eed1c006085dfa4002a080e6e90000f8817e0800d2d04e59480a808bfcdb00002480a808006f70069b4819e0800d550429c082f41322e8003e080293f00cf7480665a0d10002e080268301712480c008008bf00224480060800427003eb8800205b3c4007805927c007245e8d0001e01fb1400242c22d4001c,
  0x49944008c12668c0012080cd63000bc8802e1e2dcc004e0800427187dd080f202bb7c00760cae000110cfa960027408e3380006038724000654ada0010a080102b0088f480820803d9d001ab88008136318000608030550005748042080004f1331988022232d1c002c026b54000c0e734c004032f994016e01d53800d40f8dd00016080406d02411481220800eb7016f0082c40805d55003758829e099f099000024800844c08c002a080d8a10003588016bff10c001828cd1c001e0803d330057c0806e0803707007eec801004524c00c60e3c2800300806c1900499881161cdb0c01440232540006812e480070044ef8003608cc4c004e08004e1102030801a08013370010ac80280806b27007a64800e03b95000c410318800d8080079d18ca08801208019cf000bdc8008216484004e,
  0x80e7fb002814803208083b100c7108022097aecf00000c8026628fa0001c029568001827100800060800167029b4480088b088c007e8e2b60001c0c8b9800664ff1f4004a08285df000068828e085624900029c80600801edd00484c800cd18814001608012bf003978801202612400ea06fb70008c0802a73006818805808593801700816223000118831e052994015008002830500e4801c081c7030010bc804862b31400600802bbd0487ec801e08001194fcf6880120802e3306aefc800e02a7e8001608003a10106d480060801607008bb080840ac03800440800167a5046080c687ae34014a0a070000ac0800dc7296508811c08001e71b4370801c080254b000888803e01b62c002e08016451b35a080e6b76754008a0bbe800028080e4470012f080d8281e80000608091f30002948264080134f0194f4808c080855d014c74805202223000f6,
  0x8045ef00c40880320800c9d00aa6c801c183bc40042081fc990005e88038036f98001808061570004a88172081be3500197481860800e2f001ae8801e082250d0004d480380801387151d74848c080275f05392c82a020b19c002265fa6000560800b4741cf4480a801a0fc000408002b3038d0c806217d248005208002bdd310ac8002082b1f50003b0802e04086c003208046d30036b0804608003fb120da4801806a22400086b0bdc0034080175d01c52480720ab168001a080187f1c3ffc8004080069d006864817c9cd2ec000a0800455006e7080a20d5a5c000e045b900010029a90003e08d79ad00003481725a759000666132b404f2c280800062088063f00004c80420803167000718807e0812095002594804608006fd004bf08036080058f00c5dc8012134e200024109d580006080014b037554801e08004c101e210803223e36400420817b390000c8800a,
  0x80f0bb00019480060a52e990000088046054534003603f030005a035b4400560805045000590809a42a6740006478e300006420c84004e080469d000d388078077598007802b75800022d42a4000a100002508000431817d100320823cf900017c80c608009a300b5a080960802773037bdc80c408002591c9494821802e1440568080097704755c80440804205035d4c800c081406f0000c4800401fadc000e115978001e080b57900598c802406e09c00280801d21000894803829e2c4001c08042d30100d4801407783c000a081e67f0001508096082ff7d00009c81f20801a6905c3a080987f1d70001c0801e71002c88804a0800515011dec802e0800c31029658806830fab8001208125a10004648012057c100046147fe4003008058a3004ecc801e064008000e71900c004808000b51c0c848006080c317001130803c1403480016080098f00c9e4802a,
  0x80155f00f41480aa0828ad1000188800a0801b590011f480263d4708005a08033a101084c8048146f14009c1afbac000c303e14003008027af0025c4805e36d21800d2080006123882480ce08122d100194881ec080138b0322d080c00923f00010c5f310006804c70000280801feb03d230800c080013904b04880540804e9101d9d0807e080055d03bf1c80bc0807f87004e44817e319f8000f8080035b2b00f08120080028d00acd08172080099b0017ac800c08009d9079e54801a2171600042080029504c4cc80120325d8006408032d100273080960802ec3000ccc8006093b0fb000018800c080009501a5e08086317e6c00040365940036080654b0002a0803808065f3003410801e08018c700508480d6086838024c0cf3f00324787de800ae18b82c00aa089998000c080d9a9007c6080300818a910008808006080074f00412c803c080535d0107e480282ef59c002c,
  0x8023c500064483548b1c6c005a03d13001e011d19000dea3eb2c004608001cd7bfc18800220c3fc006a080e4f500069080260599b400220801d350516608012172d34009609231000b608146f500014c8028080016f052fec80060801af3001b18803c58f350000e08050fb0003c4801208006550771508046080023b0d91348018845f3400720800d691d1b70800c209388003c080098f056220801221d22400380eb60c0022094ba800840801511033cc0802a080ebed002a84800c080031d080041b0079bd00186f8ab401b8593b24020e04ce1800320808321001ec4803a02f7c000300800b8d14b860802008001f7061a6080640da4180096080319108b6ec81380800b7b03e7fc8116080095571abf0806a030f9c0138b84b7400200801d6900098c80063f5500009062f960008e04e54c001208002410334e0803c080024b6b4198801e,
  0x3057c006608019311afa188078026778012606836401440810c81000bac81c808078dd00135c807208009f5002e80801a0800b1504193c801003bb8c00500676c4002a080189b038f3880581bdc080008775298005e080176308d984800c794994001a08001850226f0801e0809ac3001694801c080095942bd0c8002683eb8002a024fdc000c080062f0908a4806008000715c3f3c83720a24de30000088160080163309e058806230284c00c008077e900040c80101bb6c4004474f7ec000a080125f002718803e081cb250000dc810e13b550000a08003c76fadc480e40802a010012e4802a080006d080058f02a8a10078547770000e09611b300001c80b80806b39004b9c801a080b173000770803c040198003a0801a510078248012702f6000720e9de4002c2b01cc0046080033508005cf004a2900541000017b076f0806639747c00261216b800f0080074b05bcb881e6,
  0x8144130007fc81c03f1b3c01b00800f7f0dcbb482403b9394005a080ecad0046f88038080029508003ad008cf9002408002d700a640803603fdfc003a080263f001ce0801a08002bd0281bc8066037be0000a080ac7f00030c808002386c002e08044f90339308006080013708001c100e93500140215d4000a0c7c68003e02629c000c0803bd7000b8c8004056604004aa000d8001e080c019003cd48006cb5af001f80803b7104444080a20803dcf00effc835a080077343f1a880488d4268001c01a880000c08008f9bf74c880500800e57001dc8801c080023b12af508006029f4c000c08254c90003fc803201e988002a02587400ac08000d30f81fc803809482c001c080154309681c806e080058f45a4a8804c08071150138c080f8080002506127081ec05d47800ee01ccec0026080f3d10046f080b8050e20001a24a2ac000c08008db00b44c802e080062b350538805a,
  0x3674003f608079cf00109c80460803bb90066d8805608b750900006480220803feb00085880120a1a99100000c800208014450020f080060800dd553eb5c805e080017bc1f0388018080575f00f138803c0800ec3003240801492ad4800160c62640014080026900ec54807608acf9100001880960800cb914e02c80660801bd904c86080440816dc50016e88060080d84d000a488022083561100036c820423091c0266080266f002600838808006b9098910801413b3c80058080023b00b3888050080016f024428801224b23400340800a8b00b1e4808a02e398000e03178c005a08008ad1d2e088052080042d0330e4802c080087106757c8034091664100003c80cc08000b30729cc80560800c9505b72080f0467a8000360804f0700b1d4802e08005b301b0a8806e08007eb001cfc805809c16cb00000c805608000530330808030032de0007006e1c00032080031d08d494801c03d59c004e08000fbc38e08808416d100037a,
  0x82ec8500078c801ec3f06000500800df300e20080640803b59016848801408000c528edf0804c0800dd513eee8800c08003fd0097e0800808001a50752f080640865b750000d8805025dae80052080008308000df256ee501b00802e39000c3c82b4080469d000b5c80300b85541000004833c080133713336483160a0668001408004c700ac308004088f7130000a88006803f7c000c1e4284000c03093c001e08030df0008d08026080f2bd000c5c800c084364b00004c8010080821f000834803c3b9cdc0032024130001e08002dd749f8c802a08008e90cf520c0a00800089065820800605097c003c0ad85c000c074cac000e0804c7f006fc8801e02596c00a60800059d3626080304a0a000024066018009c080042d041280815c01c6c80098080134300b97880c6080630d00548c804c0c06540014158dec002e08438bf0000f080200e6470008408018e5008dc880d008054eb01d7a88224,
  0x55a600012080018d04c7248096496f90004e092b2c100001480f4043f5c01ee0ac9f001c63454ec01aa0810e0700033080c80437000052bed4e400b608005d11353b0805a73b2cc000a1a6118001202cb140020d9b6bc001c14c4cc00bc4999fc002e0801d9f000d688008c44b78000a13b51c005010e9dc000a4663e0000218000113d790c8018038ad400880929a2700000c80960402f000c2038dd402be080005303d090800c1b2bb803f00801dc50eed6880c00800853001bc880462a0d7400380997c7d00001c806404e93c000c08005a77373dc803c66cf9c006287986000460fe004000c54bba4006e080013701f720803a044ba4001a08005e758e1b8801203e35c000a082d0fb000a8080140b01b79000008804608003c70055bc8030035fac000e0a8710003a,
  0x82bca9000284801e027fb8001001cf98005008011594cecf8803a0bb86c000214ff50001c080b795000b88806801ac68003a23f064002a7f0b60001249596c003608018a700111080120e634c014c0e07c4002e04aad800440761f0002a080017b084a948012ae641800529ff81c008c080771b001c34801c37edd407da044df0002c0813199000a488052028704007e049638001e0801069003cb4805001994c001202e1d8004214fe6c002e080089b002aa880120800f670ae06c80022e6fd000043dd1d80008080fd7b000ef88060056b48009a6494dc001a0801c2b11c4b0801e0800b2900b35c802a080083f00280080520802ee702b7f4804201c15800561b872c006408003d700c1ec802608000b30222e8801c91c6200002a6f934003a0808735006c488030219b580074,
  0x2b5288004e1a3a3c001408006533babd4801e0919a800304097c8000c0800af309a670801242573400c00fc59c000a0244080020080275f003418803c08009ef06ff20808a3c0a1c002e0801fe102adb0800e087eb150000348010080337f008bd482b408000491026c4802ac478580048042b6800400413b80036080074502886c80d2081a6ef0005b8800c5c2f8000f00cac20008608006477e194c802e0800c770f6a988044080269f075ef0802a053fe40018ad6c6c002426368400401ee544003c1e8424001e080982f0068708014080c02f0026f8815a025a4c01d60800d81064b88807e18cdc4001c58bbc40098408b84007c0dca1c001e0801163042f30802c080186727c2a8800c52c060000c0808cb100d53884900ea76800180843c610001c8803601f05c00060806aa3000240800e08101bd000d248060,
  0x8017a50011e4801608001151aef208014080034700e728802a562c040004554784000c0804ded003cb48014151c2400362e46f000b403afb8005808004090baa38800c08007bb004a4080680803c53000c10800a0801f01046ca480200802921001c0c80dc109884002608c54804267a362c000404f2fc000855c8d400580800de51a8a4c80782927dc00e4cad81402b40800e6b01129c802a0807d3b002a1080a61b426c001426c69c004824b92c0016aedfe00006215274002c8ad904004c08006d9003c24800c08001d307ac4c800e0805713024d308046080035b04a9c480300bc81400142b4d2c001e7a0ce00042087f7630000c480602c4fec009c080289700071c80dc04653c00c005952c0134080076d07385c808208009351e6cc08026080044300810480e828f53c015c02552401ce084a9710000f08324,
  0x8005b300dd20800a080b22d00b9ac80020a1f18002a4cac5400300806db100ac1c802a5d89c0005a0801c4b0061fc800608000250800047619a01000c5f8e08001e0af654000a0800595027fd8800208021dd106604800a0807edf00cd808048282630009c080041b056b0881ac0533600154080b82d002d4881401bab0801560ced7401c05fef4400484bf56400320801813007738803c0c9c2000941cc368001e08001191a83ec80f208096d3007e688034080157d002370804823e3e000500802735005540800605d41c003602bec80042983dd40004080bdb300036c80620d5ed8000a080881f0003e480140800683710dac802a08357cb00006880060801655000d0c801608247f90009f080320d4c2c0010146d5400ae08000493eb770814aa8f12c035c0212fc03460802dc500052880aa083c22d0004248124080c5d7006ccc8006aa3c700002,
  0x800185016608817408092bf00a9b0806c03256801ec399720027608005510215ac81340487fc00a003792c000e048790005808000e5015540804408016f7002158807208004b1054b0c80821ae11000323fbddc0066080da9f0001608054080e3c50002c880420245b4008208c2f870000908026080713300f8cc8154080bfdd00498c808008153c5002c74800a08001f7080020905b429002c82031000960805afd002b7c803008079af0030ec801008b76a900002480a4084ff310001ac80e408015490035848022c163b0001a0270ec001c0802ce10209ac800e8d03e800640801ae30e3ac080aa08031ed00119c80701a516400ba080038b0128b88120084f89100004883a8082094b0000d88012080006b605394803c0aacf8b00000c802608001c90901a080040802ed30163f88014080e0f9000670801802c54001e408000fb080016101d29901b008ad980038080048b11ab98800c2c16b0005a03e3d4007e,
  0x802159019d0480600803995002454801e08102830002d0800829f4e00064080a81d0048d88096080040f00537c80a408099e50001fc80d808185530001c483b208002a50157b080e40957d8d0000188056080696b000b8480a201c31800585713380074080689900d900805404802800ca08257db0008ac80e0c6c81400b41c693c00280806d930051848032080fe09000518801c0344d0007e048fb4003c162ce400367164f0005608000c10215a481961160b80062038dac015a1bca80017608063170009d4817a0460a000ae08087f70016cc80d06774e40080746774003c081124f0022c48046080552700186080020800e090047fc8006080032b036a30801e080e23d000694806008011590032cc80beae5328004e0c27fc00060dcad000181d82c0003c4978380056082122f00022c8042080c9cb001be8810e02a7e400060800ce302d7d0801c,
  0x8015bb006a0880661da114000c0b7d44002649d51800b4080478700c62080120820e4004623b8f0040a0800347145dcc80660801c8b01127080225aa47c0066080001f10eb408030385f200006080077300ae8480920800241107c5080641d9e08003c08007d3430cb08018080df690020408008087ad5b0000708006523a9c002806ef0400ce04f6b8005a080144d00ca2480240825fcf00060480360800ddb25325080a80805abb000f80802e0800dcd361cec80d408013192461ac8022080d76b0005b8802c0800f670039e0800c07a2d802d408250d9000060817608099cd000b9c81c203a21002e6080006508000c50cd1f500187636a40044080099b0683d48048080fbe900182c801c0800329004b248014080019900be84807e9946400040461340003c0800d137702388024080195101bf00800e08001f30ac72c802e080e0e3000a9880ba0407340030d143e4005c95cc6c0028,
  0x5df78038a098f4ff00000c807e6b4888004a43337c001e084af950000688082631dc4002608004cd0550e8804609c87c000208003051dd568804208021c100cae48018080e431001534806a152d9003c808001610e110080b4c98f980016132324000c0801ad5011b8c80060800137080032b03df39002c08011c3001850800c255cf8000a080064d26ebe4801236bca000020ff5bc003a080038b00a6f8804e0f3f0c008c058d5401ea08064db002760803e87dcac00a62f86c8002c08320830009808184069ca8002a08002ef249f0c801a08002a160cb90809a46572c0042049ed800d43358100064944f5800a4048b80004608293b700006c806c080009d076bb4805a0808a6d0008b8800208002650800313036455005408008294e25ac800402d9fc006c080354100189c822432755400720784f00064080035500f1f882ae080c575001d5c800a,
  0x8397240024151fbc003e0d7dc8001c0800f470b7de0802c08046c704833880100803b3900dae88108080013708e9c88044080008b01a41080100d7fd000060800d1f039b7c80540801df50021b480140805227000cdc800ca4306c0136022650000c08003b300901880020b8cc4005416034c00660800815328c00827008001cd05896081e008103990000e0807e080d4c5007364807c081154500141c80300800737017724801a20c63800660800059080033b0938b50256272b2001b2091aecf000044802819ad54003008001af00c2c4800808002dd00691c80285c0acc000208014bd0042b8805e032e5c002408014752024ac801e0a084800260cc0a69000004802e080003d08002a114bb01009008031990443a08014100048b00c9f880a608029d501317c801e0801fff041f70801a080008901a37480580981dad00000c80485eb99c003c080a6e7006e64801208005d504f3e080380833ec500007080420803c0d03901c812a,
  0x1170c000a4080006b04a398800a219204005608063c500761880100800bb9001848804208000c50c240c801252f830000c080844f010c9880081711e8009008014e7001468809402c100004e080d03300018c800208a1600018047ad0004c084771700025880320800b6f386f44800a08083cb00a320803c08003f10183a8803c0801499005550810808106d900072080120a18d7d00000c87da080341900e1d88014028360001c17e0080044080015102d8e0802e0877323000024801808038d506702c801a0a7a20001e250c3c0028161b4401401a548400240800cf1094f0c80400802a4f0007748014080030100979c803601f688003c0801159004fc0803616aa8c0024051efc0006080042d0ead00801c08040bd0369188006080202908e4ac802a0fef8800020800c0b00877c804e080074f02dd4881b02965b801ae0802443024714842eae6c10003c0802aeb03ec18808e,
  0x2d488059408002771b7f30814e7325c4001ab51e0000060800dcd00218c80420806bbf009b50800a08004c102001c80c64fb8d000140802225003ed880062ed66c0004080049d2f516480720800935002e50801e0801d8700723c806c08005db0b00f481b80814d310001cc809a080134313cd288122028d2c006a08098fb00b5e0802611288c00280816c4300023480aa08051f70067d081126d835404802180ac00c64779c0001a08001af08001e70797bd001879d57c003c01d7d4000a91c3b0001a0817d4d00100c803c080644f00248c802e0805c0f00127880d2080007f080018d020a25004a0a5b30002a080a53b004fc4801c080096b00408c800237e880001286e3ac00166081f000021f717c00640802c7701b9fc800c080124102fd0c805404272c011c024efc032a02525802a628cf9402ac04fdb4007808037610119bc801c06bacc0006,
  0x8019a30121448372080033737f1408008145330015a03e304018e03c560006a4649dc0032080cee3001af880063074a4000a0819759000228801aca8dac001802c62c00e20800059080006d3f822101ce226e540168081cfdf0005ac805c080e4cd00371c8036080124100c73080480800c5f03bec0805408059890003f8802e0801a7b06336c804a0805f330006c88058020c28003808002dd02beb88016080016701da9c8032080003d1dfa38802808328bd000168849a080055101d9148024020dc4008a080178d004898808e1e0edc0018080448f000f24802416c404000e01c018000c085c94700005080de0804e5302569c803cd2414401020800cf7003958800403177000065e4d54004e084502f000498801a08062a500079c803c0819fc900020c8024107ee400040d39ec003808004cd723d3c80043ff48c00360800b8d00754880980800071024d8880845bd930006c,
  0x8000591a0ed4801a0a7188000a0801bd10013d48008080ce0b005bac801c283aac00080800b9b03b5b48018a528ac00120b32b80012080110b16a3548048035d0400300869043000034807207fff0002aa42a5c0058080004708000df1533fd00140806e8900351480120abfe0003009c5800034080089f491538801e08013af02196c8230027a2400300387a4001e0800133083c6080d60483240044084c52f00008c81ec03238c03c00802e250777948076ad2488008608993c00546243340004019a7c00120803095000708800c08004bd003510806008000ef029970802008009550036108018085c40001008238a90005a0806c8b80480084080d0130030c080300802c81002520810a08018f5000f74800408024c504bdbc808408018d10014dc811076005400520854a4b000288807e080577d000384800e2d0920000408053ff000dc8802001fe28003a,
  0xbb226c0004080068500afd48014191614001608003d728c1d0801808009230dcf2080740806c73000368803a095c7b700002480c8031f6402aa08000950a962080c60801efd000ad4813218e010003896f440004c08006f7008a4880300286080384212940000e080299b09d2a4803002a1fc002808003a103bd6c801e2687e800327012b40064080067f0029f4804acd86f8003c7a228000060802eeb00706c800c180724000c02c8dc00300801df5000d24803a08002230087f080328bd92c0028080025100a71c80020800de71c50b8802a08044d702a8a4808808001a51311548002080044f007330808a08002ef0457f48090b65b1c003a0804e050114a8833601f95c022e35e320010e080095502447482104aadbc0008080637f001204807c36cdbc00620ab7e800cc11a5c0000408011a1012558803e2b456c003c08031b100b98c8094,
  0x806ddb00b6bc802808014e301f02c8002193cb80084051a30004c0b8128006608011c30bb32c802408000a308000e903ae0d002a080b28b00069080142e88f8004e03ac4c003c08059750243dc80100801f8500107480080800eed00514480100810e7f000324801a08006118dd810802208008dbb896d480240800209080026b03c5050044021af4000601e110002411f2b8001e0497e4001e292270012605efb4001627cd3802480802263000f5881c001fc3800120802309001e3c802a055fb0002408b777900001880060808fb90007a4803202acf800f60800c1100148c82880803d330389cc81b02160ec000a0205080032080141b0074a480dc08002c510ae8c802c10b0c4000431ece40006081eab100174080600800be14c608080125f694c00180801cf9061c44801e080092b028650806208ecf89000064805809b9dc000e0993db100002080520800e09069d748068,
  0x8109b70005d080124a8cbc002008519770000d4804e6518b00102080279b000dfc8022080015d0800161015ac900ea0e24ac000e4b9578002a240b14005a0a37b00058380580008a10910400a41d9fcc000a08008290141f0807408004eb0057f8802a08013190186a48010080040f0083c480900892e33000024810a36328000fc080263b0c8528857a01b7440008080009708000b5ac826d00660818d090001a880e4080011b02e310801201e41c000a50e668000c65d420003e080012537e6ec8030a4ff7400280800ffd2cbd3480120802f75000f30808408008594bf07880680a242b500000880100826ff90001688014080062f03d8b0805e0801f1b0025ec802408584330001a480360800e8749a64080c2080739f01271c808e08000ef08002590bc16101b008003550045c0808c080020b0dc808863408001eb09ccc08002169bac0034080089b1287b4801a149ba0000c0800511010d688030226898001e,
  0x3aac000040802c9f00388880080805d130005988048080189d001ee8801202908401ba080001d1368008008062650004e080548f0002e480c004c0b4001c083abdf0000b4800c3c0bac00560801933000b788016d5ef94001e080150b024db080980800d0f0766c0822c0b8cf8034e156dd400060801bef007bc080024da14c000c0268b400060329380030083b783000128805e15aaac00d832b77c0128067a8c005822c1dc00120800709068cb880f8080685d00b0a880220800407016f7480a2080235900b7f0809008026b3001b9080ea08003f1016dc4800246cbb8003072eab80060540f2800542411900436080015d11bd0481524a3aa0000649166c001808002a5122494801608023f30c8c5880300cd42800f608c7405000054837e0818e330002108002080010d056b6c80182622d40006081e9730004108034080051b0453d8800c,
  0x40358000a080629500c774802c080015b01bd0c800a0790380008081ba1500030880100800805008628800c080006d08000d30e4cf1002c01eb38000a080281b000d44800ec52468006408022ed0073e080b0080020b049540831e5f06d403540803f0b034eec82880800137031c24802e08013f300a3b0807805cb80005a0800cc700186c801808173710000fc80480d826400240800851003a5c804817ae34001e0800419011ad88020080446f041318803008028510d02988030080cc430002a8800408008dd00aef080600e3c10005a080032b5e91c48008037a8400100804f09002694801886ab340032080e7d70005388078823108021402f760025808033ad0004b0804e0b8b24005008001c90285ac800c1a69a400348fb9a4008c4dc76402440ffd8c00b01c55a4023e08000c50800239027e8900440802ce9001090801608134050005f4800c0823869000b1c804408016a90388848012,
  0x60fb1000ecd59338003c05d640003608019ab00113c809408001150ecacc80721de878002c59627000ac08000670225d8803003f8e800780802149025b788018ba3c4800561d3554002a08058d500098880cc19d800009c08001a3080032900cc8905ca0805f77014ddc801611d678005a080058f26fba48056309b98002a08005cf0639ec80520800241113bb0801ebf36ac001e034cc8001a6c974c008e9204d8005608851c00340844ea90001a480120804c15003ab0800c2800003654ac8c0a808005290082088024080122303e40080d208007c35da59c801808ef14002a08016f9004128804e0802b99034b9c8002,
]

theorem S0 : RSFrame.seg 52065287000000 52065287997772 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145515105544505155151045144145155511545144455555145145554055555515544545451555541555514155145115545545515555515555554145155141555554155155555555515555555115554554555555555555515551555515555554115515555555554555555515555555555555555555115555555545545555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555554155555555555555555555555555555555555515555555555555515555555555555555545555555555555555555555555555555555555555555555155555555555555554555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555155555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065286991808 0x0 D0 7680 = true := by decide +kernel

theorem F : RSFrame.finOK 52065287000000 52065288000000 52065287997772 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145515105544505155151045144145155511545144455555145145554055555515544545451555541555514155145115545545515555515555554145155141555554155155555555515555555115554554555555555555515551555515555554115515555555554555555515555555555555555555115555555545545555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555554155555555555555555555555555555555555515555555555555515555555555555555545555555555555555555555555555555555555555555555155555555555555554555555555555554555555555555555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555155555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065287 * 1000000 ≤ n → n < 52065288 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065287000000 52065286991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065287 <= b) (hhi : b < 52065288) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065287 52065288 RSData.cov b hb hlo hhi
