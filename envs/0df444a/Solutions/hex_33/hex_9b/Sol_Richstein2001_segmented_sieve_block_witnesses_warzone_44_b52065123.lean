-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065123
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:30.267779+00:00
-- url     : https://prove2.me/submissions/110e3100-fb17-432d-9aeb-962f5324a3d0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065123. Every even n in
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
  0x80013708001f30bf26900aa60ea2c002a08164fb0001608028037bf00008080349702554080eed1d33c0018080007f080040f0b097d00261055a800580f0f78001408003fd008a70805e0800851004cd480420800a1300861080120800d8b00144c801e080015d047d30800e231cec0042080052f4daf708082045b1c002c8ad1ec00888b221c0222080187112a560856c05037800b2ac17b4002001a89400641ee46c0012084be8000e0815be10003c48010081bab10009248054080011925b234806e021c58004e83c1bc00520905b89000018804e0800595100aac8002050e48003a08cc0eb00005480600812a6300066c801a0806aa3000fd0806c080178d0440688012084078700006480185f053400400800025080014b06144d000e08a9561000038803a0e78c4002c0802e010008148018080050b20ef64802a0822147000c0880301c8758000a0801655015954806008007d30027b495f6,
  0x80b93b000efc8052055aa0000e0804f85002d34802803bfac0038493edc005a080a18d001bd0803a02366400020800b474032888004080017f08001f70216f1004e080b4bf0006fc8044080055d0898dc80ea0800d8b74f0f8827404b210024c314b38002c0800d85004400801008000c11388a08050c1dcc0008208000e5a71b4c80e008125d1002b6c80a04961f402104f7c64007e08012710049e0804a0801241055b9480760800347576de0802a08001eb0091ec800208037f703b9f8804640d0f4004aba6628005e20a504001406ec7400122bb6a0003008037450005c0800a2e530c006808080410025fc80241db69c025e08003f501d008865a080094300184c80343b721c002608064030005f0804608076b7000c6c803e0800e7d002128806408c2e0005a080035f008c4c801e725bb000120800e351e675c80080a037c0010059c64006e024e80001c,
  0xc4b684005401bb7c0072080199900252080ce4d20dc053a0800209095ef0801202eff400520800fd10057188002040b040004080079f58e6248036b831100024080051705fb98800208097b10001cc80160507d80062080081571159c8016080005308005f30633790440d2fe38001619d58c001a0807a5f00c5d8802488b140000a080832d00b67c80066e29e0003008001151d28c08014066488002205e4dc0008082446300049c809a0800de7045090801e080089b04740c80aa128d800562088294300006c80080800607007364801c0800745058a7c80423b3550001e0cfffc00080856add00005c802a0800ec30025f0805404532800160826f870004ec801208d2b8f00004880780cc0180006433c14000e0bcb40000c0e5768000408025730241e080061e8a0c00542555ac015808005db07138c81d21ce8e80014080014b7d56708036,
  0x8080db00bbb0820a1b6ffc001e080026901c7a0800e87145c0018084ee4001e082c419000448800a263cf400fe023fa80124022c80018002f880003e08000c501ce44802a0e52d000d208382eb00068c805214c2c80032320a94003608016970d1818800c38888001e0080005908000ad02864100c6331a9c00b40800257009b4480280800ce31aef74802406a43400060835f7700025880c018775800027f421c00760802467006a98800c080895700fc60824e320ef4030ac2c9d0005675a65401060837a3500016881269190bc002c4fbfd4009a08000e5078ea08062081b5e100071c803423d9cc0056020ea80016538fa4000e080812f0011c0801c0801ec106f6d8805008000fb034ac880a208469400240c466c003402669400122d98d000080801e25001c40802a2f4cd4007c26edac0024,
  0x2709600012080116300ff8480620801e070ab748800c08002bd00572084607655a0000c08001e74da678802c0237b000189e17c0034e08ed65500004c80c40801e0100195c806808008ef007a74802a0808fd50020a8801c0800565012e40807a2a6304000a08145210018d8801e08024fb08550c800c057bdc00480801e8f0d96a4800607d2f8003208010870032b48072233e00000408020ab00a0688050157e680016a2ea54002a080044900a4b882d8056798009a401bd400ba080170f00168080a808021af140250806e0801e4f00121c8042080d69d0039b0807c080094d5dded8800e0809e5300385c81f203450800f40800095a2add080500863d4f000130804c080014b05abb8803208048b9000dfc800a08005b34752c080f89aeef00078201fa0003408003cb5e5d088098080051500654881360366e4011a0801139051cd880d20811641003d8c807808ef8b5000024800e0aa1c80064,
  0x2583c000540b10780006680a9c00309f894c007208218a70002b88066180000bd1b0a48036080006d08000bf032f11000c3f1038000e85162c00240b02fc01186b86a40020080f8ef002384801c1e7e54002a658db800420695c4003206d4b000460809cf10012b4804808070bb00021c80200cbed5b00000480300800ec301778c81240800bcf008a54802a08059f50108a8807808000c15ece48803615293400180de99c004e0474f00078080025762bec0809808013490028d080240801675003008804c081497b00027080c20801aab03689c851a080154319531880180808d5b00a038804808023090027d8805c080521b00158080d0080001d083d608026080098f0046c4803c2e540c001e0405200090080701f0011c08010035ee0003e080144d36dc24807008005d113367480240baf24005c5434f4001c11774400363830a0004e067a340072,
  0x69b44c006a08010fd25e3308020080051101e37080464d1a5c004408334970003a48052080241901afb8810208019c7002064802008023e3047a2c80540c22f6f00000480308d127c00be0800d21028ad0801252c8e4000817f284007e0809bc5006b2080d808008270037f080a0bfef5002300800f0b396890811808016ed0184208270115680010483bfd8003a59bddc003208006471e7a60803c686eb8006008000bf08000c7694c490054436cc0008808000a308000a707cd710002098d1400d208057890039f880c608016690568b480241b5dac001c03254400060801c4b000b108018577140001e03c6fc003001c1c400786efdfc00660801e4d012738800608f724004a08000292341d881327efb8403540800067197d1482e208272350009b88054080080f01ca908016080768b001944803608041ab021ca8803c08017b3003540803608003730585e4805a06ed600030,
  0x803ae10232d4800c2dc3b4006c650f64004a0d9658001008006856071e880029b765c00220801d2100c8108014039dd8007e08031990963d481f6d99e60021013d5800026031c9c000c5700bc0022027108000e08021d710ef1c80840800a75004dbc801202399000180800445003fa080481186f0007615465c009e081ad8007008010e71032d880980800463874dc880e45b2a90013c08025d90032588050080006d08000d30474390112080009530abe4800c08001511a92a4802c156104001e2e608800c4080097700486080086a50d0001608002094dbecc812808011a7459c64807c1042d40068084a39500031c802208056ff000318802415fd80003c080019901d3e880680802a25000b3880e8080021d080033b00685903d208002a501b90c800208004c10190c0800a0801b2300f8c4804208022db04cf68812c0800c9d003930807208007b50271bc81e84cd5fc003c,
  0x801021005f94801208000670800301095e990044836b00000604f6340028082118700014480540800fbb5eea4480240802173000cb4801208058f90011108002430154001e9e6d70000a08000650374f4800e08704290000e0800c0a0bb8001609b694003016d424000c082179d00018c802a0e6250004208003cb0813e4804e08068ed00309080420317dc0072375a980024080047f027fc0801453327801f22a8e0c021a080010f08002a1051901000c95056800020814ef700016480280802beb08c1b4808c0f6eec0556082e3490000f0800c4170480026d0b07400040800e090027e4801e080151f11d138800e2fa604000a0831315000888806008007790ad568804e0800b47a66c8c80084eacdc002a0831d0f000188803a0b1a4401520808e8d007d60801008000170a7100801202f5d4000812041c003008be11100007480248871a400b80800de50037a4830c,
  0x3d7b80014080f2ff0018408076088a2b10000b4804408016e100551c8022080759100121880ce0648c400040807b550016d480a209dce000380800e870023f0800a7fc344000c8371a40006a1bb18005408006b9002190802008ce2af0000708060080050908005770034d1005808005cf0a7be0817c0824ddf00047880240871be500002082520800fa7083f5c8112130548007e15e5bc01c20802627006078813230974401400910abb000034803c080052f01a764800a09d7e80038080c2e3001018806c080844f001ba080701ab80000620802a730007ac8028080108500375c802a0804bdd000438805c0804555001820800c145978001c05fb500048080086900f900803210001071007bc806a3d54c8008c0280f00058081196f00060080240804357002c588134080045507711080280beb00005c04c6b80300031d3800e4165080052808021c7059510803a08067510027cc8108,
  0x8009075faa08806c3f5250011c1e242801a408011e7006d308558023720017e2e8f0c0042028aa0000c0802ab9000a6880025d1b5c002208007f701ecc0802008010850f5f008072080025f0f0e2c802849182c00180802a13002fdc8006c1fa1000240290b800024dba4400a0732a2c000608077ad008dd8802c08018070062e0801219de6c0016080766900df50806603cffc002c031784004c080667d000a5c80060800335370de88026197ca4008e08018b9005be0804a14815c00223088f8007a08000bf023dd4805808195ef00066c802014ba54000a0800ae503c2d080120801feb003f5480600b0484002c08000d3080031d054c9501a8080fbb70002ac814008277cd0000d480480849a210000f4816c0809d5b0005c480980800e71080444807008001b700c71482220b36b8039214726c002a080f88d001370801c08007bb6dd9288030080246b01ff688048,
  0x8aea6d0000c4811e0800b15091ae880ce03a97c001c08003054a86a480440800c3103df7c8156ca7db00102080eac500017c823e1ebfd000e40829687000138808a0800bc30049d48018080560f0043d4800e080058f4928088034080004708000710ea7e100b40a6e7801200896cdd00004881269661d4000206f628003001b3e8002a0ad7440006085408004e080d459000d6c800a09701fd000018800c080002b08006a3097c210020a988600024067ad8003c067120014267f67400861905d000420807d450008fc8034081eef900062480fc982b9c04d408172f100281480500816c99000b2c80b804b41400500800ce5016084803c01eff4005e100006b234de08014052928001601c9bc001401c19c0012157f00004c8d43080044530f600006080071f34dd7480220801e130016b080060803577015e7c8014080848b00492480400801f4b001f44805a,
  0x6e0a2c0010023a3c007808002650d4f94809e08010f100ea6882aa0801c4b07d9c480c8080037122f27c80940800b6f17877c848c26ed7c0020080170900244c80ee08d0463000018800c08005db00321080780dff80001e07494c004a3078b000160806c9b00981c800808956e7000034804c080432700471c808c080018d018064803c0d2de40012080031d08007db0057e9003408038d70135c0801a080cc410002e4801ec94690008a157c4c0072080289f000ff880e4080229f014c30819c080275f01b8b8802a080a6b50018cc80080800f434119a4800a4e006000800800107012ca08018027c50007c080715d00037881dc0f700002700801181002f2080522854ec01740900fc0012080096b3010b0806808002e7086320802e08040f903f354800e0804f2d001b98807e02c3bc01fc4f164c000c083874003601e21000120812acd00207c80140ea1f40034080863f003ce48044,
  0x8000b302f4c4800601f97000360600c400062b3bb800400ef898001a0805fa1000824801208054eb001160805a0801723198d0c80100804df901689c805608733d30001a0801208004a900de14812c07348c001c0801c4f000fb4800c1476b40006080028300a968809608005c901e3248002083308500011880222c1da40030081a79700009c801e9004c800420802cef000bc481220804d590015b085465a87bc02763fd2f8004c62cd60001a08002232fc25480480800e6b00c3d4803a711df8003208423f70003d4800408001a54bc8ac8036080017f7adbd0800208005930365ec80760801ee30883e0803c086e68003e487934000a080037314a9d880361a2a04000608001b100b9a08008025c30000c1726b8002a080421f0185d480a00aa9fbf00000c802a082cad700021080a8764880001e080010108002f901a545000876585400284d3c1c004e42bfb8001a,
  0x800083080010d0d4bf9001a080310905ae2c80040801d4b0a011c804a080105100b9a8815a0807c8b000e34801808430970000cc80246dde74000602b170003c08063d9008118801a02d7e40076080080f00484881a0080d9f70001a8819e0379f400460e4690001e080611b0022d480fc080b9150003fc815e0800eb717d2208162325c3c013207f1480046081325b0001a48026090900300002080460806839000aa480480d3d4c001e080001708003291722a9001e1b222c0002080083300af18800c08017330371508060081028f000f50803408024cb00187880060252cc00901b43d4002408422b3000054805a0334e0000608003d70640d4802c0fc16c002a08006c501bf58808a08044ad02d84480e20800b1b0a83f080360800ceb006fb4803231aa4000160801cc900083480fc0221ac003c08008db0058748042896460003808735dd000070804c37e7680054080380b017010889408006d900a2a88026,
  0x84d1e900014480080616fc0036042a60009008004b1112f00802824b610002a080110500b1e480360800191009bd0803607cb54001a550cf0023e08b007500009c800c081247900038480664d5c50002608003470424dc805808014e706b07c80060843d830000d8805a615804001e08005570643388018401ce8003c0804c5500261083fe08007c3004c0480b83decfc00e404f014021e107420001e081b1c9000124802442d484000c0800335004804804c0800d01126d14802a089e68008008051cb000698800a0f0c84001817b65c003802e904000a817410000c080008b1f27c880140805083028a50803c080083f4cdfd8802a132a3c0028080913d0026dc808408503b9000114839e052030003c1a3678001e25c484002808000ad25317c804a080002b080017522aca901bc0a9be0007010001f7011d00802a08000f101b234809608005cb0349808024,
  0xa717b1000008803631cfe402a0237a3c001c0809b590002c4808a0519f0001e478e84000e08006bb0c3538800a16a7b40012080076100420080604704c000380805f3b006dd0801008231710000f080120800c5b014844804a01ec38006c150fe000521e4e3c000632e950001e3a4de4000e0806179001eb8800c0801a05003e0080b80800edb004890800c08013d50a6248802a0810cb70013d48012080000d0800011276001005a0802d890017348096080025f094f208036080103d00d44c80140814345003ac48030080118146ee748006080094305116080ca07d2bc006c080163d00399c81f8080051b187d948062080227f000a00805a0fa51400221252f8005a033a7401dc03596c04a80802d07005a0c80020823a430001888036085e1c900019c8064085ec8d000054804a054f8000340810a7b000c78802c080033b0059c0805e090ea3f000024806020e26c001442a4240040,
  0x802a4f0013f0803a08000c50800107073f8d00265be970002a7c8134000401e4a400541c48bc000c080039708006fd006fcd000ea22968004c082d41b0005a0802a08008270144cc807a0800653009098808a21f58c00241702c4002408d398100001c80281409dc003208330a70002c0804608000490800337046bfd00180806faf0019bc80aa082c2d50000b080060a0de4002e080033d08ef0881100402e800a00800139ac72c883a40811d310007a08478080052f4377f08032080664d016e64802260ce28000223db5c0030104444001204c9000004094f9ff00001880320802ce100acfc808208004450fced0801a01aa04000a6c4008002a0804aed0017648056a79fa80010080277f019248802c0800b513a1b30804608bcaa3000084801853e2fc000608033790006a880140862a0002e080cf790002f4808008001c910593480f6080013d00f4b8808e04acf4028a080608502807883f0,
  0x75094005437f88c005a4aaf4003a808c77030000508004025db805ee1c8264003c08a0f4f00002480248a35ac001e0800359185a90800e3a001c003c5ba6ec001608001d31119f080080856e7f000040800c1a3428002e1b7ca40030080213500f96c803e0800089038270807025f65000080803191009b0080360805b790069ec80640801b550039cc80363f0120005c080365302a418801e080006b080006d06cdcd004856b5ac00100809581000864805002729c0072080856d004258802a0850dc0010082c38300047480083ba3d400e20803af3052c50801e0803b89004764801a08001b7049480800a1df04c002008000fb018f1c804808011fb000d9483120800115011dc880180800959006f58859208032090178a48030035e2c008c4c3a0c000c08012df009e8480340801ec50050ac80240fe0f40078063da400842a9d7400320814e2d0014c8800c,
  0x801bd10009fc801e08000b3024840804431ec28009a08410ed0003cc818e0400b80166081cf69000a8c81700800c7711bb648100080300d0069cc80f60800c5b009330800241f3e4004c04415400740c31eb10000048012080175d00f2988006080751f0027ac80181526b4001291499800662fffcc00100835e090000848020387b9c007c0809d9f0002f4809c080405d0003fc809e0800509003a10806a29ef44001208062830070688048080116f015bb8841415dc80048c325608001e08000df02073c80506ca274001ea1dc5000160800049080006704caad002c080568902c5ac8024080169f0019ac80300ee1fc0012b5130000281f3fb0001e08302f90003848062023b70009c080214f060938801808006a30102c880062d14fc00300800a6f40a38c801205ade80016171324003044ed64004a034298002e14fdfc002a1fd8680026,
  0x809d010072b0805e13cd1c017c1e7d840244080df550018fc808c19a2b4004c08085d300911482240815bbd0000ac83240805b3d015614804c0f7764000e08023dd048880807808022a30523108016083cc40006082bded000078806c081b56500018080240800409145c988012228a8c0038080b5e7000164801e0802ff500c0288036080051b1ae6ac8010080029500cbf4803680f4f00042081e0b30000fc805003169c00842bdb9402e608005096d807880320805d79004fcc804c7713b400b0554234011e080007108004430acda100c6370dc4005a0800dc900192080180468f0006c11d078000208002e324dfac800c047c140042b12b78000c1856200010304740008c02a0e800fa7fd55c00c008000f1080042d03a49500301d445c002c0af9f4002e08000d301b7e080c2083ed9d000164811a88602800061a6fe4003a6af0980036,
  0x830e9500041880d0080b9cb0001f883e027a238026a2e43e402f442dc6c0022d6add80012030c3c0008021974000a082767f0002a080727e34a4001e0800097276180809c0801b83037128803c08026c90082b0805c05e35800480827473000148803c080044325e5508006083d64005208002092b6ce0803c4c91b80002080018503691c80700805c870065c4800612d7e8005408215ad000210805a0800e5912bcc4800e15f280016c026e38017a18818401981bbdb403cc082b0ab00038480022ab55800340801625004c8080626e2cfc00480802dc500380c8024bba7ec010e08002231ab28880761a83d4001a92d1d80030080068001c44e7100018080abb90019e08104080065b01f7a8802208000d32337cc800e080cdd90018988012309cec0022080132d0d6c5080066b1f84001e05d1380050080436903a8b8803c,
  0x801bd700a568801606e2d40018080021d01b7148020390bfc0096870e600018094c8b7000010804007005002ee088faf10000cc802a080091d5823c080e00802969003280802808006b900231080740255f80070179b3801a409582002880802ec301bd5080fe06839c0010080222b003cb4800208001b1040cd0800c085b5170001888004080026b0332d080020df00c002a0a6868003c080973700080080301dea20001e258f14003008003e5044194806a080021d00a3b0840408a3c39000058802aca0e34003c08001852b7b6c801e08002ef0cfe2080180dc0d00010039ab0004a0493dc0028111b3400c0039954004aa43d38002408009492341f080b808000490889e08012084e640020379c3400220800be907501880740800529003d708036825ecc000c081945700035c804808007db00484c80760891a770000f0804e6d9af40056,
  0x9f41401341e97f40328082c07b00009c8066020ee000ae0801843000bac80860825cf7000d188024092025100001080600800a8526c5f0800a04679400023b90d8000a48f32400080809fb300440c80180ce18c0006080bc5d0001b8801c082d77500060080420a0740100000c805608024f5002ad0801808001f33768a080b809108d300003082541678180046080037101b44480780800dc95a2cac8018089b40d000054800e0800751048140800c130438005a21e894003606566803c408000170e70008062080728f01651c83ac1ad5c4002a0832a6100039080260869d40022084ef0d00030080a40804d410147e88018b7c4e800065be83c002e080371b0013208024080004f07e1f8807a0800883848e3c8076080002508003550b7319005008005810187b88012031d2400040829f4b00045c80080804e5f001324801209d57c50000088034080240b00483080800bb6d000180801951138160803c,
  0x110c3400ae080037302e290810808006530024c080600800a6f0036008476080033571875c800c01a0bc002408002a1026684802275e3d000081d88a0001207d3e4003c08060bf00e06c80a20801aff007a80806408086801380804969000378801a768bcc0034080005910d2a4806208008bd00b63880c408001af01a6a08026080fed7004714803c088cb7b0000c4800a080060d0800821003709001e25a9ac000808000e5699c0480820415c8001408044f9004d308130080006b08000bf0fc45101eecb8c64003c0801fb50103cc805e088920006c08001bb01a8388140420f6802a6330d0400b808018e500d6a480da04aa880028080c56b0007f8804a11f4ec001808015f70e7034802274628000428a3ec400f002730c00365b84b000200800bc300295080120733c4003c0490b4007008003b301161c803c080043f047f6480060801d7b02bc50800e080332500ecbc8058,
  0x8002513634088038c9ca180052080037304f704803206e230004e06220c001e080539f036f2881e008004c703138882640801855000f508048063fe0004808042d3054ef08132022f2400ac0a671c004e01cea8008c080010f2568e0807c24007800240aa0a00036080010d080032b0242dd00da08004c122e68081f203389c00163bb6b000660ee53c001823daa4000e01c348003008001d332bfb88004082d689000210801e0801e17019d948006080020b0242e880181080480018080637d00f978802a08000ef00fd5c801e9b845800720d2e1c001e080009508001f30d88b90012080cee7003fb480780800dc712cdec803e01a698002e0804e670085d4801e080f8c90000f0803608173d50002c4813e100007106085880327e4c04000cb2a8b4001003e3dc0002352378007e59c8340016080042d13c2c08138080015b021b70818e43b5fc0004,
  0xbc9bc000d6cfa89c00ae0803215003828803c0802e9709fe4080720803c71000f848188a71f44001e08002650a4e3084a2080052702547c800e1aab90007c0cfa98007203630c0122483d10010201db64014e0800239023fd080604523100026094a2b300002c802a08002330603b080220be8cc000e0811b6f0003d0801608055fd032d0c803c0800043d2882c80720806d2b003ac8801a0818049000c94802202361000260800fbb3f770c806008057c5000de480d212c580000c0961ad30000288070c2d0480062080063d42abbc81b008019cf00487c802e1b751800ec08002e700d370808a0849f8100011c835e0814fad00036081da0800eb10011f4800c080025908002e702d38500620800059080009d07fab100100800f5b1375b080120376bc00120805a29001c98806208014b10022cc808e080179f05836880327f64bc000cd3640c00060801741001000802408001af059d98814e3ee3bc00ea,
  0x80008b0260ac804a080018500e360804601ba2c001401c15c003a08006f7158c288024080017f058b3080382be700002803ec70004256ebcc000ebfe3d0003a0800c770011dc806008df9c004a0215d8002853c928005c62dc400058080036d00651081280808ad700164081ae080052901497c83fe07b188039618f07c004044b91400120febc8003208011c30697e4802208001a5080050b00aa71005a1e3c6c001e0819ee5000180804e080031300bfac8032080023908df80801c42c408000e0800fb500ee548004080788300075c80a208000e368dc60803008001b710ae80800c0856957000258806204596400540800aed00db64800c08047cb00fddc800a080004f03c2708012080049d3cef64800203fe78002e062afc008463bc4c006e3ea2180100081014b003bb8802c080a98b0010d0801c0873b01000078803c0801877010fe0804a027e240006,
  0x8002b3141e1c8038035804000c080064d1c77ac804808222d700020c802286ae40000274a3c4001627c930010e2c6de4003c0936e4000208004253ed728800a08000430a07ac804e071a18004208001f701ce84810e107a78030e01f48c00f405fb4400860800f59274238831c089fca300006080e01a4760005e0824f2b0000cc80200b8ebc00820801169004e608032080027700ed748030080033d2e715c804e02a1c0000a0800517a26ffc8012080249b0fefe8801805a8280056086c8e1000044804608000a7080013704a1610038080010106e0b08010267a5000d4081ac5f000158800c08005bf0039508004080103d1714688018080017500f4c880024ea7240036058e8802200801021004698852408192b30001a0825c0800f25000f1880bc0805453001e5080120b9a1c0016080024b013ce080023d1b3c004e3000002c40540c0044ede1800140800269439150802e,
  0x94acc00006081e107001094802e0a2c780032085fcfb00002c8006134a98001208006b91eea7c802a0801fe70259908012019d6c00480fb1bc0016080223900e85080800807fcd000730802a0801f01003a6c803408016b5000d8c802c0800db70020b4800c080025900d304804e037c78002e08071d100465c82b2080015b00a9f8807e3a87d4004a0802e3700071880a8773b1800ee0800e950016bc8002517078004e08012712b690c804608004250e33a0801408010f10aa0c880540f607000ba0443cc003401c254000808001e7008a5c803c08002bd347efc8120030a4c0046080051502e260807e4612bc025408031ed00283c83fad70b98000c0800167bb779080b60232f4000a2c4f30003c080136700574880ce08036bb004b4c8072081fa470001288006084a68d00003480160800ac10b8ec0800808010390124f081f60444e40030080588d00072c801e694f980006,
  0x4e088006c08d9e000248826f800c02650e8006c36a000002e08004eb00c99c80060d324800181239180006080eb090005dc800c03560400f813b26c0022080017f0fcc90827008b6cb900003080aa0842e2f00052480520810a0f004e48801e0811e9300189c802c035104007e080005304d91880c60803b5f00202c829a0483680040158b08006608005d100a08c8072080003d08fbc88074636cd0014e1e88ec00d827f024003e08238eb000478801008003d70096488020027538000c08ed3000520802e3f00135c800e04e8f00004080118d151fc880385e0fb80016080161b01548c80620801b4100dbb880ae0857f73000194800627260000060c8bddd000004806c0306ac017809873c03ba0240a8001408007b50242308006080858700428c8016112a8800303cc8e8003c08014450af380807a145c940066,
  0x1d2a402dc51fe0400420800e0951469880d2085865500011480d4080017b20dc1c801c1afa8400a2080004708000c503a891003010881000140801fe1029eb88084080bd9d009100802a0804b85001ffc802459d52c00d208044bf0022c081e6034cac021c08305210000c4808a5470e8003a08005bf00ac44805a0801c55001680802a08082b50096fc8012080307d026868802c057d10000401cc68001e1879bc00489742440026043cd001ae09b9a6100000c80360805b2b001818803c080001f08001eb107911008a067b9c01800800a670164c48008338b04006008026c3000dc480ac080f121002f9480206d317400168e171800382f852800160802b4b0149dc847602816000e24bb07c00086d508c0004073af4002605a66800781f24a8004008001fd08006ad00b269001a08ce443000014805a08003e506b4e080040876f130001988348080462500067880c8,
  0x8f63400080829999000064808204d490004813a46000601b9de000b00804289008cc0803a9a002c00260802c5903d180801c07d9e800601c4478001209753eb00000c80980800683068a1c80b2432690004408009ad01457880400d6ea800c608009a900399c809863a324005e08045410003f0803685b05400380b4574002208129730014d080cea8151c01e60800acf149828841a024424004208004e106df1081fe080427300f154802a080391d02d5c0802a02762c0022d3d5980006100011b02f5ec8012132ac80038080078d2d4e58802e5a9e4c0014b3bb4c000a08003e54efc30801808000110e64c0801e0800b29014304802a081c1db0004b0806c188f88006008021e90d41a8802c08009d90021408028082fc6b00057080480802195000d20802a080186703759c8060080115f013c448032082e35700005880ca080121f0ce52c80b4080b10500594c812c,
  0x801271000e48803c085a800058a338f000840800773002478800637c4f4008c8263240048080a7ed002e9480423fdc10007c080bf8d003dc8801e0800139080038f01fced007e080032b121e6081b8228a10004c08587800140803dc1000470803002aa9002621b030c00fc08005cf0165cc82cc2cc73400a008753a90000b4800c6c747c00022fe7e000060815daf0001f4804e0af27390000088052080015100b784804a080096b00674080300e6ea000460bada4001208019ab000a5080200876100066a54ad400240800529002fbc80840804bad009b54825855fef40282080013974d460800a0800a49002c94804e0c40b0000208002595f9adc802e08002232762d0800202072c00b4082bf15000c7c804e16424800160800281018a8c803003285c00aa080080f001ce8809a05bc1402a8080321d01594c8010019b5400b608009a3008198800a,
  0x31896c034401abf402d6082f5970001908130080006508006cd0494710018687300000c080d891000348803c2a05d0000c080040701edf8801a08034810074ec801876b20c002a0579a0002e08001d301b2c48012027c6000540801f49013b4880b008361800822d9384014c081f11100026c805a080029308006b9007a09008408000e5058dc08042085bcc900023c80343eff1c002a01a880001e0804b0d02b92c800c080011901fa1c8032080052908b1a880d60806c3100338482a20a88d800c608035b701c264809609a7e000340568f800022796ac00e208011c30013b0802075c7d0028c08003b903c978801a08d15ed000014800408d6859000054801234c2d8003e080467f0113a4804015743401da3ecbf80002080067f029e7c80060800d2101fdd8804608016ed0336e480660800409003720810e0802a5503179481d61264b80156080489702d23c801063bb2c004a,
  0x1c68c000803c5b4004e0df8b000520800611080069d002ae500c808030cb08b7cc8034065fac000608004a90daaa8804202f07c001e0800119ad641880140c51a00012080092fc1270c801ed01080007e0801ea10053cc8040c6335400322cb42000701949400006082af79000b04811064b6ec001e245038004608002330fd0bc80020803b390043e884d8071f5804049c8e30004e8ca6f4001c11e5240072080594500bad880120801837000e4c800c2c3b44001e0800fe900f2a080560801b6b00649c807e09ce07d0000088018024998004220765c000a08006830026d080780cc180002c0b186df000008800a08032d1002484802008073bd0001f480340546cc004808006493badd4802608059750068f0806a080107949e4d480e61880b0018008004ff26b8b080ba02009c00a6041fd0000e0e54b400221619700006,
  0x81ff1b00124480880ac3bc009624fba0009212ba2c002e0bdba00026072244003608047a50010e8800608004079360a480460c0ab000907b3ff000840800dab039138801e4e67bc006ca586dc003008074b9006234802c7e5d9400dc0870dbf0000fc82e4044594002e080004308001bb09c541008c1542f800de08037010023548280242a6c013e072c90001208004d500366c81ee08009a9001ab080100ef3100020080074500235080700800b89007410800808000fb0800905010221000a08002570cf15c800e02771000120c145c004201c2e8000408000ad02a5408080200e40019e03ecb4004c6af3ec00440602cc009a081e407000e70806e08003b9006f8c821a08080470001e080d408092cb0026a880766914dc0048080028311f40c8116762cd0005a0800827011a1c82b00813205003e34807823ced4000c080028726fcdc800c,
  0x8041b7007e8880040801f0d0083d08038080102b0749c0800c086caf10001188012079994002408046a90013b4802208bdb33000018800c09e8e0002c0854b3b00005880280801c1300409880961e5de40008076ed40024080018d02c62c807018108c00b603d3580006080028d007b4c802e081c35b000180828a243f64006003a69c0070080013d05ad448066ce82000008298930000608003d707b16c800a080057705e170804802d3c0002c547228024a0f7a94048678ea7800320802e3f00ab4c8006080158f039748801095e638005abbee6400080803ec3000f34800a08042730148e080145a1988000a082a0b9000cfc809808006f1003b248004080011b1187c4801a08032cb04be3880641bea9002300800d810877d081420f8bd4000631fc80001878ba30009608047bf0028a481c40801f49077cbc80c60807217006d3081984fef2000a2,
  0xd9770800780802acd0041f880460479040018080d0ff0064d4800809b0b4000a104988000c08036e9001a1080240838680066080860f0005dc800c34488c003008015b50027248018080023b096f84803c080017500a2cc8036041a9000920803bad0003ec804208033eb0816c880a20800f070216f480b2080010f08005d501a5e1062608000f11449448196080006b08001f7077cb9000c7a7cf0001a0803aa5003d4c80220800d034f68788038081af8f0007e88048084081d0002a8802808010c1004038804801e978003c0b9d0000020213ec0046a99a10000e0806e03002a74806653ff98007208104ed00176c8042080103f023d20800c08638f9000178801609b10c00140c90e3b0000048058080559701f674805c05929c004098a65403de063810055e3d5534002005024c002408004e1d1ae84803608009850063a080060804541000f148018080156b014954800a0808e630027f0802c,
  0x800043080006704ca19000a08007b53d820480bc0803983002ad4802a080c7c1006f6880e8080022308005a70125290056080022d08005f300b9ed000c080d09900076c806408018b90b59148014057d3c0208080097100263482e40812b690000dc80b8045a5c0006080002f08004b10db60100120800683004794800e080033d031f40801e21f3dc004608feef9000018805c08003cb1a06c0805401fd9803e80801697004008807e04875c000e080015b080042d01439100460827cf50002c48042080856d0095a0803609c6b4000c01babc0020499d6c002a087808007208e16c00729f65c00070acff20046808210290006f08020083e1310000d080040802e7900196880201952f800220805fb3000804801808474c50002dc802c17df8c008408003ad08005d500425d00cca648dc01da02e95800580824b3900007882f611feac001e637bb000520800c41011cc480140800e3b00c4f480309832f400900ce2640006,
  0x8001af46f6f88012073a640036080049d008268804e080052700426c81aa080016f011da883f220cddc008e0812aaf002238805a08021dd05e1dc800e0802ea30a69a880282470f800621a023c0166080413304f7b8800e064964000a589de800c60800581008964808c0800b89001ab480a6082a0a70001f8802c0800e59027ac0815c3773c8003415de6000f608008e9003204813a08b5e490000408058086f10003604032c0014082262500029c805a0801c0900b728801042f5b8002c08086410007708060086852d00019082287cacc0039a08040a9001c2c8104d9eb8c009a389fd00018080858700b82080207000a000102772c00036024e94000eb47dd8005e0bf13c0008b85cf4003608017090267808024b5cb3800040568500306080075500969c802a0800e7d2a9450800e6140b4002e080ad810027d8803604aa3c001a,
  0x80243d010610801c08003fd0186788036bde78400560802d1d01f720806c0801a2f0a3c48803c3db4d0002a08002e700c56c803404e4d4003eb927a80082080098900a43480140eb534002409f34a10000148034080394d0033fc800c08003350dbfcc803615d3c8005c080023b6a964080cc08001370800251037e09010808017cb00bae881f8028568006408009ef0046e0850c08015c51b12b880640800305056700801271dc24001406e0bc001008abac001808793c0044d7b8ec000488710c005490c4ec000e265cd000a8080002908005f30f5b41001e080028d0162c48070080096b56286c803032aa8c0014164e3c001608083dd000db0804e080bef9000564804e080031d0add488024067bf0002608016970ec834801008031c700177c807a08001159feb10800c08478030000888046a23fe400de08004ff04e9908006080040704b30c808a41403000500a5748f0000108004,
  0x80004f08000e90637bd00360803cc700e220800c08056f3006828805a085614006c0839113000084805605fc9000fc080010f057d78801e80929c000a0800611199e48803c080022d815d30801848b820000608007f7646eb48068056cec003a080442303f210803c08097cd001cf88134080136d157cf081980800e090098c085c418db28005a080075101594480400aca34002c08002330bae74801008000d32901b48048080a59d000294802a058428000c02c610000e04b41c001826ef64000a065d3000240859dcd0000a88084080006508000fb0f9061000e0c6104009a02e5f000060f3b340078080089f0048248006080028d00fac8800208008db001bac800a080040f021150800803ff20005e08000e3095ba4818e0800e3b44fa88812422404001520c730400820b4a6800380804253003b6880dc0426f00302035c5c0040283adc0044080086900dcb4811a,
  0x18834c00320800b513a673880540800ceb010460801c080026923c0588066cc3ec400240421140036234c48003c08000b508000c10152d1001a080009d0e3d7c807e0806a91000740820439bf4805b8038a580012080019910c0b4805848a56c0072080b0cf008310800e086373f00023c800446842c007e08000a70174f08018032040002408001d3082f6880aa0801a7b001bdc800a081c513000b10800e029d5c005208032990055b080260659e4000cda86ac006a72b2f8001e08002cf028e9c801e11526000360800e274fb1d480720802821008670805408231d90002e880249406e000aa1bd0c4016e1074b0001c064c68001a0b83f402280800329370ce480282db5a4002a08011832ad770800808004c1006f4080120800b2d02034480340801acf000bf4814c080ad65003484820e02a00000e0080001d08002871a924102fa1ed84400300810a0300034c8010,
  0x778600010080002b14d0c0802a08c966500005480b608002cf072a00801208056330007dc80b207c128001421da900034080099b02ab588020080340f003148804002bed8008c08120370004d0804c0800059054018801a50c224000a38d51000a8080394100afe0810e0800557106efc84bc0210fc0002080184302c6488030080029502e978801c0a317000a40a68d75000008801c0800115080f7080540800511028ae880a408000b30e8fc08024031c880018080a04f00e79880c005d548001e08001d3824dbc80360802d710007a0810c466fc8000208005ab006314800a2fc8500032080050922c8dc814a02f6d800641ea950000e08000a301e63480b40e564c017e0b1f30007214499c001231d8f8005c09c42630000108096080038b8e8d4c83fc08178c9001c0480b80800ae510f224803608000bf02f250801a080a24d0078d4808403238400961461f800ee,
  0x8009ad3737b0807008000c7022470801e01c494015665adc8007408013c3048ac081424e1ac401da080176300145880c20804133005b9483c0080fccd00497c8082080094300330080381d9090006c0478a800340802cef0012f08062081609700011c8010080392f0041ac802a09f76800020801ab1001e048060053f14003649d0d8003ad56c540050082d5a700008c806c02f88400ac200000dd87764807a080074b0f0dd080ca08fba4000e0800029074300802408045ad0113a8803c4942c00042d30cfc001c080065b06305480022bc280001c4e8a4800b015a7a80028286548000e08006b900218c80280800727001f5c80665deb20007802cb500014080102b386dc880280888b9d000078856602b1d4001e0800955003190806a0835e8b00026481b87c920400340808b2100030c800841ee0400ca0806781003de08072080013705bb0c806e,
  0x8038c904ad4080120804db3000a948046b20410001208003fb046cbc803208082c7005668803008011053e59488004160b6000080801b2f0070d0806c0800815004868803608006f721d2bc80063a42c00010150660004e0801e1300174c806e081d280166080004f08fa0c80c0080469d01b4d480420ccbb801c808026350021d88134088efb500002080420800b0301234c80520800e955ebbb882be2580cc000c080c9b5002afc800e858a7800180807207001708801e021254000cdb306400305682ac0060105cbc002a3cf7d0002808000ada5dd40803c081cfe50002588086086c32300002c81c60801915001bf0804a08001d302cef480062c14d00024b69a58008aaf460c0006080044f0dc9a8803c080599900ca9080060804807000ca4801208001eb101d80806a3d4874003208088cf002228804c08074150113d080060840a3500003c804e026328000c37fd700080,
  0x3cc84800c0080a5350075f8801e087ee0b00008c804817ad840058358be400841a69640002080004f113ae0804602a834001e08008ef0738d8801a080585b00f8d480220800a970743a0807808000970418b080360800d550011ac800c080051b05247c801e080298f002a308030090152700003081dc7b87f8032853cd7801b602637c01d60800dcd007f3080282a4fe0000807367000f628795c0064080008b0205748026080092b010d90803c5796880048080285b000b7880be093d71d00000c802408ccd1300003c801e028848005008015b501d038801612aeb4001e0837beb00018080020803d6f02117c80e4086a519000184805a08000ef027400804e03875c000a080006b08000a71b4d11002009e95ff00001080c41e199801fa08016db041f7483c411447401b80265c4000a1b6438001435b3a0005a20d13c0034a46d84005067a9440072,
  0x5003c00220f62b80006080019100a9ec803e048fa00030075800001e1f75ac00281f9b54003c08000c71048d48026098410000608001bb0210dc803608005cb0ea60880820481a4003608000532c980880080802fdb014ca880dc0800b151bd500846e04a9dc004e0800a39102ee8801a18bf2c00360800af10852f8801001b5e802820801d9f01110c819e3c3b28000808006cd06ca5880660a20ac00120801d7106a8c88058080062b06bc88801408116db000190806c024c580024397fd00036080016f00b92480060812db700140880a0080a3af00055880120815b410018e480060803d1f067b4880320800293010634802808001bb0f0864803208073210010f0807c032778007e080415900096c83f63b6670006e360cec0012080006d0800161038db1005408010c9001cb880ea08007db06056c800c08001bb10d11481260806703000bb081b6105b9c002a8a92300054,
  0x7786a4004401f3540060081bc850006bc80a0080081501e06c8018580e9c001e215f1000200803cf100515080300806f65000790800a08072250033b4800608015052f2590801e08009ad4c76f4803c032874008608007450102d082a4080023b59f23881920802513015c84820c26fb34001e08b9d0007e035b9c0016080014b01f4b880506f77680046021c9c002001a1ec0042033f6801e403d23001a0c54b300012172c340006080bae30042a08022080224f01275c80021157d80076ae981c001e090fb4100003080660fa6a400120801777035580800c0803b9f00205880300cb748002008023e300de088046591654006e0800edb0e9b60801601d49c00600580ec001808a19bd00005480ec08001390706c4803c0801db300e75c80466ad56802e40819cdb0009a082340802ce1038ee881f608000430fea0c8288080015b080028d01c8e50008,
  0x806d2500387c8020080dcb50016fc81ce08002dd080060d009909016807c22802a4080002f06e7308086038bac00d895f63c001608000e90c8d7880da261164012c05242c004e0814077003bc0801e0823e2d0006ac803408034370220ec802c04b16c00d6572b68003c8495a000c0059e20000cc7540800124a23740054080018d00e88c829c08030790033148150080ed1100016c809a08064850003f0803e91939c00d0080026b09a14c800c62a60c004a08007610bbf8880160800f9505a21c8090080013d02313c8182049048018002c5a8000a56c31c005a080149f2f45d080060800ae7046e9c8048086f3cb000054803c0800b2d0915cc8002280b28003604457c0072049888002e0800049080026913bda5003c118e54000605e098003c334170004e02e4c4005c19891400d608104a1000450816208015c100258c817008001330800137266efd0004,
  0x80015d054a60855c0804e530017588002037b7400d208004d5033640803c080abfb0020d8809a0800cb30029dc80420808d010039908032081694001e242450003a0801a510e253c80560800bdd00a1308016080014b0800151037105006c17e0d4000e04325000300844d89000050803608001370e1b3c802e0801e2b12b718806c21b310001e0f4dc40024080057708808c80320a47a5900000880a00801541000a9880120808eff00024c8084dbd23c00260800f95000ef080480800eef003080805e080075121711c8014080228500c43480280807589000354805c0800b8909d59480ca080006b080007f0b7001017a0340bc056608016e5000c40808208019ab00642c80080807e7d015cd48028b722bc000203f878002e0800029087da48018080619101313480aa08001e7080052700aec9003c0800359087f80800608004451557dc80061e7e58004204ac2c005847be6c005417c0c400606609b400560265a0002e,
  0x800fb5056c30801208023f300114480461a23e0002a08039ef002784800c0631ec00380d8004006c2fd8bc001001a10c00d209e328006e0806c91012f44804603d200001207bfb40002080015b13d308804c0804021045240817480956802fa080de59003d8c82ee09cb2800440800871008e00811408016db000b388028659cb8003e407af40046023280002008004a920024080a8080009d0ba6d0800c6b3878000a085decf0000548074024e7400c0081f83b00008c803639787000d00810d1b0001b08008bfa040000a0fc8dc00a80517a400140b7a6c500000480240800a75006484802e08001fd0095108062080069d01049c800a046ff8001408060bb0038f0800402a2e8002608011fb057c4c8022080184301b6a8806208966e900010c80280804f8500fabc804203ac2000381338b00118080074500354080740929c8021c,
  0x8514000060922c2900002480380802e39003e8c800a235ef0001845b700000231db0c0028080006583ff04803e09bc34f00001080340b6538000e0282dc004608311fb0008a080d4080036dd9fe68803ab210f400a2034440048c0800f475842c881fe026fdc00a802ea34021011c8bc006c0801a4d00153c803202fe00000c0aa578003cd9b250000c02781800062952740006910240002408020ef0010b88012080566b004184801e0800e5d14f7288106944f94002c8e2874001808045e30219648088080015b080027705004d008a34b7e00014080102100d148803c16c1c0001c02c178006e01f0f4003a36cdf8032c0801d99004a608370d4238000200800061028fc080101b6ba0001e2153dc00d21c4dc0000e081bacd001f3c802a0840f3f000110801811c96000d20800eb700bffc8036,
  0x800d8d062880800ec7e884000c38435c00520800a85003bb8803c0800d798507d08080ca855000040803be300187880142c8000001e064e1c009c0293ec018008005ad01cc9c8466041dc000260800c1109f45480040800269006e4c801e034d10002601f32400460801db7013308817c79f2200120353ce00004080387d00064880800802fcf000d48802815a068001e080d9ff007bfc806819081400be08062fb011040800e08007bb33534480360854839000098801008030c7002ec880e00febd8001608009ad00183c8054081b4690001d4806011fd84002408013df0459848008080863f001ad4800601bfa000543888c8004c08003b308003f500f661010a080ba65004204862208027370025f880300800511066048800e649ebc02d6080064706ef208052080406d02394c800e030820000a080094fa5e73c800e6cf55000240800e750012b88024029fe00070,
  0x8002dd008b20809e182c5c00180477bc003c50b7b4008807af1c0020080017f013a0c8006028c60000a039354000e080015d0182f080a005ccd00156140a84003608029e300b598802a0801a93007404814402c01c00ea080e837000dc88056021014028008001bb1c9adc806e080038f055de0809c629e180058080058f0157f8802a03096c00fe080a349001da88030080199900a5f8801e48ed04000c08001af2fda0c8030081cc9d00031480240800d2100448c80883903cc0158080287500b06c814e0800449007290819a06559c001608095b70005d0801e08062d70204848006094ea800c001d68800d8080394d053f8882b80831cdf00022880e02324c800340800593020580802c05d9c8000676df2c00300805827010c9c8016080037100645080184d29e00056080015b08001cd028fdd005a08004e10a4b00800a1c1ed400325eff880004,
  0x8070c30028288070080041b13192882880803cf70007f8801e579aa4002008534eb0000a4802e1819e00096d201ec001a2fe9c0001205641c006a0800c83042d68803201ef7c01e43ee95c006c080051554e37c80f8080049d094114802a08134d70002808094c1ac58000208005c9008d2c80460800dfd13a808800e020cbc00460800f7f0019e08036768564001e0800e1d0e6ef880860ee694005a110bb8002a08044bd04341480246e585c00a20504f8001004c0c8013a08007c98ade348058080d0130086c4836e0801da500191881f608004c10871a4801431a5c4007c753414002c08096350003bc805e080007108000f11b610900a808003a90091c8802c56f8d000180800a9f01b4c081723807b4017c1f10840022081258d000420809608129c70001d48014099574000c08017bf00ceec806a14a5a0001864059000300801835020f708078,
  0x8151190008a88010080686b001848802c080029515215080100800d2d012510809c08220e5000078800e991604005e08bc7310000608098180000b08000595a055100b208000d31ccbb480c808002d779f10c80223c1ed80020a0ec280090021668004662763c003c08007eddb4b0c808c080055d25c5dc81b024994c0054d108fc00d20800be98d2ff0834c0807dfb014f88802053dec800160800dc70122f4809608009e3401e2080120810e71001af4801e080610f0021c081f208016cf11cff481c403109c0016049ab8001408002f50464808084040c8800060821fa90004c4806408025f7003ad480181f27bc001e08001eb023568809c08035ef005a00803e35a79400c608008bf3f04a88046080239500684c811608010af0041c080ae1c50dc00461980d8007e080618b00654c80560d83d0001c08dad2b000018804408001df008cf0811a42bdf40132172df800102dc5b80128,
  0x802f2903ab748012081013300128880e85111e8003e136cb4005a06fe1800c60801f5100132481b608003d11212d08006080876b00fd94812c0329bc069008010b1030cac800403213c00140807b7700310c802a0933cff000028803a080022d0171cc804208083b900dad0807e08001750b6db48012178c50000c0802b8d00a84880080800dc775d6a8802e08018f500cdec804e160950008a9b1dec00660800b9900f5108066b3bb84001e861af8000608059b30017348036039450003608019cf05631c802001d3e40022021ea00018080078b4cd61080180818c490000c08066245d840026080358d010fd88118201c48001a1a60b4000c02c0240028080266f00a53c80023225e8001e08007450d0b8c81b4080094f1a97cc82840c1b04013608001eb025d4080f00215a00138080015b8f94f08272080f79f0014b48028080658d0003fc802c080017f01a2b480ae,
  0x8006a10128ec805a01cf90001208094a50003d480e408003b300577c80e2081de790006008014a1bce80064080002f08000fb12987100062957340044080457d0007cc809a08032f9004548802a080d67b0004a480360806e8100eec88098080e90f000118800a082155300021c805a0846c3d0002d080320814ccf00049c807026cacc00620801cb7003fe883e808003d1029ec8836008036d10349388024082bfd50002d080320801d4100cf44805e01f2f00068c692c0002408abed5000058805a5f4dcc0024bd322400700807dcb006d8c81a40803001001c14802a080011b01740080060431ac002611b738002414fae0001c092d78002005a60800303fc958007e0807939000e2c80660800d7906a7c08018259b500064b57bc8003808001750283e8802208047dd00966c806864d20c005e1289b80014080040900d6a0803a08001f70092f480180394ec0032247eb80006,
  0x3388d000d00786f0004815f180001e082332300012c8086080220909c058809c081e52100050080041da8b800120816c3900017480f60807ced015b28801a01fccc03ca08000e5096ea0805008069c5000580804c080349d041f28800e080161908b0ac802408001f704b79480642685cc0072337d5800380800d0f002788805808055f301b43880540d7df0000808001eb1ea000801208022ed00c6dc804c0fcd440038196a5400cc0b8b940072036958017e0b45640072080201d11e9f8809c0800b5701be40826c279728002830d9c800020800a61003ea4802a5f9e40004208027af03319480820367680120080122b00358882e8049de80048023c8800560805f650065cc802a081d651000cb880060801d99038adc80040800aab44e074801a0827b3f000df080101acc700050080040f021d10807809179df00002080220800eb900372c8050080928d001a0c82ac,
  0xbd0ea40088035c9400740c748c002831056c0054bd89ac005c02d6f4002808054df0085d4807a0800a6300a8d080a60851ad3000084803e13134800461c974c003c3a14fc000e240b18000a094afef00000c801208000530e085080d4080010f0229b880244fe3400054080a4c300029880244d0350007817f020001e08a8bed00008c8022b3cfa000ec0896b930000c882140199e00048088284f00003080c8122a40005e08cec4100006c80ba087a56100003081b83bd2e000b2081c8c10003e483267b8e10000c03072800480800a6701c46880240b2b80000647590c00788a72a4000a0325b00018080022d024b40805a087b1c000216ded8001808010f10629c8802288fc2c001e081169f001fc880b612f7dc018408005950a5c3c81aa04a0700008383f000046081681100078c8062,
  0x4fb94c0058080016708004a301ddfd00b613259000960d0e94001608009a327b358802a08024430e6c6480140362b4002808000656e0a54802608006b9014120801c0800551033108800e080e43b000e8c80a636f9c0001e0528b40012ad90a0002a606864005002696c0018080e97b0003c4802e04f920004808038470021908002080746b007f64806a08054710038b880c616674c0020065b9400f05cf7ec034c080052f0064a4809e08005d10192b8800c35b460004008003fd00a1a080240394c8019a082ff2300020c812c08d87f9000034802e080014b717c30802a081b4ff000d748060033c6c006608000c103309081ce080028108cd9c80203e0204002204be7000900801c2d0562b08008061a800012025124002a04ab78002a02e03400285c549400442ad294001608498a3000030808a08000f102fdb485305c47940180,
  0x81260500294c804ac1924000a0033f00000c0808d0b0028c8802a1ca6f40012047c7000620804b7700258480840803865049c6480281021ec000808005d13daf6c802a080184d00e33080c6089a7c002202e560014621473c03ca080010722f20080380804aef004e50807208269410000f4825e08007cd099d1080880800347004560804e077f1c00060817591000df880320825d3500092c8006611db8006c123470004c1ea5480042080042504743c800c01aebc00565577d0000a0804531039eac804a56aa4800100821f5300022880360801b910ec0648084080097701beac808a0801a870b5bc080560802ecd00212c80600808d9b000f7480100807e010008ac8018080042d010ecc80503e339c00121da04002aa083818300006c850096789400605684d4008a087ed5500003880467a4e0400182fa384002408004c1019a94801808000ef187a3480bc,
  0x914840006080004708002650e47010022082cb6f00072c801e080405d0010808014081fcdb000128801e08015670b755480a8080103f044dbc80280800b23b9d54c80f2080152b001cb8809c084d0b10000a08096083bbd30003d4810c08036e30050c481fa08125210037b880540801127000e8080100331e0008c243ae803f61931fc001e08008290e30208132080026903fd84801e080094d03f380801c022938002a0801ab901cb0c800608000e90de37880200b4257b000008807608008f50dcd34800e08001a3323060802808000ef080011b1ede9100060806157017ebc800c080048b00393c80300576fc011a0caf68001a08002573756ec809a2b05f00020080771b000310800608018d100161c808208000c70800397043621001e726dd4008a080cd930001b081586eae2001ae02205c01881bb894022e054b48001608024af0028a480303b055c016e0801da7041b508006080079f0b22cc806808001b70081048090082f1550002a48070,
  0x3df9780016080085300264c8074b27edc002e089e61b0000a8805467b2a0007e08bb84001208067bd000900801a64ef5c006a081a7ad0006488014080065b0200b086b4082ea8f000208800a08033a102e82480080890cdf00001c802204e000003c080010d08006110113e9001208003ad38bc74801e082adb700025880080801fff0300f88016083040f000294800208017f501f8e8807036214800420800e6b00369c801808002390101ac801e0808da700670880360807f630020f4817c08000bf01cb44803c080574d00f37480280293ac0056536140005a58077400120868e9f000038801c140550006e08091f300800c80400815197001224813e098479500001880de08014cb140994820c0800a3d01390480be0800fd900631883d408000650800139559fa100229216cc00300805c4700b694802c4d6ecc001c0887a8d000054801424577400342300ac00241af8ec00140803217017a34801808003ad01a9548078,
  0x800be90511388104232c3000e2080014b1601ac803c5d4e54001821bf94009089dc3c05f60801aad01a678802819fab800080800ef9001dc8804c9942c0003e1237840016b94f1800085290180004160b00001a0859ef100008c80c008043a5001804806c3efe5400ca082af130004208006086cd9d0000cc800e080623b00dbc8806c08000efc6a2a080120652cc004c082babd00081c80c608034f10087a881640801327007750806a080075738d51c801e1eb340002c0cb8e800349c2700002c080149f01fc288028039888007208013af0138b481942382ac03ea080548f001328802408000290a28f0808a022d5c002e186e40001a0820dc004608002391d880080c00800b2910cf80802a0800d1300177c80060800017a5b9a080aa025454006c15fc8c000a0800511007c2080060800b8900b13c806e080109300176880108d3b280050,
  0x80037307c4f481f401e3ec002e0812f050003c0803e0800607128714811e08001990129d8806025f1b8002c08006830c479080161ab044006e3272d8005e080d5370001748008080010d2f153c80120804465016be8805a08007cf0236548034043c2c00060800595002d908020100005329ca70803a0b7edc00b608001f71238b0804011fbb0008c0808fab00422880e4026dd0046808003e501db00813e0813d8100013c814a08002657b8a70805a0b51d40042080ac63000e48803a2fe674007e1f18680024080a4590003008030057360000208095bd005c248006069eb000401f5e10001405db48002e0800ad900945c81620800049080008b2d9cd90024080002b052080803002f8e0000c03a9f8000e080010105b624803a1b93a80020080546b000a888010080366b04a628801e080e7e90001a480540802f830061748096061b18000e0920149000034807e1c8d3000dc,
  0x91a4cf000040801cb5dd78003c08001f708f550802427466800e0080003b08000470dc059001c06135000180359a000740811c5d002cd880220d728c00185bf86c007e4a17c8007408903950000a0802a08016b50405f4802805d1a400601049040456080346d02ac9080500a68b6100001080880800295209ca080e01881a000fc080e77f0003e8819808048a1000d5880c40809e950003f08038080b7cb0008c0800408004b10114a880ae7ab224002408129d3001a4c8008080b281000164801c3e664c00081b71bc001608000e5031a10803e08003710057f480e40411f400180312d4000a0813099000a98803208005ad002a7480820800de70022208014c5507800a80808891000448812a0848ff700029480868dd888004e420a1c006a08002dd0794b883d8368628006684de6c001a0819c390012e8803a088bd69000054801a0808d7900040080300803611001760808e,
  0x8000610493e080301e09c000548146f8003004bca80018080078d0175c880140801003007be080601ecda0001c04b648001e08004eb003894803e0801625004d3080040800049080004f04b04900d80800713022d58807a08024410840dc81ea080045d011370800c0801343099ee8805a03638400260f50f801660808ab500783c802c0801777000f1c801011f6ac00300edce4010e05803801dc085c9330001a0804020aea002826d71e4013808013d91ba1dc8014072874001e080c031000a488012080d5df0001548022080075507bea080860b55940060080016704d9d4802e0803d750034088078721cf800480800175080019902ad9900020817c6b0003f4801e029758006a080002f080012528ba2d016a2851d000840800af1355bf880e20bf7fc01e8080bd1d00090480dc504624000e08006d30062e0805a0801e0701c88c806608a86cb000020801e03a114022e1ca5880084,
  0x80005308000651cf351005004cf3003fab7ab24008a08006791198c88054082c64d0000c0804e0f099c01e219736000f0034280000c471db8000a080ace10001ec800e08011ef194758801602f4540014080025101d77c8016080017f080051b00b089003802e55800820800f5900462c807a0800025080033737aff100301e031000180801acf002540824a0818ded000a2c800e3f4c90000c080f517006328802208183970009548002057cb00040097050000e080055d2ee554804c336a8c001801d5bc002c08c747b00002c80300801069000dfc809ada63a000920803ea100067c80d2133e68028e082bad100025c840e08004c14951a0805844bdd0001e0800b9b01548c803c0c6da4001e08003fd03ad40800c02d6a8002408000537f8ea0803242bec40078019e140054089593f00003480d0080015b010914803003eed4002a08003c720445080480804c7f013f808030,
  0x8002bd0b4ca4805eb87c280024493b6000240807f430041288020080044301dbe8800a080017b0411e4803208068ef000520808408b438000608f04bd000014801808021d701ba3480120eb228001e08a2d4013c080003d1e8ae480180206f400080800c9d003494800c08023c5098f8c8024080023b3fff4c80481f16d40004080153d094f4480fe4dba5002200813c010001b0803c08001bb012d08823c08002cf06952080547023b800525762640008080366b00d4d48042170bc0006a038b4401b21a235801a408001bb214fc080300e5d60004608016e1001044801206711000960efed40030080d2e900537c810494fa8c0006252f70002408002bd011c388004280bc0007299723c000c080158300209480142be79c003c080161903378480120801471002e0080ca9f7c5c003c2d2b5c012cd1453401b808196d3000794808e,
  0x1e2a40003c08216f700012880161000013b43e9480200810f3f00414480460800347053d30800c0800b9b004c98807e081ee0900056480b66426b000280b280000b6081e1bb00040c80b80c495c025a080062b270bf0820a057fdc01d40800161080031306e62d0120082ca950000d481800801021000ebc801c08283df000294801e0800269080028106270100360946965000024800eb7c4a800220800821005724806c021bc400360800ae5045450800e07330400284c353c0042039000003008008e10796e0800208090c100047c801c0885a47000054802a080013d00c0f0802608014d509994c803a2000005a0cf50800c0800af3061db8804803133800081a5b9800280800b650717a88002289c84000a02b0b000440800355007ce8802a0891bc007e0d8a180028109a280522037524004a12bb70033a0832a0b00063c80180805507001614803c08036bb0082448020081180d0001f48018,
  0x80dd57002f90800a04767c00241ae10400d40801b9d179b9c801c080055d0083f48012080a535000450805c080566b000398801608007370d127480440800259008c14803c144fec0016a62780006606fb7c004ec9fcd8014a5e6044013e1e2d78064402e580003008c58e5000020800a082e0a300009c801408057610087048016080084100a2d8803808003fb009a88800c03eb90001c0801b590091c8800e08027170ccba4800408009a912e0f4803e81c068001c08004cf6c41a080f608148d30000fc80560dfd6800365b43b400040800bfb0ded44801808ffc4003e04920801ae2dde24002c08057af0005e480360800ad9098398804e08b6c3500001482380800dff04db8c855479939c001608002bd08008a5005bf9000635ea1c00480e13e40006180fc000146039f8002a0800c250016e4807808015b500b57c80400803841000fcc801208cb9650000308038,
  0x8018072209c880e40800125080016103bf71004208238fd0001d48066080026b0ede40844a0a4a66300000c8054080570500798c805c08aeb3900001c803a0818afd000228800804661800700e2ff8005c74ab90001e21a33c009a082cf870000c0808c08080d7004f1880a2080001f08001d3732a9501ec080c2bd00019480120868afd000028806c081af0000403cf18003c080095505be908006080a45700048c802008012cd000e74812008033f101ad1480360802e57001fe88052080051138526c80300a19c4004e2d4a8800081df46800c405346001a0114fe004240832699000078800808001f7018dd88016081909f00065480120800377691e4880021dbe4c002221be500018325680000651d53c004e0800301041058806c080017506db008008040990022612624c017c0805d4700059c804208011a5001738800608006df0038cc80b40804d1b0006f4808a088c99f0000e080c4080052700dfc88014,
  0x82a5b9000158827a08016db009ad480920b4ad0001046d790007e05076c00020802bcd012a9080302187700054035f38002208012af190df480060804ad5001698813e0806dcf004df4809608024170234908008bec30000e44e26380048080775900066880720ad7bc005401b20c0046616a1000560807d0900bffc8094080892d001ddc800208034970063b880428da5f400042f274c0008356224003c1c900c0148080648d00218480c80804639000794839663ed2800fc042d600046081387d00012c80780803df305274c802c080dc750005cc801003fb4c00a808002cf0abad4802415aa1c00080c15dad0000048060727d5c000c0800bfb003ee4801c080e3630000fc824803cca400060800071b319f8807008016f7013f388066080023900879c800805ad0c007c08002f908005db005b4500620806f83002ea0804c663678005608044ab0006348082,
  0x8000c508002a101e16900e601b404018a1cdd48005a2e434c004a0800cb30563008018080cd670037d080f6052a0c000a08fa30000208031db00b6bc809601dba0003a091aac0002028ca8001c080008b08001331750b1001e082fd40096044898001a01a51c0342062870007804e260020808080150023d080740804b590008a880060804eb30022c48016259050000879a0e0005e03bf7c003008096a7001b9c801a08016190d1350808408a59e300002880220800fe90033b4807e080024b00cdc88126247a4c0078080887b0001bc819a08003f5066ea8802208002410330e48072080092b24cc908008a308e0001e0823b2d0002bc801e1805d8000a080194900549c80bc0801367293a7c805e28e72001be0800b6f02a644802a080975b00c49080040e0c280038057ff800185ce358006008000c108000e90131c9007692d60c00b6080186700f91080e4,
  0x80af330003788012083585100015c8048133b5400420800aab0162608168080001f2946908032080127300323c800c08011fb002264800a08042610006c0801e080019105781c801a8aaff00022d1b7f402a6869340019a08005cb00373c80120800a610245d88022081e63d000174803e0251d800460a0364100000c8026080058101889080100684300060080023302097080089c0ca000463e04e400622c1eb001020373b40078042d54014ec4458001a008004ff5336c080340800d1f005d48802008013af0044788012043bac00d0080073700f93c801e356058004805f6b8000e080586d00b8ac8022157d88003e080422f008ee48016152d0000080720b00082080064146e4d482ee0f8bb001bc080c5d7006318813e26085c00060800cfb0012f08036090d8c0012080e545000780802c40c988004208000c104054c803c08002ef03604c8082,
  0xd80c7802d20803be3000c5c803049944400520800ae70838e0801408003770f3ad8802208003d117f8bc806008007e1ae2a9c805408000830374f4801820ae640074080071f005d14800a01b42000020a2620b000014801e0800d8502aee0800cc82358004c5da1d0005a01a4e4000e0801ec5017260809608004eb0442fc803c06de140012080023900f1b8805a0cab5c00940804e4f003d5c80140807361008374803608011a7494428801e076fb4002e080032b979ad0809c0805461006ac88032080a37b00031c803c08150e3000af4807e6a93c0003a080fa07002bbc80140800bb900308c808408c3e9f00006480840802d610186bc81920a310d900001080ba08024df001d24804008096d100089480fe08009eb007b80811a6e765c046e08002814e46d0800408001cd68a318805408036e3004d40801a07d18c00700805d19001c5c80660800371004fe080121c23840012137ad8002c0800083bd46c08034,
  0x2c9ac000e824d680022032304004a08477b9000250801608072670066848024080015b047c34803e2b7d400070080521f001020804e080c1e10021e4804433c0d4006c0800cb5025a24801608000a708001610d7f2900200804cf10009b8806c080006104f060806408003fd348438802601e68c006a080aaef00883880320801f6701b98c81360809527004ab880da05629c00eed1bde80084084a21b000090835008008f900f9b080e4080103d02b4c8822608001df4cf9d48006080357b0126f08006079f2c00020800f5906f80080100aa5e00018087784f0000308020021190003c080a52b00308880180801d870008388060025ce8000a450d14006208d63970000708034080dc850013f8809036c378009c08017a500a77080500800137017db08006080129704fa9c803a0804c6101e750805002359000280800e9b4d38e0801e09ce04000208011c500afa080965e7cd4036a08002391a4ae0824c,
  0x8009d900331480300808233001edc80180801a3f03a0e4804e065830001c0800e4b00aa2880121a2ca4000c0806b930003fc801e08000b315bd0080440803143097268804c0834f09000060801e6c80ac005408004b138f574809201f5e8046008003a90078a8801e0800de500140480180805989001df4803808005d500ca4c828e75f9a001fe08000ad08000e303d7bd00a608d1980012082fe510002f480660812ccb000138801818475800186f3eb8000802a4b8000c08745df000160808a01c55c00647a970c000208003553195808034080040736e1a88038236158001c32f250000e437714001c0800f3100c68480149bd67400540803095004c9c801c082d56300018c80d80800af35a4e9c80060802ccb0795a880aa0c0bb6b00000481840800107080011b05e89d01b0cf903c001a16fe6800360806157007e34804c0ca74c009009038404a60802a7300263880401ad258002a,
  0x80006105982080360801c451342bc83240800f2513f89c8014080291100e714804e0800779059f38801c08057a1017550802041b9f0006608bbc2100001c80060a55f8004208010f101e04c8024810b3c008408029830010ac802a0803d19008b308054d9e5a8007201ce7c006c080013d908044802808000610808a4802008240550000948012085d6c50000c8805a492bcc003608002f500dd48801e1166b400300cd4b4000a81c55800384d1a78004801b508003432b1a000020efef4002e080153704e48080020804c21000ebc80600801d1b00095c80340c38ac000c853614001a0800251005ff880182cae78002a3e0a14004e044668001202777c0022082a3bb0001808104080065b014b8882c408016332095108154081330f000be8817008037df005168800c08000e5016bb0803408498110000a8810808683a700004880a208004a9005c1c8036080024b8ddfc88026,
  0x26a50000100d0260003c854748001a088544000607f50800040233a00014391628004e080042700536c801208494cf000118807013060800660244bc00a4080eccf0006ac800c0f349400460800c410a0aa0800c084b88000608018f5002154806608005170037508008cefd20000a0801d690013a4814657640000ea08045050004dc8070080597b00a1048026080648500c10080d8080097701be3082b00aab5001fa9f163400402566bc009e080003d080016f0a1541003a08006f70afdc4804803d914001e0cf30000cc08012df0667f8801e05129400c208b9611000038801e08085f900029c805208013372249588002080c89500235c800a762f90001a0831a4004c08016750040d4818c4fd184004a1d8d48005a08000352a6f8c80120803ec3001d20805a080089f1932bc801071196c00c0019a6400cc080044301c89c832a,
  0x8021c7011dc0807e0881593000024800801e8740076063ee8000e08001af01539480460800293566a60818e0887a404840807621012d5c804a0800df3003758807e088859b00001c80043e17a4001e0802cdb03ef28805008297d70009c880340803c29005e2080bc11484800ca081297f001104806208045490166d080124a59fc003c93664c001e080139133d2b8810601c80c0042080254b002658800c0c5a300014b91928001e0800709003a0c80b208001b101fde88066681474000c08044fb000a7480560801ebb14c0488052080015101046480125ddf5000241509d800d80800a970a2eb88008027a2800187ae2880066143cfc00821c03380078080055d03ddb8833206aea404ae081fda500124880bc080047f0b50008042080a04f0084ac806030fa0c005208047510034988026080bb1f00035c80042afc840006080526d00e4488032075a94002a,
  0x80059501a918805e0801f6700143480240982440062080010708001f70ab201001282e39400120800a75001ac880a20800ce55b7df48004425a6c017008005570051dc80e407d99c0390a5fa9400a608007e101afe88006a8abfc001e080134f0090f0805a03639c00240288840014029a04005492f5dc0004080063d00858c801e08067df00090080200801e9500514080ea08008e907043c80580801b7f051b4c819a0803c43005b48809408004b101b4e080a40800c89952ee8805a04fe1c000a1925700018080079f01b720814a080119b1e4e24804a080204d10f9188240037fa800a216ccf4007c08018c10009b4804208010b100106880f008060e9001ab8801808044bd017118802c0806ceb0027d0804808034e100334081980800137017e7081aa3d470400420492c800e40801d75054430802e08001751628f480060de28800540d73a00042c889bc0048080188f003dec8006,
  0x3d0a70000c0828ae30001c880920543bc00120862d0002223eadc00a80264e40014081c4a1000e9c80162248f8000622137c006806743c040e080217300131080a8083b21900008080880800287034b908050d9b71000640815ba50026b880c208009055a75ec802a08000d30bbd5081c208001cf3ef2c481920800bc300285880485ec468001004ce7800441622300036221cec00064638f80040080788500bfe880780804d05011388801e0805395005e148006030d20007808012cd00dbf0804227be8c0042237eb80054294180003008015b5000de0809c076c9800ae6f18fc00f603e52001b80818b3f00175080ae080101f04491480d0083775100030c80c608080e7000858800c0b3d300044320db800040800ceb012000805617400400220802c170201f0805a0fbc04003e080017f08001d30ff2e102866f45b40086,
  0x2b96c4006408047290059dc801801d5a40032080031300e3208058080045d05a2d0805a0802fd10632f480180800cb90074ac806e080033b00d15080ee080050303372c806c080006b70b3cc8012068c58004a08004e1005df48030080236b0ef9fc80840803d9d0083fc807038c5bc024ea9802000540801d2103015880d208033350323cc81540869de1000024810808004cf002e5c801e645c60002a46d7840032b5e038002e08021f50581c4802a3574f8001e0801ad7005b448002080061f00ee58802408003e502a850809a083c3f1000054803008170bd000324803c08009070dabd4804208a95ef0000608018080025110f4108002709bec008808001075d681c829c08056330004cc802208009a307ce6080aa2aee6c00de080037300671080b29a81bc010e2169f000080a47400040080684b000240800e04fff40024080990d00960480360a6b16b000010802e4333440014080317300726480ee,
  0x8010690032b8808a080348b00a0448012080da050020d08036ccf9b4003c080101f0ee95c801e019a70001808012530070e08038039e300010794370004a1c36f400780f5bb40010beba2c001808000590a329c801a08001b7012fe882ee0804783001bbc8052c92b9800240800517337b008078080e72f0063908264080d48300313880a412c4000054081007900158880100870f3d0001c880120801e2f000cb4801a03eba00046120bac0050080c7a500155c8018080394d042f14800a106f50007e080092301cf8c80322192f000780800a31008d208010080003b080031d11130102880800abd0017d0801e0801db30b66dc803c0802e030008c480740803db500133c8036039358002a17bd14001e0800ceb28ffb880040801843048690800291a17c00ae04c1f0005e044e2c050c08127130001f48108082fccb0009dc802408323590006a48004080000d0800251710f95002c1799ec00b4,
  0x58b70027a0c5154003e034a60000a081a6ff00027c804e10fb90004e080857b0077c4802008901c7000044801c0841975000474802a08174890000d88050080230b03dd688046610d4c000c02fc040032047ba000ae0805deb002014806410f80c0230080191b00e3d4807c080108726c25c80660801d7500394880260a627c009c080785300040c80060f9b68008a080591700064c824c0800dc704633480fc92425c01960804243019c3880868ff59c002816cc74004e08000f11e2940802a080ed110002ac8002080016132f3f8804c0728d0002c5d804800040800449017970803253cca40070080018500d7dc80c60800329553da0800608008210b0bec808a259980001e080062b0439bc817008071ef00044c81b60b5318043c0800e4b00858081640800f47002428801008e338000e05081c0042096c6801bc0803b4500b780800c1003d80040,
  0x8002870b5fa4800208002f901c2e88042193cac002801b18c005a080da0b0001b080980800119034300801c0804465009168813812d248004401e2f001ce08013f901282c803a93aec000860432640034080bd4100798c8012080016707b55880ba0800347046344802405a0540012080146b373d28802408000e9080089f015c01003c08000e508000fb02548901080767b800800f813800760800ed13d6554807ecf12300014060548006016b59800043100e00012080332f06666c804e066c6000cc0906d1700001880a8080280d09b0e881680801115015648802442ab6000f00800083058b00800e08723b900004c8010080045502bbe480022e9dc00058080127108e6b080368c5c1400143bcf6c006663905000580803d8503f600801a080277f002f5481080801b8300151c807008011830182dc81b2c7f118006608039cd008e6c81ec03283c011e080d9a90003a88104,
  0x80b5df002d3081b266a3ac040208003018afa7880160802a130007bc800e080e4e900716080043a64b8001a4ac53400307904ec003a020c10000808004bd0d388080100521a000120805f650002c480620800101036718802a08044090003dc808208000c1108c60805a0b44d400ce0801949002b90828c22dc8800180800815012978809050a4c800061fc704001e02e1a00014d60918003608009d902644c805e5f40f0015001a7f0003808273c50001c0818a080028d26649c838a080721100cd08804eb0e7f4001408026650b8504800c08003355f65b480060800df3004330801c08013af004338805c080222b003340801c350a18003226eb4400640808cdd00242480ce08046430004c0821008003e50045e0804808001cd07eaf0801860d520006a0801b91000d14805a0800137145ab880ba0801ddb00e0c48030080013308003a10111cd013a080083f19d2d080fc17bc48002e,
  0x800be16c77f485582f68ec00a80800e7d034e54819a048080003008004fd4e12a08028080008308001374d88f1005602c7ac000a80ec50001408053b9002438801e880c1c008808003d100d9bc806e08019a91723c0800c0808885000808802e080040f0fd22480024a733800c01579d800fa08023dd0007ec8008080629f0119cc8040088cec0050080099b01dc9c80d80807efb00baf4861608059f50004088006087bc77000024803c0804897038fc48024080003d17fb74802c0800e21023ddc802803621c008037de04001e08003590a9e6880c408181b100261080f00800259091dd080720800ffd0057b48030080010705373c800e08025190040d08058080010f08003550253e10038080238f0097d080b8a8e64000740807e41003f88800c08008c30049c080165723f40014080017500eb0480460829209000060801e31f2e4009608000c7080010d69a12900080800089061fa88016040974006c080570100c9cc800e0800133126508807c,
  0x9c379c004258c2a00016080025908d1bc801808022e1003a8c80f00207840042199560008a080016132b1dc80320806217001258800a01cb8400020800d3f0324108076080cf0700033c81220859e4500016080042e636800020803d910009dc802e08000590506b880500c28a801ba777a14000c080848300b364800608006fd03d2c0804e07be04000c0800647096564803206a7980004b3fca0007e0800e8f05f0dc80480800b9b0055ec804e04738805f00814cfb000758806c57e740001e2de0b4000c03b81c004606ebe0005a987ccc006207908800180362d8001e12439400842ad7b4004071b17c003e08002230304a8817208027af008a0c8036020478001e0c62f4001208000bf080013d145bd9001408012fd0104e0804c080066500b598803808463800220a9855f00000c801801a63400fc0807a2300489c803c,
  0x80017b0429b0804e0811c23000fdc802299a410002609a18400125a9740004008008a556e44080500229a0002208002f90056648056080024b08003cb00f971008a04fe9400580800e1d02a0e480187e66540042080017f0255a8801e0291e4001e08001b102e2c080080d3e700024080998500024880180802b4f03b4b8807e2bf42c009c323d2c00d0080302901a3048176276dd800a854ef9802880801ec50163e882760805cc9002d2c8018080010708003ad06a3ad00b2853e7801880d5c68005813df58002c08005d1890000805a28831c004270d7080052083a1d70001d4803c08000e901308c802405acfc0018051624000c09a673500000c80320f4f18002401bfd000e80456600012080193100648c805404b90c007208eb3000540f6dc8030208008bd02b45c82820801f7b00344081fe3192940024cb4314000c,
  0x8000b501aa0c801e0800cbb007c9880306a72f800080806539003098800c0813ae3000d30800c042e98007c08003e5004c208074080e83d005b8880180800f250819f8807208000f10158148028becc5c000c10a97c005a184158009608c5b4900005481bc05edf402f408047ed0101f480505a9d4c002e0800101080022d1287c1018e6cd4e402020800097cbc76081f214aa14001408009ef01741c80120803ca700eef0800c080015d0d8e78801e0c182c004808000b33418fc807e33f790001808013f9011020800a08028bb0945e4801e552630005c080033b0150588004080fee90050708006059b74004208000b3080017b02ae41008c0809737000668800408034ff049e60800e07a9bc00720802bbd0006a08060080486d00bc60804608024d70024e480500800bdd11f6ec807c6c318c038401a99404ce8886a8003c08001a3ba51608002080b9d10002248040193d4c006e080019137ad408018,
  0x800a9304df44804e0801c8d0b2a30802e0800e1701b84c8024097eb4001e08009714650f080200490d0005a01d4a40070b6322c040208008dd025f088102080009708000c504fa7d038a52b9c0000e08018710054f480dc51e46c00020769a8002a023984001e09d8b800240801181003d10801608004bd053124802c16082c004e0800d2b08a470803a0800b031f352480480800c0b013d7c800834aef40058080061f00408c800c08001cf1000a4802c3d699400420465c80012ad7914004216271000581a7d20002a11b4f4001e081ac950010b0808c0a4cbb1000008804c052260004a080116f00a77480602b451c032e08009a308d0308050081afbf000a90807223b454004008012b300719480e438cbec002c53111c002e038c7004a07316500078772e40001c4fe438001e57f3240008085071100008c8004,
  0x17de94002a097ef000025f950c002e08001eb115470803e0800dcd3e8604807614053800de2ff184001408000a7080051703ec750030082fc93000a048048041744003a08313b500006080366dba740006026bc80020057a58005808349670000a880563fd88c001c0804531000624811a034b600050080aa81000c408010080246b00726080440292a8002a080268f003dcc80360e0ae800460e061c00e02f06440066101bc0001e0801feb002ef480360af972900000880120319cc007ec3a3b805e00d03f80014080673700047080c00800ae77d25b0800a2c151c000e08943f300002080400800d4f3216608078862fb0008008363000b2abc92400062295000086b034440078082464d0000ac802a081c0fd0001908022090ac7d0000248042081056b000bb8803008005ad092118800608004d543e69c8068328d1400c0,
  0x9ff90100000c800e06622000245782d8005e08001a51b039c8038405d54004c0800047034404802607ecc80010082eb110001f88060080249b08b128803e0f979c007008002ef00671480ec07ed9c016208436270000d080ba08000ad052364802208035c300109880180800d2b032238823609123400f60239b002da08011a115174c8018080c011000dbc806c08002bd00d7f4800808015bb00c224801c080016f08001b102f995001e23ec50001e0808663000a74801e0814f8000e080b65f00061480782b7894008201bf7800300520f8005419ffe000f608002ab00fc6c800204bfb0000cbb8338001e061a3c004e042d40001c54c2e8007a0916dc01ec05e4e4001203381800c67ab44400160be3e0001e60fe34002a08000c1080015b0c66f101d40801ddb0171a884b249ca9c001c041d24000c81fb340018,
  0x8005f3012588803ecf6b9c0036036670000a0800c5b002dcc801a0800f0d1db438800a0fcc24005a08003970393008036080280d003f3c80fe19d76802620bf1cc028a080018d026ec081e6081d5030004348024080260f000d3481720433c80036080094f00e94c80300800125039b94806e1fbf2000240d49f80006080398b0003dc8030201bd4001c080049300d14c801880de1c0024080093505af3c809e0801f39048380805e080303b0036cc808a200df00020b84e10001e125f2400be0802f4d004c08828204b6fc00380804cf1003aac85d6080963b000e98806c08001bb0d9040801c08009f7007e18804aa6c27400240802dc704090c80040800aed001bb4808a0e0250000808000611ec08080b29e3fac00901787f40002020e780024080bc83001bd0800c2494b8000c0801ebb047980800ac50ed400062eed20001e0806d4f019b548054,
  0x80067906b34880125c8c0c001208040b1000500806c08005ab1222888010b20a58001a66632c00042149d4001a08004c10052a88048bc4458004c551490021e080033b015004801608164e900073880ce0801e3d0043dc80420954c8016c082fd8500081080cc08027550d5bb880020df814001e0804c93005998803608000e304355c809c3abd5400d8080238f03a994800419353c0062088e08700003880d2080958900f74c802804838400200802113001f4c8024080059502f0bc801c03fb340038080011b08006a300fbb5000a080017501dbe0805a080303700c81c80240803e05001464800e0804dfb00431880820800b471076f480780803bd7000cb480440802c2f001ce4802402c75c067808002f501eac480ee0804787001308821808047b10008388040080014b191a48801460c6e00010100008303edc08024021198000e6ee38400040f156c00140bea2350000048016c24d800144,
  0x80016f076714802a080669b00b2d88148080f9a30012488012080173301655480de08001a317a13881a6037a6c019c0806c5b00e25c80140685ac0004080016f0efea480860a2d8810000088010113f88001a0a631c007e058138005a08046f90045ec8016080024b008f28803808f0380078a3e2c802f408000fb01909081187a5d400060340f80000c080146f0218288002381854001cadbe24003c08000c103f744803c5f28cc0032058528003408042730028b0809208003f108003fd0056cd0012019d1800e250f64c0006080232f01fab88086248a1c00eea580100012081bd2b0000b4804a0802803004b58804c05442000f004344001c2080fe4b001dc481520800aab01ef8880a2080240508eb5c80400801025033f3c803c0800dff0485dc80a4080059f013714814210b3f0017a2e713c023a04615800426a22c40032080018500ebc0803c,
  0x808d7900020c803a066af8002a080006b4a1324803004a844000c0804429000a7480480800161838bfc829a0801c991bc3a88026080df850035cc801eca37e0001010aa00001279242c00020802485000e188078597e480040b3ce08008c0725300192080df330018ec80b2050bf8005a0818e450003e4835c86ef3c00e80481d4001e081232300069080680803001013b80801808004ffae74b0801008037f103b7f08014272c08003009f04dd000008803a080946d0003fc80a208000c109ec10800808000352ddca080f4080737f00277880780807ed30025c8818608121d90017c48096492810000e081eee30001dc8064080059500cbf4801a0d7a5800060801b25002cec8030082001d0000948052080202d0689e882fa0802db505169c80240e9064001441ac4c005208000c51ca8e080680823f0b0000d0800608043690034e4801e0806cfd004948800c08018b3000970804e02b53400b4,
  0x806719020ae88096d0dc14044e08001c901eba0819a1435c40060080009d0d45e480708476a40006080022d080026b00db01001a08008e100d2d480244b904c003c0801079018704802a55c7a8007629fd24003c080005308002f509f5c5002608054c5001cb880220803e230007a480665bf6c8003c050880001204344c005c100002ba4f86480a8071e2400c608ae89f000028800a040ca401b001a10c016a0804f63017a8080580885fb7000030819a09036400a00808f150007ec81400800bb72ef09c812acde2b80206080009d080015b238635001e08041bf0340c080360800dff061dec8028080a8c100879c803008026650042cc8062535820000603b6ec000a02f340000658b02400c208003a104a5f0800608036ad003e448034082766b0000cc802a0807dd5007278814666d8d4018a2773f803620809d2700ed1c814e0805077034608803808006530542688048c6de08001e,
  0x8328c10001208020372fa00090080043f080058f00904101c608000e508004ff01c77d0032080a829004bd080fc0d9c18040297480c003007c1cc005a08192bb0005c08112056e74009808057a900a63c815003bbb4003a0849c2b00031880500801271001a38802e080de6100014480240800e57162114803e0da1c8002a05e68400121eeae00010080019108001c10174010002485b34000a23a07800120800043080030113c7f540ea1283d00030a8fb100174080b15b00040880240e2f2000ccb7b2f801a4082a0bf000180810e1ec11401a40800d87014d54820a037db8009e0816903000a7c80163a06200024079ab8002c080009d03e200801806b810006422db38002006fce80154081275b0023a0800e0804ac00040ddd0c00d408006f105358480461090c8000e0829f33000a3480ae0800e3b07d710800c0804327000988803606d0dc0012,
  0x23c9cc00460829d770003488048080013301e0d8801208000ef01abbc807803186c003c08013373642b4801e080022d00bc70805a0800dab7f97ac800c080080f00d17c801208000113b4480801e0a788c00186b8a3400562d25a8007c12cc9000c82b9820001c066d0800c0447af8008a0800cb985539c8026080064113a2b88016140ae400bc0d80a400041ca3dc0018083c24700009c80060326a000740800fbb28b068802a0805e450006d4807002bf44029a16995002ee0c1a34008c0973489000014802a083a8790000988034080001f0f93608042021a5c000e0883dd9000040803a0800eb700a68c809c0a9404000208006550072108048046c00006408004b102b3f880320804261030f74803004978c006c0800283005e0c800c7309c400ae0800d795a50088088731bf800180805ebb00040880c83b08e80004812a300018,
  0x801da5004d44802808005b3d9542c809008000710208bc80129027a80014080594500e5a0800a262cd4002a081aa29000e58806c080032b0dcda0807e0822f9100018c80b415fda40146080044f018310813c036df8001e0a6a04002a1326d8004810000e51355e8807808001cd8ca0a8801208002f502efbc800c0dc8240008080e6ab000a3480961e36500048041b60001803e0b00066080021d26e3b48022288f60000608b365d0000b48072117b100114500b68013a0af6c4004c08d414000e080364d0007608072080d24700013480e20801ad7022818833e10ee84027004afbc00ba12a67800241223200064080004f08000710778f900180a3128007e0cd44c00020807e73000368804608016b5099d5c800814cc9c001608000e915ba60802013ee60000604cd9c006c08003b90232fc802a08000c10673b8804608028ed0014648104,
  0x800305104848813e0274dc00160800107035ac0802608f14cf00001c80044b07d4005008178af00016c801c080127908abc480020c88f0003a09a254002604a59000360bacf400a2081052f0006a081f2080f7b1000b0c811a0800f670024988040053e380024080127140dc408096080099b023f3480260801c330009c8800603e55403fc12eda400908d7ed4000a0d1c10002a56ee6c0006cc2310006601ebac00080801bd90012d48028080b1bf000e4c802a625cb0007e0d8ef4002c0808cad00886c82921000017b056f8801eababe4000c38e8e40002034ae00024086c6df00011880720802c5906e7a483d006a98c006608034af000eb880a209b48400240800cc70d5ad4805008002690ed0948022bee3d800267bfadc006606de40004e080512500182c80640fb79c0050080156727d18c833c08024d7004c0480b4,
  0x2e34fc005424ad6c00420851e9300011880220805c3302d174815c080224b00611483200801a4d00945480667ed5a0012c080078b040aa88024319ac0000a081a24500021c806208075250018f8800cb3cdb0000c1d79e800a2589fcc004c08007cd03cdd4828208051f70008888044080002908000f11eded100ae24d70c005a6aa8c0001c04ddd800261041f40076090454f000030803883402000100800e71001a40801e0806a7b0215ac802664a9f8002408032770038b0800608002f510561c800408032d10007ec80bab466a8000e0dbf14000603584000300800dc900d3a080101938c0001a024b6c019808002b3117e74805e06c12000b008166990005c080d6080017b31adcc80ce250898002208bf7df00006c869c93039c001e032040001a080259f000fdc80280801acf00bc3480020801b9d0232d8801c1e2580004a327e5c0042,
  0x1f07c001609583800fc069450003c08038350013c88018081b919000288803e08006a300427c80400752f400ba083d00300007881e008003011d08088002082a47900081480420813171003230801e08010a3013f7c8048054f740012ac8020006a5d75e4003c08001fd639d448018684744001a3fe7d000300b8d9000840df8980030080032901094880a608007578f403c816a0806caf000de880724efd2400d202098002d0080047f066aa081c808001e7197030800a32d96c00140b41cc00040800e090406448078031d040030080052901434c80120803b1b0082c8803e08001f30094b4801e08030790011e0808e08000a701542c805409639c000c19ea740030080021d240e3480fc6a75d400ea42d4b800180f655802821597440002020ba00012043f6c0070080569b0078fc803e0806a070007a08004080022d4b70988002,
  0x66fc9800e28022240018080635f01cfa48006080051b018828804a080c8390097c48034080018d0800241084475001227cca80030080021d052e188012080077317e4c4805a046ce0002a0f34bc009804615c003405022c0090183e9404521b70d0003a9b6514000c0800b1500a6ec802401a6940014cf128c001c0a57ac500000c80140800ffb0c274c8082165a5000d808000ad0176a080c209dd2c0276080683f017a50803435db58005a092476300003c80120813751002970800c09c798000c080044301dac080300801327002ee080020800fd11a4bd4802a08000e90320f8804c08072170011d0800e03689c00300839c130000a480780232540030072b8c001604690800140800649462e3080520801b9d046b9c841608017770c760080b801afd0007e0800043080005304815d00300823fdb0001d4802a0e24a0003008001374fc9808060080110520d0c08056,
  0x80138700bf888060080002f7de7b88012080d7450003e48006080e257000df8801408003fd00b840805e07f3d4001a0803469000650804c080028796151880320aea2400160826f4100064880f8022cb8014208000fb013b5483802b97a4008208037010372f08110020350017e02562c003e08024b5006968800a718a1c00620871837000040803a080012513e17480180813847000444814408099e500093c804858f32c004801e33c00980806cc7002ec4801e08003b398d24880122cd194002e08000a71caec8800ea1b8bc00122b7e88001e04568c001c08016d90045cc804a081ac15000ec080be094c52d00002482000839f9b0001fc85e27909000012027904005e080460002a7dfa9c002408002abdb879c803e05b7c8001208003fd09d95480220245a000627c72040012494e18001608004a9148644806e04c6700030020cb0000c,
  0xb3c7400609805e4000cc1dffc0084ae8f5c01620808861000590804cd8ca08007466553000180803af300f760803c13b9b8000a03093c008c080103f02162c801e08008bd069e00803a9ea54c000818c55400340800af3012f54807401cb64003408005772c9a84808c0800d0301f784809402061c00c208e40000a6baab84012cd762ec01320801db71437d880426c4a9400200800593003314800c090822300002c805808010a3004ee4801e0802ec3085410808008005570086b08252080023b009b9c812009ebf402b84c220c0052080074507ce48802c02f660005841bdd000b6bb016c01d46256ac000c037b64004c080020928c1348108080114704fcbc800608000b3569910803c0801d7d1961588012080023bc4ab2c807e07e34800689d7a08000a0808245007c2c801808026c3021dec8020042f440046,
  0x8013430299a8801008000d30476288060080026907db6880181a4408000860e908003a1370f40026080076d003898806630df7c0106089f7bb00003080323a2ae40034636f6c016405556402340800f29001934801c61e8dc006e07b1a000340801999001f3880080830f0d000958803408005a70843c0805408003130050b88296080191b0e38dc800a0c7218003e59fee40076080198106ced0801e0802a8b0821f4806c08031190094ec801427f634005409385c00341bf23400360805a7f000c48802c080043f007ba0801e1fa0b4004808000a3080013302db0d01b40a9c2c01b001a4e400780800137053d3c801408056390013e480c40daf0400de080008304623080d408010c9032b488060080099b00830881b408003f1011be08144a4ed58005008039eb01ebf880060800419632fd480240800d213bf86c806c057664011208036d1000c48805c0236b0001e,
  0x89ad5700005c80400800cf184bde480140800fa73740148010080199300359480243a053c000e0804de102667880460800c5f022794803e0800a1f006220806608001cf00a0cc801607cc08009608000d399255c8062238618003a08022e50176c482967e8728000a8d04bc0008080008b01ce448018080474d004ad480b2242be0004e080152500614481b6080edd7000b2881560800c0700c06c83f60800161080037302250100540961d5f000018800e046a84000c086e0f300007480120801e17006200804208430f700004c803c31b0a40004025254000c01a37c00320803d7900aa80800408006a10287b880140605b0004204375c01c8080009708000f1044e6d0040046fbc02c6080002f059ef080587fcf800050080115f1b3b20804c021ca8000e082ed570005fc80460800a31002fa0805a82527c00600610d40006080004709a7a0803608108c70010bc81f402ebc40264081a957000ba4804e,
  0x8015bb000b0480aa0808bff008ae880220c83dc00900803533000da480020370a00064d56c1800b40c7fb0002c0803d9700f6f880220806bbd0009b480ce9decc80010384d98000c08025ab0cb100802a0824b9f000114803808021b501d3e480480800617069d7c800a101898006c080003b506040806c084fe97000048803e08eba3b000014804008005fb02e1dc8012db2d1800307500a800080803d2d017968800a79389c002402316c0056065ef0000a08004a900a6a480300895d1d0000848078bb20fc00360800059289980806208018f50530d4808e6aa2e001c403be1803e4c64670000c08008831ecec88016080017f04cc14807e08024a1006810801e79e21c001e0802c41001068808a080806501511480065a0b580006083b4c700012c80481f1f04000608035810226b0802adb234c0002080e017000aa88070080011917f838803208008210029748090,
  0x1282a0004008003ad06b820815801a29000e808001cf04ed208012080501b02661c801ea3f8c0011a039a2c00ec08257bd000ba4805a3f980001e47928e800500800be100d5b8802eb2e6fc004e0800119100aa080020817fcb001784802808021a1042504802ccb8714016e08055f3030a48825005635800060805b1f001d6480320839113000148807804e068005a080020b23c174800c0801b8301dbdc81600fc204028808052130003fc8050080fc650002448004080ae7100087c8012080015b10a5b080141977c801020347ec005a024b3001180800e4b0b5fe0802c0aada7100000880cc06e71000100e0f7000260800ae505fddc80100bc724000e082fd800341034a0003c08000530477d8802c080277700215080180819489002360802e26669401fa72a4900168080011908006f7013e810012123404054608001af02ae50800a0802d6102ef5c8030,
  0xc2c60000c0a6757b000008804608784bb00002480380622b4004e0802ba50063d08022080946700090c800c03908400140417a4002e080058f005370802c172678003008195df0004a880c008022e504a7f8801c01c0e000500805c0b0064c08046019fa4019a12b08001784a211000020800b9b4ff3e4801e6afbd000ee081429f0036b4819405d5bc003a08b3a4100007884bc0365a000020800a85004aa4801016f9a400660849f2b000030801e080139f009d8c802613fee800280516a800201d28f8002401d1b000481e6b80007018ae6000380801139009d1080900800c9500af30810c0802aeb0115f880bc0802ea5007e8080780462100004081c91f0004c88008080006502a6e880c00803b45001e68806c08010510028a080182e6a5000400800ffb3d3b30802007e3b0001e0800dbd5dc9c48016033a38006208000e569b7348072,
  0x58e2000280801693025230822e9a3cec0014080109302123c80b20801d69007f38803803fd8800100376680096080c7ff0015548014080161b001504803c1901a4001608a56d300006080d408072c7000ad880040488d0000e0b3d740012027830001808017e90a01808012a1a31400480cc88400720802cff003628800a08008cb0e190c805a0803b2d00042082fc080145900321881fe080a70f001eec80760380400008106f90000a08010030027fc80f205cf08005208081bb0002dc805c0e534c00040d7a84003c081723d00015c803e08002418be020801e507ecc006c0802c8703e03c804c0392f4006e081a16d000188812c0802cef00100081d2081028f000474804e08008410456c0802a0800e590d55ac800c0aae14001a08009710126e080100321000054080049308893881b0080b4c100034881083a663802e8084552d0000a8810e0f62f4000e,
  0x9cea300008080eae5002bc0803608002a527add4801008007f704fac48084d28e2c00060800277085e6080062399c40038080184900116c81600805f6300062480b0cd32f4003cd778e400487cc4140016080004f054690800c085f513000198802404b4b0008605d514023a08050a10015d080420805aa300556482a608f26003fc0800a990037b880640b5b60001e080141b004bcc80140802a0100257c800a08021b302e698802408040db000420800e080538f003884811a0801367007df0803c08a8cb500002880040800599061050807e08061cd0005dc800c080049303ed6c807e04a9400006084c7f3000234805486cba4001e5024100036080a5cb000bac801e0800829096fd88006081718b000894802a08001911a1af8802c080009d023b3080a807036000780800d3f004670801c019a2800a805266800721aa114030c08000fb08002390277ed001e08200e7000bd080501371100078,
  0xc49c98001a08123dd0006ec8078080713300187c805209f9c000320803c1100085c80640833c400360d984800aa08009e3018a04806a0771000062116dec007808143c9000a9c815402145c00a4480344007660a770003c08e0f8000245187c002a080175d0a6ee0802e0810cff000564822e08000ad037e7882760800fd1001d34826c0f25dc002403326c001c0801d87056f4c802a1cc8300062621dc4000c8be134000401a10c003e0f2cb0005208002330619d4802603d40000482163b0001e080a1ad0001fc80d024390c004a65b90000280800257b3ccd0801a2d995c000a0805e49000708805c25bad0014a11f0fc0160080a6c1002b2c801a080551b012cc880523e28fc01e208bca5f000040804e08469a900004c8394080078d006c6c81680856c590000fc805408006f718db54801e08c37af000018803c,
  0x938d000062d8ab400720a92600038027050013208001eb036b4482d0020c8c004079b09c006054345c001e0808ed3003810806208000e5010654807005403c00060495c00014b0f10800300800bb9180968800c12f3e0002815c930000201cb4400820804b1f00e8c8805a08000b3014cac8062085b10001e0f233c003c080ca25003e6c80be0b856000140806a8d0003e880b8080036d69d848807202541c002a083e46b0000f0805408004cd2c8c688102920fdc0030080007f312edc80b65eb178001c08001cd05fbe0804808020c501d31081883d0a80004e0e514400664f9e68004c0804c0f007f80831e0800949021d44816405824c000a0807fb50010c88008460448003408001613dc530801a08052bb00215c800c55c3cc008a08008bf15941080d608008ad0030e481086b76e400fe0802f750040188028,
  0x22c1000c602998401d2080030511ed4082ae7626bc0036400bb80052080c07f006f54800e07aa28000408002e71d5590805c0ecba8000a07be1c002055e8cc00580802f27002cc48048080655f0018b4805a080009508004a3036ed10116080014b08004ff00b0550022081125d00024081220804c8d00805481000224ac004e3a81e000200807b5f0004608046343974008c080405d004e348054080059f00587c838202ee30008c0890c800780800d2136abf8800608099af000374807c0836a55000054816e08006bb46483880cc51e85000c608003350cf4a480120483600002392e8400b433f194000cc24efc008208039cd0036488116080004908001910fa7e5403a224ad80068d378880006080425300059c8082080546b02be48801a080065508f9ec8030184c6c007e081a9d50000f880102cc53800061119e400d438242c04a208219bb0000908090,
  0x8001070273b0809a03a3bc00920805245000e78805e4aab4c020419ff7402600800bf500ae1c8030ae5524000a0801cf3000960804413bd28000a7ce4a400de097068005c0800a5744a01080940c2088019e080fa99003d5c801478227c0012766960013e0e428c003c01be2c00120929a8006408001fd00c9c0809038ffa00044080102b04ac18801c082b3d500006080a4080babf00050880e4080130d020710801c10e8b8009c140520000808002bd00f110807608003f100623481160d1fa8000c80fb600040080148d0371a0803009ad40002608029d70016e481020801e6d002630800a57b88c016e4f968000260800851002d048028105084003201b98000064f40a4005e08000ef0d5df88024080072704e030817c080230b004f188024749270001c220818007a0800abd0017cc80060900380144,
  0x807303002a78803c06a170001e0809bcb00069c80380823d830011a48034080191500189c815e1f9dc003f002bea0008408003b958ab8880120800c5f2201cc806a080064102e020802c073a98002886e5a8004236b6ac00540800cfb01043480ae08497a10004508006080394d00123c80060376c800b4abf6f000560244dc02520918a11000020806a080011b010554807ac468580106080006d80982c802408004b1004b3c802a04215000306964500050969d30000a080179b03807c80083b8cdc001e0421f0002208001bb2eebc4813408157a900010481060801bbf01c03880980804b07027568801c923d9000380ef800007067ff20001408015bb005488814a080118d00d0ac82260679f8012201e3d400ae036ed8007608011c50832748012046578001e08097b1000d5c8062094628000a433674000e02ea480084,
  0x6ada40214080020b2a0c24806cc1c55400380860a400760800a7f025938802406f7e00018089eb0007408000df0b7ab8802a29624c0012130a30000a08021af0049748018044f4c003c8978f400424d5a10002a080c6a9002f1c805c15946c006057c85400b40806ae700c76c800a080092b055338800e0460f400780801a891ab2bc805a080067911c8e8802e53b9a4002a08003970fb928837802fe08002c062990001008007f751d8908038082353d00008081e008000e331b0408114080044f08005a7004b29039a0812fb30000e48042080045d0133208020574ae0000a08005650032dc802a03b1a800142352500046178c14000c0804e2b0006fc80920803e05006338800a15dac4000e0800ef900b4588012d8a03c0012076cf0002a080295d001a5c801008045c704e0e4803849b2ec0028080149f10500c807e080f463000d20800c,
  0x1613e8000c08025270012c080123dbccc003808004c1015dac801c0a728c000631de98000c080002b1477b0805c0508b8005808002ab3def78808a087e09d00005481a438d41400381bf334005a08a798f00005881f8039a1801a80f8748033e08026d50065d4807008003474afe44802c087409900002c80520804f19006270804a039d7c0010c1e3b4004a6bdaa800400d4ce80018069f18001a28031c004008077e90067ec8168454bb400a2080bd190075908162080239501b8ac801a159998002e0829ec0018080097100c39c80084533c40024bf6c44008e08003590043f880e0080cd490001a8808a08032b3015fdc80b2d5b6a0002660740c00248477d4003a1e15480080b3cb5801200800293279c6883900806d61000578802a08255eb000674803a0964b00026076b1c0046080014b00e4a880aa,
  0x8350b7000144800608bb789000018805a0816c9900062480380812faf00026c806608000b301fd0880ba08009ad03e77c811e0802ecd03166880fe081275b000404826e26bfb002160f0c3c018c6431c400020b6e2800280847ae300004880146b6150000c28d488002e08009eb008e448032080529d0124588066c9d6e4003c080cff7000a54802408006f700277c80ea080127300ad18800a045384006e0801f51000838800c0371f00028080c203001260804408001a3361cb8803008001cf1490d8804002ab5800560813b25000dac800a08002811135c8801e5afb7c009e101ec000240fb96800040802dc50028b08006080625100fe1c807e0801aad180b2880440800b1500e6e0805a32874402400876c2b00018480c6080025900b1a08454211a88002a3d581c00a2080364f00576080b0665a80001e0803199000bcc8028055dac003e02aae80006158914000a,
  0x80c103000504806e027b20004808024b505c530807608002d70c07d480680802f0b0121cc821a08001eb08007ed00852100c0670da0000c02e0980056081578700010480160806641001cb08024080004f05aaf8806823d6f800b4032dd003002b8ef0019225efac001c1312bc00660800a670a300880020808fb7004144801808000ef40df2c802a080004908c000808282d9940018083a85300024c806c08001bb00f3e480aa2820200046082411b000234801a29e2a000d604c3a40048080392f00abfc817c031dec001e09d459b000010800a03cd14000e4b3c4000660803ebf01787c81b00d7a4c001c080065b19f17c855408002d7080063d00529d005e0805579018378803e132004003a080001d0b24b8806606de0c005a038928004e5e37dc001408001e75e77bc80720d8460001246be3c00361b8510001c08001eb080059300ee3900560801d35093a4c80dc,
  0x53817c0036099833d000018809e083187f00008c803c14210c00400801edd0dab14803c11b3740374080029501481c8034099174009603db30004e465ef4007220ba10009e080163304e46c832405cbf400cc0802fdb00347c80d60800c11143e6880e6c9bf2400460aa7900008a18880001c0800577129a68801408055d902f1e0803401fba8000e082e59d000544800431e7a40042080028d00b790801808125b900012080020800191020c748054116e64005a08002390f2180801c08031db003c48801208f46c005a080ba6500267081b0080169f00165081b608001a58641ec80ea086ebc100015081020805903000f5484d00a433c002424c55c002a080055161ab90803a0847fad00021c800e0800167152f00808a9f6434002a0385e800280800151066498804a085d52100004c803608038c9000658801c08031ed00e5b080142a5f08002a080139d0023bc804c,
  0x80003b06426c803208003771353d080220801a05038a2480540814d310000e4800e83c78800648cff4000a8378390003c0f106800780805e070036d880b6157edc03be08001850acda081226e8444012a080701f0184f880200800d133973a8803a0f5a54003204dd10005a0800f9502ee2c801e07c580004008002ab068a00800c1cea9800780804ffd007638801e080099b2e284c805a1974d80044080158f244a80805a24d8ac02b83ef3d40010081506100098480120baac800a80800bb7010068800e1ef31401da08007cf02bd98829408004c11fb29080360816fc90000ec80a608023e310b8b8801e03117c00026011480106080748d0002f480500803d97001dbc8016080002f080004304e60100060800aed070fbc80183239dc005a080071f432750800608005e70067d48014080178d157afc805405b21c000a111ba0001a766e5c007c1f29240018,
  0x80cdbb0005a88028080038f07f5788008080051b50f438802213758c00180805ed90003cc8032080e8ed0004d0803425bc78006832918800fa0829f93000054827c4f7694000c0800841001b84800208011ef0028908036043c6c0028080166909ede48042d29630003cc63288002c080a321008f00803646d5e4004608a441f0000488002080156502a884807e0817f210020f8806c08002390256f080180800a6f0b3c008024a1348800420c979c007208057c5029bf0805412cf88001c0ee110000e091176d00002c8024d8c32c004e08032b707c250800a04cc2c01080800265032cf4805a0d3f9803d408589730000d0804e08008bf42870481080ac2ac0324087ba8b000044802e0800b29011520803c080a331001a28802c06a670002408007bb0020d8802e029b4400028b9f7801320801ec5004c0c800a0800dfd009a508060080017f010230802c423ea80052,
  0xaf74c800160a652400540801cb500fabc800c71136c007837d0ac001873a5bc0006081badb0005a080120802b7b00a89c80180488f40006080061f2ec380808405f898014043b688000a080625300074480c60805d6d0298c880180803f3d003618803c065250003808098c300bb408036082265d00118c8012080480b0055f080360814c750001dc811805348400182e586400f21f720005ee31c37c000a080098500fbd080a20479dc001408020e70056cc800a080007108001071844d100120800a610315e4800e0801777010510801208001d301a98c801808009ad00410c81780806c290004ec8054080045d00dadc80721fc38000b008006ad0142a080180800283006670806a0800241039c54801e0cff60008a080901700135c800c06441c00080800a9336affc80061176f800665a9074001e0a267000700955eed0000308078744540007e080b6db00033c869e,
  0x80a82b0043948028068c7c0036080f75500015081080819def000600803c0800883acea98800c7705b000a805aba0002c0801f9d006e68800a92481c002a9c3660001a08000c1080035b016db500be972ed0001408e1480022080178d0013d4801a082089d000f50805408043a900c668803c2895d0003a0ab30ed00000c80f808098fb008494804007d9640062082bffd00009880fc08002a1179090807808056390170e083280801a030203d080420801acf0015e4809003e87401fe080141b34fa708044039a5800362d244c001e080c2a70004c08030022720005a462d94009c0bde14001807357c018c21e9d4004801b18400229a564800560800151036614802205b3c8003c234b700006030534003608016af0f1758801a081e1af001694800c0808b0d000b74803a01d088001e080037302b2b4843a0b2088029a080134f02df9480ae,
  0x80375d01fa88800208016af002f4480184003f400240bb724004e080010f22fea0804c08006bb04e8e8800608001010800419012355009e0801a93000a4086001117400010042ea0001e08077f90150cc80140a31ec002a0803fad00b3a88010080015d00b5c880360ad6dc00480d26e400fe05c4b002b20260240046263fa0002408006550813d880c6b61ec40024a82a24001e08038cf00ee08800c08006f100c210800e080b7130070ac8024125854001e03caf0005a08006bb176ccc805a31d828007608009351918bc805a146c28007e032124005404866c001e0838bbd000468800c0800d0f00573080360800dff0bd0fc801a08192d300037080360a9f04007816609c00060814e80004080008b080010f28224100a80800acf06efd08096bca0b40096080013d010a28800c6a14000030a4c8200128ba9cb005e2115e640060,
  0x8101ab0015d880423667d40024030b4c001208083a7000a98802404536000300801a35028800807a0801d21022aa48036685de0004808163c9000af0802a065cec001c080e3d10025bc80540801d71000e1c8006080015101e4b08078080517900aaa080a80800ae50018f080660f524400aa0e19b000be08003a1031efc828407e754024408009257050fc8014070ab400a604a79001e0080022308002bd0168f100b42af198000e0801fff025b8c8006080044f0b7ca0803a08001853ded8c80680800373049aec80100850aad000054801404367c007c31604400323e7e7800460800fd100126c8012403b48000e082b0c100005c80ee08073e500075080320808065009284805a01f53800660c4ec7f000004803c081dee50000bc81182d6e7c014410ce3c0216539070001208004811368fc80e6029fe0001805099000241bd168004808016330061e88010,
  0x800fd93efee880065a062c009408f1c55000054804a3c89600006080051584c37c80220884383000090800808004810d78c0804608000c7072b64800208062dd00dd30801c056658001401ecd00040c27ab00044070808002403a5800010082943b000060803003d50000ec080360500489880ba08005cb00269c8306332f6802640800b51737120803608018d100641c804e080015b038a2882fa0a74d4001c081b4f70000cc80480809deb00039c80120f0318005008000df741488800a16d7cc0006080add5000b88800e0801a510533bc808e0836863000300802c080020900bb488046067164002a17b218000c0800a210a7f10800c099b65f000018806e08004e10066ec8082346a2802e4040ed00204027b78002a357c8c002e08000c56c760880840800dcd125610801208559630000fc800208002e700b4c8804e080033b037c5481680814c63000a548054081961f0000bc802e,
  0x8000ad08000e90bdcb900120db46c000c080431f04bf64802a71f018001e096404d00001c809c02eb64000c0800ed502092c8034080280d002c3480081c8194003a080003d080041904ed810038a1273000900800ce50083f0802408014b7003fc88024089b72f0000a080a8082202d00017080040803ee7000af8800808039fb0006b8804e2d3ca400a6080425b001050817c053018049001a2c802303677d8006a061efc006e0802203004e088010134208000e08001c1448a148034853e3c006c08054c5000e9480cc0802a97000804801e4cc0380024080063d0fe8b0800c080029300a2a8801408004b1b54e1080180800d7901466080228f7984002005c65c001e08031db005e60804808004a30662f0800c0803c01000418801c08ad1e90000c080620991b69000014809408003770056c480980811291000974802810b60c0756022f6800f0080121d1d8ea880140800137080041b00c4a1000610286c0096,
  0x8030a3004bdc804608009772081b8807202220c002402711400540801c130010148012067b900008699ce00144082bc2100042882ce079e9c001e07368000324ccd24004608006b9074bb08080d3027001540800425016ff880446a346000280800665080073700273101920803b53000a1480b40804a8100074480a808003b953ba3480aad90420014e08000c5080025701f3a5006615eb98000e08017a50216bc801e8c5de0000c085ffc90001188066083a1c30000ec800c08196b7001c6c802408002ab007ae4802a3d83c800c008189050027688004100010f036f00805c58dba800fa020724006c082d3d7000bc48014939034002a0801093304d00800c08045f700032880520800f670016a4807e0a44480162b21dfc02d808049d300038c804e08030d7040358800c08025070007a080580800c5b02b11080c60800ef914b25480c25b77e0000a06e72400120803e570037c88050,
  0xadeb000f0080f0170010b0806e080065500383c809c08016090109fc800408002e31cf224802a0800c9d0e1f60801808006537ff8908024080031d0242888006080401b008f3480200804133001904806608001f7085490807e06253401b621963801d80800679008c288458021aa80006047f84007802b834007c08001cd080033b01b96d00920800065028c70800a08008f9017c94800c080026904b3fc80180de3cc0006080001d09a3f880444fedc000108591a0001218785400323fee58002e45e6f4003e080024100d340819219228c000c0b572400b4080349700b47480b4034ba401540803dbb005e2c801808004810202bc82463c31b0003601bda4001e081e30d000468804401f2e000600805bd5000ee080ea389e9400f0952bc403300e48b400280801619003abc800608142b1000510808c080065332873880cc03fc40005a0801697006afc800c,
  0x80296f00063c8026080080501a1688006020f2c008e065e5000027f46d40034080269f004f8c804e087f069000048801408001fd00740080602665c0006608002ef0321a4819208000a709b810803408000ad028638802c0800869007970801608006fb0ab41480c8886c4c014491476404680800f67024bd4801601e45000120811d3500033c805a0800443080059500955900a8080006d1b73f8806608084050014ac80f809755b9000014800a15e8980050516b4800040800b4706e13080500801af30f10d0801216cabc004c0463ec0024080023b080026505c49d0024080015108ed648002019ac0001c08006550d66c8804a0e0adc004002283c001e0800e170093488086253f54010e0807b170005b081ec08021e900671880d2080258d0f2d2c845408020b1019bfc809606954000ce246b8c002e39bf58001a0802831001c34801c1c137c000208000bf08003550b4cf9000495bfb00030,
  0x15de1400785019bc007008021b5009bdc800e0801499035398801e057ca4001c0b4a5c00480679a4000e0b382800060800ed1002d7480ba0820bab000578803a0a2e3fd00000c800208004550a4150802813a100008008424d500040083c008078d300128080ac0806fbf0008e88012083dbf1000504836238774000063d19cc001c0800abd16f23c800208ded9f00002880d0074538000e0efb4c007008001992782d48006386670001808026ef003060803c0800b11286a88806c080157f0036f0804e08011ef0689ac801208da55d000030803e8c2184006c3c05cc009a094d28006e08001df01a59c80f608003590154c0800a080062f020cac804a0803259017918808a2df9c4003a0638700168080007f043ec085040af368003e02d2ec006c080c07d00103480760802e93000bb8800c08014b72f62e080207b65e0000608004a912028c80520803aa9062a908066,
  0x8064270037d4802a08939c5000078800c08007451f8cf080389518000084080201d0058e880d608128e1000b4c83aa0800af30026188058022f38046e08077a7001bcc800e0804bf10003d0801604ec3c002c08018b90cc4dc800604de40000c50a238007e08001b70110cc8022042d6800080800841012728805408020b100d2d0809008007550100d080181782e0003003700000121ff9ac0016080034701761080360800e0922488c80ae082b05d0001c8802408017271755608036080022d0507cc805a15c180000c080020b00dbd8800c08006a104f8f0806208125e7001b9480ac08058a302aa748192081b425000210827608004630095ac80c208030370081e08016080c2770022ec801408010732a3d34802a0800f4d0261e8809c16214000284817d00068080d0e70002e080420802c2f008c24819c0800047080009d13d10d026a081a91b0005d0806e06413c008408f7e6b000014800a080022d00ebc8805c08000ad2fad608006,
  0x19704000608000c1029568802c0803ae104d39080400802c3500eeb08038080e1fd0001a083960800fef0037e4814208011a7004d70807208057af003e4c80c003e63400e6080015d00c440814e225e7c019a1bae500004080008b080017b07c789005008731f3000098803408006174ac220801e080136d03deb4801408008530049fc80340803367058eb48008080096b071fd4802a1b9d900088118260016408012c1014a6880600800bb9015658805a08010910fc274801804dfcc02f8080122b01a6dc804e08000d30800107022bd9001e0807b37001adc802408360e500018c8018084086d00027c80240800cc70054548014a9cbac01e40d7f7c030212f1e8003040242800220801dc50013bc80780253bc004e0800ad909eb0880200800f07033ae8801e4c5ba400400810f75000f6c801e08004cf00e1308122c0b38c00040800b4705db64804408006470089448018081c48d0012bc801808001a308001f70c8b4d00540801993000ee4804c,
  0x800f7f00913c800a080edf50000f080260bdc2950000048028271efc007e080c7730006a880300d543800620800b9b03aa84801c04ffa400900811213004014800c0622ec003201e5600040088987f000060800c081208b0047b88036080011902541c801e06dfe0003809000070000508036032f5c00420878c00064080002506baa881c201efb4021c3adb44001429953c001e212618003a083f63b00006c80060805fe7008d488062081c38d0000bc801e0804dc90002d880ca02559c0008085d21b0001dc8010080010f080035f02d805003827938c0204080018517161482da0802e25000e88800805c9a800046e53b0003e0801a3f04b47c804208000fb01789080540819499001b988024080296f061b2080180285b000180801a89004c00800a074a84003818b8b4002208006f137672880420800067062e8c80500787ac0096082473d000518805821c0a800a2,
  0x8000c51a3cac800608004090109b08026080d70b00287c8030078e24000ac0d9b000263f9fdc000408011f528902c80140433e4002a080048b0b6480800a082c26f00006c80aa035428007c9d55a000e0080033b6bb6a08304027048056c883b80000a081202b0000e4800c5a3864003c1a7f240030cf0534002a9df068001e08b11c004e32a330002609115400dc08000891f86b4800ebdd7f0001208015110a99f4800a08013452cd108800808006f70148e880180834eaf000088802808002510183d880680800a7b06a808805a8793f400547131c4003a082116d001068802c0800095b43b508094089d5a1000018804e287364014c0800dfd0031fc801e08038e1043138800a0850ce700015c80120809469004ce080b41d2248002a34f86c00ec0803df301b4dc825e02a2f0052208004a3003154802e080095904f6b08026080dd1500119c8030,
  0x80e6090007ac802a0800a49110cd880280800d55003c78803c080008334ef9080020803b590051ac80160800373014b208224080afcf00021885bc03af20001810acd000cc02c028000628ba74002401e0b4000e080f80b005e4880360801fa50028ac801e0800a810c5c00802242287400060800c110b6f1080de080069d0088a4800813d3d4004c7b36cc00123acc6800bc08010f33bb550804e0806a8d006a6c801e0a6be80048080013301e9888094080078d002e20803e06e474001c0800fd3002ed48018a3ba5c00020800d03005d38802e080690b001194809e08034c90237208054080305b0008788042084167d00007c8592081f0e70005d0835c3ff9e80006080058f00df0c801698b1a0002408a9c73000018807e0800151080023903be8d00541f356c002a01a220001e080485b0083048032321b80000c04a798001008000530fa128804a0800cb9001f1c8016080715f0009488036,
  0x800067080006b05a30101e80800653010a90803a2e5a5c00f240bc5801980800fef01a54880ba080144500138480400800e870fef1c802c0801c2b0101a48016080055d0e721080542609e80020080f9b90005c880780694d8005e08003a1261c24801808eadc00840803eef00fb7c809608000c5239448800c0800239058320809201ed540004080059302c45480660803d1b0091988038682748001c080006508000ad034681008c1d6bd8002e08009ad02e29c801803d8cc0038081313900020c805a65f438002808386110000a882d8c4d7e80160162b880270a3ed08010408010bb0029f080520801633003354801808056f30285848006080022d01a130800810b9a0002a080046303f28c80a2084cf6f000128801c08003fb2f409080860832563000674801e081745f000db880245e024001180800ffb047130805c43ce58004654da6400326ce768004c080187f0009f080140801b550079e8801e,
  0x8000b508002b3032a6d00060806b410072488044083235d00007080100843900078025ce0008402a46800029fdcfc00160802dc5007cc88060066dc80014080003b08000bf140501001608b1877000024806c0201fc0066047eb001100766700058083dafb00006084e2080b21300b7bc801c0425f400080800f5303ced4801e1714b8003402d4b0000c56fb3800120490d400720510300026080819d001204801e08002c500cde880060800eef046e2c8066137950006c6324f8012c07f60000880800713001fb08062080d387002e34820eaece1003360800fa100a6a4802a080069d0e0eb0801e0908d69000024814c111d3c003673373000780b80a0003470b13800a2080172703231c802a227820005a0800e2101706480745e829c00160667f80044080011901f8b0801c0804219003cd8800250f1a4006c081c4bd000b84805e,
  0x8008db005de4802608059210030688016080055700e4b480260207a000240428780156083e02f00026c80e40801a6900220480180800419004e948064080329f0591e480c834e1f4001c05454c003c08acb4005c080033b682c94807016c32c02d0081a5a500087c82120807cf700d5d0838e0802ff90004bc800808007374bc61c8052630e40002408003cb004f388048080d1b10001c88050085044d000058803a08028210a62fc802c08002f900be1c8022080a83700b508806e08225890013648004a1595c000601e588003808040b70004b8803c08003ad005c608030080009508000b36320010012558d0400362734300018081001500284080ea1717840006080014b241de0802e80ac9c00247400f400141840fc002a081cfbd0013c0802ea66e9c007808011c528f65c8104080351d00f61c81860250a0008408002a50087c88168181988018608004cd02f83c8016087ab8d0000308006,
  0x80ae6b004fec801e0826e0011c080bbb1005ff881a40800b6f74b720809c08037d501556880120ae2d4001031fe5400c208004b1325de0802a0355fc002a080d37b00012880120803e330233d4800402f70c00240800095078d5c80120802bbd07cc2080420936d99000024809c0801afb001be480660766f8001aae6bec005403dafc001208010fd000fc880d006946800845c2bf000680800cb300472080720800b2d002f9c802a203b180070080127d022398801e08006a1499a4c80240839d9300039c807e0e8d8801082294b800f0080022dbecc0881ce034314059a0800445004b18800808007cd01e338806608153c004c1b87e4002c080018d50e43c8028080052f00d43480260806f0d000220802e0807a570002dc801406df64004616df70001a16214c00060464b00054081490f002cc8802e06596400020b0fa8004e0803085023d348004,
  0x38d9c00b61d718800d801b6f800280802a2f0234488048363558000827218801740ff6400250080187d0329a080a8082ff7d0002d0800c3815b8001203f9e4003e0eccd8000c0ab9800046080357d0015e4801204bb700066081da4d0000e480aa0802e1f0b2e1080be0a3cbc02de08000430906588046308c4c016ab92fa8000a61649400300807d450033b48018080042508472c80129800d0002a08038c9000e7c800824df9c000c45b074003a72b0a0008435089800bc047ae000d6c48a14004a08c818900002080420867d75000034814401e6ec00f408036bb017a9c81f491951400240800c2f6a81fc80040800ce5008d3c804e08114c50014288002100004f3bbfc4802e0800aa927ff18802c16bce0001618a4dc032a04c6e0001a7d4b3c0192081e287000628801c08530950000f0805a,
  0x80578902045c801239b36800b404d530001e08000650debd480465643480048080030500838880240801e0b000930800e080632f010f24805878ce0400aa24865000763ea17401e0080040909675c808c129554001e020bd0001608002c50bc8a4800e6cc3680058467388006c0800053080025f07dbe101860801eef00378c848208b870009a054b1c002c0803cf10172c4801608015cd1d6238805a09a449900000c801a0800511012f708016177ef400a8080035b02ca24800e0800959033358804209c0925000014800c03bb8400be0800277123a8082c438e66800080803541066a28800c02cab0007219480c001c0800905005cdc8056092ae8000a1ff34400920820cdb0000d081680800067080047f09610102ca08178cd000214802e08001df019a10803871eb2000184c7ef0001c0808a490005e88006080289f043e24806e080c881001c1080340801cb7001068805a,
  0x80336b00212481764d2fc0003408000f1080079f016f09023c5547a000a008012bf001f2080422f865c0042089bf2f0000d880600800e350072d8801e6ea12c000e0802897002500804208023ef000ba48012084acad000068807e1ea02400b80808eeb00162c800208002c53037e88084200860009410cea800bc0806cfd00034080d883f29000b208000a3cceba4834e091ae1b0000308092080017b08004cd01c43d007e08decf7000050817e0802d6500e3ac81460800bc303c0e880460826f3500006c800e0800fb34b7dc080ac0776b800067bc03c00720882d8001e9dbb0400080e53ac006608824f3000020805e0b0a24016e01a1d80026080c81d003de480843a3fac0024081213f0000dc807c057984001208002511aebf080501b8ed00012080001d1a543c803008008cb2e345484c808022b701801c804c021324000c06b544002c02675c003a01c4a00032,
  0xa13280074080033b00f9d08034086589d0000788030050268006e811594004201c718018c0843aef00023081840203b8002408016c3004e008024224778065c0810823000d00801e259bc40022212580002630c1cc00580802a9d071a3c801809abfc00060801ddb005058802408248d5000300804a08062d50008b4801e08006d3003b90801006e010001a2397f4001e080010d080048b042fe1001207cd2c0070080087100c0e4801e08002cf1bc06080268cd7f4002a080b569000140803c0f23c800340800ce30016e0837a191c5400e20a6098001e08ffabd0000548014ce97dc006608008c30031d8800a0804c4b0003fc80320809ba1001180802a0801ead0035b4800601ed60005e038d84001208000df08000e3151bc1013808011ef003270802a073be401823a7de801d808001af8abb98810e08040f7001cbc80021a4ef800540830a2b000100806a,
  0xcc5c4f00000481ea01d2c8004e08004cf05edf4803201fe3800160800bf529f3dc801a080028700ec68800c25ca50000a1af10c000608008c30689d0801408017cb00d65880220803be300689480320b05c0010608003fb00a464800e084da470003b8804c0800515b428808030b4ab60000608003cb01f35c805a019f20003e0217b401de0a429802a2873bd400280974c4004e0900d80002080a76f0007c4801011dbdc00740831b850004f480940802f4d01043480060803067000798805c08005f3073f00802a08004fd0fc08c81e0081bee700178c81c0a8968400500800f67048904805e0730b0000e08018430228dc802e08011590e7738801208809a70000248008c0efa4007201df80006015f2c0002208006d335b7dc80180800f95351dd4805401fee40012080071300f780808008007b52198808004,
]

theorem S0 : RSFrame.seg 52065123000000 52065123997250 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105441010100541414454151450404511451555551155414415555555555455555555555555555555555551555555555551555545555554555545555515555511554555551555555555555555555555555555555555554555455555555555555555555555555555555455555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555551455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065122991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065123000000 52065124000000 52065123997250 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105441010100541414454151450404511451555551155414415555555555455555555555555555555555551555555555551555545555554555545555515555511554555551555555555555555555555555555555555554555455555555555555555555555555555555455555555555555554555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555515555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555551455555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065123 * 1000000 ≤ n → n < 52065124 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065123000000 52065122991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065123 <= b) (hhi : b < 52065124) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065123 52065124 RSData.cov b hb hlo hhi
