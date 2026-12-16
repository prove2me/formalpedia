-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065256
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:18.566643+00:00
-- url     : https://prove2.me/submissions/9643dd3b-7aaf-4fa7-985c-bbf6f78d37b9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065256. Every even n in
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
  0x8015bb01abf4802e050c400048061530003c0823911000078802008005f3008698804604dacc0078051c3c00140801ec7002cd4803406c2ac004407fa2400280259bc007808056ff000e9480140bfa9400784d1a6400460803f41017b808008038770000a077c7c003e0801cf900c520803c080275300ac888034238b000038804350001613089c00120800047080009d0ede4100a808007d3008c70809c0c67f800080230080094796080060e73e8e4016806d9ac004608009232ba1d8801208007e11e1ca480020447a00040c98160000e0802a5f085a14800608008270272088060213a18001c080258d00594080381ceaf00028080115f008280800e08038dd01ae6c80244502440088090bdc002c4b97c400ae08049e50004788004080178d02e2f0802a0800773501f6c801214f56800b4a93a1015bc,
  0x80025103ee1880220344340038084a2c900006480beda3658017c08005990cd7308016083256f00024c801e080bcb9006828805008027770073188006a464040022a260780048c5aa3800061b527400620808ddf00087880340800b6f48c6f08020019ed0002a08018d902392c80100804a7d000a14802a081103b0008b880140d3f0000583934b0000e82e7c40202080041b168450848e01caa4002e080d2350002588054033d50015c08020a10034688026082c3bf00008c80041fbbc4002ccbe1440040055b3c0050212abc002a0251f80082080b61b0002f480260800f7f03bed8800a2ebcb40008080319f023ec48090080300108ade481ea075c300044061538001c5660d000480dd8800026085d85d00008c810201b4f00246080064d003a8480041c81ec0008080152533c76c8006080023300e680800c08010b12449d88066,
  0x9c78f40048031b4c00ac08201e900141c80128a37c8002408001eb0a9bc0c02c8a88e8011e04eb1c006e042fb0001604734c0618836724000e24a078003c08022e104e260800408676210001c880b4080015d08001c90a8511003c0d7628003e0804db300062c8052080337f000a68804e01dde400c228248800460801fe10bc76c801a080028108004cf00c3c9004606014400aa08030c700165880040801e6d01ac10801435064800120801c8d010cb4811ac23d1000420800029080011b7cd4a5003a8509c8000c982b00003c8783b8006e0801565011a94801e080edc5000370803a02b5cc01560800ceb063150805422edf800080803f8b0047c8801c0802a9d04632086f21b260c00280800ec300365480240800949001cec805603635800220837c4b00006c80447a2c64006a0802b5500a968801a084f753000034804c22f7040036080a3db0022208074,
  0x8000df0d8360809e03406400161f9a28005c0800ae500298080f60802a01000a3484b6080ad4500788880420beb7c000452bb7c003603cb10001e0807b3701043480020818cfb0009b080580800709052a40805408000679ec958801ab3461c0046283ab8002c248680001608007ed016b3c80720804c0f000c9080d40806f3d00039880be2d549c008c080514701a39c80d081645c0018190b0c00600800445022b6c803e08058a3008ea880a220c6cc000c9498ac00a6b57e80013a08016970013ac83fa505428013208002dd712734800caa175c000806f32c0046080009d4410008006081a5ed0000e4800e614de8000405103000d403b64800940801c1903ab008092080fca70027d48084029e3c00121213700036080eb31000224801208ab600046080015112348c8050a7be1c007c743094000e0adce00066,
  0x8852c1000078806c3144c0002008001670bfe008046080015d2c8c74806209b7e130000108042484dfc002408069b5000244804008051710002f480929acf40002824243000081c4020002808056f3003c30807e110f640038309ea400a2080085d0075a0801008008230941408138080025908007bb00861100f008110e30004b08020c88310005204df34017007335401d80f6714002c082fb630003ec8226099b2c90000188164081b2a7000290801208009eb121ea48052062ce8009e080511100050c801046949400320c38c8007c08029e30083d08044080417701ac4880b8880908001a257ac400400800ffb01b1bc805a0800061512df08012082c2df000444802608004c70a5dc0801e0801ec1106814804e08004d5037138800a08001d302b884802ab3970000d258f41c001e0802063004560818e081a3f50000f48084081363f000f8c8082080139f13d23880140801b2300d7508118,
  0x8028670684bc802e0800089398f40807a08031f70233d4800c286264002e0802d49000ee8866e06f5440006083bb9f000050801608035d50022bc8066080220f003288804a084bb710000ac80160802d9d011aa88002080018508001cd0f181d003404d8bc000608001af956dc08002080044f0159ec80107668cc00060541b00032080058101416480402676b4004808014b12786ac808c080370700105481f6080082733d9f880c80856f2f00017880f0731fa8021a08001190219e4801401f6e4005e08013eb0129f08026906df4002a2253b000240805cd70002f88078080015d054e98804e365d2c0034244cbc004e0800d8b019818803e4575f40046080d1410031b0800208045490061348084084b4bb00003480580801b5500e6048066081aee700058880780801ab1003a3881d4034230007a0800e874bbd0481680805f77007cf4815a080030102eab8800c03e520009889087001bc08058c70027f88250,
  0x808e7f001bdc801608003d1785a0080620824adf00092c806a0804f2d000378806e08116290001ac801805c554002e3867000018081c8af0003f080060257f40036087f177000138801808010250036788066080016701431c81ca080b3f900042881980916b8004603357c001e1590f000020800e596e0bc480340808fef00060c8072044b8000b615acac019e2e2068025e08025e100157c800a0800493004e488030080f06b006558801e080a72900018c801815d35c002608000710262f0802209dd4c00264646e0001c1243c8000c100350003c080038b014838807801b6d800321c664c00fc080017f051404803635132001067e09b4002a08022bd0019808008086149b000050802808000ad08003f1032fa1008408123730031f8801e0ede4c0008b9c864008239cc18005a08e47c011a080032b00966080e601ffe4002e081e31d0000a8800e,
  0x156bf4002a08005c91dc9a0801e08613df0000b48032274c00009a1491cc01040803299004dec805e1800007c0aba88002080d0c10001cc80820801ebb0af500801403d3880028cff3780002080aabf003d4c804c080be8d0011dc80180800089080023b033d2d006e0c8f20002e034a7c001aa24430008808049370021c0819e05744400eab23fb000141e0448000608072d700496c804c080061730fa5c80541e94a40068080041900ae7c81724d7ac801d0080ff2f005878826a01dd1c010e0803dab008d68813e06a37c0016580110000cd4c2f8000c0d09e000420800101080038b02f90500260815ac30024708004080298301b5e8802408fb800018080cb170095d08014080280d01f8c880483fbd88007e080123100ed1c8298195b34004201c0980014a7b340018001fdc0020e0800bfb00560480720800043055a40800e08004a3044e9c803c,
  0xd963c001251920800d2080a577002d1480281095b400780800269007314803004494c001a08021fb0069e080b809b3d0007e080263b003f3c801a02b340000a0e892c000e08000f101cd3080a80800095c0ca4080481000025858370828623724c02de2006c8002e0800035080004305dffd00aa082459b00101880660801f4b006b9c80822f47f8006008000ad080019902fe990036c6c44401a68512f0004c5ad2780002080051b065ecc804608002e351b2f880380800abd4d42f8804803c398007010000c505e4b8809c245eb0001e08a7ed5000024801416d18c00dc02e74c0024080006115cfb4803608000e9038b20806e01dfe4008408004cf139e94800a080057700c738801e0349a400120a6f080014080022d01bc20800a08000d308000e512b1cd000e09b63f5000010823a401d8c04920c95d8019815ff680004c01260001e1b540c0018,
  0x415c5800fc2f8b2001660800fd913707c808a166080002008000fb09e0c0805408000e5018d788028082ea2d0002b881b8a01348014e080e327001674804a08028db0958d8804c080279d08a210806e39d6b4011a08007eb0dde008094b88ca80230080047f1d90d8800a0801105001c14800c0807a9f004344801e09dad000860d6bac001002c484003ca45254000e08005f3012850803609716c700001c802a08116e70043d08022125ba400ae08016eb004a70802a30f714015e08126ef000e60805a0815e210002e484d217d708002408006110af8c0800c5c65c8009e17069c001213e6b8001608000257831ec802ab6a528001a08115f900304480ae027778006008089ff0095c88054080e257001790803a0803037003d2c806202d38800ea8dc2840034098afc003c2daac400145a9f8c000a080c15b000198806c12dd7000aa,
  0x2fc8bc00da080fd99000cc88024120fb000a810aba001f258514c010209f29801c8081fe800a008005ab004428800802a3f803a808003f5056d6880061a15cc000a0239e80078070128002408001910f40b0800c03dae8000808005951123588034086b83f000060802a093465300000c8036080095f0031e0800c0800aab001ba8802008002cf6c29c8800c0804289001490800a040c7400cc1bab5401860818d15000eb880ec0a5520005e080146f00588c8096066888003608026b3002c0480420802d89000b2880920289dc016608564bf0000a880121d7054005008018ad041974803c0800b514ffc7c8340080cd9f00519c803808027c100376c80b808063d900026480380804e850309ac80cc28ffe40058080421f003b4c80080803f37000634806401f5fc0006080032900eca0800608047c300254480321224b000d208000b341fe4c804680a4800014,
  0x80033500b8a8801c1494c0002cd5f008006c206a100312080079f013fdc81360801181003300800e05e4cc001c19f3d401d60802eb1000500801c7257780002a89904001c94b414000224d588002808118c70037c8806e06cafc000c08454d50000ec801c082d22f0000b48090020cac0056080023908002c50148c10040125dc0000802621000160805f470099b4803003bc940042080010d0800283011e21003e02317c0102080077300cb6080de520594008e0800665050dd880060810c4f0015248098c385ac029e79b0300054080035500685881f40800c61160c40826212363c0044080166f00c53c8024cd0f0c000a08903230000d880181de60800380801d6300420880360d22840076080758b006ae0805408086cf0006d880440814ec70001308094080247d000618803050e848001827c318003c2d2f4000142b12480076,
  0x8aa2ed0000348066019da80006029eb4005e08007ed008220809008000670309c0800c0271c8004e080014b080058f015535003608009a9119fa0802609bb7bf00001481b60e7fc801c2833e3c0100a4b3740036080051b01a358803c78d6800072868884003008008332c955c80f20801e2f0716a8803a080570b007ddc816a0806949004c30837008005030281d0803e82fb4c0022053850001e08001af0090b4803612b0e80002080092f061414809a08002c500abf0801e08019c703cf24801a080026903146080040800097080011908d46900d483ca70005a080033b00c88c80cc0800d8700345483ee0801acf0228a8804e084c9630001ec801e0f5d90000e0800a1f00b8f4803c08007c3005624800c05d58c0010081081700012c801e045d08003284ca4c007008009eb0029ac80121ba80000182ea3d000a4080c34f00054881300947bc300001880920712f402f2081e5570008a08014,
  0xca09cc005a08005e70027b080940800175083b38802a1e5ba40336080277f015228814c0802821000dd0812a1d08a400e408004a9471abc80440c734bf000004800c08050ed0187f48046080296f014f2880500806f1700f2a8808407966000100800a6701fd4080c001e3c00032080d06f00715c803a255498002ad2b7fc009e080684b01b248801e0cd444f00000480043750cc00603a781400e00801f970187e4800c37549401aa0801ab101376883ea0801f8500db2c800c084036f00029c80580c65f40048d3fc1402cc4bd6240016072ca8001e08022f70088d48012081ebe7000438803e7236dc009417190c006808003c708008bf00500d004e01a9380006080605f0008ec80041952c4003008006cd028d34805c03351400280585cc00440cbe6c000a368490006e0259f4002a080fe9500100080e808027c101be1080b00804c670007d083ae,
  0x802eb10009fc80920800c5b0028a081ce2f07bc0408098bdc01967d584800320801db7018704801c0801625024da480360801bf70bcdc0800208018eb235dbc800a037b7800123d9f440030080017f105054805007105c0162080078d01f1c0801c088a44b0000488024080071f22a34080e6025d4400188af79c000abe8e10002a0805c7701aa848030080384701e5348032389ea80178080ae8f000d0880422495340068080312d001db481da080ac61000fe086061c0c7c00580801ac900c18c80240800773225fcc80660800137070cb080200807591007bb080100800aed006c90803c3545b8006803080800461e1b840062459cc8004608055a900d1c480aa863878004603c7440014ac428400460800a99002238803001e288003802fe2800040802429000f608020028fa00030080010f0d65408004080004f0ca488804e04d6ac008c,
  0xa4446900001080700800455055f50806c082317f0000d880020800eb900323c8070055464006008089f5003c84803c08005032327dc802009b9c4f0000148058080cf1900063c80f20800c411fe1b882ee08b781500006480647d0064000e08016451fbf3880b4033f200082c8cb8c001a6b843800340801945043e0080060800b11767fc4801e0801183012f1880242ac5d0005632b0cc02a6064a0801da0810d2300128c804c08012470021b48006080236b000c60807e080009508000d31d928d001808020e300d89c80b4d39f2c000e08021e513357080041c5c1800b608005d5871294805808003b90e21c4800608000171379408020080075706d6008004080249b000d6880c20800989228d4c808819248c000e6616580004080013300f0c0804401b8c80034533a3000300800c0704f8308080ad19b0004c0800d21002748805a0806d7f00042c808a08269bd000150800c06760800300812e1b0023e8802a,
  0x983f8000617d5a400c004be2c0076635b500086c1cbbc02c2080006b688f80803208036d101d5c48082080166d002238802a02559c002a080446f000f30803808002ab080036d023f01006c08000ad09c87880342ba3400138030510010a080009708203482a4085eea900009c8086080bdeb00149880460800bcb008694804a0805e730002c880520805dc7000a2c8018517c2c00741d35dc0012396568003005895800220801aab0114e480b0d6f98400180800949bc747c8076080069d00ab78801408016eb01d1e0804808033eb000e3083b40801e9505cb78803408045a30186c080c60fc054003c0a671c001e07b000000c080013900c498803613c1dc00363000003540bd080200836de70001708076080275300c6cc81020800551795ea080260ae18400b408001a300ab94809c0806b27000c2c80c6498f88017299c66c00f208003f1013ae08010080a2b30007808008,
  0x7d628002a0800779052f44803c0802a6500387c80327cdaf8002808039a700769880302888e8000208852c0034080064700318c80121fbdc8001e511a9401b0080da7b001df480b60800607004760801e3305d4003c08019a3005f9c802e08094e10006908018080c853000c60802c35a898000422368001c80868e5b000090831a08009fd12d90c814203a8d800d808008f501a478801408003b300c3a0801e0800a7b00be64803c0828cf70006a4807283d1d801901e32880212084319f00020c8054333e9c00068f9ed000a80936800030080456100f6e08046080009d08005cb033b9500720808d290008108006133c74006c1130f400783b553c000e0800119017140801c0800acf007968804a083fce30000948076080156700e238812801dc7800b8080122b002178829c1b5990003008023ad01b6508040080074f24cf30805071ea500034d02e280050,
  0x8043b503f604801c081399100078c830e0810c4b004a0880721aafac0006080759d0008a880222f48ac000210000e30b84c0803a080160f00126c803c080006d0222b48054080004908000d3355d950008080073700931c80340d923c002403593400de04da300048083337d0004e08062080509300463c80300804465001b7c80544397ec00241bfe9c00340c00e4003008017b9001224807a080c19700203081ec080e4eb00056882fe2d3e7c00de080016f02f1c0800e01a24c001c1c69ec00560800a57173fc0807208004430e9404803408001753cea84801a080009712fac080ead24c0c0046080037121db60801a7271e401980a7264007e080b04b001d8080040edb58002cd10020009408042d3001c98800c0ea9600042080006503df44839208006f706878882c408bb500012080ca0900056c80100800f17072cb48042080134913d418801844d408005a08021e5000fe48036,
  0x8034ff00081080ba0246cc02480803c65001c4c817e080127d008250802c0815bbd0001d8800608991e1000104800a064b180002081523b0012bc80a80209cc0036080dfd5003058803a080215b00093c804e0809c5f0007f880540800b99030d208012080022303a38c81340800e8f0c22cc810c2a0d5c01bc08155570002648120080061f66696c818009c24c011c08079d900046480160805d79001860806821a6f0000a3b463c003271a1580030084bf61000088804808075250009688202ad121c0048080035b039a44801e081aadf000348803e08029bf007dbc80120d8b080084510430000a046bfc009e050320001801d170003c01ce68007e082a1450002e480362614d0004c101aa8003c0800c1101d100821e51e7ac000607175800240800ab5001670802e02cd6c00840848aa900006c831801b45c00300a225ed00000c804e080a58b0032a0804a,
  0x4ec6d800605ccbc800443c5240022627975c069c08007d304284c801e08001c94f8a80809608000710497648032080025f021e3080180800d550202c0801808567730000d0807e01bb24008a082ff6b000380800c080031d018898803609aba400a06f4a7c00180800b11159cb4800202ba7800220807d090017dc801473b0bc000401a94c0008021494009005750c003a084f7a70002108078080103f00828080d2c9090c01a61925900136080050b013764818e103e2800fc04c390030601ac24004c02e76400380843d1d00044c80700802f51000c3c800808000e5048454800a3fabd800080800259022a18801008007cd022de8801a410884001c100038b06978c80420801a6b0149e88024080a88f00357080a202055c017c0538e400f008f72c01000feb44001a0c3a40002251c5dc003c917a84005a,
  0x2801f4003e080040900385083d24bf94c00040886a2500009c80062acb280048080043f01c428801408004c7198280804203ba44002a8e8ed8001c081816d000270802a01fa04006c2dde84002408021fb005a84810a0808b210001b880ea256e2c014e08003590087d8802a08005ad00c33c800e02a26800180800a670061d8802a6a967c000a0800923076c508086081cac3000364801810fdfc011208907af000030830e08005ab002a7481960d5f480012080246b011ed4802a0805245001770803609284400060800aa900ead880c6019ac401d00800bb90ab5ec80e4080059901381c807013a97c002608000e5037b68803a16590c006006684c0012045de00026080085f010a54800409bb00300000c80541040c40048b9931c00140802d6501b29c800c9ef2cc001e1da7e800480fa5f800762556cc001a0669f80010,
  0x805d47002a64800408015b500671480205bd024005415d5d4013e0802b130009b883dc0800151080015b15f36100fe180ebc000a0800d8d015b7080a8034500000c06ec88002c40db30004698ad2c002c82b86c003a02569800081a01380010601158003808014710686c88016096366900000c80265cb8e0005208005b300c30c812c080011900c99c81dc30119c007269bf08013c083911f000090800c08007bb07d02880440800c616816708070080010709c27080020352f40048081ebe900007c82ac07d7a4025208036e300d000807e080188f01cba48004098c34008c08614f50001dc802e0801b4f016ab880503c1aa80052088f71300003c8002080007108002830d1e41007e343d9c0010096b34001208003d700b10080a80800a3d05d390805408054fd0002e88018042d68001a3f8e4c021a945b7000c008006b908009ad0021910018062dc0002a,
  0x400ef404a208055790007f8803201e62c000c31e9c4000c353ef4003a7e6570001408041e7000728802a080b269001b14807c080249b041cdc801e080017b0800209044d010024037608001e4f6af400ce080102b27ef208018840f50002e02c04c003e069f0800160800373018b7c8008082caa9000b6c804e207b0000460801e89001b6c80140800bdd7bb68c80b2080003b136f08802c1d6e900012080083f005654805a6218a802f2049f44009c080003d21384c803208001e7080033b008279007608006530e99c480561f79e0018a08003370233c4805c08149a70000dc810c117ad401c808031190041c480b4145dc4006e057e38004e2b24ac000a9224e800260b6a1c000a245388002c080018d080050301228100280d61700056cb5534006c02dff400162c4480002c08024d70024e8807686c0ac001408072b30002cc8048,
  0x81826f00056c804e1e77f80010080ec7b000648802a80af8400664e9ca8003261c23400280802e2d00095480b40fde9c001e0800a3131b3f081320806dc100147c805408002232fc25c803c0800b93029d0c802a555498002608008c32991c48006080038f6f7f008090c88420002408b8ad1000038806046ccb8011808003975f18b881f208054b30086ac8038179e1c007e07e2a80018284098001e09064fb00004c80100833aa3000864809e08108af0021d080f0080405d009cd083040803e33037698801a08006d90b9fb4807806e654000a58719000440586a8009a8c5fec000c080094d00351c801413b69400226e4d5000500817ad300013080e803cb400066d74b1c0008d4f1ac007cbd075c003808689400301000013280cdc801608000df08000e905091100500808f710005508052080785900dddc816804f23c02cc0800a4900524c8024,
  0x80d8910056448010092d32d00000c81ce080040f00cbe8820c0801583001850807e3bb3fc002802655c008c0805c6f008674802808001010e4f8480680808a23004fe480d6082da0003205f914000c080848300206c803a08002e30081308032080064700f1e4802808002570bfc7c80ce0804445007be0802481c2480076080028d239964803608017e90343808044080a5a7000208828008012d10900d8826a08001e70d78ec803e084c8d10000c8801208063d900635c80041246bc00120840f2b000168801808339ad0000a8804a1826fc0130b3043c01642decb4000669422000240801b3705c78880220264cc00320858d39000130807e08075eb001a2c807c08062d5001bfc80080862b550000d48012080050900507880120630d401964b12180044b35250006403baa801043e3420002a1df5b403d00802f05003174800e080075104f39080541141e800403f3b280002,
  0x803215000534800608006f10115f8808c083f90000a08028750077c4803046d4b4004208001eb153618801e153d2c047008056d5008d04803632d9700024080011b62cf78801c08026690006f0802a080139f02934c819e057600015c612fa8016ea58de40020080161901519480782f68040078714c740052080179b02c478803ccd9350001a085705b0000d4801e0800b6f4640c0803cbf90680042080083301e274800a7743f0000e0800f7f56ad1c80d608001df008e6880500805d3d014ff8806cd0ccd00166118fa400fe0404a8009c26461002d66960440046080102b2b4b38803208007610484c48082080052f1ba3b0800e080009708001f30845d5009017908c00429fee9000c40803b8900049880ae0480fc009608000b54c7d0081ee021a6c000608003a9812de88028080049d620da880cc0803367021c308030251bb0007810e5a0003e,
  0x12ffe400060801115016350802008106d9000e3080460800b9905c2148354240b4c0032877f48003c08134810001a0801e080074f403e3480369a63b8002807b168003c0808a5f0037b0805c0803b9b007af8801c14418000200800d1f4a09c0803408b900300001880e40a0d70005c38b958002406e450002a045ed4001c0b7f240018080015d020dfc80300800713287b5c80a403490c001c080025101c824809c194b2c0032080c8e3004888801008044bf03b2f888fc86edc0001e080077900df94800a080003b12f030801e0265bc002603d20800964cdb0c000a0ec14800300b7d68003c25a49000320800d3d002bfc805e0801567000ed0804e08008dd00579c800608004c768b278803c0814d79000270806808001a30bf8c0800a0b24dc00080816f930000dc800a077718005c3fab7000468ecb0c001e0805db900ba48802a,
  0x82b105000230806602845c001e0f2cf8000608e36c00521eecb800123be8e40002080029510a630802808000530800241041a0100e0080017f00f34080d208043cf0007548028080083f03d9a4801e2b5e70006228f184057a6f5c580024088ef0001825dee00030388c8000f008000610800095506be1002601b0bc000a0891c0001803f81000800802e6f000710800c07ba58018405b110010a0800b9300b7c4801605523000c008964c100003080500ca73000300339500016087f0d90000cc8044131e24005e0800623002c4080120862bc00920800c07002de8800c6d52e0001e290cfc00040827d2d00027c800808267e3000284801208002dd006568807608005f3010c448014083e7af000094817e0800c77066198801803c4f80036080061f035f4c800e080e4c7000620800a080022da18e9c80080808c5300f4c483ba2d74480226,
  0xd267c008e0380a002f001da40007c080a0db000f4881c80800d1f05f14880b40836e6500009080560800185b8e5fc8030cf32540028ad595c00422ff3100024080003b08002811115e900aa02f4f400a2080259f00365081ea18654c0128497a7c003c080035502306c800c0800be100422c80280805deb0039e48008236b7c00160801a690020d0806c6b03e800020800c5b03a19c809a080125f0069c0807e080033512cfb480142be094001e080741500ad208028080007fba3ab0801e28224c0086080028d0065488030082c52d0000988006084773b00003480364f60d0001207fbac01726a91b801f4759e0001fc04c2d800240212400012ba86940096b9d8d000060801f6700ab8482700801d711aae9481e2082a3df00044080060802e79004d4480b80800d69025434800e0805d310003b88010081715f0000d8806205ae8c001c054dbc006e,
  0x10000ad9664ec81be080014b015b3081060805209000c9c801208069bb0131a08002080050b0efb34801e080003d09cca08066080da77000ca4802208007c3077eb0806808255a9000080801605cb2c001202a93000060803853003ef4802a4dad50006e0801915145924802a0809a750061a080280802e070519308002536ec400b208013691165f880440276a001080947ca900001082ee0832e69000484808a080a6cd0001a0823a2defcc0186080283f00d76080161321a4001e6371280006080063d276c6c800c080336b0007148078035ba4009c0a2a1dd00000c80740815dff000c2c80c62eca3800120800c0b24feb480520812ce5000150800c080353300448880541cb090001e08007db9c2db48096100003b112968800e08356d7000194800a02af78004e08122110001a4802c08029ab00088c815008010a500f514810c0364740036066480000c4d917800184316e8002a18cc840014,
  0x31cfc001208000b3082528802206cb9400860806cc7002128805e038664006208027b90030e88096100000b59e714c02a71943800520c2a0c004e080132d00e6e880bc7d5dc0014224cd5c004808066890014c480680f6cdc00180802485001da4801c0800685771b04800c09312c00080802419002e54803c08863b9000154803a3d686000661408d400325a9470000407bbe807220d73d400180800b290bab748054080ff710017e480420800a49001b288040080b72900b0e8800c0a3890006802726000be9abf0c004e37ce480006051dd4000c08760ab00003c8048080554f0002c4803208117130000d08016081d791001b9c8042023dc0003603d7640018109fec003c08000d308001cd016c8d00a4bcfc8400580800035053c648062080100f05ef70805203f174017a080345502a2e881080f3fa8009e0803aa503140c8220,
  0xd15a400300800d1f00d854803e08080ad0010f080fa08010c13fbacc806c080006508002230560f5001408016390191cc811825155c01b801bf9400720800125026d28802408b124b00005080b208170630027cc814a08017bf0eba5881aa78a3a402222aed6000260741c40036080031d07fd688034ce5d4000300801505086ca0800808006d964b8b0805e081ad4f00054c80080808d7900025480160801c8b04993880bc08008e1001ba080700add00002c35d398001e08019c7007e1c8028039e34003c0805c510065c481742118e4001408001b103e404802a080edbb00124080b422b5d8002ad64d4c0010080120d0d10c4803208003fb01b800803c0819b3d00057881180800b293e0c8881ca9e3b4c043018a4ac0044080004f080007108c20d0018080305901c87480100800e9b198c8480a440337c001608000714ad31880380800df304f678809404c980001ecae684000208000670341c0802a,
  0x801f990312c882ca979cdc01a8083022700009c802a081ddeb000210801a08014a1000dac80ae151000006c448d7800241d4620006a08024c50148448032b12b48001c0800f3108c6108012080058f03da7c801208001df058308803ccb4bd0000608040bd00123c80268d8078005a0846bb9000044820e08000650a696881f80802a83000678805c0801d870b43a0800a08008bd02040c8018080238f001a4c8032a4cc6800040834285000090801e08004fd00a32c807808abe450000cc8066080013909f46882e2080042706f5948012080023303e670800e12481c001c092debb00000c803e47d280001801ff1000220800bb700bcdc8032119258000608018b90ce4c4805e08000a33e20e0803e0245e40078a49164002e0714a8015808003b308008510043e9027001a488000403ac8000500fa060000cb7e1b800a80859880034080031d040e3080aa11a76c0058,
  0x3c8f002447143d8014c08000c708001190382d104e62f4c1c000c0802851001a2c80160801c99000ae080240800d01166248801808001391be0e880600808785007c08800c08001df20a7b08036080ba0d000cb4800802c41c0088080f937000e1c801804db8c001208013d504b0f0801e0597cc002c1ac6540022081467b000678805c8e9220001e0800fd9019a14801808027a708a34c802408013df0084bc804e08536110000b0805408011d11b58b8804e04b85c036408013810045b480860de8d800604dc72800de0800c890295cc801608007f7004e308024080045500b0588002080fb2f002ecc80520b48a00006080e0270005c4801808167cf00264c803e0800bb7162418802e0272040002080084130a2e8800a08006ad00b034806602f53802cc080015d5497f0800a2800005b45d848066041970000c0833edd000198802408002f5055d70804843f140018c08012fd014bc880140800097080010f1b2c01009c,
  0x801b23201e6c805e040db80090085a4f9000198800608025d9001e6c801e1f5de0004203f804001807b0b40042080551b0128b8803c08079f30004b080c0083d9750001b0801208017b314850c8018b91abc002c63958c001809b923300001c803408097d9000804800e0807bc7000610802e080062307e1a4801802289c003e4917b80004083b59d0000c0816408002ab00548880280e82d800e0083fea70000e880c609560c029e080019101b7e0821c0803c1100cfd8806c0800277039d5080200704b0004261ad3400480801e4901aa7c800c079664001c02da140068085ff030000a4821a4f68d800980c4688008849414800181886880026082a4d30008b4800650f6600046390dbc00f60800755002b38802c0eb210003402500800322af274005e039f4800184d1498000e1c20bc00e480f7640192,
  0x85d28003604f4dc00140890c610000bc80400800313a12ac4834a0880b27000020804608051350020ac808c0835adf00025c81680802ff502b544836c081070b0000dc80282baf34000c085084b0000cc806039738c0060045e4c0006081449d003a20800c0fbd48001ad7137c00520801bef01527080800d9d9000dc276a3800680800eef00a748800a0800fb5005904800602de280068042e48003a0cee14004e08653e3000108801808003ad9fe9e8801a1d5ec400047a990400060255f000865b42fc008a08324cb000050848c06b5b802e8b3f618000c163190003608003cbadb15c80422d5e6000300800257017080800a08001df03369c80382ee3940076032b50000c08002cf005da8801808059890007388096080c763000bc4805c080073703193480165aa00800240803c290361b080060800dab0025ec80aa08008f5075a908006,
  0x29011400de091598004008005c909baa880140800d851879c080465bf68c001827858c001204cfe0009e04678c042608494750000c882dc08000a3073120801208008ad0a0154805e0808d5f0050408026232a2c000608022a31348588010080464500cc7880a80803ec30010f8802a5b989c0018081005d00528c80200803bd700247c80040800449713c948012081278b0001f88006042d44001401b154001008004e10097448038080025146ea9c8028080033d03b9ac800c6e451c00240803d91028914800c080044314283c801e08001070369c08078080038f004a1080d4133a18019c0803ea100105080120800277080059500de550026080009503980080546787280088087719700007880c64c0ee400360800805142890804e38861400960d68a8006e9daa94005e08009a30cdd10800606a2fc0014080036d0093448064080ed8b0008348188099d92300001c80660221380028,
  0x8006470045e48062bc57200186080af4f00c0ac80a00b9e14001e044058002408008bf06453080027b415c00160800b93005b20826a029acc01da72b6e8007408128e3003250802a0802ff90007c4802a0811c3f0013e8803c727150007c080397d05dbe88038083722500005880e2a047cc010201fb600020080026b07e0e0803608006410da56c809a0849ced0001808038154c700006081edd50001f4800c03f56c001e080433702eb70801cae2568004801bac80050080035b2db468800c0212b000120808fd5001f4c802808005990722dc806e081a5430009a0806008009f53d0be083760800aab0049ec825e080305b000618801408047dd000910800c01daf8000639ccac000a080245f00526880840805035023eb080020802acd00064c806613c3c00058080e80f0003f080500593b0004e2b537c00303480f40064080141b0b6d2480e606aee0019e,
  0x800313080059500ca2d04d6081f6570000e8803a08080030006cc80180800fd9006d14804e0800083020ad880c608000610800065469b3d000808008a5001bdc8024080b08d00086c801c0e3154001406a99c001208008ef6bbb1080766e6d540002131000002a16edac004e082c1dd0000508136080003b080035f0f945d008c0801a87028c6c80220808c5300064880860800c3100509c800408059db00057c8030cab174000824397400700807b77000474802c03176c00ba080276d0790b88018040f180498027808009042b7f8001c0408600030a9740000b6208f0c01b6080047f0050c8804008043f1000dc880180c54a8000e08007274f8c14803a08121b7000258805c03a090003008004271a261080a008005bf0dc9b0807a08001bb283b148046080327b000930803073f7d00110068e1000e251b8ec00ec03165401504deaa40022080083f01d430809203bc540004,
  0x800dd31c6650802a08089b90020ac800c02004c00420801087200d008012054c8400420a519800180e3268002a2e0a7c002a080042d03c1808042d8771c000e0804193021a60803a080003d04e7148020080e71700137c8030080183506da9c80645a470400860a8c980088175f98000298139407aa080038b37e8f0801c06a2d800120800151080023b02277d0012912390001e849894001e079578000c027d8000440f17c8001e714ac400540f51640034080654d00162c806008004c100a104804a080085d007498808208009eb03410480260800295013eb8800602a1e400a008002bd00abe48002024d8800041af0d000560b82a4001208eeb8b00002080ba01d554005a080146b048c088012080224b00e22480ac1b46d40018030114005008fccc004c080e70d001764815208016e507c7f0819c317fe8005a,
  0x8028db02a7e08678047190004808008db00ee20803c2bc398005aaf134c004e4eade8004a52ab4c0060385de4001e24224800180800f670043e8805a08008dd070acc80a83f532c000c0815d730000c4807e092e4000060b85c7b00000480280ccedc0014a5535400180804f0900212c8004080031d017f7c802413221c000c08069df00a71c8002080587b010f6080a608027c100abb48020082b03f000334803008019fd03b00c800c91d714005875c084008408004eb00a2e48200080ff0d000364808a80f2f0037e080009708002f508dee500400805d5b005784802c0800d8503142c804c038ab4008c2956b401fe0800d690ea070807e1501cc00240807133002684803a080116f001308803c08018552135a0806004fc20001e0c35f400240800a670099fc800c0801cc903f68480ba0801a7d0091b08020080021d0084d08040029b5000064f257c014a,
  0x8036d101fb5c8076139e7802ee08b1a8b00002480380806c6700642480242b77f400b453e43c0288458e9c014a01df48001208007270040c4803029f1ec00820586e000424e510c00a801e80400420801b2f000af8800c080044315eeb080183e820000ce6c730c001208003710349c0803c0801471009a788142080673f0035ac808c19c36400b2080553d010488803e4389ec017a080124144195882ee15970c010e1b82a0011a080103906276480281be52c004e0819579000e408078092265d000030801808017cb0afce0800c080047f07ac28802608100e1005a4c801e0800455021580801e0b9af401320804a8f027820802a29674c004e8bb8f000040800301008cb8801e1628040024267774000c082fef10000b4804e0802db5019a70801e08172070000fc80482c5d940036a0e828001e08001c1be6e24808a0800a6f003a6881a4,
  0x800e590077f0805888110000f20715b400040552cc00024977d0003a080170928f14c802005d76400e8099dc0300002482d008004eb00575480d4446bc4001259062000486e80f0006a1800005b5962cc01812bd240008d3e4e4001c08003fb006e64804e082bde70001988024080070916cc20809e080663b002644800c0acaec001e08002dd09b290802815738000060800107080059301d4fd0032052fd0001c26dd68006605eb3c02120a29b8000a0802add000d5c8080080833f001d6c80fc080021d0279d48570080030102eb4c80b2080217300c558800c040f80001a45670400160800ed10b63a0802a08118210002ac8066080018d027c00800e112f94001608028f7006888808a092adc300000c80180800e4b01248c808c0801da50038ec802a3f4cb8004c0800067149970802604f70c008804d3c400ba08007ed00276081520e8bdc0024,
  0x800acf0672f8804c1461f0001808023f3000fc0800c0801387002658802c029890008208009d90049a4802ad1cb08001404d5d0010c0812761000768802a0b05a400720803b53001500800e080137b000fa480367d31e800c6080047f09e264813808008cb525604805a09e7637000008805a0819e670015ac8034080e9b9002a248030386dfc00082e66fc00b808002ef1ec894800e41c1b000100800427033570c0360c225c0006085b1bd00019880b408004fd4f8a50802408125090019c88054080077300aec08006071cdc001e555ca8000c0387600048d54ef000180800a630197a081620824ac30001d482760800167080038f04389100300810e530000f0800e0802735023f2c802208024b501dbb0809808000350a5500805e080f6cb005cf48090080ca390020348020080128f01403c83f408079f70002648038045cdc0054090f1a100002c802e08018d1040068803e08015f70015048036098da4b0000208078,
  0x8031730082508068080487901256082440801dc5002d18801a62974c00fa080001116d73080360802cff042bc48012093960000c0800907001c3880629c443c00ee08011ab003e58809e094e64004c085b10f0002dc803c2d581400600801bbf06a644804e06948001880802f750007d080ca08054d1007c8c804e0ec04000201f4b0000240802e5b033f8880182ea4080030080044f1686b880be027aec0036080002508000619e484101280800a8513493080f051f6d0010c13b5b8014c7d03200148080160f1d0430811c0802a1d0010888024568db000107734300006080151f00128480540ebbfc00c82f8ef400be080015b258d50803042003000aa08013f93b73d482220b6e4550000088006277544002e08000b359e6b0800c082830f000378807e0a4f7e500000c8054031a0400440801871052ef480302190dc03ba29ff3800460802395003a448032,
  0x3f69000020801ca300110c804e1521d0002a0877fc02e20800bf537f41885a04f586800640801139022590800c0de888001808006a1020da8803c0804be9000450801a040ce4001804a794006608003551382608016405ffc004208de70005a0800dfd0012cc8054080008301fdf48062080033d023a508016080ecdd003b7c8038080049d01aa14802e49f158005639e75c0118be2774015897888400cc100001d0800061100ea5400a080012517fb2080180801d69007ef080120801511002184801208006530061c880060639e40030153bc4003021b9ac006e080017f00aa00817408003df03fed882100802bcd002dc883d80801e0b02531880400800f59001ff8800e0804e8b000634801e08004cd4996308028080535d015060804416e1a800460807973000564803c0800f0d03b8bc801208004a900b010801808711d90000c080244c1e08004808002230dda18800c1dbb300030,
  0x5e4a30003c0800cb900343880aa7c2e6c000c08164390002e480280673a4006c029f340068144c74000a080080f0167a080201184e0007801b830003c089e1d90000688012310e0400120e06f0008291ff14002c01cd2400b25a0ed0004808056b10002a080386729b0005a08001df00c314803008005f308006d900482d003c08021850c5eb4809a0800e172a9d508186187b8405b208069e3000b40801290eeec001a0a1017b000008802801d5c80044049870002a080023b01bc6480360803341016cd0800c080078dc5bc78807608004a30800607004af500024a454800486e7da80024c51410002a3c823c001808071150124f48010080de29000a14805a02b9080054085368f00003081020806c91002b4480120802a0100ade8800218b74c000c03736c000602ba20008a0805a2f0002fc801e2fccb0002e2f454c0012,
  0x305d00000c7ccf380014402dc0005e33d7940002080406100460080125ea7140006281510005e080410b00042c803601e6a8003208005cb4124b48012081f59d000320802808000252d6630805a0801115030264812c0800af300e5ec80082554e4002a0808ee70006e080540800a210037a88060080c455000b688516080010706d49c81560ae9a00046080f1b7000d14804a080003b186b00812c5e58c8003c36d15000040800b9b007ab8802608012532b5494801e0814ef7000aa080040803ec50019f88072080136700132c80068aa4e8007e0806da50006548054082fac7000114806c0801e0112282c8030080033b044d5480020f01e80034080095934c4a0808cc4b6f8002408003df277400800a1cec2400300802f1108bd04807e08108cd000ed0806c365ce8002a6a3fbc007208016f915408080489a425000c27c2adc014e0842e630003308444043968015c,
  0x8010b155584c802418696c001e08000df017bf8809280ab24004621a818005408006a105d420826c08048cd033118801c3dc7700026080fa9700157c8030081e833000fac8156257d5801dab2171402040801d9f0e414c800a080455500f3488018117618003c080bbed0021008006080232905c27480266f1568000402ffa0002046f2a0002e02bdf4003019f74c014405082c00242949b400660800233020418802a023afc008c080183b001364804602367000120801693001464805c7c59ec024c08119cb0003d480b4cfde4c005208001df0b34f0803c0801efd041418804204032c00b008021fb00b94480461fd77800081d3608001008002b35ae208800608011813fbd848062023e4802ce0800a572e0eb480680c522ff00000481500800df3092fa4803a08001390eb728801808001fd027018807e0800f4d2ecadc82a0080003d09d9a480de,
  0x8005c90118b8800a0803f0d002ba480420801a2d000cc08068059f50001609b42e500000c80540800dd339dd4c801e055860023c08356390000c882ca084576900022c807608001b10157c8800c0800409005d30802c08001a5020d68800a1b75cc005a080524b001bf080380d5040006a080005308001df0db36d008c08018eb10070c807628969800980800b8d45cb08803abc55e40018080023902279480260d6498004604c194008608019cf00175080400383d0000208029ab000dac80287da1a4000e08ea48100004080901d336001da520d5c04b60800b9b040f00823417679800340fbb50007208a8bd1000084801ebf2290004208009250129b480747ad014002808018d102df3c8008080e1e5000274805a078ad000640809739000468809067420800020809d5b001b34801c200f7c0014080314b092ef4804e45c518001c0804ac500fbd080380ce3000022,
  0x8004a96b6630801013557000140720f8000a0f672c002c080602f0291dc8016362df000381dd6200072028dbc006c088310700003480700812c2f00165c80863cf9b8019c080154109fd8085960800d2d00e72c807812e954002808003ad7d5d34800e080926b009e088046080023901212c81142d5dfc00120800071080010d13bf6100b6080092547b97c801608101f500514880200215a8000a050c640012b5d85000b60808fb90006bc81501000011bd2c5c800408028130cfaa4801809fe88d00000c801e0800ceb001890800c01afb80020080156700d618801608379910000fc80260804bbf00574080be0800c5f17946c80141d77cc007e027e60038807a070010a258fac01ba88597800200882175000088806c08002bd1377708052080058122623c80d43a757c019e0802b970b5418801608006170125ac800c080062f32fc04809c03a434003c5dc6e4000e,
  0x8015050033f08042080025f13623c802c0800347080061f00472500340800295005ba4800e0292d0001008000f108ff70800c080098f04e498807e0820c45000d2c80900801b59018c84801a2184e800180802bfd0121288030081a47f0006b880160ca2e40074080074b016714806008002b30266e48054642a240070100002b0e694c80020817b9900018881dec2dd8c00f801f9ac01ce24c4300174080028308005b300614900a886d2d8009a330dbc000805dc4c00a80805a110003d48018080017f051904804e7b8468000a026bd4002a08003ad1441b0803007be70007a0807c07001e74806a1e90d8003c0590100048828f00003c08993d3000048808c3750b0046c080fe41000198805a03cd740050080048141900c80c42024ac002a08000c78d17288024080059500afe080740ff548001008024af05359880e4082c8070006f080562b91b4007c0803325000d1480fe,
  0x80240b003618806e08000590341cc800a0800bc3004ba8800c084d8990001e0800e08019b100a8f480060800fe90b9b1881620801f4900502c82ac0835ee10006bc82760801aff0996508016084cb7900003c8096080d75700016880c002fb6800060800425003b7c801401978c00160800b5d0094988018421038003c099f3000bc08002e700d378806401cb90002429ce68000e29c954006a08022ed064728800c01f68000e4068e3800360806f530002f4812206d4f80078080229f004738800c180001d08b300801c0800a7b05b00880500275980064551e20006038322000740553d8008208007731d2fd48078081ce4700078c808ccc34c4002208023950016988020080002f080008bb123a900042efe6000181152900066080bc83001554814008001bb080020b064065031e0800427479728802e4373c4002c957c7c02407a3bc401300801dc510acdc818601d688003c,
  0x3f8e7c0028080096b00dc5c801208001372a24c0808c87e2b80018081b2db0011388078080276b0020388028094338004208474b500012c80020803023041fb0802e080191b007fec80486bfc4c004408011e73b17ac807008107cb003e1c814c0801ab90180ac80ba08005f308007270029b1006a8b119c003c173a3c001208004810e96a0800c31c4e8004410d8c0020e51c9cc01ce01e16803f208000430a41dc805208000670409808008080227500a4b0804e301ae4001607f7880044541760000c0800511074f18800408000ef113100800e086274300019c806a02ddb0008a08007bb4196f48002024a78007208000e5080018d111e250034080928d01098c809e0801e8f014330816c09b7615000018808a0591b4001e1b3ac80002058abc003a08002e701ce30803e055b4c003c0a7b54001e0749e000780331100064080008b032148803e1021dc0022,
  0x2116800181951f8006692520c008c080a7930088cc808208128a10001e0808c082cb13000a2880300a999f3000008804c4f94700024067818003c01b5d0006c7bb8c80014080100300ee3080423845e400b408092c5006cec801c0803ffd000e34800c09b24f100000c8056ad5b380054287840001c02899800080800aa90c58788052043a4c002675aaf800340679e00312092b06900000c82d208008bd708c08800a02f54400c6981918010a0800aab210f148010567ffc003665bb18002608007cf0c796c804608005fb1620c081fa0802f0500833c802e080149f0066908062394e4c003408021d7035f7c80728e3ce00036080074b0f1d048038198bfc004208a1521000080802808022090171908038080016f0107c080184d185000280800241092940805a080013301eb4c81280902dcf000014836a08011390020888060080134f28fed8807a,
  0x8011a71f80c8801e0416b4003c0cef3c001c019e2400845b4acc00125a9f600008050170004c021fa800a80754980006089e69f000084802401b114005a06cae0007e09a9d4004a080458f000350870c06b2c8002a080a85f0001a4800209b7200096080176309a42480160800a57016728800819b9e8000614ef1c000a44eb78001a080134f00bd8c80180800f290034c48042080064d0277d08060099a7000547c03880024ce4c80000408002690d2918807e080f5350009248020089012700004480584f7d9c005a02de88003c10000112cb6e080300808dd900030081080c1e9002364ed0dc003c9eb4bc000a35f5c8001a08009eb0dba1c8028771414000802a974003c0803263005314802a110c7806c006d61800100800599090d988042085774f0000fc801208178210001b0800c,
  0x5a760c00840f0634002e080136d0018488072080732b0155dc801a02e910000c08017950013d8800c05efa000120801e6d00094c8054306a0c0448080017f00c60c803028a394049802a21c00060859f8000c0801b7f000930800601b27c002a08001fd4ba9b0802008006530427f0801c0800eb7002c88804e0805a3b0002dc8050080d57700016c800c0802b690457f4803a08000c118417080f241071c000c0808f990052548016080143301b228802608019c704dc84804c0e193c00325732c0007e077fd40022353880005a0a01a1f00000c800607fec00014080fa43000ec8801e33709c00180801ea10009bc800c08a5da50000dc80040800779535554802608005cfd336c0803c1e25e800babc281402f808006df1ae4f48200085ab69000154815c04ea7c00fc4f9a0c011808493f700038480aab8e89000d04eed90001a0800e2f036df48012,
  0x1d81c009a83e92001346dd25801d4080222509f0b082285d1ac0004208029ed001b2c803c0f61ac001e0800ffb01ee18801007225800ae02c7fc0078081cce7000444800c072b64003c077e5c0050062ee400720807fc3000818803603b8ac002e0803a1302cdc0800e080199300ff5c80160803581032e38801e08001331ab29c804808001bb02c9048012083820900025880720815f7f00053480960809cfd00064880ce03aa0c00a206519803ae829604001c0219840438080233501035c8066105a980060026598003c081b20f0002d0801e08019fd05f2bc800c080335f02a7bc800c0801e0b00c1148018090ef4003c14609400780800737002cac8014087bda500004c801608228c500007880020800a8b00c68c800c11adfc000a70a71800060802e0d00495c801e08003fb13fec08098080042500e7b080ca0803ebf00437480140800dab04238c8024,
  0xbde0c014445334c003001ce2c003c0801feb00244c803a974fa0004e0800a85001f8c8032696160006a082865700039c800e080025900e3f0803472bf28001402f2600046089501b0000b480180900cc00140cb5411000004805e13b54000140800481023b488046058cec001408016cf00169c811201b24003f80802d1f0021b081c61afc9401640800c7700146c802ab25908005813768800780ecf5800960800eef0050f4800e1262c00034080080f003078809e049d0c001608001d300a6b080500800f0d001e70804c10000ad075dc8807201bdbc00d20c663000505f153000300b26f0002a081183d0003c48150207de400280750e400980bb8ba900000480d012870c00b66e74f000ac0804b0b001098803608007c398de1c80366b8b0000060801edd012954805008024b50273ac80280db3540098,
  0x2e78c0010080c6cb00012c8048041c7c002009c74c016839346c015408024af0019d48128082484b000064803c0807d590063ec80340398f4000c09a4e3500000c80060802a13002b98803c08002b3007f80801849a4900044043d38003001c3180016085e87f000054805608016db05ebd080160800b03009114801e0807939000ca8803e0bb80404383585ec032208000831558f88006080026906093c803c0809145003264800e080a075007fe88036508234006408041ef00edcc81c8080017501ec8480aa080028d01b2c0803604ffcc006023e4e400220809b35001170805a18a7ac00144849fc006a080058112f420800e080cbd5000a048040762cfc00420bd000002001d240003008de929000020803c082c05d000268803cb8c49000183481c0002e0bc49c00c0080149f11144480e0080bd6b003d94800a3fe130027c083371900016883f2,
  0x800d2d0015cc80263a50d000180808c5300782080d801d870000c7fe568002a5678bc00fa20faf000bc061be800220800511012c0c806c0800ef900d5b480d808032b700050480f202370804c6080a29b0009fc819a0803a030011d88012080f0a90003d48028099da4003c94e42c001e08000b50729c08062062f8c007c053634006e0800b8d00176880340800d1f018b408008304cf0000c01dfa8004014f68800aa08229330001648028094565700000c80380800449008fa480180800e091331cc802e01e2b80074423290000a02f2ec00f20407d801b61c1efc0040c0c954008008010f101d3248034033a74003c080004308001df31a88d001eb30eb0003608024790045e4806048108c00600e88b4002c5223c40568080b21f0001d4807a0820ec30000c8809008006411e81f8800608004cd00a92480160800bfb001e90803e,
  0x2b7d000200fca70003a08007f707167c8092080049d006868800c03b600004e06c80c00c00977031000014802a08018ad009490806c08006170ae268800acc702c00200802fb307235c804202eba0007e080b65f0012c483d808079690097dc831c03204c00e00945c4000606611000240817f83001b5880180ff99800100e46d8000e0b8ae4002201a808002a26d414000c19716c006c46b39c00140815ffb001e8c80d2330068001c391d100006096c3c001e08000b508003290a3a290024666a20009e6386bc0046081106b0028688042085a5c9000234808c08295c100065c8024cab23c0136080052761c128802ab0174400c80800b6f0028f485b6086f93d00004880060800cf10014dc81ac05141c00040813bbf0011ac8050080010d09346c80600247540046187020001e08003ad1be93480780be7ac000c,
  0xce4400024080011b01d1c88028080a41d0070f88012260bbc004a08118e5000790805a0800083080058f0408ad0066028d300696081dd7700010480402659d400261c3318000a08078e5003864801201b6c00062063af40088b276ac003c85682400240916ccb00003c80260800043080023325b5e101240828015000078800c06c300001e0800fb3086b5c80120800ceb003de080500a0000000c028418007e0805c4b00038c809a1e80880170080af9f005ac8802808846c100007880627c8064004c080039700daf480bc0265e4011e01d4a800fc029b8001ce1b690c00020bff20001c08004b10209e8801a288bd400d208002831bdfd080be2bc38c02640801c1914d3548012081a61d000a38800e0ad83c000a08000df0139f8805c2c108000120802195003844801c08006850d19ac80868db8a8003608003710525d48016080091d0043808048,
  0x45a0c001008c55a900009c802a7d6fb8001408000c10dee908046080002508003a12ea52d00c613f8d8001e01f41c005c08c5b490000148096081075d0002f880300802b6f02865880480800119b927d8800a080080f00cfe4814c08056e70039f48102080aee50002a8841e21f05400c6080bdbb005a308008080040900488080120804c8d001d0c801e140fe0004c205068001823e9080032019e340004160914004208001010148c8802a080261502da1480aa1a284000186cdc10002e031344007a1e22c0001e08002690ff9a4804808009f50232fc82260800b5d003af8811603db140060080063d00eb9c80165d9990001408061f1008368802808028070b4438850008000e515254880700c00d8002607cd44001602cac000840c751800720800be90f602480505183fc0010080158f00c45c804a080038b4ca800802eb541840026028ec8000c,
  0x2059403c0d2229c001608033f105b92080081469f000520c7404032a02188801aa08173d7001524801828ddb4003e03d3b80028086328001a0800da303028c8004080199914f0c4801a1d5bc800281c3c98004a1e4e7400360801fd300ef78809c0805435000bb080b84a83200014087c685000088803601de94000a4f3a88000c08001cf1e462080ea0802e1f0a6aac82780800b1b00229c800c08001f3061b14803008001cf00ce54802a08004bd3068b080240844a47000038807008000250800061427bd9009e03d6c40036080005303a000801608003ad03978c80240800115080074b015aa500080c39cff000004801e08002f9015c408004080014b0800269047d49003e033ea400e40803841001714810c0803aeb04859483fe08004eb9bf12080dc08014a108c328807e08050fb0157a4808412503400b6c5fdf8008e0802a2500948c813408017bf01810c807eba26c800242095d00012,
  0x8027550041a0802c08086a50001a88018078aa80090cdf148001008323d7000048807a3d15e400300808eeb00317c806a1f2ab0000e4fbe840228083bdb30000dc803608000e908001cd08a7d900940800a6f06d950828a08003d70055e48088080ecc3001164806e2e43f0001608013670ebdac8008080024b2fa644807c1269cc0006c906f0007e5160240008a29c44000c5f6104003a211278003c0802d4d012420805c080645d000238804cd202d000540804111012648801a080156700350c822e080007103378880e201e204002c0802ce1079c9c804008199ff00011480781a1744006e07cf9001740b24b5d000008801eb66dc400b4344adc000a4f6ef0006c0ffbe8000c0292e000060800853a56f54803e080d247000c9881ba08017f30afd7c804a0db310000a423504001834e69c000808003b901ce9480640800e8f041c948014,
  0x738568000c080628d0041e080361d6fec00520800101101fd0800e08000e904b41c8010080018d010a0480480cd8b400020810e71000f40802408f7c800480803eff0078088078080079f099038802e132a7400de08002e708005b300e6a100440807d3f002c4881c601dbbc00c60817a8f0021c080aa77b6f402460800dab155f6083900287c00036080099b0b18cc8046080006702c028803806ad180018080038f2322e8800a036d74001a08002570094a0800a080364d00786c8042304a580072a98d440012080022d079d40801a03e44c000a25b8880006080138b002de480181e2cac0002080288101056880901688f8007c088221300012080500802add0197008004080189d000978803c0800337010080801a5abcec019008012231086cc802a0803941000708813a080061100b51c80220287a000cc5c77c8000204462c004c080038f011b5c8294659f6400d2,
  0x8000e5268d10c014021ae80070080159120f088801a0801ddb0048ec81a4083960100005c80220800e59003b58829005ea68004c062730001a0800373018664805208023630104e8803ca4e44000300bd420002008004cd04bce0802e047b5c00360627d80026356bb40030021d0c0018082ea2d0000a4812a0800dbd004038843a0259240012028e100052262ee400800801afb0893b48082088338009813c26800a236cfbc003019a944000a573a80009e08000b53e23e480a208011a504be008076169824004865262c001a081242d000f70802aa5d8f4001c08013ff001584803c0801087002c7c82525be2b8013469c44005aa01d7cc0066ca16a000200a4c60002e1000017227bbc8002247b80000c029618001c6ca650006e0804b07000a548010c2198400a208005950f5730805c,
  0x800eed0064c081c230d2c400943fecc400080826e73000214808e081f849000078806c080059f00a11080060801f9100fa2c80367640e8000c53e080000e2aab2c001c046524006c08023d501253480c00809efb0046d4826c0801a690a8d64818c080035f009974804808000e901cafc800c08059d1001864803001994c007c0c04440018080121d000d74803e080183500101880221a4f8400120815fc500063080b04ddf70000ad030ec002408029d50062c4806008001c13746dc803208008210082f08078143c00003a080271700e97c802408004eb027da48042080050909b6408032080041b00698c806406228c0090027a8c001801fac4000c080004f080006734a5bd00480433d4006e34cb40010608dc6c00a8092db4f00000c80b00800137027c648036080064901f4a8802e080078d1c48748138080001108001cda9f1dd42600800bdd0024bc80de1107b0006408000610fceb8803c,
  0x8003371a1f54806208002f901522080de1919a401d808036b9000c5482367d88b800b83fea4802de080201d0b7bb480c0095a40b0000148048196bd4000c0b72b53000004804608000950420a8802c291d70000a039e4c003c080281b072b1c80724adf60003c4414c80012080002b2833a480300f933c000c4c9794006808008ad0dfb2c80422b3bf800dc4a010002ac18f0a800441c8520001218c78400b40807b9b003a84800a080096bc979808008080373f003a10800c080035f095a8880180806343007ca8805a42f91c004c080059931590c81020ab768005404e6f00020272570004c080c8ef00016880fe0d14140090080068501b614824608013f3179f30803624d0e400640800871002a0c800605a0f00044030878005e0e17d4000808005f308006170046b5001c08744f10000e480b60800cb57f6e58809a18cd5c0242,
  0x3524c009c0a675400220801d7b006570807e0806e45003bdc8048080b91b004efc824e08118fd000578814464a6c00004080b53f00022880064f5c6c004441e7ec001628fc6800a40805507023930800a01ef540006080004f080013902d8d10036080013d08002b302e5e5002a080009508000b50cb0710048052d4000a208018770020c4800602337000b472ba78000c080380500bb50805c0801e25000c68800608077ad001874800425ca7c004e097db800840801ca500c900802468f8f800083875f8006408043a50064e081140cb83800aa9ded64000608002b30275d880480800a99001cd8800c08000f1080052701f73100100800db7003570804e08a19ab0000848018080003d08000c503c98500120538e000900846c31000180807803b8b000b02972f0004e3d51ac005482950400be08002690686d08062040c54003a0808a6d001188803208002d70067c4807201a2300046,
  0x8007c903060880540804ed70012808040080077302fa0080f0081ab81000120805c08003ad027398810208030850042ec804c0b841c000c175a3400260828603000328800c0326900016080215906d284802a024e7000120bbbb40012081825d000528803c080cd5b000e10829408006170278588032080052776abc4803c08047890063ec80465a348000300802f81000720801859d870009808a009700004080407b86400050080a729000ee0800c7139c8005a0875c6700015483d6080037700a54882460806ef3000594800e2270800006022ba4004e06f6980030086cf650001b8806c080074500382080d20b74db30000048064080015d08002a100dd3500ccc0723c000c0801871032bd4801e3f93d80116040dcc00300cc95c000a06187800800e5828001004906800aa0587ec00100807c0700477c805038bbac002a5eafe001200801eef09196082fa,
  0x26b0c027c080618700146c82b60a4ac0000608005fb287cdc8072059eb00002164c5c00160800a311dcee0802a33c74400187c74cc00660933f00068080006702db0080400bc58000369ff9e400660800a9f7c4148807210fa34002a08007db05b3b0801e0800137080050b017ebd009e08003550800599009c29001e111014005a080047f0e44b880060383b4004e0ac100024c08066cd002dc8813e080074f006f7481a8025914001a040b98003408019ab05fa00800e080238f000c648040222e34000c080016107a364802c0800301176644806a08000591195e080e04137e00252865d5c0036b64cd00034080f5170026b8805a08095cf00432c803c08000ad11c634802408002f541c88c805a0800c830021c0803c0805c750172c8830208002dd080040700eccd00ae207c080004080019900d260802a4a8ecc007807bb4c005a060f18001e17e83c00c2,
  0x8db13c0002080b91d000a28879e080baa30037dc80340d48ec001201dc400054080049d0815b880420804bdd006edc80180800cbb003d748008081735f000194806008082c7002a04802a0807b710010408048058790000a04d34c002604e4d000045c67180074045a600016080352d04854c80020800abd02dd10801808004491f3a80804c040f98003016129800300801b4f1a3178802c088ce2d000110801c6fbf88000804c7480052d2b724008c02e0c40580095a9c001805631c0080080c5fb0005d4811404a4c40024080335f05caf4802809573c009c1189ec0098080007f080085d020b9d01ec0810e1d0000ec801c0800e6b00aa1c803c080fe9b0001d4800808001eb080078d00800d007003dd64002a0400080018d60ed8009605f8a4003808004b10056e480d2054068006c4b5f20001c080003d127938819a08123df00277480a8,
  0x387230004c37ac88001a1002ac00529644a0006610d76c00860cc068009a3ba2ac02d808000a751575c818a01dc100038066da00064080748d00d188811a02c4b4006208003597968a0800c01c91800b20cd97400b4080120d002184802a070b18010422f7600070600fc00054080004919b0a8801a0360dc00540312c400180804855000524800a04c75800500800d033305a8800c9b29c0004003fb4000c808009c7001990827608aa78900002c813c08019810d9c2c80381ca8040166080d15d000b708038080d21f000560807e47dcf400ee0800cfb0049f880840201c0003c080028d1a155880200241e80024084722b0004c0800c08023f901b78880340802a730428408030080a40f006360802c0800f2503deb8801c08023a70067b0806c1bc3a8000201a4a4001008015b5025e0c803c0bce740168,
  0x1b01c021c08045550010cc803a3b43d800680806c8f002758800a0b07e400200f646c00180803dc9057d348042081542b002000808a0c45d40238080004f039594802c0806ebf000704804c4a9034000253115800760ae204000c080065507d5bc800c10a844000813baf40024080291100656c80960800377b14e68805205b194011008003351099dc827c04abf4000a459468002a0800161181c448030080489702c8d4801a39bbd000220802e3907caf4802a080143300a668806e08007570296448076095fa2d00003081a0080ade70007f08166868284030208001cd160fc080c0063f40000413c758003c130d40000208eef6d000014803c080144d05ba548028080010f079af4801e6d0f3801e808004ff002c1881720920dc000e4e04b800ba080112d016acc807c080b4430055bc801204279800127739c4002008038c9000f8c8012,
  0x8007bb06cb10800c096a3a100001880242acb10002a0801c33003b4c800808085cd01196c803c080032b00b43481c601f54802b215155403860803a27055798802408008bf01a1d080040802f0900085880420e7a2c002008079d9002bc480100806fcb0007ec8032656320002e080295d041a9c802c096db4003c0819213000124802a0800a57056ea080221a8464001a0802ec30007a880580801ff301012880145f1c5000340800d2d01eca8804a08eda3d00004c800aba2040012601d55c01b2080001f08d53080660803e0500bc14809008064030044cc807c131b1400bc5552e4000a080040914c3a083e06129e000a015d620000c619d28001a0ca724002a080015d8c1f80802808098c9000450800c08040df0141d880180809c6500625880660a161c00123ed0180038083f57d0000388018080af7500636880640804937000b1082ca0b252400081b162400b4,
  0x80421903c524804e08003594cac5080700807a0f002e50806c08007d30259c8809e080fbc500017c82320800d85079c08809808044a100969880541286e0000668af4400300801e2501355c806a080020b2a43e080020800b6f003124801c0800295a8c51c809008000350800191055a4d005c08001852ea71c802e080006b08001bb054e71003607232402ba244c9001b608016090026d4805408061550006ac8046081319500261080120800b2300306c806cd4d384001e03e5f800d4247e70012008015290034d0803c080070900c8c880460800053080022d0a57bd009e080011b08001850324d1001606c2dc0014080017b0163b480940801183027654802a080016107ff80802028d3c0000a0810975000984800c08004192be7bc8038197044007608013bb009f18800ca28fa000d22eb60c001202abb800367e70ec002408145df0021548006161f28004e035e5c003e2aec00004c0807b3b010608802a08020e30006fc8012,
  0x4209d00016886ecc002a063e1000020806e8100124c802e081762d0000f08012080d06f0001148066080004705dc0080a808d21001102014d003fc684098004609c2ac003c0801b3701b3b480185cf154003c0582cc004208006a331a4488002b66a7c001c0801cb7005b2c8036db69c00054080061f042e5881a008127c9000a1880904d3f380004040ad0006e0800c2501b37c8010a7ddec0006080177b0b536880500afd125000008813c08014b101ec30802c024b480028080016f0ea918801e080079f2ed5a4804401a2cc00a80800287023b7c822e042778007c05bc800020080014b1069c0807c769c98009c0693f0018e3577ac003403b2bc00120800acf002bc88030080049d0df728800c0f18f0006203a96c004e08170e70000d0810608006d90af3d4815c08082b50001bc824e08023b105b3f0803c1ef2180006,
  0x81b205000188800602c2b4000443da6c00561656f8002a318c4c01d464c04c0360080094d0120a480d25e1dc801ce0cd5bc001cc9deb4000c0cc84c0006080e2cd000870802a055d1c007e0800e4b003420801e048e34006002601c007e0802ff9026d1880da01ac440010032acc000e08027d1024d188010084a66f000048808a080524500063c80bc34fef4001802e454001c0506dc001e81484800020808e150019e48082080742d00bbe0806808007c3a961b080e20849bb9000204802408075b901179c801e0800779d037e880a408364fd00008082080276900006085f30f00003c80260812d190003b8804c080475103b2808122080096b00f86c81f208018370978c880d22fd9bc012c0724e400341438ec00123f1d1000f6097fec002004b06401fe0803229037d48802208001eb031374803008061b5007a34801a,
  0x16a160002a08035e7000b7c806e080010f080013903bab100160800137084f8480ba08008bd09093080740801f75001148806c1936f0002e5a4974002a08000178b4ca08050698480001608007510118bc8024080092b0032ac802c08002810800833007e8d0058080185503530480140802923014fb4808eb649c0000216873c0114184e1c007637efa801ec0800d3f6f0f90800ec55894002806249c00563d4a28001c27cd80003e08000b3619e648012080baaf000ee080dc0801ab100a098802c09845d300001080100e7e70000e080177b00ac7c803408ff4c005608000c501dd808054032f68001e0807e9100aabc805a29ff08004022e978022802d7f8015c08011f5026ee0805c208528000c958db000e408121800040c7a40005a038a3c005008ca51f00002c8076080a6510001808024034ea8012e080060d1857a48018789d040012,
  0x5200f40022209490002a0840f2d00003c8002080666100699880780803067002ac8805808009ef8b5fd88014041050001e08020fb0b5504800a080009d351d808018080312108b9b0803c0801d39008a78808a08002e700abb48006084f9c30002e880a210d394001e080004f23f3e880720284f4002c08002b31412b48010080005908006d903c0fd0006aaa0f00048080007f08001c90a65c1003009696000660aff4400a829f0f400120800209008b20800e095404300001c805803492c0032087baa9000050800404eee8009c0800a8b1266f0803e083187d00019c85e208009fd005db08016ceccdc006608d738001a080001108000d33d2845400a08026650db9f0806673772400e4080a30100b4e4806008130d900087c80440807f6d000efc802a0802a25002d8080a001a64000120801237092214810a01d2780004492c00002a08048ef0016a480922486c8000a08026f5007314806e0800347009808801c,
  0x80826f000f6080720820593000f0c801e0507c000600800cf1014400808a080881f01053c82ba080017b016a0880707496e800502c67e800e220bb0c006e080026b0a2808800a08009e3009a5c81320f4260012008033470038a080560846b6b000134802e0801271001548803208005db07e65c807e1704f800161af04c00140210dc00301404ec003006811c004c067e2401bc08002650800425009c3d00c20a1e70500001080840209380072039eec007c0801619012ef4812098727c005a382638002c148ea000fa0806217011c9482762e1e80001a7f7ac4000409d6c1b00000c815001f2840078080074b008c64800208001b7105fb080460a3a1c001a080058141f93080240879613000058801802c27800240850773000110819008000e5080017502e231003008006a300795080f2080c85700605c803007d764007e4d0a50051662177c0108,
  0x124260005a08001bb52e39c801e08001611538d0805a0a896c02000a807c022c080158f0433ec819401e5cc005208021e90028388176167e54001608000613ce88080aa08079f3013c54804019491c0026080094f564a60804e0c1d5401083368e4012a08002ef32dae0801a1e8d4c003c0806e950002fc806a73f2600006080071f0358a4801e0899aeb000078806e082492b0007e4803412fb3400120807efb00861080300800acf31fb30802a080243d003e1c810e0800b89567de0801e080064120504482000800fbb0055c481c8330e0c01f006324c005608002c508002e700a7f9006408011ef4329c08062080c99d0081d48052080130d07b8b88048717798003c08000bf08002330b7691002a0c9ad4006e01fb2000d0080013301b900801a3d6484001e106250001803b9600006116324002a0804643006400809429eea8013a11cf8c010c0858dfb00003c8036,
  0x800be110447880c850e318001208000fb0111ac80220aac10004208145e7000a148054080028d0441cc8032081736f0001c08006080353300157c8058028a340084080031303366c800208001b100cfb8800639bf2c0006033020000a27aee4005608038570150e0808210db1400080800607003a648142b86848001e0800167539364800e1596100042080037300b66c80484cc5c4000608093e50002b0802868eec000360801bbf0010bc802a0801f9d004980803c045d38042e080233300065c806a08010c104a448806e09b65f300001481da0383480022080058101752c802a1837b0006e03de1400228abc10011c106ec8000a0802a9702112c807408020ff00086c803601c130007e080123102f3a4802e08006df0082c8804e02400c0048a2bebc00980c316c006a0802923000f4880020d0c3c000c13177c004601aac00030,
  0x1ec8c00341210740096080026b08003cb01ba0900680800f4d017ff88018108c88003c080335f0185e0800a7e4c74007e08dab0002c08043570007e8803408000ad014cd0803cc7e6d8001808016450041e8826c080253d000e9080e276230c00f807c064004c0a5a9ad00000c800e08000977f8908801608000c10800119066a45006e08110c500226080de71bcfc02260800e7501cff8806e080393d0030c4810c0803ffd000834811a0800137080018d063cf1001a01a5dc000444f4b40056082ff230000f8809008035e70039b8802a0279140004080095900b814808408019c70069b4800808068ed0135dc80280800a1f050184803e08026830031d8801c0801fa50027f080780803f3b0048c080cc08006070800823003ac9067808010690e11f880020900745000014802a08000ef035da0806008002e31d9620801808137b90020f0800c24d0780024080015b043df0803c02f0a8008a0800e7d1b8c2c8042758b000012644cfc000a,
  0x807ebb003704801208a56d30000288084082146f0001d080ca080bc4100020480f60800859020df08234da63e8018e020da4044a080187f013498805a0800b99096cbc808a0800e3b0738b080bea85eec00322767100040080015102edd080480800623080073700372100126e031c00060803dcf008cd0803e4fa9d400821120b000140801e17028d4880040800551512580800e8aa3e4001e082ae6b000058800a0ca8e400600806bbf0186fc807401ca8400340754140024080867d0001d480383ecf3c0012d7eaf8000a0800407039894806c0801349119964812008002d702403c8618200fc4000e08009f7079850803a08039a70018248026080136700b4b0800a080028dcb7714807a0ae088008aca0b4c001608002230cb0e8807227066c006216ab00008492df2800780808ac1000658800604991c001208024bb00107880040800f5300f810806208000714c84848030,
  0x800269080037303338d000c080250700adfc804648073800d40803f670004d0828001d7f00224080648d016aa8805253b29c008c01fa3c00100800a57073a1c805608007097922e080a0c53e20013e0800821c454a480743ab02c002a08009550024b8801c10014d5000f90803c080bf870015d8804208011ef289674801a311140000c6507b8002408044db008da0802424791800ee066f0c0050080a40f00430c802e08004253f81c0832a08000f1080016702559d038a6aed3800380800fbb027998809008910f10000f8802403a48000180800355006670801203a57c0096081589f001100801c08018372838188078080007130f318814035f31800900800293052b588028086c1990001f880385ec6a8001c08068d1004440804808981a90000f0800e03a36400100801ab10336e4801808003a904c4f4801ebbb3a800180803f5f01e858800e08265fd0000d480d003deb4000e080015d0800239023c010012,
  0x30673400362a52f0000c09fa880084080913d003d70808e081816700051c820c1cfa4402b81f3d0c01e60948e0000a0806faf000474800801b34c0046082c3a500009080b00678d0000a08008cb0241748018080b1b9002de4802a080098f38e7588090087d38000e077c9c003401d40c003c08002230338c48032080095f36f808800a0800d8115fcfc8014080078b002d14800c01d21c00160671b800920800a1f00bfa4800a17124000200f4a80008a0802cad0136b480ac0801613001a4c8548844a8c0004084add300015c800601c53000560801b6500134c800ccd9dd400420800dd5004238804c143e50007241ff7c005008024cd0100e480060800f29008800800408209800681cd4b800600800b2d0a7608822264127c00584fed8c007e08039eb027558803c08001d307500080d8081a10700009080421354d40008,
  0x8041ab00544880240800fa10c9ea0805a02702401380636e401322456e8003e08017b906fdc480c6026d70003608005d50177bc810020640c00600981cc001a0802821005ff0800a06723c00a20800337d57e78803e654df4006008026290a3994801c080079f498fe48092762d4000580b3bb0001ed102d4004808000e50800949012a8d00141fe5a4004c0801229000dd4802006bbc400b2080001d22dee08020080024b03c860800608043ed000fc48090029f9c00a806be04054008072fd000b14823e0223980042080291106210c80f0080061f00bc04803008014a1003f9c80307f470c000e08008c300b648807608ad5c00f0080035507dc34800c0800943001f8c80140800a8100154c801237a068001c08000ad02df00802c1020680024080146f1a0ea0809408000df0800139041f89003e23b324000408192b300024c804242603000022490c40048,
  0x80e16d0004748054080700f00366c804208002a137345880f20814a010009d48016b31288003876dc4800300801c3d020f1880420800fb500ddec804cb0bd64007a109d180034080e14f000330805a1206fc003818dcc400de080a65d0002b08034084047d000558805608005e77a49dc80ae08029230090808178080232900c990803e0807163004f3c8492a3a87000940802c39012b88800c080032904a4f0803808015f700b84080060832ecd00004c8046080a625005418805008059d1004118807c12351000021d46740016080016701bde0800608001612d2e8c801e127c3800540802173129b1081ce08023030278f480e4080ae05005a9c8038041b64002a08f278000c08002330b17708016080132701b4ec80920dcbe00016083cebd0002c480bc0800ec307aecc81f808005bf11f9d483420875f6b0000f880160800449240cfc808c02191c0046082166b000438806808017b30079a8801c1586100084,
  0x8005cf0118bc805408a845500009c804a0a9e10001e0803f5f002e1c80160801c81148758804e0800b512106b48026080001d217dc0801608061e10005348084116ea400ba08047050313f8812e1add9c00520800685062e9880d208064c90003b4803808e9cc004e0489980018080568300cce8802490a570002ea4bd9400aad057c000369f89d4007c741f9c017001f2ac0544081737d00036c80f279879000b21edefc002008a46c0016080010f024b408032080e0530003dc8058076d0400d23b503800a408012bf0220c0801e080033d14b9ac801e0801807000f988028080207d02b6f8800e8706c4002e08005110108008014080062306e4b8801c0818f5900012080122c9fac00480800acf22a94c80ec0803cd101379c809c0327ac0114484f0403ca08307670005a0812e270e9c00be081576d00085881100609580046d15aac0024,
  0x80010f02de90803447b248000e08043cf000484808808020e300072c805408012df00b88c809201b910005a7eae4400b4080504701011480460803c350150d880a4080031d005ce081f6081dd5b000b048444080031d0b1f5481c808000a70265a480540800f6b003a8c801a04b040001e08001eb00df64800c25ed4c005209f6d8001e09b8a0100000c80120acc38004e02649c001e080015d43fe30803219facc006610cca000840805d950007d8800c0826819000940807230b1bc003406b18400a408006d93f484480060808a6d001ae0804e0827c83000cac8082036900019a0805e450005548006080159103dc40801008000470875a080300264c0000e08001b7049a748028080033d09b64c800808001af15494c80ac0800a8109465c820404334403e0080280d004a74802a08020ff0059508058081a0a70001e080020549ec001c120354000208024af00152080840800d870046588046,
  0x8001c1bccdfc800e022438000a08034c9015aec808c083cb2d000044831008350fb0002c480140851ea70000d480640ab33c00ba9ae828003c053d6000360800137641db4803208008bf004630806a08003a103aeb4803c1d849400260807fed00c1288034079d700012087918700005480120800ceb7bed78807a08046d3014d7c8052080f2b100075080b008001df00d070802a358a14024c080b31d00503c8016080468b0005e880560841d3700018480401780bc00aa080041903af1881ce0664ac040208020110ad7c8808a22a0bc00469f03d8004208079570003e48012021e100030080003d08000e93817b1003008000c7080017506b551001a0801a6b02225c8040600d8c00060268b0002414b8d8003284a01c001c0807195000234802c0822e19000364800a083283f000180800664d22c000c3c0e4c003002166c000c0807219003d2c802a23af3000487572000008,
  0x740044003408007371b9e94804e1626d800927bbedc004608009250118f8821e40e0d400fc100b0405e20857d51000100805e22ebac0012080002b08000616799e10008080b68300085080340800151080017b00e71900140bba80000c0571a80042080775d000bbc80647c286400480607d4000c080004708000df03356500029a3f7000a0080588d000f30803c0800f950020b88024080e70d00177080b60af2c40034080045d0071dc80360e7cf0002a0803f7d05489480483dfe6c00020333e80090080007f08000f11b7b59020a08019a90dc474803c08016af020d8c8168080011901000484da0c4aa8004c045480000e082313d001264807618cc480036054f0c00242a01d40026019b98005e080b33f007f8c801a4ccfa8003c01fff0007808141070027a0804cbf58a800080f47f8002e052e6c00600fa374008a08009f70019688012,
  0x4185c8001c01d22000b6080552b00c26c822e088a6e300003881360891a3900006c8038080cde7002bb4802a08051f5026db88004a4fd6000320800059080023307675d00d00800fbb075ccc8224bf593c011808022db017124808a0802063022ad0825a06a2ac001cc5b734005a08d94fb000030801a080283d0bb354806c043664004c01ddcc00fc0a04c4001e08000a77ecf48804a081742f001724801e0e4128003a68d30c00120cc6f0000e2acd9c004e323038000c22e56000d808001d31e63b080e4080161b003a5881620801e0b043514801208002392722c08018080041902dc10800430154801ee281d14003408047830014ac82f605978801a2080009562055c80620800a61001570802e08008ef0719ac80ec080058f0bd59c80160b90d00032030cc4001c0809cfd00dc14801e711768004408059ed00fd10802808129730000c0802089e400002a,
  0x862ae50000a481bc080005305ba9c8042080025708004b10090b9003443fad00018249d8000563c36ec005e04c698004231cb6c004e08088f3000c188054080085d00b790810a0802a1300895c8048415b04007008002c5080033b01212d00120800b11043b4880960b89d400504af95c0034080048b00e97c80080391fc003408001e744a3b4805c08fc0b500002c8012080ca5b000ee0803008019a3013c40805408007db03ffc880580803637010788800808116510016a880221865ac001e08002590079c8801207ba2c013e080041b04e138805a3846cc021ec4b71804f202f3d40006080017f0c17a8801c03a4a0003e982cac0036083a1cf00009880040827719000f90803e0819e91001d8480101a8d1c00120800a9701e8d08006080189b0008f4801e08001e708002e701def900060814d530014dc803008005d57356e4801811859c000620cb80003665bcd4001210000250fa9b0802c,
  0x80035b0059a0806c049e78018e0789c4010c01d4e4006e080fed700015880481366b8003c080329f0733708028080039708007cd0050a1009808002c503c670800a18f3fc014a080788300022880020e283400240814add0003d4802808004430796bc800c08006f7059b74801408027b9005c0c804208007093fcbc8801e01b2540106080007f155220805c0801efd000bf88046082d60d00032480422c3ce8001a03b684016e14b7980066081f82500049485320802b8d005aa8815008003f108006df0039490006810e1c001e022d1000140425d8002808025130019388050080644300ff98803008014a1001c78801c08496310003c0801808002930bc970802c08046a9001708802a081fa03000bcc80700800ad97576bc806601f548000e4249fc000433ba9c0038276cac00fc05e6dc008408000bf1b791c80123e5300004008064c7018480809e1d3c8c027c066f5c021c,
  0x4086c000c085f4d7000084809c0802a5500e4cc80020800fd345047080040800e1d015288808a0800b5d12e9dc80120c99f0004a08002d70e1374801c083e9e90000e481340801b0501282c803a01d5f800840803c53018600802c0800c61001c58808808454d5000078800c08024d7005e8084340808551003ba8800c080acd900280080462e011c0012080f60d003db0800208002cf007c9c805e13c2f0004e0b11bc0098080014b0d5f1483ee5a5d48001e03f69c0008804c1400100800cf100174c8056647d5000160800bf5008544802008ae0850000c480a80800419019a0c800a08005152c5e0080080347b0002a0b7adc00e2080ac090032b88498080050b05fe68805408005cb00ba00800c1af1a800083aa01800520801a7b104fdc80a415535c001808018df03788c8016080363b018510803e080833300cd7c800a0800edb00270080326899b4004e080238f015e008034caaa1800fc,
  0x800301080059300eac1001a080ecd70003ac8064084a78500029480300ac464010a21fc70005408c638004808012fd03c6688096080029302114c8016081a2c90002408012b75bec0014080df0900184c80e40e3ac4009608135af00158080280800a3d58413080140801e4904cb38838a3f982c00281494cc005a080266904bf908038166e8000c60804b3b001ba4802a08005290069a0801619374c00247aad2c007e080b1bf00015080380805e0d0008c0840809f65d3000010800a0803d7901bffc803008a96c002a0801cb70edf78800c080406d0010b0801263af4400600bf8d40006433920000608003cb7c2edc80480377ac010a0800d3d004b70802a08025bd09428c808202302800181818a800240801273056d60806e080029500c3dc80280801f9101a34c81343a2e4403060802c770056c080b44f523800de1244140072080107b00b8a8818608992b70000bc8034,
  0x8001d302b204804659c6e800440805db9002690805208012230033848042080277700a488801e0803901001284806e026c5000ac023b9800506be53800c408028f7005c70813aa5d4cc01200800989003d54805e08050c90015c080d858557002a6080093517241c803e646658003008001c1009ed8801008004e100a518808c0801e171a0c30831cb4b2980044080006dc37010803608011a1000f2c8016074f28002608355f300031480524b625800680806803000808809a0800377827a3c803c0edb1c0080024004000c0b4d9c002a048b80050a08e64c00d608015b5057540801ebac1bc002a01d5b0005008000c113add0804808027a702dd00803a080062f00639c83c2080f0e9000268800a99ba3c00627a3e10001c080a88f00022880140801bd70026b0801e08003a1b1bc0c80103269ac002408018b3089ea4800c080c82700795c8008573e740022,
  0x10db640046080004f03dba8803c67b060003e080094d02b1a4804c3aa1b400c229fee80138153568001e669e8400423963b8003a083532d000114801e0807e6b00e898807408003f5040040804c080189b051f1880129a116c00320823a2b0010a0813205410403700aa490300000c804e083f2f90000c0802a1c407c00360817ff9000480800c0800125073de8803e0aa62401aa08002c55eaed880b808091f30011b8807e080004f08001f304203d026408009e301a694801e08001eb2dade8800802a2f80024080c8ef0042108004025158003e089bee100006480040800edb0012b480680c15440016080005908000fb22a5390002776b2400460802f0b000af8806210366400b2126cf0039e197c5400e209cdb00048080021d255000806e5b079c003a5a20d001ac4b27f8000c20a1c0003c080f35b000c0880700820ec90000a880ec08000b308000f10360d10006,
  0x8025cf0017c080481daa3000480800551220a20800a0800fb50013d4808c08013070172c480043217740002ac67c8001202b9ac004c3a6f1400301a922c016e080023908002d702f3d100180800295035c4080569c767c00060800b650e6218802209444c0002099d400072082e5bf00019c80a0175554001a04661800fc0c317003dc1a00b800a45e831000ba713c5c0078026e1c01e4082da9300009c806808052db000bfc80a08f1b34000208003df0800595005b91001608078dd0019ec804208003fb7ef780809608030d1077cc480ea0800bb7002280803c3661f8003254adcc001c0800823023604803e080e2d3000bb0806650d694004608010bb00112880f0c33be8003c080015b0566408380083466700014080eeaea02c0042080050304b8a0805608071db00215c804608095570009d8800e0806bff00040c801e080015108001cf00d67102c43881080012,
  0x8002e36cecdc801808004cd08005150086ad000c0800269015174800808018d101c114801c89529c000cb8e4d400241596b400241134cc00140c548c00060d3e50003c08051df0013d8808a5dcebc00d20803d79029980822208025ab0081f481e401a28c01c4080026b1e14b4845a081f6ed001188802408000fb00e790802c08008690023d8804c080132704bf0080021dfe3c004608007270091b08002022bec002808004a313c74c801a09e908000408009550019e0800e080664d009f7c8034080a81d006144800e0839847000040800408046450003d8800c0800985009060805408233290011b8801403e3b0007c083a48008447e9b001d6098f4e70000148018080094300a2dc80425513b00004080092500dfc880141d2840009a19b8f4008c080009508000c102c0bd018008039af0006bc80469af638017409870001500839a001e008013af00726081fe440f340032,
  0x804c0f000704801235d848004e080049301c7b480360806b110064c082ac0802a6b008df882fe21c9e4009c9434dc002a080023b0fc4208002080d5c100047c804c08001cf00b07c803e02f5e800240809f8f000400800c5710480022028f2c00149a6d740054080315d0010c4800c0800f0d0d159c800c089d99100004c801e08063c500c9e8803003518800a808032cf017d08806a0932f40074080010f3b428c801c143b8c000e65084800c4080a9eb0004e0801469cbd80004049bf0005a080051700383480840800e5d143f9480c60800a810015a8806208038990019b4807c0800713113f04800603d0e0001e08001910ec52c802053341c00c408012b905cd24808608065ad000f1081c80800df30f274084d26fc384003c0800115040c1480ce08629f50000388052080141b00201c80300801837082efc8042207c00001e04731c0008082f55b00028c803405ba940018,
  0x32b4000a008002cf00e880805044656001ba0c122404f40800089063d6c81d458a5240004086f27b00002480060465a8000c2f4bd00012080008304f40480de1b9f90002a0811c0f00117c802a080016f063b888062080273700677c808808039cd0020c4801a05c0600010080353b009600802008047dd001c40801c08007f7008c28800c0800d3f01afd0807a318604001ea4284000120801b3100211c800c0968b5100001c803a08006a1941430806e0801b8300112c805808011050114cc8036560d480036080425b05111481385bfdc402de08016f902c50082260853d40018021f24022a075730002a0800c895d43ac801ca651140008137a04002808151cd000654803e0811c170027688064139e0000d802211000e00d37500006024454002e9c4ba8003201f38400764b8ce8005c84d52000041606c80056,
  0x80113900c78c802008025f90021ec801e13c948004c53025000bc0807bf10015c881620465a401e608edb9f0000588124080006d0675c081b008002a103cf6081740804fa5000378807408014a101b53080040818af70022c8805642967c003c081eeef000104800c080157f001a448006080fb7d000bc0809a1b29c400060800025231000802a5b451401920801ab9000a68801203c6cc005056a464000c0809413000cec8012bae848000a1ee1b4004a0804a8703242080ae2c2934014e0678d80044222fe000a24adeb4004e48238000c00d6d0005b660bacc001208057e5009870801e0a065c000803fc64009408000e3052b54800e13a9e0005808000c708d270803208122b3000794802a0815ba500014880660802eeb000afc80640800bc310af64800e08052ff006f0880060e0414000a0624780018081396f000a98801ead5074003e,
  0x905fc1000030802a0801f9701898480208c1424000a08faaad000048802402b1a0000208010af3671e480044067ac00420800139011c1080b4080045517fa48801208039bf00aa4c801a0805dd30004f0803a0800f6702d2dc803001f20c005006ecbc00b808001511047fc81260800095bdd8608702080161b08f60480060800b15377d90800e0800a1f3ec62c802e01c2a800aa080546102a1cc8006080d535005d288030bee208003a0800065080007f991e0d006206bea0001608d75c003c3f74c4000806da2c0096080030108abc08018080254b03efb080420816a77000b6c802a03f728003c4dc740000c0800469019be8808411e8a0001208001af08002a50148b5008208010f149c24880b60801d4b079124802805e7c400080233240034797cf4001a080017b080033d038771000a080038b08003a1006b1d003e08fc8001600800fad01434080060800f590b51948014191cd4000c1ffec40028,
  0x8007cd002028802c16159000100800f43152910803e23e394001c28e4140002080273507325880360805197000464801808010f10ee2d4803408000c17c6f14804408727400104ba614001808002930c18b480323b6ae8005e081313b000144801e7a5f20017c82df7801b604efac003c0800d8b01f34c86ba0814c8d00085080966d891c001008002f919b4bc800204c900005202c4e40006091fd3b0000308002319cb400183880340072027ba80034619770001808022a313a220800628a7e4001e0870b0d0000788050080015d0114b8802a0381a400460434e8001e115bb4002405f1e400742c2bf4003a08001a500ae488002b6159c003ab3a7800014080625300195880b40801a2d002630804c08014b10032e88066080154300201c803c080281b005c1c80480428ac008a080074b002850802a0800a39005fc48006,
  0x80283f0381548024080148d000f0c8006628b18001e1936d4000608000291c61a0800c153198032c080007108004270659b100ae6c9cdc014208007610276f0808caba298000c3e5e20000608003c713fafc81122cf7f00066083989900008480320c10000024022fd8001c04158000200806ceb001f40801c6e79a8003e6999d4003a0808fc90004688042080052701356c80140800821b55164806a08021490016f8814406cb70015cc5b93807148ca930001a08018eb06e21c802a080025116bf0880100885a8001402c6200024082e75d0000e8804e29bfcc004208023950020c8800a0805b1f0064a4809808010a545ec14800c08b55c0012415118009408001510e325080560804d8100295c800a075ed0001a080110b47246c80225b7088002c081b4cd000f40805e0802b9704296c800208093010002008060080016f65f5408012b82244000a,
  0x8002c508cc60801e0801951013bc4806c0da32c0018080440900064c80241cd0cc0022080061f014fd0804e084669d00039c801222be100048080044300cfc080420cd25400180800f4f5ad80c80440ab19400764875780020082e97b000208827a0801d4101652481040813931002ca48178095b8c02840803605000cac803a08019b5009f30801a5eb52c003408009f702ed4c806e080085f015248802201dc3400f009d17c01be0803f41010dd8800a083408d0000b4808a264f90003c08030d70005e880600800ffd0032b8800e0802ed30036a4801e227da0000c080b0cf000fc8805808191b90014b8802c267b000274022d5800da083a9070004f4804808001bb03910c80e40803e29002b4c80903238c4001c04b1a4003e081b905000368811a08008f503e174803608006650b4148807008085fd00061880660853d2500006c805003b32c001c0801915015c0c83a46a145c0028,
  0x80b3cb0006b0800408005cb017ad8800208012af028b04801e3ba178002835fb38001404ca90002808017a5293a608008087e32f0000b08034080f1070043f88086053c2c000408002f5077a3c80242b8ef4001a067778001c03d260002c0e2b38004c080001d08a450805a080e72f00045c802a021c78002a080129701065c80b003aedc006a1dc0a002123b992c01808eeee402581a85040252970418010e08026c9002e3c806c08004b11f273c800a080f635001c20800c1642380002d343bc008208003df0c66c0801a3102a40046080098f08e800800c0800a97650898804e081077d0016bc8014080158f1a67c4807c8fd9cc001808000a701e63c802050dcdc0076081cded00009080cc080003d08001a36bbd89000c08543b30001208030080017506894080c6080112700f65483b601c40800ae0c627cd00000480100834dad00038480685eedc4004e,
  0x80092b04717c80b2080028100f618801e0802921002cc480200802231006d54801602fa90001407eb4800220800d130c8b14803c08022bd002d248036080037386ebc080060233f4008c3f9e740082080e2190002e880184987f8002a2ccdcc02ea08001f379f04080a802a7d00004116f28000c428df000ba09feac002a0e4198001e080e1ad001f1480620824785000de8817a0487fc004c1a982c007e1eb40000960821c310007bc8018c48534010a0800fad29f95080040b59680038113398001608003e54ac67c80120800c5f1efd988008d65cc80040065a4800260800cbb027fc4801c0860cbf000084805418384c005602b36000420802681000c5c809a0813d1d00256880a4080011b02eb2083341ec9a803082a245802f8080913d0001f880140803ebf037610807c055608005004aa98003a28a8d4004a,
  0x83c58f000130806408001cf00e4a8801208002f901917c803e1ccf88004e082d0c03ea0af17802aa08485f900005480120800a21011a008048958a70000686c0f4002c08122ad0007c4802e12b790028408205ff0000f880b809e25ed000018803808000a308000bf02eaf90060080427d0033b88034a273e0001408156910000e8804e0203b40048081d3650019ac80241e916c0016087eb4d00007880a208007c909608480e603f518008808001df080036d00ea49002a080043f0be9ec82760800827b9bc98803642f1ec000808599990000ec8024950edc0004080127100afec802608000ef1c62e0801e080970d00053c804e1b62080022092eff9000024812e192818034e08026dd0454ac823408002e3059fa480125a2a40003c08271800340800eb101656080966db27c00261d86d80048040798004008005115fb72880787995a8003c04a430004a0800ab51b622c81e0,
  0x9bece7000014801208007cd0097f0802a08039cd00768481060803e29002f1083900804d51000bd0837e08298f300027c801a074ba0006c0d2bd800580801cf3000f788026518d04004208114dd002608803c1c41b0001c06ebc8007e0807d7700aac480240802273021d14801a0244a000280819063001590808408016130367f8801a080398b008c54803472728400720800a93101c58801a0810c3d004c7c8016041298006e080090501195c80c60800e1d0d444080460800a6720439c80320810bb3003c5080541f47380064297f6001400800d850d9a6082ac08020a10008c8839c0487900024083940300014880164ad6fc000208004fd09e3988070080029505b038801806fa3800a202c2a4006c0dcee4000e92dad00012080321505af6480520802903005e688002025654007238ea2000820b7c9c003c08017c903759c803616ca2800124c15bc0002,
  0x800277013098801e0804adb00039c800206cfc80046c998dc002c61be74003408006fd1bef7c800e0808ab500df90800408000c50844f880d408007cf141e0080ac0803f6500ca688032101da400ee47e2a80018080159b01828880380b04c80022235854001a080016f011ad0800a0bbbfc01f80b7b04023a0855751000228843e08002dd0326f48018080245f08b98c801426e9b400300800a751773a4801c0800cc701dde4803e0803d97000610806c080033b029e78805a3703340018081c4a70003bc802408084f1003d0480160800359008c40805a3707c40002080034700afe880303e1ad8004e08279f100006480f00800773003dcc801808099410003dc801e08007db00d240803052d4a000100800151089040805c08000ad066e18800c853b500010c0fbd0009c08005d10eee1880185809680056080275f00fbe480fa08009f500b2f880e4080074b54ca80800839fdf0001e,
  0x802581003fc0803c0800185017e088044107ec0001e626f54009ab01570000208094e7000f2c8040080003d080006b09318d00b40d64c4001e080038b045e888020816de800340c9c0000560464b400fc0bd86c04d20800a6103fa68803608068ff0002f4800c080004f6348cc802c08802d500001c801c0801145002afc8080080025903cf64802a08023450f7a9080940862ac100007880aa08016132a3974801c0800cbb009564801a0b783800180804dd7000748800408002696bc7f0801208002cf01395c8014037e4c0016080551b000498801404b650004613311c002a0802fed00d770808608062d70007fc80540802047001d6c802eb557e000420dc85400e00492a4008408143630000dc80d608052eb0012d8833208000a70514c483ea0800f590f73d0800a09300c004e0303c0002acb4f84001226a018003e0539b4001005ace4001e0800593981750800c,
  0x1aa02000300829ef30004c081fe10e2140214080281f00b0c480060802bf3000ff0808c021d1800b208018df0048fc803e6524f8001601fefc019ac4c91802da080152501542c80ba042cf0000c6e3e0800c805070800163f420c000208000a708001370196a9001257616c001c08215cb0000b480440810f690003a4804008017410145ec8026088bdff0000c88004180000b080007f3e4001006c0806b23010b48804e080017f3f636c801408001fd00f53c803c163384001ed8f31000760805d4101cbe4802c7212ec0034080214901d3dc801208011ef0ed720802008693c70001a0803a221b8c00c80800b2d00d51c81001306a40020087e74021c080013701dc2c82280800287045c94846216a270003c01e0580004029af0007808004cd16a6a08036080094d0ad52c8060038a24005a08756e90000c0800c08006df04b438802c0800be1001ed080100baf900078,
  0x800d132bce54803c05ab94002608ef4cd0000388006031864002a08005f30fae3880160800df322fa3480aa08007db005ea884c060db1804dc080247f005110803028145000180802185001880806008001510161c080040801ae30fff1880780806341000678801474e4e000282bd7300030211b30001210b0e40020571d3c000a2fc058002a02becc002408012b315a734804e1dcdc0002c9f2c180006d16fec002a08052270022d8805808013450049f88018080047f080064900334900260c182c00a808014e7053ca480246fc2fc003a0804255000cf0802408497fb00004881b8080142101ff7881c20a629404da0803259000be080b208139d5000114807a0801169003b38803c08001b705393080d019e3f0000634ca640008080d48d00025480280793a400209f745c002e01bcd8003c582870001225428c00241f263c0032,
  0x2014f8000e38579c0018235894006a0803d9d00ca988008080021d0d3468801c48a26000120800137080061700d195002c16c9dc00420804b49040b2080340800cb90b97a8800208029e3010de48066099218000a0f5934002c041354005408001f7801a04804808018d70024ec809c0e8b3400a2404128003001ce5800280803d210008e88002080028d080032b00727d00101a871c00660802e7f0511088008081d6f9000148800a081070b00488480542a5ed4000c0800b29001aac80060801b2f00778880360811827002a0c806e08001eb08002a50589f102d4089f45d000018850c6a71b0008a13e8b400e80803bff0102fc802049400c00103c4f8c001a2ce498003a080085f018714801a0802da1003050803408bbe0b0000788066481e3c0038088791d0000948016545c40000c080006b6924788012080582d0031ec80200add9400780809c9d001484801e5369680016,
  0x2ab640002c24b458027c080a913001850816008015b500ad7080ae080cd5b0065c482d67a44c8003c0800095080018d01bf3100309f4fb000924f7d14000621cfa0003c0801a2d008228807601c65c001a05e5c80054c52a20006a08000df0a8c6c810208387790001388050db47d8006c0800c2f19dc5080120800053080060d03274d000a17fa780056089eac00b81279440014080010f01a74480de081a1f100020882320853c650002ac828a08b72e7000020804e090940500001480580a110c00540802e6f0009fc803e21c13000120892ecf0000bc806cbe489400181e99bc00f41bd2b400380800fb3022004802802adec000e0801f49012b0080360802f0b03415480340807a050003e480303d2cfc005c1848ac0184080075703b724802a1294c800240800239106170803608010690465fc8216080100f113aa8804a03bad405460800e8f09ce088058,
  0x2c368801340803cb500ab40803c0804505007508819830af28048c080076d005980802a0800dcd001ab48010080080fbc2c44801808059e9003dd4805408008710023f4803608226810000a880600cd5180006080017f068514801a0bc048001c08005993e991080240804963008988805a08002590fd53c800e08194950000b880420800b47005e0c800608001852178e8802a06743c00b4080035b13b7ac81360800955b076c0813208c0f4038a08023e3001b7883140800acf00c5e0800c08031c702430880180801ca305f6488016122a3c007808072f5000b04803e08001cf01cf4080100800ffb1aac6080181177500044ace6f8000a0801273064f8c804820a3fc00080801369077d94803c0800eb1003cdc801208021fb007e38805e080c63500015c8012133698003c7380c0007a25b4ac00120801981003fe8808a01a62400ac23dda4002a08000650427f88020080a5a3005998809608000f1020284805e,
  0x8027c500c09480300800035044e3c803c03cd040018086441b000194801e0800611002a38807e211654000c048d3c002808034bb00936c806c02049c000e10fee0002404bdd8003c0800ce3235d608010131ac000440829497000688802a8d4bac000a037dd0011699f89c00100800fb30017f480a423e7440288080006d079d9c800a2ee7f8002a0381b40008080075557e9b48018024ddc001e024a58002e08024a11138d480120816d77000d08802c4e4cd0001c0800aa922f21880a8bf1fd800ec080358d005890821c216d88007208624a10001b4826e02e608000e028f04001002fe2c00480198e400080af1cc0084082e11500068c8028081987100059480020800f4d00152080240c9838004008015050212b8801e03cf9c014a029778005408004d51d36a080c0080011b0736e0801808013af0642f080e4,
  0x8144ad0000f0800c080060d09b68880c00800fe900f04880420806b87000294805008e158900001480041cea140008080b6c003c0dca74006a145b3000240801c4b0012a8806c0801073000db0809e0cb00c00c008eb7c00d008024bb000834812608000434be1a880b4080046900d6e0803618288c003e080869901169880665fc0740118080f2bd0002c4832ad5cb2800620625340084081fa2d0002b48012171e48002a11edb400b412199401a20800abd0314e8802c080cd3d0061a080280906529000030803879072000220928fb100000c80084dc1f4001017040c001e449a9000140955b80024081fed10001c08046083ffdd00044480300a7d68700000c813494ff84002a52133800ac0561c000e40808a85008fb880060800ac10256bc80500800ab500725c80640809aeb00108c816e09564af00001881f8081682b00178883f60321b40008,
  0x8096fd00045c800c08004691f2da4803008001b70174fc801a08007794d0a9880780800eb1004228802280ecbc002c11df4c00061f6ca0006001a96000822b6d34006e4408c000060804a870089bc8096081e4d9000e38801292ba0c001e08164ed0003288088080125300dc6880ba080352d0012fc804e080675b019cc8807409928ab000020804008004fd01bae080c2081a3d10014fc8006070750002806c9c00014696ff800cc08b580015c22a6c80442080727f000a8c804a08002f9080044500e7710012031c3c00280806a2b00723c800809b80c00120f0728008e4df184001e020c10004e0800191969bc4803e080555101af1880b808002ef56bde88018176b38008c08032ad0021a0806015b360019818de5000480eb6a0000608016cf000c1c80401c9b3c00240800d2d015e6480840800dff00150c805003067c002e0978949000018800c,
  0x807c310053f0800a0800b650041ac801e1d4e4000180803a2b05de70806808008055fb3c080780801afb002770806a80940c00e60ad7b0004213e59c0046080064d00cd208060080044914a1e0805a7843bc00121a3b68000c4186b000620800815001eac808281250800a208012bf001d4c813a02b79001bc0344d8036601bb14018c080391d00095c804c080003d069b048008080110b0121948022451f9800c608000ad01aa5480020805243000ce8801c90bbe0002a0822a270004448038845e3c000c0802c81009c2c804001f53c00060804b6d000708801208003d7009f0c802408003df097b54804e071010000608032cf006264801e0375d8002adc1cac0014085631700017c800c080baaf000464800a1d4000001e1ffa6400200c92391000004812608018d9037b5882020dedbc015c08063430096b48414080016f04005c80085c28140010,
  0x800c9d0506f4800e06eed00022191e2c00180801993000c0c804e08002594f84e0801e084a16d00003c80260d406800be0801a6b002f0480cc08045ad01ad8481b60804e0b0074b8801402bcf0000428cd88001a08004eb05918c803008002b30059448070082e44d00012c81260800359150f4881c2d2501c002608052bb000cb8809c08045bb01e2e083040800c618ce12880121095240002080467b0028f0801e082e60f00008c800411184c000e080393d000970800a703ee4001a67dd580006051a0400940819bb9000da48098026ad4001811480c00060801dd7029108803a0abe04007414eb7c01c811326c00ca0800cf10271f8802a080030557162c801808005570ead5c8084080011b6cff0c812e080a7fb002840803405eba800149529d0005808000138b9b0080260d9bd4004608000ad080071f019ed90152080077304f30482463cd9a80220080022d086b088014,
  0x80abaf000b60807e336704000a7567b0012c080041b011fb883903a1e98015c04d8e0030c11950800060806a7b01cf8c80a4046054002a0847c7d000460802a0fab1c000a08746b300004880749c599000521c875c00140669a4000c8e6d84000a3b6cb80024080281f08d87080541e9ac8002608046d3016c4c801e08001a54e34a08018065bf0003008266450006d0800608032630061fc8022080662900048080084a353000cc0810f61000808819008227e30005e8814019979801f2095d5c058e08efc05000038802e0805d670026ac805008001991d43a48022980b38001a08018ad0fa8ac80180803edb001d6c80040a372cf00000c805c0800e714c1bac80160f3738005a057744001a0800167aeee408004080cb9f001c388060080b1790001c8803c081d873000480801809267000620800359198d54802208005db0471d8805408001fd061920802a,
  0x800277ce59508026181ed4002808011d105106c802a0800065879ba0803e4baebc0052080d06f00060082a20800a991c450c8052080011923c05881b208610ed00005c83c0022a5400240807ed3012a34805e02e29000440800095035d38802e19e444000c2bf584001e08002a10542b8800c0802a6500a4a0800c080004707aec8801e970c2c00ba0800c890b416880e408000df0f26108020137db0001202516c000c0a0b04000c0805e7301379c8030080151f0015a480040300b4000608008cb00b8388048087e580056905084021ca582040538081619f00077481b2786700000620da340006088889b000028802808003a9005b6880124f8984005a080ebb10002408032080055d0073348006080269b00c250807e6a714c001201a290000408000f13c8118800c08003d7003d508030071790004808001e7bc2560801495e3e80010112e48005c,
  0x27c2200048080308500077081e00810a75000290800a080028d009a8c80a808530c90001a4802a27a248000c0801d69090f0080440800b6f0c0ae883f00264080016081eaf30007ec80300804aed003d2c802a365568003e08008dd0a0dbc80b8085dd6f00018c801a0800175929768803c028e2000421afcd40004107acc001a080045d003b6080220801b6b00450c8072044c58005608000b508003c703c18500220806c59005658802425680000720f3dd4002a08005cf27d00881b64fa634014608017b9123550802208dabc002c12cf7c0016080366b002928801406dd6000b8080074501da308038b146000024080060705ddb880342a1fb004ca0891d7700002c80100b7d74008c08005f30413ec801203f1a000160ac194004e0800da317a8e880120800a97001dc480f0021da40098080062b0054d48066080116f1ac008805a08008210078c480220805c0b0013e08048,
  0x801e0700a548805408071f500ba30800202d8fc008e08289af000090800c08007eb74f178800608000df080015115822d009608008290dd9a0809eaa3dc400340802c0f07c3bc808c072c04001801d5ac004e081780d0006888082080050b00402c80e4080240b00819c800c04f5b4005a080b61b001200801e08001c9015dd480080805dd3009ac480180803a6d00457c801c0808f2d0029c48420055b0c02ee02c4f0005c6442b80016080026b0114fc806602d18000083a2850003c08001df380c78802a05b01c006c0801999038eac802e31f110002c080080f862808800c0800f0d0379008060080015b066940800c2e26b800120803d9701b83c803c083003700017c80480b6114001c0813f490000b480b4080023b2a36548086080232f005c90807e1662dc00287b4cec00680809ac700c0ac80be080358f01b0d8808c08003370048e081c8080292303d310805a03460c001808020c50140848006,
  0x7b5e8003e08019ab08c7a4802808000e528902c80f208058b5001c88808a2504b4003a03e1c0001e66a8b4001208001cd009c60803e131b5400040ac0140008080107900bfbc801e08406bd00017080be080f02f00017481fa080017b05dfe0810839cc5001d811fbe0004208007cfb01fe48026050ad0000c0808fef00872880580801223004788803e04eafc014a13c92800de08064f70033c48082080132717cb98802644aa0c0052090a7fd00001880ba06e8ec00422f307000322d320c010c080a649000714801202ed100002023264001208025ab000938807c08001c104fd10800e08003b976ff3c802a05f6e0004605742c00660368b8002a08008a505d6cc80540800abd00eeec82ae080001d1c1d7081c20db4e4015c087262f00004c80b408688db0000bc824608004c70fdd0080100800239038d60802094a62000287409d0000c,
  0x80013708001c103198100cc03aba80116080629b00053c82b6462db00294c9181800ae080636700035480b45177340014080332500c4dc801e0800d0f0130008078505570001609cd7400200948edd000034801608027b90ad7a88026080139f0170ec808404b8bc005a08005fb007a508010080619100cb7080120800df3056a848002100ec8001c0362d0000e080021d08002e30559550030082834001c08049d3035ba4832476fd94002a080001d122760801a08233c300017c80121af4f8007e028f4c00fa08027b3000b58801a03118c000c0800dc90018d4802e9c3030006e0801fff001d1480240801a3500112482160802fcf000e2080ca0802a8900d7dc80720836f7d00013880d8107fe8005c043480001c239448009097a0280042a5f8ac006c080045597571480020822f800a0c84d0800a4080085179b040819e08216f500052481000816997001adc8006,
  0x8666000c40800f2909aed8806e08188290009a481c203f41803c608010c13de0a4800408021b51327a4802c06f7dc003a090b2800500802ea5000a2880a8134158003408000a308001eb03a5c10048080146b09b490805a08005778d477c80da080013d12b1288172080707500d9bc8078080160703fe1c809003e39400140801d9f002fec8064080028d0c98f4801a0800805003430801c326a4800380800e5d08d1788012080015d1188dc802e036228001e0569c400360800b477552e0801e08b2ed900002480e68085c8025e02a2a4006a081c0e1001a8881b296de7400ea04ccd0001c0e73d80018083454f000408810a22561401bc0800c8300436480fa041bc8001208074e7005cdc808c03babc001c08001cd0670d4807a083f4330005c080be08024f7008874801e08025970a7da8809208a6f7b0000ac80060f36280022080d0e7002ebc809c0977f400aa0800ce5008b588004,
  0x3ce93000180359e0006c0800c310ed4b8811a08008e90077b480f0080011b0276ec813c2eb87c01e253e058009408007374b37b0800e0801efd02d88c802e02ae28003602b65c00780d4de4000808000ef0800199010d25001c080009703090c802409d6ec00f6082629f000b408030d4cee0006e0801d090060148006208ef8000a10d67c00a80800239080f64803808667400a00adff4007208003b999330081161fed84025c0ba27c000e0822717000200805a08010390034dc8046786240004a08b834001e08001eb00d910802408013eb000e08805206903c00d2032460003208004c70b07ac80180828eef0005cc8028081a1d10003e4816e08000ad014820800c0814bd3000408801409df60019608aeeff000024809c0805213009174800e0800281080032b02a6a100a02850600014b781b8005e080069d01d2ec8014080658f00353c80300800883026674802a,
  0x800c5f00145880180fa878003c737ac0003c138ac80068080031d010688801208006470096648036080d565000fe880120a084c00c416f9ec01580717a4047e0800df3001a7082a6084a24300003c80bc0c21235000004803c08025130191bc809006938c0048311cd4000a08036b9009e1080722ba3c4000209717d5000028803698de5400280802285012564801208018710ed5e880500801a89006908803408000e328044080543803580074c3259000d008009070045908296080075700a55c80960a9378004c0b9460010e92519400680dc9e400460800107b6407882ee080151f2717c4806c08044ab01e9b480140809a250004cc80060801a0301f94080420800b15001f9c8082080006d08000c715271900620811c03002d74803a0800185080085300bb8100540809ebd00a998801808009553d0038804a01da44006a080023936fb40801a05e5dc00240800823076f84820208161210000c08158,
  0x2db38003c087f53d000020804c0700980300320aa8002a0a7b14018c6e957400440869740010254cdc016806125402ea08004430b0770802a08044c900c9c480420808b09004b088022085986f00015c800808309890002bc80720800fe90290c080641a6ad800080804f19002438802a0801e1706c25c800608055390002a88018c20a6800305e04f8000a51d64400080801aff0057bc80043ab864002c0b8f0400600800ed5006b14803a080081501adc080fc0801709002b0880ce9c8f9c000408015b50a9c5c816e080159b02c35883180491b800140800e1723315080060802f7d00774480ac080f7bb000ec4800208be58004808046df00ccc8808a23d0f4037208001b7036500803c41d3c8002e08530a100003c804808030fb002334801e01a6a0002608c7bc00040800d4f18cf84805008030b9000a24801c08338690000e48002082f59f0004308064,
  0x3285c000c0bc8ec000802b1ec00820221a0005c05d83801d20800095080033708adbd00c2081d9510004c0811a093960700001c804c0801525012624800c9dbbac004ea17840000c0271980056080076d92333c809022f6ac016e01cd80000608029650cb7f480240360ec001c0fe5a400603419ac00ce080526d00048880220c12cc001a447be0007c17dbb800ea04523402f401bcb4033e081fe4f001030805827e1c0008a053b74002a61d8c8001e0800d6904e684803213c43800b4080087100223080c6067fac00aea3c088006c08001b10c45b08034098808006808005ad0b1988802e0804d27001d0480383c7b5c00180802aeb000ac480120802987000928800c080139f04946080300835983000340803a08018fd0198fc800208011270106b8801208e60c004631f21800545ced70002c,
  0x80091d008df8803a024354008a08011c313470080200b7040004e1bff44000426e674007e18786001580567100102080019100db04827608029c3005680809c084683700041881e60800b2daad464822c9613ec00124cf20000542144280006082711300020480140801aa71b545c800ccf225400220800f5b3361088074a98620001c08009256363a880f60800259080035901b415010208001b108002a1017f29008a0c06fc000c41d75c02b8080227500c714803e6b3e60000c086b9ff0001588042028964000c13cbbc0016080007f0da1c08002027fd4005a09d509900000880be4f335c004a08020ed00aa38802a8fe6fc004803259c001204849000700522f0009e3cd1240040082963300024c83e40837f0d0000b4802008000713cfc8c8024080084100b99c800647fed8003c03f680009c19cbe8008408a791b000040803a,
  0x800a8b03f688800c0816565000160801c080024b0260e881160800241965edc80cac9b8c8000c08012233b3790803029a63000180800fef45e580804408100150014f880d8087b595000068811a0d195c02ca01f780010c0802f8100dd28806c68ca90000e0dd2dc0004080e83d001944800e08074150005b0808847bd40026c04b0b8001e05f27c000a081b9fb0002b880020d1f74009a77b1a0003c08010f3014da8801a1127a4003a08010730543c080060831b6b0007d480240c894c003e2792300136083d5d9000534805c0827f25000b5c852208001af190918807c34a07000c8080357700260080760b142c001e167178008408071330008d0807a0801091001ce4809a0800241032808800203fa84000a3716d0005a05b644006e05000000300801b730011e080be080010f0151ec80681fd23c0016083e0f50000488006080d60300099c804a,
  0x5f9c4003c0804d1b0004ec8012081c26d000d80805a2ba5ec0006080011b0800167074c410074080c005001ec88238ccdae8007e08004cd00dadc80e0069b4400a608008cb032d608056080010d3a0a0c803a08013af078840825a1442cc01620e86b8000a089868300009c800808047830004fc80460800067080018d029d1900020269d4007608018a7005c28801e08016b5234f6c806c0800cb300387c801e0804c150099488080080f72d0037a8802a3a4e7c020a232a9000943e42e8002a08001150ce76c809808003df097994802e02479800e403ac20000208002f500abf480042738c4004a04550004060800ffb2e11248006bb0fc800261e58c400521e8898001401f8500006db0ca40028085a7e50000b480680813aad0001ac800a0434d0004a067244007c08008bf013b5480bc4453f40126080005306014081cc0d5d3800060211740032,
  0x802e390066e4803023772c00320802a650c7eb0800a089d0010000cc80546e730c001e078b8800c00802e1f000b28800e080085922a2b4804c19b024000e08004eb03be1880046df6200026031d6c0028080316101a61c817442dc44008018a31c006408014e70f3da48054095058300000c800e080348b0170b0806008123dd00245080285c3040001e020a0c005425b27c003e080098f0177a080b205061c01281f8d4c00760800043080021d07f5c1003c080e0f30005e8808a38061c0012025bf0004802d78002d80801319008330837e1705cc002a03c08000940800f47046cc8802adbe7cc001808001cf01e8f480380801a0300c524800408055270032ac80920800ce36604e88012025e9400240800ddb0071a4800a0802443008628801408022670171708028080232f04884080d4cb8d3800341f39b000142f849800700bf0880006,
  0x815d13001e18802615fa5400664602b0001c0720d8002604bbb40004095a840098080a10f0043548076080050377ce388024080067f00bca0802a0800e9b05f514804e080062f0e58f080cc08004d508008dd002fb904b00858459000108815c08086e9001a4082ac0943f800080affc2d000008805a13ff3c0006a8c238002810b708004a04641400060828ad5000a188010080028d08004a3007c09006e4c39c4000408002e700659480980800133080015d03cab50018c53cec000a0801bef01e3f0801493f2480060080048b48a8c88034080e5a50044a08014080085f02cb58805808075bb000f78800808146510000f8801608043c7008304805008b7cc005408073c10003648028380000364804cc144080f96d0008dc816a2e79f800cc020740033006e5a002be0772ac00ca08014750bab70801e08085fd00da4c80b007579c0018081f5cd00167c801e05763800100800679a48ff8805a,
  0x80019115995880a0080154307ae08806007429800180dae68005a0277d400920800d0100d340801209a67c000a02995800240804c7f003540801816ab500090368af0006e083c6fb0000ec80060800101080064100fab90010a0786800080800c4100eb58800c0800665004dc08018080f0bf002a70802208196f70006b4802403411c00021e2300004e02f1f4002a174ad0000a080015d1033bc803e0801ca5009e80811801bbd002220c5f7c005608072d7001b208658080013d08001b702fa91002008011470052d08022a4bbe40030080025105396480440800955036844802a0800101072d10800644b85c00540800fa71499a4800a3ac428001e080150b173ae480080818dcd000ab480823f2c58000c080025f038c40802008044bd000680806008001a508003cb021341002a08016bd002b54800c08204eb0000c4800611b3b8001203ef5c000a0850611000030803225ff0c0022,
  0x80183b001a94802601db78002a080a75700043c803a0800b65010c208030080e90b001140800e03d76c0088081008d0019448014080247f0048dc800a0240a800503efae800660800be900169480160800101abbdc080f8080023300b810804009f39000360542c4002404d994013ab7e4c800ac10509004fa7039b4001087b00400300e858400ce182b40004c0b38f8010e23571c008608046d3000580801c0801ae30042a880260845a670000dc803007967c002a080042d0b1698815c08000e31011b080400800f2507bb70802415052800060800cf709b0048032080004f046a9880128589f40012ac4f9000341b4698006008003c7044dd880020815997000ba4801208737c3000040802a0801d3f003e4480182dcc34000a2247a8002c2220700042536c5c001c0386dc00ce14c228020208063ef00054c8656,
  0x7d7c24009039441c00242cbe2400a201ae20006034d7600018080079f1887308020065c900060080001f100008311e271005a064fb40022080d3430008b8800e080357b05c28480100bace4003c45d80c0078c04f14015e0800e4b001198802407495000a004ab5000fe080387d003cec807e2c39680028080c4d300061883d40803bc3008020819e02a2e4004e028eb8001c080078b113370802a08006a10188c4807a080093504926880061f43d40072993878001c6787e0002a0a911c300000c80181cfddc002a080001d08000ad47a2e9003e08737400ac08030d70009fc801e0800dd50c88f88056080f485000604803c0803235016184803a0803eb905472080b00dfe400028084db0005608030ef03cbcc801e0800209734e4880d008004a9030d98811402334002880811f6f001e30803c0820b4f000a0882b49536f002c4057358000a,
  0x8261110000a88014032890004c49afb800020800c5b093b0c803a48f0600050080a829000580818a089919100005482ea070dd80006084b9c00060890800036080026b0129d480b808012fd001dac8036082c76b0001f880261352a400a2082dc730000688088253818000cb77c80001406d3580016080121d00cd4480a808049e70007bc80681eddb401da191b48003467d4f00048080004f080015b265c21002a08012530038c480560802329050e6081da0838a070004b480ae083da5d000170802808005db05ac008042080083f0c4efc8006080004345c9f0805a70c68c01e0080006503cf3c8278080d65d0001b480600800b9b0025cc801010a1840042100000b080007f667999001408000b524bf80803417935800420800955001b8480d808028130d437c80140359240180045c5c009a08059db000a38803208009a300245c80700820a950008f4805a08003c700a11080088c0080003a,
  0x80739f0006cc8014080022304e50c824608097cd007e88800c01f160008808005cb016710801e08054eb02a24c808053344c00360801c990ba868817e081c8e900017480060230a000860804fff004c4c8018117b84000a99e610001e02976c00021beef00052080127300375cc0f6071c40047601cf3400e40805fcf00aad480be08ef50001e0800b15001d34802047677400220241b000240802773008b3880800942080046080125f00141c8006a1433000680800035080008304cbe1002a080aec5003944802202584800062284a4000834e49400ae080158f0e95d0801008333bb000270807e01b90c00c21427300036080f50b001714800a03c6f00032082e30f00025481240814c6300096c83a8080b8670004ec800208003df2a5110800a080013d00c21c805608bdc8900007080180801cf30a3400801c08006a102f7d88054467e200026b44db400be,
  0x6b5d40062081d7bb00104880c4080013d02ee60807e1acd3c003c080483d006e7c838a08bc6c5000078818608056f3006edc80660800241287b8081a60800af301538c806c0972bc01ce082791f0005c080300801db7026ba080060b294c0006080059fb21f088036080e1890045048004c9512400060a1aa80066080156b0132cc8002c008d800348b7910003008017771f3d70803008005b33d01d0800803664000b45439e803b224bcdc002c02131402b64d1bd0015e0b97d470000048016044f28000648c27c0008530fb4000408149e9001d9480440800bb7001cac801e90e020002802ad50002a080268f0019d480563104b000e2080074b113d3c8036080348100396080380533b000060d4ddc00160a48980042080b39300135c80a4157c54006c097bcb50000148480080cfc500223480460800d870b5728802a08003476ab6248024,
  0x5644800140803215002960807e08098090048d483ea0802bcd011cb08040080bd1d00051080bc0801e07056818801608063f501fddc8072044808001408002f902dce08006081eff1000fac80300bee940006080243d0028d8807002a91800782d7c38005c65d0a0007e080cca70004dc80520801df50594c080c0080022d0156c0800c10d68800620acb74002e0800a3906766880b4044e2002de0804627009a0c849e0889e800100dd568000c8afb700024080040f159f18804801e1680012168324000604b4f8003cc66930000edb2224003ca4e8dc00220780180026080009705c29c8022100001dca4268800608006fd0d3b6c800e080d4e70018e08058075630001208000b508001e705f67d003008095e300171c806809088c004e1327c000581c1730003808006790023e0804c083bf8004a037f6c00100804c990003848054,
  0xbea5b900000480900431bc0070031e54001a08000e5017390802203bc34001a081417d0002a8800a0805c0b00ec7c800c0251dc0020080020b1af7a480600800cb3004484800c2c013400308e01d400403b768400e408004e1c7fdac8006080b0cb000240800c080035b0431e88062083baaf0000f48018081627d0000c48208080134900615c81c8080de7700123c8068080153d002fec8046045eb800080801319060d8880a207108c004cb9b38c01e208040a9014ed882b014323801743438c0000e0817fcb0004fc8006557be8000a08004a300d05c801408009fd0f73dc80120295e8000408003476cfbd0801a062dec0048d486f40022080179f028218801a08000fb00f9c480340800f4d0033848050028214002e080132d0d7fd083620c80740090021c04003635edc000583e00d00018541ce000361aa3fc0032083a5b30000d08004,
  0x397780024048530005e080448300036c802c08033eb00d3ac8016073050004e1ecf2400020807d030016d0801e0802da10067848030304c0c000408000d3080019902451d007e080003d049bf080029f1dd400280800af10bed3480a408008e900f11c80100800da313be4c8072080022d29ca30801a0fbcfc00ae08008c30698e08060336b200066a01dac009408005c9046a64826087c58c048a080017f28e1c88030c87bb800aa029c9c002e0b9b3800720800bc30048cc800c03eae4008c1e53d4004002516400300809ba100e1e480e69db038001c03ce1000c008001c10653d0802a0243e40014d1da2400240f240400360b6560000602b91c00040801993000a2c8026080002f1b6a00806a046b840086026e600006081e4c100124c800a08000e508001610c2401004208017bf0cf444852e081172f0005a0808a1fd9c40014,
  0x9293f0009c08097b1009a88806c080543b009aa080be3cdc2c018808000671a5edc800c1e28c400340802eb700e364801404ee7400400807a2d013b548014080014b00e174807e0a409800d2d67f2400d60428b8003c023c40000e0809a61009d64803a0811fe3000ff0817608471dd000044838e01b04800566b696c000a08002bd0c67c8802a080187700d13480560802e2503e618805203b754001ed2ecb80048657708001208d905700003c8068081534d00239c80d62a1848000c08000130cb340805c080822500b138802408018c10da6c0800a0d9b9c002c0803b53033364800c7224ec00120a206800125b3c54000c080b64700340c812a0800827004d588096046d3401980800b4700203484740a0b6c700000c829403defc00141f46e4003401f11c00200840d4b00004c80160439200038033310001e2786d400ae,
  0x806f6100b3ac80065d3d38002a0804a8f00e0048078831714002a080958100603080b4080293f000d38807e0881f110000b4800e34ebb000100a7a30003cb2153800fc080156b0a20008008cd97900012080172300739c803458274400306cb8a400380830c83000194847a0800b156794e0800a0870efd00003c801e078690005a0804bd901a7fc806c08002392f89d480143fb324000a54cfd800d4080247f0588e0804e14872c001e55cf18007c08b46f500003080c808000e505d3808046357ffc006008000ef080012502ce45004a29ba20001008035990022808054080f8e7000138805a35a8c4001a08010fd0114b08016080015d0115bc80140800c8901b6d48094080072703d65c80066426d8002c080161318c4308552080025f02eacc81cc0809a4f0001a4801e08009430039a88018375738009008061390100f880480800dc90075a88084080015b0c7f508006098214001a,
  0x8003fd104820809608029e900074482de080079f01c838816c0c3ea0002001afe00048080201d0333d082bc93f9d8005a5d88140048022d4c0008080242900279480b208238330001e080aa08106bd001004813e08001370290b08018712f60001e1cd45c001202120000400801537000d8080080802c2f0107b0815c080733d01164880b4081034f0043d0800c01cfb8003001f9780046b300c400ae0316b0000e08176f50003c48010,
]

theorem S0 : RSFrame.seg 52065256000000 52065256997524 0x410400000110500114000114100000414410014410104104414004510004514004114510504514404104510000404404110510104100014110510500114400010110100414414114410004510414104510100414004004500504410410114410504514004010500104514010100104504110415115401540415551110514544504144115451544514011104550504055454015140044510445114514414544515114541515115115155515555511515555554145555155154545515545555141555544555145554110445554055155155501545555514554144515511145540515555555555555504515555504545555115554155554145455455514514554555455510554515554555145515515555555555555551555555154555555555555555545555515555555555555555514555555551555155555155555555555555555555155555554554555555555555555545555555505555555555555455555515555555155555555514555155555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065255991808 0x0 D0 7621 = true := by decide +kernel

theorem F : RSFrame.finOK 52065256000000 52065257000000 52065256997524 0x410400000110500114000114100000414410014410104104414004510004514004114510504514404104510000404404110510104100014110510500114400010110100414414114410004510414104510100414004004500504410410114410504514004010500104514010100104504110415115401540415551110514544504144115451544514011104550504055454015140044510445114514414544515114541515115115155515555511515555554145555155154545515545555141555544555145554110445554055155155501545555514554144515511145540515555555555555504515555504545555115554155554145455455514514554555455510554515554555145515515555555555555551555555154555555555555555545555515555555555555555514555555551555155555155555555555555555555155555554554555555555555555545555555505555555555555455555515555555155555555514555155555545515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065256 * 1000000 ≤ n → n < 52065257 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065256000000 52065255991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065256 <= b) (hhi : b < 52065257) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065256 52065257 RSData.cov b hb hlo hhi
