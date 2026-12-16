-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999838
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:35.781577+00:00
-- url     : https://prove2.me/submissions/4b8d52b8-435a-45bf-b069-796e4f670b38

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999838. Every even n in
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
  0x8099c7001c5480040450e400ce0802db3078ce080a008001b700b46081380800083251610810e080095f00a8fc8026095e880022088fb690000e480020800a3d00ca0080466d49ac005a1c74c0000e081be7b001dcc806a08005bf00297080262b330400de083283f000068800408011453e76c0807e04311c016208007bb007200843a60825400040b100c000e0803259000f888018162428002a07fce400123f364000522c66dc001408001cd03c704800a0800b5d002ca08042080023305fc94802c0ab21400720802d710010a08006159c7400965d8878002802215800500e0008004018e05800380804fcf000dd8801802f9780048032668004e02e8dc000a19be58003c08002093970208014080266f0896d8800c23aaa0001808000c50bd050801847fd80005408004e13828c8802e2c8e24001e0293401624,
  0x82bf4b00023c809a144b70000608006bb00e2ec8342250e00015e15a45c00060810a7b0001a8800603e1d4001c092c38b00000c800608000a313807880720868f030000cc800208002e3105e008016080031d793914802a850380004201bd8c022810772402bea63e90001808000e997ad0080b608002a108005810085fd001e135ad8000c1826c0001e08105f1000814800a0804f9100b850805c5c855800180827f3b0001288048098dc8002a486a3c00840c9fd400460808c5d0012f0805608002d70051a48012080add500044081260cd39c024a075a20007a08007bba0490c801c0a2dd4000608058ff009b58801ad74a9c006c0801d3900265480100803e11000d1480320800a9f018158805a0800277005f5c802208026c9000660805008001a500ab80808408b89a3000028846001ab080032031a9c000c08320b30002ec80520a795800240800a6700c5d08026,
  0x8001b7080040f00f0fd001e081a885001e48804853d6a800143fa7500028024cc0002c04a258000a0e9c94004a080c42d004340801608000b508003b303537d004a080007f029b00807c083c08b00004880240815e210006c080ae0800a3117f76c80200840c3700017c805e39b478002c1539d0000a08026dd03687c802a051d380066059d3c01a620c7500082b8dff4015203407803ae02ecdc009a080044f0078a881d018bf08002408155dd000430800408026830143b88062070f1c00400800b57835fbc805a27f09000baba7854000c0ba24c000c0be6bc000827416c002e08002c50157e0802a0804c330004ec80202af0a400060801e3d0115c0808208005db003eac80361c4070002a1ace2c00b0080abaf00035c800a0800e5d0025f882c0080169301c1688132080064d1059648034060c6c021e08001b701060080060ae6140018,
  0x8133cd0000c080b003baa000288e9a7000540b97d800bc01b8f0005208316a300071481200801b8300666c80120805383013a5880d208010c90012b48596028918009c72262000a83ccbf0015a3266dc0042080006d3c1188800e0806a370009a480160800923008d908030080014b02a81080cc7af3e8005008004a315ed58808263b9340032384950002e0a8fe4000c31644c00360801993002250801a22c4b400189840ec007601dca0003c6e8c68001a0801d99018a84804806917c06ba080309500e3b0802408011ef01328880720801df9001264804c2920ec003e0814099001450802a01d8fc009c06ce8400de0800ed5058138807620aa1400c8080b99900056c8016080003531d580801408025cd004b28800413d9700090080006d08002a108ea71000e08036af00163480102f031c001e08002b3010fc880061316dc0054,
  0x80429d00c72c80141183540052080c0b300102080380804c0d002cb080f00b1e9000762a56c40552803b80001208007c9009924805008149cf002264802e08175a30029a0806c322128001e064f74003e5df91000cc4e3598001e08d904003c267ae4000a051e100060836d90002c0802e01002578801610000130800025c3a015408a0417d8009c08001af00a02080aa02de44002e0803ee10491108014b70548001c28c890000601d70c004474a17c01200467e403f61104d003ba08003a11e082c8018d28164002e0802c9f050a9080060800c0b005f4c80560849f7b0000c8800408019fd00411080180801297046ce0805a08001e79d7c34805a080fb3f000288803e084e433000104800c0673ac004c0800dff03b6ac80360800a9900246080060801625037fd4802c080d7ad000cdc801602efb0004a080119b29071c8004212f7c005a,
  0x27dd800c41e80a000ec0a133800b20800ef9064b2480d8052b6c00240802b6d0a76348534080011509768c806608fa4ed00001880625b0f0c000c08032d100106c801208004d5bd3268802a0800f5b01bd24802208051f7002be0803212238c00280af314006e0801b91001b5080240802417012518801c0800bb70a55d0804e0632f400a425f144006408003fd026d9c8008d0916c0024032dec00a233c27800721defcc00aec6d22800ca08003ad214fbc80120800b15023c70801808d9d1d000060800c0800649461868804a080028d01d3cc800a08020c50044a08096041004050601f6d80036505f0c007008009a900648c8020529aec0066080153712335080180801acf013c60802208030590034ec8030080038f0589bc804e060120002a022efc00aa080011500d0e881600800da308bf088056080d0150055c480a00aa825700000c808c081700b0004dc8004,
  0x8002391bd5dc80f008005b341adac802a02f7b8000c1b8110032a038e9402b80f6bbc001208068ed0005988022034e6c00240823821000144804808000a3023e7480b4cebfbc0054449c94004e080015d076e60804e085242100003c80020430c0000608ef15b000044802859d90c001e0eabe8008408006850a37a0804408014bd002428801e0800c8319dadc802203e2980008080402100bd888084080794b010c00857008fe49700002081e4080f9b90051a8801a0801d7100ae14800a080175d001bf080080bab0000ca082babd00053480127601e8004203a884000e0bf998001c23b770004a2fa19c001e02632000a0428fa000061b8064000808019fd10a96c80161ecbe800c608002590a109480242ad05c0018950ba400060801867000d6880260802f5100183480fab72aa8001408067df0061a08052080051700f324804a,
  0x800ae795039080183b9440003c08000b5120158800a08017b3001d7c809e0800c5f00f66880220802ec30260dc801a0800301005780802808006df26ecb0802a1df7b4004e080170f007440804a247b2c003c0804f910063348006621f88006c080863f0066b080f01163b0002a0802f27000adc807c080017b8df98481a008025930292ac853a1503500024034c28000a080198102d8dc80241650e4000c0800bcb1ddd748008080004f080033d0e2f7d00040874cd1000054806e0f6ac0001e3d61cc006401b48c005001fe2c000403cc540192081df4d0017708068171520003a095e1d300000c8014d7668400104db3ec00381d8cb4003a05a480002604711c007243a83000a087ddd00030080077903ed3080320343cc006008016970027a480520806ddb0002588018045e8800145667d00022080a00d0011dc825a1b73a8001e,
  0x11da24000c02c71c001e3d7c800100080018d09df80800208d6c400e20800dc7706cf88176080160f001a3c80660ca700002e0801a21001dc4805405c46c00240821f7100021c801e0804625021f488264080007f0299d082940d3ea8002a697074000608038d7060c488014030700001808046c700b930807c07123800025df19c00120801f850bae9080661e3764006601d7c8017208013df04be7c81fa1d47c0001e08018eb02075c800a048f90002c0804997001508806008302db0002488016080006b080008945e0ad0192082a8db000558800c0c1230010425b718009c0800b470b1530801804d900000647813c000408006fd003dec8006080007f08000b39218a1008c2dcb980012080049d0742c4802a0812d1900217080fc11378800a6080037108005c900492d023401d67c03720800eb91f2e40804208000650691a4800c0800119080075100da1d00080732440012,
  0x80dbcd0073b4800a080134f055fc8800808002dd562a188028081b3b30001388006080366100cb648068021ff40034080cdbb004a4c830ec2739801421b9a5c018e7e099800480840ded0000988006acc574001e0804f81025850802810000134cfe00808a07da54002a094cc800120f912c00241c9ac40006080a6ab002ee08032080033b00d804820a0a95f1f0000088198080122b187ec8802808513490001688030080003d08004ff0675d9006620f5bc0066080017f080033500b7f10002069b140018080051116e50c8016035d90001e04ac7c00482c63f4000c072324003c086116900008480600800acf00c33c817608001850138e882f808006112972e880aa08005d50026448060080004314fbf4800a08000975ec1d0806605fd5400060521b8002a084776500012c801414209400ee08000b50feb80803202372c00ba08005775bec9880d6080930b004e6c817616ac30001e,
  0x84601f000114806801ce3403643746dc01ce08038b700255081320801faf000c9c80542c94b4005063b4d4002e080094900364880f60425ac012c0816ba1000234802c4a792c00b80801a3f00207c801a08235800060803cd1003a6480360800f67000f70800ab5062c0048080014b0c73bc802c48ba44001c08083cb000a7480200807105012154807808008f5004ab48036100022301a8a08040080832900ace08050084ac3f000040800c13fef8000608006df693214814a337408016201fb7c0022336900002c0801a690021c8803c08279d10000b083e40bcba800d808069710055a8801c08001f706918080780800101051cf0800608001cf008d3c804808005a700b9dc804a0e6ce000400800e35010620809c01d418000808090fd0049788070080094d0046688042080486b01b4a4805404793400a408ef0d7000034806a0fc39000da080292100075481ea080a5850001f88026,
  0x6fcc18014a0a67640006080003d06382880361ed914001e08bf25d0000308098080035f00b54080ee080100f15f9e4826608001f7080055100f5f902082384b800fc020f700018081afbf0002a08018028ad0000209c4c4003601f0c000063a8fd4007e04ee08000aa196f4002c08017b301d89c8010080914f0005648032081d5390006b88064664680007806f0900008081bb83000380800402c8680006bb7fdc000203c2f800360c2208f00000480cc08007130752a4869608000d344a6b881aa0803d1f003d04807808011810079cc80820800115174d5080180800101085140801e080009503fc84801e092b680038087c1e9000118805e0800b9b00a5848014084944001e127eb80022606cb4000610840800500840c1f000328807608001910c8d24800208046330007b8802e0800de50014dc802a0803b9b05830880020802987001bec80220211e0001e,
  0x802ec1003648801210d40c002008005fb00d0b48010080005308002bd032c4d00060805d190004c8802c08003fd0f8030801606bc4c00ae089dc03000018803c0801dd70138f08030dd28f00008080180705a0a080041c6e7800620f71240058060aa401f408003d7013ed4810e4d026000220806b5900500480424d35c8000c089dc00026080059301ae6480042795c4001810626c000e0a90a000420800047080007f1edb8d01920803d6f02028880040800e7d00f27080060802e7f00137480a810002b301c6bc808633d4f8000a0832a4007a08002a5229d80806c0dd858012408036310074a08012cf16d401108532f402ac1d0e64026e02a918013a98c14c013c01d40c00da0f0cb8001e08001df9936ac807099b1b400201f8cd4000609a290700002080280839ca90001508006d99b9c006e01eea8001eb12764009a,
  0x2c3994013208001f700c2a080c003372000080813391000790803c299af801440804efb013f70848a052cd400140802e370057dc8006080a86d000988803c080038b0c84b08018080d397007420803a1348bc00020800f29173ea88004080374f031e60803808239270002f08060594890001208022f702ae6c80460e12400084058f9800d2080031daefe34805a08000a30b946082f6d7cd4c000c10ee74001c029cc4002a08003df006bd08072112824001808001394d91fc80360c5f1000200809df1002870804608a0d95000024804208005fb003480803cad5bd8005a08199af0000b48008080023b08002dd00649d004208001c95137c0801e0cfa340088080008b080032b05634d0008080435702b9cc819c080081500ca448068b607d400d20804d590188788324076670000acbcea4000e104bc00052080033d080037300ab0d0024055adc00860abe619000008831e3a04fc000a,
  0xd6c4300018626e60014a08078e50088348370080041b0091d480360800a1fd36500801208002a5005c1c80480801ec100dca48006080018d0417c0803e080025100e90c801c0800239891e0480ec0438d400600800fb5002b34801c0801807033894804a0a1fe0b00000880161e19a40080080051500502c8012095551b00002880e8b87e38037a0807b4f00389c80280a59b4000808668c001216bcb0001608000e3080032902a6850012080214f006e4080aa073aec0054080481d0041e484c608299cf0000d8804208035330203dc8012bae070004264dacc005008003972688d4804e0805315009e9080240800abd00be18801008076330149588036065934000c0819777000dd4807208006a3a73880801e5c9e2c00088fc024002408b3b400ca0800ec30ef08881701e37a8004603b154007a0805f57013ee8801e0802753033644800c08dac65000044801c08000e5080025f0a1785001218a3380162,
  0x32a2a40006683318004259d1240018080163d0016c4801801db34003002937401c208039b30038e08346080169f00bed4800e719e58002408298490002f08016213dec001e03919800180565c80044058630000a5cd054002005a494001e0d8140025c0813801000c78806808039af0194f8800a2b74cc0020080130700196c801c01cd6400420ac0c80090084e28001a030554002408005778754ac82ec08020890008c48006080085f03f798802a752fc4004e08ded9d000018802c080cb53000220807e4cea5400044886ac008406411c007408008330020bc806c0ec9d40048080121f003fac80340800cb304b7d480ba0800a7b002118806e08055c90026cc835e08010fd016e90812e03f40400300800a7f0415dc800408018d1001a9480060de6c000c00800cc70033c08044080625f000e388046270f9c000e,
  0x800a3d04c170820c080ed1f00132880460a8db1300000c80aa08023630215d880d808527210001e880c6080ca39000cac801c083b71100003c80120800fa304a580801a0800025080003b17527500220801231001b18803808017f50027b8800a0ab400b00000c8042080006b238200803e3f4534009408007559e7d5c802a080016f080041900db19008008057c50063888034080051501a82080081a2ed00046080a3c700279c80840800a990363b480b0659d7c03f697db70001c702ee8000e08013ed0011cc803a6e30280006350b44041608000df0846d0802809ac20002408155d500016880660941dc00061e6b40005003fce0002808007f7090f9080c006c390000e97a1ac0006080148d051a18802a1af36c0046080bb3d0013c880560239bc0088082fe3f0008948042580db8001206501c00140807c6700737c815a080e0350027a882d63adbbc00bc0c11caf000004800402af3c0014,
  0x2efd5801860414e4003808054490003f480060db05000180806ffd007f008060080009721ac4080a00e9100008634ada400064816a8009c160f3000460685ec0002ceeba000480802ff9037bb080460825f07000144815e08031d5004dc882580800bcb006f5880a814e048014832ad980014086bcb3000050802236e2ec0018080017f01e204800c0800101021ffc80140800287005b04801c08004d500398480965a2658001e082f2c002c0326fc007626aa980008080276b00071880520802fab001e3c816a2ab9f00114080f36700513880e20800125080018d010e2501f24e80a0006008058f9000ea0805a062a3c0032080bc83000ae88024520d8000240800e9b0033b883f40800371043650800808002a104cf408028083da750000f080860812a51004124803c08006df134594809a08001510148c8803818f5780010082496b000f78805c4aac100070,
  0x9a9443000014800c055e5c00941456a4002a080e7fb00022880380225f800de0c7dbc0124080108742908484020a6260004808084f7000870803c080044f08004690054d900f045805800c6046e54016a0868609000028806408001bb0255308050080184d00d930803409a93800060800b1500192c802a0800209704a18804a4240fc003c080664701a954808a1c3958002a1d11e40040080095f0287ac818c0920dc002ccbf2e4002a080013909b2308018080073703934080280800409022ad08032080051b192b248036080036d04ab60809c0802141001f78804c080c3c70011d080620800773dc789c80be1172100110080107902c83082980810279004bc0828e08080a500b8bc806024f63c00860a3af8005ecdc554002005d02c00120800c9100ea68804c0802dc501ea2080180282f0000208008ef0b25ec801e034af000120801b2306e9bc8046080033742780081a4,
  0x1aa54016a08009a362c888810008041150011b8840208035990004a4808a0801d950016e0800c30e9e8000e08018b9000b448036080519700e9008102080024b00b0cc81200803c4f007aa48162080d549001b88801c086c4000122be03c0036a9c65000260a4a4c00220800097027ea0801a0800989b1c934800a08008db0172c88030080371b031938803e552db400523766c800060ec184005607bbe0009424edd8004e0276b4004e08000c1080041b02eec1004a5d38d40096081208300380080c402a88800021392dc003a24a20001800b1900005a5cc244015c47c8a40054080082905e854865c1ac68c00163e1498002c080281f00e23080349cd6c800a408005b308b000801211a53c0006502790000c01e6b8002808002a10fb568802c080e1b5000310806408017bf004428801e08004fd00cbf4808a08001eb008aa88026,
  0x8000e508b548800c02e3b0002c064e28000608fc09b000014801808326bf00076480100800089036b64800c08000bf0288e4800c08002dd09305480126da0e8010209e46c004a080a11b000310826a8071b4001c0812f4f001eb480720800d0f74550080080800a99002c9080120808f8d001ff4800a099048003c0cc240005008085b700a82080be0800617016c7480de0819d801280fd2f8045c08063f501ed6080420800d3d0190648004080473500dc5c801e080178d000a088072024f0c0018082604b0009cc800809120bb00001480120826ad3000070811a0800fa70a227480160800be90c6210803e0802077016424804e394e8801ec0803c4300040080460806a37014e2c807208003ad01a550807a01c03400043800003923014801a080026508e3a0801c08556010000d88098085826d0000c8805e08096d100036c802403b934008402a5ac000808002bd00c56c801c0803cd101c1dc8002080028105f1e0800a,
  0x80c29f001e2480ec08025d9000e7481f804b6ec0132080044f163550833c0818c6b0000b8808208000e30363848038080d6c300010c802e0827c83000078803c08001b710fef080660ce24400ce081568b000b9880ea0801fb50fff04801e0800e71259bb880120806e7500355c801224aed0003c5b7e8800a00881ca70000488018713e3800060814539000e048006081a8b7000090807808150f700018080062c79b401b205737001840360780528211c98000606609c007a08100fd004cb8804008001070150788132080004908000d3af4de5002a3e748000260800c410688e4807c2e2654001402ea9c001819a2640006579ff80028080012514335880bc080774b001c30803c08f4d15000038803c082790500056080420803d97051dfc80467f809000840af84800361c39bc006e07eec000f60800133028eec80d60803a4b01a9e8834408008bd01432080cc17e3580130,
  0x2fcdc00020dc5a000e8556470014c0804555000778809602107404f60818f3b0008a08006921594004e4fab68001a02aca4001208001a500a8e0803002a94000040c010800380803841000668809a03405c000808bdaa5000034805a0800287006af080300809395000370800a080019108f28c805408182350004d480305170ec007e0acc68000e0800b291b41748106363cf00036080268f00630c80720764a000442a43d80094080013708001f3099691003c08052970124c880b6080004f08814482509465fc02c6084f8890003e0802e2d7254007433a3b4002208067df00046880d808127df000a0880d208006df280bfc801a0808d290002308028398dc0005a08049e70008ac804408040f7006e9c8016080078d0048a8800808037a900d4488042080b14d00476c80100801915016b0c804e01ac5800140832e090001a0800a4d58e40074d0229c0064,
  0x3d31c0012080010fddd8f8803c0801a2312c140803008164a1001ee0817e0b7a5c014011533c00a808002f90800301005d95000616a498004e080059900608c80e46395fc01ae080015b157278800c0825baf00051080380800d81065bc0800608004c101a474801806e324002a080300d05b6d0800c5b2248000a081d0bd00054c80a8080046900452480500800bcf0013c480be236ec800180831e0d0003a88036080089f246b4c803808042c50032d4807c08000c5161db48150101a84013e5560f805840864ff3000110800a0802f110098c4803206d558000608239ef000104800a08006a3049ea8803255ddf400f4092c7c004408018370040dc801c080050900e0c480360853f69000060802c03ae9800367419ec001008040610080f4801408128cb000f4c803604ad98006a0295ec00203134cc001e086f313000028804008030910494888086080a289000844805e0804ecd00219082d6,
  0x5914ec0096080003d097590801e0804c9303eea4802a0623a000600800617002ca080360809b9300a674809808015c101f654800a1ab83001640803cd101b14880580802af1000c18800c0800025080017f0b2021003001efc0001a080637d0018dc802420cdbc0036061f1800100943680174080044f2405708300080084125035082be081d17700014480080800bb901237c8004026d0c006e1d0960004e0802e790006bc803c08008db01103c812c01cacc000a08011ab1471e080f0080007105b200805a0805aa1001614805c0860d030000a48018100001f5d00a48046080260f001848801a28168400540802ae3000584800c080006d02e7fc80300852cb10000348034080008305b98c802c07b4cc004208002ef0170c0805408041e700320880a80431c800160807f31000264802c081c35b000a4c800cd344ec00300b828fb000004801e09c3d0002e2369f400da0803ec500080080ca080074f007c448008,
  0xb1b74000a0dde20001a080139f000b54801c08003d1005214805a3ead80002a0864f930000b480ae080062f08d3f08072080109101cc44812208002ef008068818008024f7000a58818c92935000cc08006650023d880dc08000e91635c0800c752a18001a0800ed14121fc804ec0e9d800b83622f8002a0ddeec010e086cd5d0000d8802c0cbba000480800b5d0081108022080039700638480240800a57001f2c800c08108d900033c80981acc6c0022036648004a0807063000b84801c080065500ee5c80140777f4001c0804be3000a5c800c30e4cc00320804ea102887083900808f4b0002b082a09cdbb0007e7002c400040800abd66ea6c80420805c77016f0880180804b13001278800e04ae04005e0827fe30000608012080074b00cbac802c20fdc4003608055fd000338802860ffd8003c080122906c6908006134f94001208000b502a000800c06bf880006,
  0x86c1db000038800a0804253001764803c080521b0008dc800c02771400120800287275a0080500801ec10009e0812408016d310dc8882060808a4900019c80420b74d800520800269048ef4800c054234001a08004090057b880223a344c00ba080055d3578a0801e0a981f300000c801e0805539023508826c080013702a47081180809fe500882080e6080a421002a5c81180c56c40048403fbc010e06f3d8000e08184510000bc803c083381700004c8018080ccd100133480460800d130091988020029f68000a080010f080042d0131dd00260236d8003655c8bc004c5c99c400487b069c0026077c780046080519700098480c8081a62f00050c801826e6b401fc080118d0028148230080958900229c81da0dfe50016c58cd58004a0800db70557fc800c080399b005c1480720d0d980004059ee0002a0267fc003c082920f0009848018db765c001408000fb1704148024,
  0x805cd1002694801a08000e508002090465b1042a08978190000b48054587fc4002c6c10b4000608001390a14708046080383501533c803c08030df006c9c8036ae4380000e08411a70001b480120807589001cc08012522afc0060080260b005b948040284064003e080425b000be0801c3ae3a8000c020df00002080e6f300082c803408000959b3a3c803008000b5080027704263d003c103e240026496d80005837ec30046208021c100b25c8008080ddab0002cc805403296c011404335402b6080095550e5c0806608005c9697284805a08002e36341408086869f140052079770001e080631d025a1c8002080047f00349080d001df10000c08004930059288008080003d0800125ad08190052081123f0003cc80420803541001260800e080d8bf006adc802a081f9f70004d0801c2715d800260ad6ec0138080016721cb3c8384462754001608002cf9e73d8801a34ea0400184ae30c004e,
  0x48907c0018080421f0074e4800a523248002c8c54e00010080002b32c4c08008083487100011081fe08ac5c5000044809c0801517003b1482b8098102500001c803a03ef8800621636040028024cfc0224a09d8402a008029110b200c80360800ef9025ed0802802acc0009c08007b5059358800c055a70001e03d2240048080b3cb003144801e10bd68001808006410c3ee8800e0d549c0052906d08001e08495c10000548036b926b00006097d76700000c80060841425000438800e056dac001c03918c0048058b3c00060807af90084a8802601ab540028079b3c023008007134b8d94801e0856e0100007080460821649000984803e08002595ea6c8807c1095300056c8c29c00669ed45800ac080006704fbc0837e139f1400ec800cfc001c0801253088044802a0227a00006080030121ab9c806e2b1f38003a,
  0x31a9580024080187d000b40800e0335ec000a080015ba7f6d0806c08010910e79a880421f8a44009815aa2c006408000c7059b14822a0800b23166bc88022080412101f29c82a8080bee7004b94815adc79a000086e12900006d1aa7c00040801b730093548066086b009000030803208010f1001954802e0800175062250803608000bf1ac3948080057f14002a0800abd00a010822008000530909f08084080008b02bcc88036576d8c00060800c830165308014140398004618000111030ec808008016f903d384808408002410086ec801628c54800447e1300007c08021af003bb8804a02464c00cc080163300118481b0080a49b0003f4806a08017e90184988002a8c97c00165662f800d22e3dc4003608137c9000588804a0bf0655000004806a01da000084083cdfd00043881ec1f8ae0000608006df00360c805021f1fc00ba080079d0025008004b285e8003e,
  0x1b3cf0001eb98efc001e080df730001c8800e0800c6d00275c8042b13b38001608002650088a48030080227f0025d48066080061f05af00800e05609c00642f35bc0024080801d015edc802c037094007609d6500062080085f0982c480dc6bdec401e8264b9c0100080049300467480381f1e7c00280ac13400200800167080075701099d009606fe68043008246a90000d8800e0800bb9012194802e0800337019ec0809208037f3001aa48052281208001a05c79400ba09793a10000108060149290001677304c002008344c007c08039dd00c7d48006080988700d32080248bfa8800200818a310010a8801016cf980078080289f00c048803e05e45c005203c3a800028e00c4006ad982d0000e0801079000efc80100800b5d02423480a402b16c00786b11e4009408023a700063c82ae080aaab0028e880828148b40006,
  0x8004ff015ccc8048afbb4c00c21de370009608028bd0029148016272ce8012c08070cf002ee08032027484004e080eab3001f60807c080149f1908a8809e07024c00ac080036d02c8a48006043e78000e187a0c001608029110018c0800e0805e1b015dfc805ac973f0000a08001a50222b48086080011b0800283014f91022808320004e608055b100b53c8042080366102435080b20800851092a848006080649f01d1c080060808a0b000ef4806810a6b4001e2141680190080008907f90880380506980060080172701e7a8800a0800e8f01ac348062080013904b400802a0def440028080017580136c80b40800ffb3fc744807208016af008970803008006f12d2d90807e026bbc000c112efc00180803199040ecc80240fce7c00120dad0000860803079005d64822802a46c01ea08002ef005c7081dc0808eeb00228880f00802ab9007af88232c40d04008c59638c00a6,
  0x8001c19fe1a080280802135001410809234f6f4004c083b68f00006c80f60805e310026e880020800f17005fe48142087cf73000060811608000e51062bc8012878c500018064c6000100800fe911c4c0804e0ad2ec007a29d470001c0800607008e98803608297a30002f48438ad100c016ec9e34000aa1aceac0096080127d0877c080520800269b338148002082d4550003c8807e03556c00101ad2c40006080001f08000610e565100300803821000f90801a0800df3003004800616a530005808a8e65000060815ec205ac0118080109d00593481dc0804771000db4801c70626c001e080fe95000678801408009fd00aca08016087684001a0812413001900805810000ef19e8108084b26c68053c085c50f00005080123d1f2c00ca428da8000208005abaebeb4800a20b500002401ee58003886798800420c1a0c001208000d3017fe08028080a1c3002e508036,
  0x80605f000968801011b4e8003c080b821000180803c080dfa3005f88800e48c8740040081cde9000414803809afac035e4a0c4000201588000066080363108044c801c08009770593c4805a080739300028880445af8c0000408068590105d880263cf96400f608083e700338083c6080035b007afc804030263400060808f5300eb38805a271d040038081dd9b0000dc802a080d69d00427080300823b7b0005508004080029509e3e880180349c8003c0801c1301302080180c44100032665f8c000a0492d8008a0801d89004614803e0806f85001b2881840801a0520616081f2a1b3440128137f44001e08002770200b0801c2fddc8004e080005308000ad58355500320e5e980052081b121000a7480aa0bb60004cc084e2b300025880500802029002eb880120806d4f007b1c8028080105109d50c8014080d5b50002a48022430bd800124716fc002a1b5b5000c8,
  0x80028d0069cc8044080289700224c800a0380400002771b3c0010080112d0112d4807e3aea2001c8b9a87000200ef030004230313c00345caf6c00120813ddb0011408038082069b000a90800625fcc40054080411101297c80a6cc2130000e01c9840060585b740058080115f1612ec806e080f2db001148801090e50801460800eb900c7c48016080003d0800061236c1100920cb7b2900000485ca06c818000a0802b550071348012038520005010d48000060203740006080078d079b088054032cc000c44bdf9800624864ac001008047b10008dc803c08002b308005a70052a50054ae147c0006cf04f8004a08000c10652dc801808014e7026c84801e080052f0160e8801e0808cad007834805a0804553008f38815aa9152c00fc080f551002d3c817c080014b0172b48022031c500008080025f5852c080240803e650010a880840819883001090806c,
  0x267f7000103e02b0001408002a105fac8802a0ad894000c053a14001001b42c000c1643640008031c7c0016080a9070002b8802402e980001a3190f4007201acf8001809f137500000880305372a8004e7a0734007e086b4a3000040801e0d6904004c082588f00111c80a409a244500001c8144080368b005ee4803461551c001e06db7800aa02022401ea267690006c228d08010a08514250003bc809c091294000c0aa1740006074ae800160b9c9400840800c5b2ffbbc80b4091bc3f000024801a080156b00279880d62d9354009608164170002a08002080732100c524800408059f50005c48020080050b03affc80cc08341db00011c81e40800d3d00122480b6368738001cacbdb000aa08030550025f4804c071d24005a0803551048330801e3ee95c0018983694009c10000255dd95c8378,
  0x44b2c001808003c7080050b005b8d00f8081963d00026c80c0080a0f1001fc480461b304801b0080730301177885780800f17028c28804e08b2a5900005c80060994700060082b9690002508088080006d589f80804a174f4c001e0800fa105c23081320804e1d001b1c802802a8dc001e0800dcd0549c08012088f081000114805c080068329390c802801e8340008086a23700002c80600f592c0022083e67d000180803c4198c80020db9b38009a6b6a3c00244e0444002008082f9002b9c801c0800e4b014a3c807a0805c890011e080700807b01006f0080e008016bd000d4080d60800c89194dcc806608031610139f887dadbfd1400140802683014ad480220808243010938801e080023900bab4800e080175d05e5d0803019ea100012086133f0000ac80240806a0701588480061dfd58001e02adb40046080008b0d04d0803c0839ca3000078802c0800db7024b60803608055a900329c80340286a4000e,
  0x80187d00e690803601fa9c0010080446f0485f480680c01dc002e08012790032e8802002e6a800520af6ec00481429bc000e06296800220800b513ab39c80240800ad9b01f54802c0800a6114d51480960d42b80070080074500634880080801ee30662f8800c6627500010105090003208004ff0ed09480c608263e10004a0801008006b92859008014020c180012081574f002d2c801c080017f06462c800e9d56e0000a0800f070059f480680805491013acc80540803b7100088c801c0378fc0360bbd094011c6c4b8c038e0804a03006bb8800c080002f080035b08bdd1002c080102101f8f8803a05ccf4010a08019fd000b50800a0800b2900492c800e08001c901102080120970cc0036d1d65000c606d7bc0088080e68d005994800c11f094002c080016102c6d4801e073f8800ba0803821026494803008415cf000044801611e9c8005401d3a00036,
  0x802eb7027ee4803c08004a9004bac801c090a140050974f9c00520bd5b8002c091b1ed00001081243fc8e800f8114ed80028044f88001408958e7000040805408011ab001048803c87592000e205ff7c003213ec68005a0c1a9e9000004820a08002d70630b0852c080fad9001308801a49ef1c000c0800d55002c6c800a08056b100619880060d3f8c003808d9ac9000034804c08011d100fbf4809608000bf01588880661b9114004810f01400141a895400460800b99005ef8801423900000968a1f84002e082905d000078800263350c004e080100303d0b880340800aa911f9d0809208222c100010c8042087cc850000e8804e5ed624004c0848aeb0000e4802ccabeb4001c0801669008b748066080035f00ba78801a0a45dc009a08026c9000630859443e88802d839a16800041805d00014082f6db0009c8804e08003f100404c804e,
  0x8066b500df18808808001fd02af18801a08006cd004a9c8012bd52d000420802221006ea4802e08074a701635080b41164a800840800b65001e6080740802c57000c288318080021dc69c888072023ca40004a162a4001e080010d02a5a0803602679c001208004a300f2d0803c0819c5500043880c60f3fe400540801003006f6c803c08004b1343374802084967400ba08c4fc900002884f60211ec000e08001df0a6b708030080adf3000590801c0d4d78000c080014b08001d30a8f0100081e19f000042a2508004e08007e11153d480020801cc9004cd8803c082757500017080580804bd900876080240800a3171f058801a23333c001c0a739bb00000c8516080011520b8c0805408003b3025de8802008006d30069c8802a4960b400ba163330006008097a500599080060800b290295f480347825d4002408001bb0add84802a08045c7004ec080122800003c8b854c03830643c004c26eddc002c,
  0x8e3fc0064082fd5b00027c80260c9ef80048087bcc70000388046754efc006208050e3002728800c08098e30056c08028080023300d1d0804e08000e34ad4748140081e7ed00007c80ee4866d8000c2aaaa0000261f204000a22c908005a080188f0acd048060080624101f824804a080067f021dc0801c1570c8007a0770bc006005f30c028e0d139801d472faf0003c0803ebd000718801c080112701bc6080360808735000534800818404c006aa3419000ea080854f00cc3c833e081c4bf0005c080966f4ea4002e082caa90004f8802a080015d08004070194c50068084280f0000bc803a0800355010920803c08001c1335ef8805a08051cb000bac802a0800371746520800e038fd40034080059512636c802a080019908001a500ac390026080bcd50092a4806c0852d4002e040368002408000fb016800810e0800d210b492480540800be100c87c80bc08001b710506480ee08005db51a33881e8,
  0x9da4403f60800d0f1a093080e4b2d31800106f0738000c07521000360800f9500e60480301c458c0038056e3400540801b7f03769c811e043b90011008375fd00005080dc0800c0b291af8803c080059321c3c0804ebaff3c001e080017508005cf01cff900ce14a0d4001255a3c800de08a90eb00002c802e0803b4500c99080026a661c00060801087021b80804c053f28001808000ad13fc08802409104a3000030800e0807d53011bb480520805e49005cd081740d5ac800c60810d270001a480440220ac004607183802a80f17a803700803263033348806e01db4c002807139400020552f8000accdd64001457c6640022080052700a2d88074202e2000ca08204eb0003b4808a9eb3080002159b8c002a08003e50495a080600d66a0002a35459c0006153f400006082d2a500010c80a8080279b01de24800c,
  0x8000c7022620801412e138004e219bec000a08006a30588a8800802cc68003c0800e71002f80802a0801253001f6c806c08003df30668c800c0800eb700c494801603dfb0008a783a8c0006080017b08001c101fad1009208013d900115c8060080066552d74480ea0343a8002e08055c9018eac802a080df0900328880060827ac300011480960800ae70027f0809c6fb62801ca080020b01e4dc806c27a0c405d6080ffc7000100801c05e008000808000671d9a9880120fbd5c000c08013ff0084bc8004599a9c0036080062b15cbb88042080127900900c8030ada45c00420856a1100012080780808a1900baf0804a0800fd1214214807e08000c50594e080ac08006c500f2588036054324004e08001eb6cd440805a080032b04f11c801e08000610800065024c91001a0800acf01726c800408038c500069c80080839f1f00008c8030041cd400ba6a8ef0005405a96800b8082d4ff00010880e40800bdd10d1f0819a,
  0x2cf88003008003f10717488018d4a10800120801d7100e13c801402d35c004e08c2495000020803c1affd80022080137b000cb4804e0416b8002a080049328d514806208000f12c8fd080283c14a00012170b440074080214f08611c830a080cdd900054083f00800043080038f10de21000e031d3c003a03243000241383a80002120a840090684dfc001005597401b8080206500af3c802a08000b5037d00801c05f4d80030100243d0041e880c008000b308002a512d3390002086f77b0001dc8030081f7ab00010480221431c000740804ed7006068802a08092210001fc802e08002cf010668801a0800b4700191c8042080146b05fd7080540800a850063f8802e0800b0301be04802c0804a0300514c80182e54e400e2080047f06a56081b2af9acc001820965c006c080076d00206c806408ebfc002c08432df00047c80ee08000c50babe8805649ae4c0520066f6c0036,
  0x82a12b00009c8068080043f1667a48048080080f0dd50480a8080b5010011d480f4bf14d4003e0802897001318802e08001f30327e4807a08039bf0079a885ca0800241bbd78c801802035c000a0edcc0000c2d5c580020080fbc50001d880dc080c173000150801238ebcc000e0800463014470807c18e11800a20800d6902ed4c813a3bda40001c07b1f80056108a6c00280800551008c0480320802e0d000608801e12f364006408000a708003d104c255003e0b13280028200000d13fd58804e03ff24000608000ad0460b0803808575fb00014080180f85d0001008023bf00843080660800859004df4815e17622804f279db5402320800a810041a08122080977f00035c801216986800482ab18800360321d400042f47bc00600809faf0046a4801e03eb38007e12ca1400020800bdd02ac98802e08000ad0b40848002080b7d3002378803a406b3c0066,
  0x8069b300bd1c8034023d6c001208051a101a5f8801e08001d37367dc801e080032b018ae0806c72166800124654a400146555bc060a17e188002caeffd000540801e3d02c5b880c0094c5d3000038802e0800cfb008994802a027fa8007e082b6630000e4803e08000710800641056541000a08073e7005dfc803c081b6350000b48018a72d4c00380800fa342c0ac8046080061f00d63880302fe908001e08700c004a080431f000628810c3a6ec0003008aff390000608006039b64003801fe8c00183ed29c016c084370f000054853408000590cd79480661c35a8008c08002411eed10800a106284004e0d5de0003e02f3a4004e0fe03800780800abd0101a8801808019ed0016188036080e25700019c805408170ef0001ac81361d1e5800300800ae502c358805405322000320802e3904f07c803a08005d505f8f8800208004811133cc804e082cf93000b488016,
  0x8002a501dc70817c0800d03028fe88028080071f659e6880840800e7505eb008234082d0ef0000d884be0800b0300dc94815433a61400060fdd58003c080624b00855080360823ec300057c801e207708000e0822cdf00014c8042080051bd2ed6880240802ed3050ae08006060a7c0048049ae4001c0807105001194800201ab78000c0335500040038df0002a08057ef030534803c1f0e3c0090080e0f300018c8044080f0f1000acc805a08003e50254d8808e028fa4003c080a63d0001d480323d9f70001e08007eb2553bc807224efb00018030f8002e00803923018e40846e0af944027854aec40096315ce8001801cbb800282a43f800320867dcb00002c8028080263b03af74805c080052901d45c805e9f5fa0000808009a9063c70801c0808d5f00034880020802e5b009034802e3379680024080232f00237080ce0866ef5000104805a14f1e000de,
  0x80017f47fee0829acfaa04007e1c7cd0000c68ec98015e08062ad01e13c814808bf99500003c800e13fcf0000608053db037744803c3046fc002a08004a300d6e880705ce2a8001a03a0fc003608028d900d98880c4528870014008016151af590805808000a303a62080542b0578000608016af07115480320be4080052049a34008611cc3800ae08002dd6f7bac80160802b4b001ef085f0870eb0003408214370000a88048080073704591880188b48f800240800c0b2ad2c0806e195464001c0998dcf00000c800c0827b1100006c80180802485085adc800208001cd0260208022080123100bd3c8006080043f015090819a0224fc00706a5eac005c08045770013e4807208013c30367a08006081ff9d00061c8120c93b2400060801de1006ae8801009077350000188006c8850c00120bc508008c0804973000760801603f69c0002643b700010,
  0x8037a90082a08078044930005403ad98014e0805b01006894800c080819b000294824e0806ee9003868821a080535d000f0c81b81b0eec00e89785c4000216b7c000841b28d8001031d328000c08008ef011e80801408007c976dfc88034414ed000bc333fe800b40800bf5008330804c0803a2b00592881140e0fd0000608b826b00003c80140800b47065edc809a08007bb00a4588056080a141000d84805a0802e010015b880d21f1a94023a27b9b00282080490d001ec48066080189b00256080f608027730006a48016b658480038080358f00f5d880540804f2d000890800a080bd9d0008dc800608fc7000cc080244d00145880060800883002b74802401c7c4019410901c0060080179b01077480220800f4f00b7d880480802777092658800e7f15c400f408029f300fe1c8032084c29b00004080342635680048d023d8004e1e0a14001e08002f50da07080a8,
  0x803d1f000edc800e1710980066138de4006a08015d701e7f8802607aaac005e05130005d0081b2db0005a0804a233134000408002dd0058ec801e080002f080014b086c59003617f3ac007408004430040048018082dc8b000284809c0800bc32775d480cc08003fb0921148030748574003a08167d7000420814ac78a74002008001610141a4800c0800b2900388c80420c0a1000be023304003ec488a8000a460f8c003608023b100373880500800083096d78801c08001af02b26081fa0966ac019608003f11a6e8081e60f551400020800119086570805805910000440801619002578803408317210002d0805408016ed010128804e080037302388c802404889400600807d3f000a7480c60805fbd012e888050080d0ff0004b880d20cbcd4019608026dd002dd880200800d8d10ec58800c09b7a09000010802e51072c0020852a64002815714c000c047dcc0026,
  0x10c9e4000408001c908004250136a50080020b4c00be080052fb67dc8801408000c56e13a0811e82485c002470d6ac002608021130032b0800a0802e19014c34801208000836378d8802c0800337133a00804c080002f080003d06a429005a7758e4001e2b37e8001e6a550400300800061026a9c802c8a16fc00c09a078400580801df90016a4804221bcd000680da0000028614370003c08b578008a0801e07002454803c08008290031ec80180800151c1ed2c806c080341b011ed4836208ced5900002082d408505cf0001c88008080007f048f0880460a21d4006c0558b4002a10000717fd190801e66c20400120800bb7001830804804a88000501ef320006c01b908002e0800313021c6c80c808079a30002cc80f4b2581c003e48f0080090593c68002e0c70ec003c93231c007208c741d000060819808006cd002c7080da093b84001c,
  0x920385000014828c01edec0362332b00004008003ad004c8080c8277490006c08049e7000a78812a636a5c0002d57dc000040800101131b3880243f4ad0003e032f84001c08043ed000384805031928c000a080022d00df98802c08000e3080010709ed71002e0814c2d000bf4807a56c5a0001c03d518004a43684c014e02e90802e40db0d0002a080155f0a9d6c800a08000610800371044779003c01f950001e0806bbf01d0c480c2080a4c5002c3080d613d3f400020800fa102ed60836a08000b308000f10f8d0d00ba080723b000ac88044080028100d970800a01c4ac004a0800cb5207848801c08004935028f08002080ab9d000454806c080025706c674801cd44f3c000c031164000e025ec8000a08662ff0000cc8038080259700283c807c080b8850076ec803858ebfc00ea0802b4f07aa6880960d56dc00ba819ae802ca0801db302531c82b80800377184ebc803c,
  0x675120004e080024b008844800c0380ac003c080078d02c18480082d39040042077e60005e080546d004e24803e0b3612d00000880cc089b1000c40376c801aa8837f4002c131a7c001e08188ef0009e080462614a4001a081405900046080520800425015294801a1847f8007e25ce2c006c0829c4500065c80dc36ab9c011608004636f8dd0814e0807bd300087c827c092bcad00003c82a8080042708005930066bd003a173268001e0812e39000f2480c00b0f7c000208343800b4277970008e0980640042080033d0103b0802c0815fe9000928801e080006d0a9a5c80360a69a0b000010802203558c001403aff400060a8e6f70000088024080121d009a3080ba1384cc003a0803d73003ca882c6ae78340006080462700d790800608182b700035c805a08001370234108016160a4c0042d4bbc0001a0858e4700004c8046192c000092,
  0x37c3800560801bef004e748010498d740012080fe2f004d88805608137c9003e54800a04e6780008556eb80010080049d903528801430f560007008026810074408044080393d002ee880a6084671100039c8060081444f000e4c80bc12358400640804f81005f1c80422f21b80104043ca000b208009c71ae74c833e0800ddb0b7e008010080006d08006df02cfa10072080031d00cdbc801a0807e43003358804c08003cb052d10801e080004908001391b0205001201e270006c08005c900c738800e08009f5001db480360800683078cb0801808239710001c0803c08054b30220588076083fea7000294801e08018770054608110a4048002860800bfb22484480240802ddf0016a4800e084b043000070807e0803e63038984805e224ce8011c08002f96a8aa08060028420008e0805cdd00c9cc80020803f7d008240800a385b3c009c1251e4003808074410042d4804c023dfc004e08057d30003f08278116de00040,
  0x8136130002e8805a0aac9a100000c8012080640300672080800918171000020802401a9a8001e08467ff0000c4804c1d10b40086080018d0c3a1880420253dc021646deb8003a0779f4001a0800acf00296080ba0e22ec012a080092b024318809817f308004066b9b8000c080015d0595b0801e0809caf0024cc803c99e3dc002c07175c004e5e2878001608072fd00ae54803808006170f35d4805a080edfb002a58819c080cef5002460823a080009701c86c8092618ab80034081cbdf0001e08044552b78005a0803c290004cc802a8699300046080003d162024c09806f04c0016080094d07e04884200cd2a8000202ebd40070068d84009008067ab001584803e06e3980054033080002e03843c000e0a83e8000470e600003808004930038b0806c082fc4b000088800617c1ec004804a45c00fc080139f007de482fe,
  0x113a00004408b97800ca06a0a400c008004093d9f44800c083904d00020480e60801cf30071808028086f6af00003080f606f7d403ae080044f22f54881388adb48006008013671897c8805c080024100b30080460b658c0110023fd4001c08e89c00080800b6f189c6480d208003a9004358801e0851e33000104802a036868000c29eac000424c7494002a2d8e4800160816bd3002ba48134081396f001864812c2dbc74000a0554e80008ab687800340800c6d1207b0800808000a704e7a0800a080e7f1000fb4808c0b944c00340803b45001a4c803203b60801980801d7105ca5880a205be9403040805597007a04802c6c4dcc00280801cc911cd84809c080465d00488480060800aed278d00802a0ee20c006e605b10001c0800ed1005e38802654bf8400e23d9db801c208005f300348c802608023dd02cf08804c08002c508003a90115e10054,
  0x199498000408082c700372080300809851002040800803c91000f005d250020808001010800359040741033610002ef05fcac811a0800f0d0155a0827603c894000e08016f9001208803608009ad0053e4802e0800eb1001290805a08003df18353480f6088b04f000030802c0800edb08c318800a08207df000504803650b4b8000212bc14001e08002ef065308801e1f8d9c004c0800eed020cc480083d916c000613e6f800124c36040042080fd97000100823e52311c0014045764000604481000541d973801900801f0d000ee880060815593000204844c01f5c400cc029a74019008001850505bc8006c71e20002c080051b003448801cd14ed00020082fb6300011080100807d4d003c30800c08f77800480801f0f027cd8800808006f700980880120651d40006083693d00032880ba071a5c000a3087c000140800f4702163881740802dc7000a708058,
  0x80b2c700065080167c6d6400360800f4d0123a880140a98b0006a46f5cc011c080227f00464c826408000e50125fc807009c4bc00080801421007bd481f24a55b803fc0500300054338848001029c1a8001a103e2c000408031c7015ce4802cc0a844000a080082300d4a08006040d7c0054b36cc4004209f279d000018801a080007f08000ef164e25000408004450382a4c042095418001802d0a80042114b0400420681f0005c0800aab004148809608006d901806481420800a570044588062080296f0cb89480160803b03000498806008044ad00043881ee8c08c40064080033504fa7c81f2096d5003e0080c0d90004f0803c2b6d18002e1209e4000253a968005a2abfe40094080049d004164800c7074240002027640004e080d661004a0c8052080107b002100803c0386880056080080506c4e4804808110f500056c8012,
  0x800119012a9480d208c24001ba085262d00003c811c0801df500077c830a2352000192081320b00080480c80800a8b002eac801c4cf1f400805f2b3400040800fd90097bc8050bd457c007c0800c5b01c3ec80143b2984001e080051700c370805e023d3c0006080f8b3005b088024100000d08000597c9b01002687709c00120a9ab001360747fc0066086c60d000138814c080aa95000ac08060080f521004600800c05a32800a008002811b79c880de0823a8b000084802608032f3002b60801020b080006e0803c35000fbc81b496c114002c080c1e100014c82b802af04027408000f1018c3c80da205a08007608049190142ec80b00bbacc0006080006708001fd262281005e080a0390009548026256eb8002808007450928c880061bc60c013204c1e80072a19b5c000e080028d080032b0371790120093ff80028471af8000c080004908001bb121351003c645b880014,
  0x80cbd100139080781ef7c00514256a8800900804a1d029148801a40fbf4006a0800a7b0bdf90801208005e7002694800802d62c000a6beba8000c08125b9000630805a0474540168080075135aaa48032115408007e053adc001e0c23b000820804cf1002604800e080aa17000490808408002bd00baf880ae080690d000c04809c0527bc00220800b932cf4308006080015110e23480060831d6f0000788068080166f149a98805404c3a0002e080bfb90001ec8092dbae2002164434f403ac0800f3105822480720800ac1010308800608360e500036c806c2b20fc012c087ea5b00002480a8102ffc0020080013900e1748016033f00002c04c25800e2080045d00fc54808ac7fad0002009eaae7000010801808003b307e3a080220800d5501920c803ea64920003a1ffecc000208016130e1bc880060845e40058ab126c0050071b8400b4,
  0x80b567000a9080160423fc000e08000c701aa988036080010708001cd00df1d008a0807ef7001fb8831e0800551634a6c80f02700ac003408472c100003c805c08025e1001a8c8186080b4b5002660808e65583c0206261bd8002808041cb0064088056080078b00e42c80160806e7b007cb0805a08001b7080033b014245008608001eb142930801e1ee83c000a08000a70800139016ec1009c08000530800133aa2d29008a08b7ac001e081a3570001f8801893b83800148f01e000160801d1b14e4048012093bd0007e023754000608b2339000048806c080008b08000e3043771002a02868c00c2037af801f608041f3007ddc801e05343000140801a2100d7c8802808006d33009a8806c08003e591e7208110080696b00154080220800185038a0c801a0a58980016085a4c00440b2d2c001608011054aa5e8808c467290001e080020904b6c4802e664a280002080421f00bfa4801caba44c008408001df01c5fc8062,
  0x8012fd006150800203c58c0028084488d000474802ccea8e4003c0800833122cd48042080006508d0b8804004a5c80006080026b012624801408007b5007b5c801e080cf19000578800c0826b7f0002c080d808006f1033d7083240805597000ad880b20800bb9001374804a036490005a01bd1c016c08019c709dc14800c080006103e094805a29f1a8005a080e6290005648030080271706b28c800e27a118001c0de7b001100802027000c5080120848e3f00008c809a08003d7768d98802c08f945b0000408078024fd000460804297010d34803e08009770072888004080139d0072c0801408fc0801aa701c3c05b608021af0029e88084039930004a0272b400e832e0ec002a03f88800120801cb701980c80625903b0001808002bd0134008010080149f0173a0801a08000652883ec801c0800a81004b2480667146d8001e09cda40050080431f0019cc80181208ec0036,
  0x8b44b7000028801e0606940018080023b009af4802808003ad007a6480062f99a000180801a17179af0801808000890800551039481001e080006d08001990f1f8d00503d30fc00fc0dea9400ca08000c10824288008cbf138006425b0c003320814b010004cc81ec280e4c010208002d7021a00805408083cb01269880600844c4500008880f0a528480046081621700057c800637d460004208006bb13f9d4801e0299a0001834f2900054203d18002c08000df08008ef015f5100e2893754000e0859ef10000d0800a08066e300278480780800265011a24801208009a924c318802c0800d8103d490804608065fb0048fc80309a821c00144e84ac0196484a7003d808004630a6da080120800c770031ec80020802f5108f1b880a808005d102b048805a020e540082081a5a50000f0801827b58000723eb0ec000c0223bc004a08080950050908042081fa6b00175c80ac02be3c0312,
  0x51cf4001e2ae918015a08016c3007ac4805008073610007848072080006112afa0802e077cac017c67bf8c031802ecac006608007b54ee4b0804608de9490000248006024fa800067942a40024080011b5191a4802c25c654007e0f50f000583b3be000c208003d7004ab481e608004c72de4b0807e1a58a4002e08013192035c88020081f7e1000368801008000fb080018503dae9005a9fd2fc00141fe43c000a080da0b003fa8800c027510001279116c002a08029e9003a98804e27e13c001e0801ea102f0408006080110b004af48030080c4f1000204818e02d57800041f3f50007402ce4800be114e6401760802867001420835a08119e10003048190036dd4000c08004bd0208448072080179f01b0f080d816d520005a2bfe0c0026080de19001d2080d20800c9d0014ec8024c41d3400340803bff004bb4800e1398b00024,
  0x8002dd023f5881f8080074500e8c88360c2ea2800301f0c98003c082118700078080325f08fc00960800acf0061d08018025fc000240803edb001018803c08001f7036b00801c080011908001a50105d90006080155f01301480260819def0001d0809408062fb007e1880f80b646af000008802205e2fc006208001012bc4b0801e6752b40036082963b000068803c1724500216107e8403244bd41400460800fd300831080240658c800320b7e5cf0000048052811aa00002cf101c0070274104001ebb80c000d8080485b004dd0800e2b399c006a080489700c4e08066080425b0019a4816a042f80012a08405610000e480bc0800eef015d9c800401b5c40060d46a84003e49c6d000a0351db000380800a9702d340801e08b680100001c80280801aa7000c0c805c080025101084c80520800d0f003828818808c728011e080010f1f4c1c803c08106eb0001a48020,
  0x8003cb004f38802a049524001408050fb00291480d80811999000a0481242629ec000e2d95a8005a08ad56700004c800419ceb4009607e5d0005a1bd134014608001af08001cf00c65101da2bcde400100830f830005ac801edc2ae000c205425c000a06ea4803b608077350004dc80660801d7b020210801c0800c610022c880061322f4004401d41c00a68c66e8007a081742f00017c80162625d80006919854007e117d50001408009fd003f288010080009d04d5f8800e0852b41000034801c08420070001bc803006bd3c000c080f79d0009fc8032081832f000098808e08009e302204480240811f8d0001a4802c03382c00180805dd7015a848004080413f0238ec80261f85d80058488448009808004450061588076080721700465c82b2080025f017f58802c02e870003c01ecb800100ade38002c080033557fc208016080bbc90011648096,
  0x9eec8027c080614b0072608014080003508002510868590018d15ce8001c0802383006ab0801a651eec009c0e58dc00183f9bb401ce2bb9e800ac080e357004c80816a01c684001003753c004a059888000408009f51dd57080500818517001f70801008029650b09108044080067903e4c8806a0955b5100000c802a029b80004808d6dc300003082b20801b6b028314816e08091c90012f0805608013f90053e4800a179c70002c31f778001e0801e4f0048f480060608f0002220b53c0108080006dcd9c8c8146032810001e1ad9dc0010084e727000174808c08011471bd0ac812008017f3001dd4810e042a600052bdc09c003808314b300008c8036c0f5e00024080035b0a967880040f0db000ea2548a40006085977d00003080ae0800c2f7783a48338353e0c00eeb79378004a9f415c005408b6e250000bc804018f8dc0012,
  0x9ba4340078082c35900032c803a209d48004e08013af0042cc80260800ac10044e080160800089080049d0814d50026189428009c159f100312080027700b504806c1070ec0088026cac0218080100f000e248090769fdc00a60802c9f00dae8801e08025310184d4802614c140008e09aa4c001e08002d707db68803e08000bf14d4c4800608042dd00ab208046080977f0029dc80a20366f000120800b23042e7c807208006c5008ec8800808010690112d88058087bec500004880320838ba500031c802a08008150045b0809a1c53240014040b2c003c080062f008f2c861c080175d002d6c806608000c12f488880720c31bc00120806fe900ecd08050080032906dfd0802e080183b00114c800e08003cb070ca88006c029140010395bec006008008330022ec80a208ef9800660800ac10120b48062bdf27800420801bd10048c4806008c40ab0000a48024080038f0a0834805a080083f0723088040,
  0x80034708004b100a42d005808024f501368c80504c29bc00280800869058a3480305b2d44005a997e18002c1a296000a80800c8300db108022a1f814019401a63c0168083ca45000094800c2d5c4400be08000f1b605808030259e600110058c00000c080bb97000b98804c0380d000320801a3f051ab481560800577458440800c08002b300b4388010080dc99000288800c0802a65000ff0800c080289f01f638804434a9900136080016700b0f480660465480062080fc6100571c80962494d8006408003770079e0801808002690170d080140825e1100008880881c5b88004e0883fc30000e4818c0ff0e402cc080045d01f75c82bc06dd9400260816705000d788010080c551006af8800e07f0f4000408002650a36bc80060800ae7157a888078380448001ec8340c028a02c2a8007c5a4da00008136cd0005e080102b00318c8006080be930052f8800e,
  0x22fde8009c04bc30001408672890000288040081c8610009188030081386b004098808a08002bd016fbc817c08002f512ba4c804808b6bd300004480a2081cf37001bc880b2020b8c0032080094f005a808010c9186000c00800d131694a0803208393c001608010af0017d080aa0801c81002804802e083ce2100042080200800025b910e080d0080060d011ac0806e0800e210126a481560804b8500174881b0c70778001ccfe5e0003c673d88003008002cf0418f88090080007108002e70cf019008c088b757000070811e115e240074237f64012a1c8228007e080625f005b8c805099491c014a0800257080044501a5e90006939064002208000e3028f08801a080020ba0944480b208000596dc50080d80ed750003c08ddc80122080526100b4448016029ec8003c080004308000950a54b1401e08252af00119480b43b94e400c676fa4001881191d0001808fd8002620ad61c0008,
  0x80473500e9b8814005294801ba0850ce700027c80a408d65d900001c8006080010f08003a902c901009a0fccb40042081720300082880421f890c00025b2f40002a0802627034154810e08044fb0026b081088ff2400376029eec00a8024bc400960800eb90068b8801209789c005c08000e302117c800c673ffc004604fb4800060800bcf00515480ccdce12c00c20803995000ef080ea080c707003c0480120800fb5045e48801c08004637d9a00803c0801f01001308800e022fac003a0800fe90ebc08803c08021e9007080804a080d0c10021dc80b2cacb1801a00822f9d00047880367b1d9c002a08000a702f908813003163801c40837b6700046081261e486403ac080043f023b14800e0800f4d025d60800a3c258c000608005091afc408014066cf80004080019108006d30091b1001a0c27e05000004801267ad88003401b9300078081bc85000120801275eb8c002a,
  0x803cbf026290822e373a5c023a128fe001f269e17c015608018ad0603108004080028da909c880500800eed05b4a88004082f7130002a0800c080028302fe688012080082100447c80240801f6700084c80301bd524001208248800620811ed90001b4802806555c003e0800ce30133a8810202528c002a080366d0005f08016080431f000e6480420a8cc0001862d5700038080f9fd000520801008180410010808042427a34000215dc78002e08000e9080015d0311ad00540800b9b001f7480620ba6d00012080306700941c804682c380001e0f177c06fe0805c0b0007d88022080042701358480240810d2d00033c80f002fd0c005608001c1009a70803c0808edb007f28801e081fef7000ae480361e9c70004c09c948000e3e3cd4001e0805ffb001ca0802a080092b001b448016080529300066080140802fd1001868802e0b2d4c005008abc31000094805208547b70001688048,
  0x80023308005fb00eb99004803f40800620800af3001ce4801802726c0016080fbc3000fd8803212b48c003a6cd9e0001e080123133b0dc80600800581003294804808013f9010cd480683c0d5400220800d690b0280803c0800c4138ea5881e208005a7a5475480462b18f8000e01b19c006402fb8c00181d34e40066080204d0016f8801808032ed04fa58800e0808a4f00ca64802208004630049c8803803ab580130ce0d18028a080df5b000d4c802408036590079948010085a641000054805a64aef8000e0865b130000ac837c0806c97000bf480200810f69001c3c806070009c004c494d9c0050080564d0010c48082d7afd800080894873000068806c0800aed097e50801c08000670b8b18801e01ce9c009c0ab5a2b00000c801402e92400306cba04005859649c000c080782500054c815201d470001608a67f900005480063e5278004a08474fd00029c805a,
  0x8018d100a044801a080016102f7b080160800b9900c78c806c0800c83143ebc803c080448f01136480500801e2f06a43c80662a8c48001008020b10605588018080ff6500064880d408130c10022f081480800af306e5e081286a5530002e08044ad0045fc8024080021d05148c801e0800089bf3010808608020fb0017cc80180808bff010f6480341c3a0400c209eb1802a6086193300002c80d008000c10271148176091f100040028950007808044bf002880803608011f503e25c8024083a2400b60800463219ee0800c0ec5e8000c08018eb0011f0803019b8900034080065b015d0880620800b51002854809c1153cc00220803ea1000c18805c0804ecd000c50828e1785dc009a08001e706fba08030080016f5b0a40803008001c908526080060810c3300075c8032771e9000b8061c8000060cc8c400380800449335a7c801c0412d4005a0800257018438802004f268040e0800509056794800a,
  0x8001a300e1d880300800a673af36880620d184c0018024d840024035a44001e06df90004008005650debd0800625ae74003608082070001f880440800f5b01f450812a027dd40096783f300024080031d05cc5880321f220c0180041ffc00540800bb90015d4807816249401983d205c008e080006b04dbe08006080010f08002a10233c50018080024b015bdc800c08129610004148036080fc37000120801801d2b0012e01ae9401fc1c061400ce080690b009d40804008000430bf4c080a808009c701d1f080505965f00034041328003c08008e9016a1080c813a66000c40805f5700130881b80a783ab000008800602f384001008000610800067042c0d003606def000383f5020001e08002650061e4805e08000a308001a5263359003009b4a800480809e870086e88008080033d06e798802e08000df3c7734825408003f5188f5c818c081ef890006048234081143d00109c8190,
  0x58b4800020808cb1012494800403180c00260801e8f0065f0803a080002f08001af1707b500660831f2b000390802607321c00cc0745c4084cac49bc00360857e65000068800c603f7000280800fad5f93a08030080032b03a2c0801a08002c50502cc80342a64bc008a080005908001071623f100200329b0000a5152d4001208a53fb00004880600e1f4800500855f2b0003388082149b44001295df90008008000fb01adb080fa08190d300119480260800511100bb0805208000e304ead4803601b0c0003003ace000200838cd70005e0802808001d308004430085b10030afbb100062082426900024480160ae78000020813d0b0002d4804e0800223d0a12080760803c01000c6c80e40805ae50013a48014080a3a9003bb480b8081d2c100008480060800d010365e8807208001c1a7865c805608079ab0049b8803c080064d00248081420802bbd036bdc80fe080081500e9008420080ccd100334081623d9e8c003a,
  0x75e9fc002e239e68010e0817d4005a6ce1d8002a080b7a90003fc8026080768b00d738804008021130051488026163bf4004e2cd6e0004c081f9790004f88026080890b0009a4804608247ff00021080d808001cf0691808006080a4ad00ac8c80388a33ec003a022cb0006863d3c0001e080b201003374812c0805215004a1481240808c0b008ff4801408064db00046c867608020fb06d890801408143d7000158800408000676f6360802008039cd004760804c0800b9305af7880200803235059ac8801278d2dc003008006b90a543480a20803d7b0079408064080021d0147a8800821bea8000c08008cb003e3080220801b7f0613bc80560812e39000320804e08000ef080035901678500420800727015ec0803c0800d3f00eff8803c5a881000240c3a78003a08001b706978c8002032f50001c3609a8000c08001bb08002510189c10026200000b2148ec80460801f4b00b5f880c0080004f0311288026cd80f4000a,
  0x80576d00f188803441442000181386f0004eca6794027801d4bc005e099de6d000018843406d0c0003a589c8c024608002f9d83cc0805031136000460800829045474801a080161b01efa080340809ded000888801405e390006079e650004c08027d1006ca8800609129bd00003c8078080f11500657c8020041194001e0801d39032300802e03183c001408167ad00270480b45505c400480ad5fc00160805afb0240a880920800bc300be1c807c089570d0000e4803c08018350fd4ac8092080b9150001a0800c0800551002c38811a089e23d00007c806c0803f0d0396d480341263cc0032081a0cf0000b0807604effc000208004c70293c08156080403101fd44807608168df0010f8800c26dcf0004e08607a50000cc801a01dfc00048090f589000050801c3729a8007a01a6bc00480800d1307432c83b408061e1013c048298029ebc0042bb1ef80002,
  0x4afcc4001471a644003c083d2410001348006762bc00024080059905aa18802808067ab00b1488038080036d213ce8800c081b7bd000860803a089252d00003c804e234ff00014082586500056880400b38c8007a0e27e4000a02e9e0001e3f5a3c0012879c000042db9f3c00840800e3b02c4fc80a84a4fe4032408e8fc01d40801d990189848032046c30000c0800f5923a3888012080187d0026d4801e074108001e0800313026a34803a309678000e080074b5a5d4c801229ee8800700809a8b000d68801438d3a0000c080026501c658800408a32530000c080d2080417b0032f480063aa7900072080d103000f54802c0802eb101405c808a78eec000b410155802280800a21c12d2880e20817e45000324803221662000720897340010080045d01a1548002030c2800480802b8d08d218802a08029230023cc802e08000499a6cf88008,
  0x2b3ec001a534620001c02e698007208039ef00cc8480300264e4006c0800647005ed4801e0809751003d5080320800071080011b0298fd002e080327b026790800611045400f8055c9c00ac873624003e2288c000127d7ddc00c00800a750ed394812a080006708000a715e209022e080dbcd00078c849808004a908005d1003235001a0ef588005208005d57e0384800808141550002e481a208001f77902308032080107b006cf48006360ca0001ccabf18001e08006d903f774801a09c1323000008800c050aa0000a08002c55576ac806c08437950002c48006080164f13d4d880080808c810002388012080325d009a4c8016283c98005601f7bc002408142e10009148006080022d0d2028802a0d60e4003c2548b4001e080025f05d280811a080307d01498c800473e38402220801d7d047d0083b00801efd01912080f608fa2c021c0d39e400be081c117001200800801fcd00082,
  0x53df800060801a050410bc803008001613932a4802e056b5000600800dc700e250809c080881b012408806e086481f00010480840802285000f2c800a0801ae30ce640801431e088006c4586c001da5ab0440004080033b0bc964805a08001cd011310807479b30800360806b590056b4811e086ff8f0000c0837a0800b1b3df774802e08002f90125708036080c47300270c80180623dc00b6080066501c408804608000590659648012b307d8001808163810017588066225ffc01e84d7d0c004e07bd90003c020af80084056030001608000f1026bbc81200800b650016ec80240800bcb0920c4800c080072700317480300802b3f06a104803c08004070059f4800e080099b04f5d08012080c2bd00814c801802dcdc00060813d81000b90803a07f9ec008c0800119202b2c802a0801cc9018790814818c84001b22361f401b008002dd00859482a62640b00012021764007c,
  0x801fa5000b40800e080efc5001d4480122d5600001e080024b080025f00cc7d0028023a9c00561f5778010808004a9082b0882d00800d810018e884c210b044001205d59000162d76d400bcaccfdc000628f6c0001c0db348009cc6a3b0002c0801ba7098818804e08007e193fa94803a08000c508000df01aaa9000c0800773040650806c0579d800064b92c4001294b2e8003008000ef0473888066080052fa2048c8042080033d16c8488020036e980018020ab8020e080570b0048e4803e021e9002da08009d9026e748408080029304bd4480260805455003500800c01a638001e0802e01006bec80060800d8d011620801ec2700400040801c3301367480066625b0004a2107ac0028080abdd00339c8090081040900072c806e861f70011e4a8f74000608011272f15e8809808585c70000f880340800ae560dd7080300807d3b007050819a096c640042,
  0x3c0ef80190080a74d00037882180803cd10003c8809a027bc402fcb60ac400e40292fc0046156af8004a084e5530000d480300800d0103d184803a2800003687c70803e1d7bd4000a080a22f0007e0800c0819e0d0023e8807827a9c80014080e6f300215080cc080444500d7a8800c0314c00030080406700526080a06823200042080068500c00c80080801feb001a6c8028082e2f10002dc80b454fd740434a6d4dc002e08014e72d2cd0803008003cb408f908014080c659000248802e0808ce300261c800e2b0310002804cec000960661bc00c60801ca3052968824c069db000e008011c543f1f0806a08001992e1154800e08012cd001840801008070270137a0800e127814001e2b5d58000c335230004e05aea4002e04dec8003c19d1c0001a2a8d2c003c0806b5f003a3c803c080017f08004bd01c25d0006080031300e51080160807e2f00057c8012,
  0x80028103d9c48444038af400220801dd702a8b8803c080109d012ba0802428d2c8006c08005c9007140806810151000160323c40012080076100cf60805604b52400040801f4b0041c4800808007c925dd5c8052be5a68003e35da4c0046cbde700060080150b0195f0804e1a61e400ea08001752d4f8082360801c81007cb4800c080b01b005974800a08006fb90a7b8809e08013d5163e14803c1898d400100802ccf04325480560800ac13ab5d880340801e4f02f400845e08027ef0d37fc801c080cfc50015b4800e414c50003a0801d95005a3c801e5ac6c0001208176f500009c803208089c3005c18801e161a64009c0800e9b01a62c809a03a0b0002a0802d71032424806e0800269bc4ee0803608032b700ea2c800409eb62f00000c801e08063c10041708086ccd90c0010a79e5c003c08002b3052734800e08149cf000790814808004ff62a2a080300800617021a8080386fa0d00054,
  0xf46fc00180820267001274805202dbb80090091a8800260310540376027f900036080660100080480020e9ba001180800a85002310815c0324a80272080568f00728c8024085d73900004c804c080025100adac804e080170f0d8198805a059afc005cd59c4c00840801b9d0e2d5c807e637ef8003c08189d700137080248945a8002e0fd5fc003608007f70238e08024d432f8005c0319a000100e040000020844a6700026c81cc08014751a32a4805008001fd6a1bfc81f220a56000a62c094c001a0802bcd000be0806406ae780054774450001e0800ffd21c72c808c080015b2fa02c80467069500006080008308005ab02ecd5003c0804ce100dc8c8054a83ad40072c26d0000545dd54800561db45c003601fc40004c080024b00658880e6080010f08001eb0237f500160483f0005c05fee8005a2cbffc0150,
  0x8026530d1a0880a60800b654ad1a4800e01ebc0002e0856dc10000cc801a481490009008002c5013310806a082642f0000fc80360803059000ab0801e0c582c00908cb314000808012c1005b7c800c11080c001e94ab300010391e9000669f1cbc000c060e7c00260e77c0002208174f700054c800e348fe0006019912000900801a8901d780812464d0e800c61c044c005c0c7eac01680805ebb00355c8456080e21900011881ce04862c00760800377080044900c7b100660820309000624804e0800b7b086358804e08088fd00027c800608034f100f120800e64a5c40024974c9c0058086f39b0001ec805032461c00280802875022a7c8012080001d08001c1b3c389003e3e14040028080380b0135fc8024081dd770000e480a21f7520004a19366c002e0800599098fd0801806354000184c515000360800eed00350480a20816e9b0001208032,
  0x8001071191cc802a080346300168080120800443c49824800c508d7c006e0804d590183f8810213fad40040080bd6b000714828a465c10005808000fb1310a080200285200088af83f003da084424004e080fa3f005f80803008017270d7d20802274d84c00385882840052045eb8002434a280000208010c92f72cc802a04a7080024080156b2a60a080700802af10384008018c8ed70007820a5a0004201d40c003e0efd20003a8e29fc006208207f500018880220802bf9001d048104080019922859c8184a15c5c011c03924404de080014b05cb20809809928ef00001080060802cb70abe84803402153400141f04b4000a91488000320841d9b0000dc80120852edf000038801e03007c0046cedcf0000cb4d7280002b49404006a080037104e540810e080149f005f7c80681a672c004e1ce2d80048,
  0xb1418000a0796bc006808448af000074809a08001e70e9b2081400825200072082a4a300038c83a8080010701b334802a025aa800d00801a6b0013c8807208697f9000054803c0804031044364805a084b0fb000048807a08005650222ac81e408041b70119dc800c05a294000c080006508000e91d5bfd002a080102b08c598806c08048310097b080660240b4008064de7c001c2501ac00328e37f800660803c3500c39480100d605c002a492258006202a12400461ea008007402e6f00018080006b08005d104334105501fe660004820a990004a06118c0006080076d00a0f0800431eeb8001208054b303489c8014c8f4f4008a080008908002c501fa19004834ca4802040a1890002e0827e9b00024c8074080013300c314813e080008b48713080060800dd50719cc804608003d102f178807e080085111a5948036bfa5d0001808016f7005400807ab1dec4001c,
  0x80e73d0013bc8024147b94003603ff60015c080072700b5688018032ef8023001eb0804aa3eed44007e0800c4100df8880720802b8d000664800a049410002a0fab5400480809b59001d6480022178c8003a0810e890008f4805a08000fb08002dd09e94100080721f0006c7b5e280028080fb930001f8808c0800a3d03a990803c08011ef003b7880489b09d800043001e0000609432c00900803ea101a934804e0801877003d08800ca4b20000aa09ab6cd00001c801c080277f001fd4820a06b6a0008a07ef3c006637e18000ce08066c5010324819880db8c044e08002931aede8c01e63d314000808057d30309d4800a0807063010398801a081c0450003dc800a0816a0b002370801879e6c0002a08054fd000474804a08249b300018880d00800d010a6878800808003a104f2b8800a1616c4002c0861073000044801c0801e1300aa7c801a0800101019250800c,
  0x2f974005a05b48000841242f8000614558c00340807f33001d7c803008000ad02646c804e08006fd1c7bc8800c0559b0000c145cc800420804d2701f71c800c0801025009e34801e031b000048028ef00026081d6ed00062c801c08261b900035480020802737058f488028080092b004308804a0b763401ea0808861004ad0815208016c300178c80e41dfc54004008001fd0f7e0c80140815bb90000bc80281e26640308080fa51001ff482280804e5f0034ac805208000830276a8801202bf140006080d6550075d88006c4d82c00261b16c0002808098e30016b08014080ce150035a8808209f5640006080085300ca68803c351fc000d40801b230072388016080085f02a69c80bc080008b0b0dec80f008000e971203c802a0804963016f40806008122c9002e0080de094dd79000014809a080078b0daa30806e08009ad0452fc800a080040700f7e0806c0809d2d0009a8800808050c90174f88052,
  0x8b9701000014802202236800320800829008b648010371f04004a261250020e080cae500029480208179cc021c08179290001e480a004fa3400380800f4f0a8be480ac17d84c00de22f4880008265138001c15d230003e08496750003ac80d208010912aa7b080cc0804ded00047882d6a330cc0004080534b0374f480180800b03058a04805025171c00880800133080068300e54500d2080a1c500396080d20800c0b002214800e21da20000408017272558b8801aafbafc00220802fe70566a080082c4bb003ba08004c728af0c8004080b2f9001c2c80541fab5c0026259ea0001c6556c8000e4b8684006a080017504a1d88036056604003c4409ac00448c457400040804c5500033c801e0659b80018061ae800240800b150025b0800611c0c4002a08018c7170fd0801e081b6c70000848042080009d1ae6b081be08090c5003bb48120,
  0x125294008e0805c4d00b7d88030081285d0010c8802a08018df009d74800e01fd6800b40801e0b00f3e080a604560c005406294c003e08004cd0086b080460800061080018504d815006e080223900089881b00807de900bae880b46e2780004608001af080048b011d25013e08001b7847308817408009070041d082460e475c007408003f50297d48054080af57000224802e080003b0cfdc880200800fa7475aa8800608070f900d20480469c30c0001a4727a40004080538f00213c802a08002dd04cd10805a086bbaf0000b4819a082521d000e38803608246970000d480820803bf5000558803c080085faff920808c0b3ae8001251db040048087bd0f000164815408001e702ea4c8086080012501406080cc0417e80214080014b013b60833c080461300274880120a4754004e0873dad00019880140806ef90005c08016022ac4005a08006f105f4608008080013d00d33080540802da1007388801650f3dc001a4ed388001e,
  0x7cd1000860802fc30476cc803c080560b00055c802e080026b00fc90800c08353e7000078801208037c901df94801a080002905fc608006080fb2f0002448004036294009e1d9a50007e41ecdc04f2038b90000408001e7013cf88014080202701ad4080220801acf010e248032bdbd28003cb7e7e000102b9c8000b0080031d0108a080040800b5d003e288038080055d01a3f8802208b4c4003c1d5ee40020635434005808223150000fc802a080006d092a1880180800b47001b78801e0840e850000e48134080e7f100011c83124366900004080100f001db8801e08025f7029f348060080317300255c801829c004000608007f783f730800e0807cdb000cd481840815c41002a6c802676d80000660800b2902761480e4cf177402a00800cb30d7a6481b0031a5c000a15a36800128bbf3c000c08002ef016dac803c0437f4002a0800755004770801ab9981c0084,
  0x3714b400361ab6f800b408000df31bc9080300567f0007808043e10007e084800800d851cc0e0821c0ca8d8018008091f3010cc880140802ddf00db80806644ef1c00340800f0b00a9bc80d2080922f00c318807a0809a40030022afc00120201700078080044304d6c08078080457d0023f0802a0801cb717dc94800644acd00010187530000e08032ad07417c800c0806fcd017e1c800a080582b0263b8800e0c989b300000480060803e2f00082080667de6fc0028d7ddd400c60d0368002c08007613f5120804633986400380935de500001480340800593022adc81fa08103bb000388806416704000545d1a2800980800469003a188024081a4fd0000a080700eb74001500245a000a208025bd00c6fc841a080c145000ac880262ed9bc005a0803055050f08803c080062f00d37080240a239800282caac8000808041b700224880120800565211574803a,
  0x800fad001cec8014067b2c00be0899c2f000108801808033a30005b8804a20eb640042080033d0a4540801608324b90001a4802008098b1000724800a080619d01e84080c608002590673a4802a0d7b20005c15fcf80076238dac001e107580000208e61e9000034804c0800029358e3c802c124dbc002e4ec2d0007824c0c0002c0835a71000188801806a168001608000df01aff4808a0803ee1052188801eaafbec02d096cf54030808021e50122fc82100803a130052548006080b82d0001a0807c08118c9001d2880080737f8002a69aa54001c847e0c01380802d1d04dc94801208004a900dae8800c08005cf381f60801a0801e6d03010480c00801b7f0056a4801c0a1ebbd00000c8002abbb7000166f6ec40084081fcff0001ec80d2ab2448002c0815ea7000e0080880801b25007590804206840c003604e000001a03992c000c13a21c0058,
  0x1ff6c004e080029505dca08028080005305235080903ad9100140a8a09002760800e4b01c01c80d2080649f0010a080c408000a708003b301cea9001e146c34006e08001cf12ef80800408074a7000798801e161b5c00240e147400c053285400300803be100fdd4803646600800420801145001af4805009d8bcb00001480120800c3104cfa0800a15a9ec023c080273500440c800a78474000260c4c525000004801e080295d06eee880480802773009178802201bcfc000808001f309168480b20801b3104e390806608004a908004c100c48d013424af7c00120a35b8004c0800d130b1c00803c0800c8316606880380800167080017b0128690034080de7d00021080080e16e0008e06efc4001408020e7004e4480580840c1900030c84b8081c2250000d4821c86f11c00540214fc00581c596c001e0800dd50791d080180805c33000cc0806e0801a11041fcc807608007b500b448800808006851fb6e8805e,
  0x8052c70242a8802e0800b6500c15c80180b9bbc004e08010030030008032a8d31c007e1bc8200018080539900c7f0819c0802f801083af8d8027208106d9004edc805e0814a1d00277880660204cc0044080206300098c8048080013d0800233034abd00eec7ba6800d8087e58026c7c62400006076f34000c02e6c4001208036370202d88022081000100015c807e080135d005a7880480985f3b000018801208000ad08352c8044080125f0068e4800608008ad93a0708022080927d00042c8086080637d00932080be0871f83000054803c3f3d44010427920c0208080391d050c7c833208000a74e22d0802a03c7c4004e080015d08002dd03dcc1005e08018c70939248006080314b03004880086688a80016080aee3001284813a0800fb3047e5882983a0698002c08000b3080016701b2c1405a06dd24001c04a1b40030080155f0038948054080142f02b134808013b1f40016080010d080021d0145e10032,
  0x4cb7800a8080029507771881520814263000c4c8406084db4f000048802408001070317708014082c3e3000068804c037230002c2b278800600398c800843fe630000a075f0c0038115ce4001e075730007208004a3006434804260a7780006782444002808004270ab4bc800e4d6830004267c27c001e034c30001c08026ad00418880660535ec006022bb0400a8080541100c36c802a08006ad00a84880300644580048179058000e55801c000608029050007d08030080bcff000dd080060800f0700173c800a080127d0169b0801422aa6801506216c802a68d9bd401600801a7d20a4a4805a359328025208017ff02fc0480e604f46800180801381045a5880d8080c5db0018288046080049d0101c48032028fb80004031fe00060080041952d22080bc08024df000c98806c25dff00052080038f02efbc8002,
  0x8004b101888880aa245ad400646a80fc00f008016090c747c803836da4400dc5a57e4000e1fa3a800a6c36234015e08008530bebe081660860b470001bc810a08016db023200815c05c038004640935c0026080018508001b7034a31007208237ef000cac80be080103f0efd9080383679a000220c41040054080006508001333b358d006e080026908003370231f900423091cc000ac7e54001b60849e9b00027c808c0ad8840196d16c70002c0802a8303750880101e54180060080265302f80880060802ba300102c8044943154002e02d768007808001a5080020b04681901260819def000a2c84983d5a5c00420800f25042978805008193bd00020880125d3a24001808023dd00c61c802a597bb000460800067038ba48018080aaab00051c804802bee4000c0944dc0062080026b0496d8806c37aa70000c0802a6d04463880468ff994000e0549b0001c,
  0x1e2d002ee081efdf0013ec817608002b303638882d004bfb8000406f24000720d530c0032085c60b0000f8801008bf2010000a8806008015c5001818804a063eec015a0807e790027f080ba026c640062080c7d5001cd880668681d4000409acd9700000c800e08008514ab5688090021e4801d40817a350000a080340807321000f488032081519700155c81680800a7b20f73481420800923009b4080300800287080040900b3a100480802b99019830801a4c0cfc001608018a70113d08110080011b014d10802e08009eb01d22c804e0801337107538812e5933b401d402cfd4001e0ffb980040c67908000c08103e50004808042080016f02b944800c76815c00bc35ffd4009a14c178006e065d6403421e9a7800ac08001e7024180806e0bd394014819b60c006e082737d0000e8800c0815ee9000460802a1d4b84003a080f9a9000f7880120239ac0006,
  0x66a24000064c18240060c6292400a202851000708c9fd0008c080093523a6588006080147500d26480400776f40026a5f920002819b870004411843800120806cb300ff2c800a08004191011f0805404381800e4464a600126163f4401160801bef00a74880f608010c11e63dc813c3452640212020560007c029178002c0481d0002e0a4bb0100000c800e03d868000c0800029080004314008100820802fc301554c800608059890017708012082fa8300039c803e0800e210c2bf08058082548d0007208032080a3a500164c80a60800cc71d74b080e00801a3f00b6b081924af7a400be080003d4b3390805c08014d50025d8816862c308004c5f22f0007803a800002008333c10008c080ca080e2d30001d4800c0800b89015a448026484ca8000635a3bc00220b6298002001feb80010028a2800020807bf100e92c80b2,
  0x3352200026943fc4000a090780008610006c00640602c400240baec400480803feb00279c80661afd780008305b88000a080753b0057e480842dc9e400fc080037108003a100422500d20800d3d099b4082f6087c1400100800f2557264c801e0818bd50005b880140823f590004908018199220004e08000ef1b7ed4800ac8d750000e08035710048ec801c0a8f24003808015c500157480660800d81791da08082034224000c080015b051d1480080805df10197bc80ee176d48000e2611c4001208410f9000578801c08123470007e0801408005d1038df8804609d86c0014080a6f1008a6480040708cc00244d7144016201fbf001b0553650003c127cc802e2087c28500008482460f0af800b010fdd800ae080cb0900299c806c080365300a874801e09f73b70000088016b6e4f400122d43c8002a668a24004a,
  0x80cd1f00162482e85ca8fc00c608005ad00da488016080406d00039c801e082ad33000060802003f4a00004081e3d70017b880c008000bf08005cf0136c9000c082bc450000c0805c08052ab00867880300a2e38001c7471b000180800f4703d5c0800e08010f1001244804207726000043188b800b408000831289d080540281e8000c143a9000140805bf1029b188064089400006008009fd2b3a408026a8cb3c066c7b7144004208117d10047f8802e285e640030080010d01eb4c80060812739001050807e08009a9022d0480540debf40020080811d00de1c800a0800107ade878801e080006508001fd04c89d00180d061400721c2468000c080001fcaa490808c080686b004fd8802826bb780048080122b036438800c08034af000ae0800605a38400b44e5fac001e4de5900002188fcc005a1ac21800280c7518004e080017f01c3a4806201e7e80034,
  0x82194100021480580273fc00a808002930335048002268ad8002a76d2e4007c08021dd0019bc802c76f5dc002403e1740018020054003a28000054504f880140802c9f002c60800a03393c0020080018d080074f00c7050010080bcd10025ec803c08038d7001b84809c0806341000bc4803641f67001280c9dc0008a08010af0246c4801c01ded40032242a7001020803ba702697480640d2a4401ee6b5ce8015c080110b0322d082dc247fa8001c08006bb0029408018a8ddd0004a080118100252480160804e3501c2f0803209a302f00001480b21a5a58001e0803e2900a2cc800607e6c0001409947800421e8a34008a08002ef1984008034795018003c0800925005820804e09945c0014045e6c0040de12fc01023500e8011c43a6e0001c100002526188880426ecd0c011a12b790011608290bf000a9482d0,
  0x82bcd80030096f28b00001880b008135fd000f38819e0802d9d03ba448066080229d00236080240801a6b003ea88004100001108000fb196cb10090094ad000ec0842589000098805408003df0420b0800a080bafd0007a4803c1e414c00962ffd4800660800e2f66f24c804e08001190227d080420754d400f608006490d7be080660b7c9c003e084b70f0001e881660842935000174840e0537f00020021650006c08097510004d88108080b7050033c880360800869035e0480240800d6900ceec8042080524b0090b0802203f894000e7063f000649c4458007e08ffc4000e08003e500f8f0805a07d684011e08000e30cd860804a080048b004f34800ca74eb4002a08000b51461a0801e01d15c000c0360d4009008006530968748018ac322c0034080f5b100015c803008025cf00fffc80420802cb70263708066083d0af00003c80960800cb500124881acd87d600556080025904c83c808c,
  0x842f530004b0803e0800679324ebc80347de7ac001e037b3000266ef32400820800cf1178080805a030d74006c080312d02171480660802e9703ac08801408004cd08004ff0098010024084086d0002988040082e12f000498800208154d50006c4800a080064720cbe0801e080009503d41c803008018ad0059f4804403f94404300ee68c009c03be74002a04f290000289fd9400280807207004bcc809208016f7002bd880220b5b24009c08041ab02022c8050069994002e080163305fa60806058ec600278028d3000880801bef00e3a080240800d8d00f9a880440809ab700d9f08060080015d18043080481b45400036b40d94009a42c360001808007e1dc7bb08092081484f001034800a08001a33b3898800c080010115dce080bc0ec498010e43b97c03e20814a290001388012080dc610017ac80120802a4f055f80807a080098f406dfc80663df0c0001e7cf534008e,
  0x42e5ec00f80806fd7000494801608000651a7c90804e090cbcb0000248024157224005402873402cc0801ec700d2c4805e0800599b622f080e408044bf00034880500cfa58001c09a1d000a4a5b678007e0800b3f01d6fc806a0800f4f09bd1880f008005510b01788026538a5c001608070190068a08008077cb0000a08007578bf17c807804d6dc0192486bb80248105ea8003442f9f0000e08dadc00960800fd100fe78805408005b3059500802806dd70013a080046300ba648030080631d0003348012080021d8bdb18800c2b75a0001e1de0fc000a08030fb05feb0802a07de8c00d430128c04f2080033b031b50803608032f905e55c801c0a9541d00000c8014a93ffc006a54b1f0015602c04c0018080224b018c3c80420806e8101d79080aa080def1003d0481fe0800509120b608066367fc4003a080006d0800095304621003c08a1863000078803c,
  0x36966c00320808fc90002c88004080550d003e4080da06b864000c6e7374006608000530800101669ae90012080c95f00637c801e1067f8030a080064104617c806c12bf6404320800649076ba8805c0386c000400804eb5000540808405ee48000ed3f9ac002405380400483edaf40066d1e3e8006c08056b100d760802808013d9005fd0802a65b07400fe0800d8d007b8080640801843002b6880240802b3d00885080620801c2d0008548030056a2c001608002f559b3e080120cb46c000c077bec0014080112700179c803c05a07c001c09d7c4014c0800fb3001e74808a5b9d2003600800da300ae20806478e508003608001a308436c804a04119800240800a7b0196108064080025700e3b88036046b3c0078082b20100009c800805210c008a07b8380132d5751c00222b3e6000745102d8003c08019ed0038c0800a,
  0x394528002a058afc00400b3e440012080071334bb4080aa081302700163c817e0800167365bb0807e08003b3031704800829b6cc0022ace7e00008047f90001618eff4008401c43401f8080150500785480ae17aab003fc08149e900088880020c709e9000004800a080215f077b8080084306f0000608005cf004954801003147c00964c621800083f44380010080003b04840880500806f8f000d88803c0a3490000c5d27f800220db6fc00ea02262001401d09e0001e17594c00040288cc0014045cc40028080089b7148ac81340803be300e63c80480801f7512580c813617be0004c2080880301296c804408000fb00f91c800a08002c51a35e080d4d91ae80022151af4003208007c33016d0807e0306ec002a531040003401d5f800060800119080039701683d004a0809da500266880f408002dd00597080d2,
  0x81ad8900060c805c080052f0088cc80ee08016e114751084443a2528001408180a900140081a8080063d011250803009522df00003080980800e5d2b27a08006084475900006480180800b65005d2c8006080867500020880041a7510001a0800f7f2491f48022d31748000e85548400780824de500040c80061c8ac000360803b110006d480420ff7900022080051b010ca4800e080026500a2b0800a03eebc00f202d458007c0801cb7036f0080b6305d040052c262b000320eff84001008025e100f18c80740452b4017a08eadd900001082220df364057c0801867011c848012190cd0005a20f7c4005803a4f4000c08416510000b4800808003a90a628c80220803a510028e0803008000c102a30080d2080f455004614803c08007db115c748012055ec0000c03b9e80032080051700c92c805808631cf000054802059be74000c05177c000a74f4d80038,
  0x37ebc002a0381e002560824b9b00015c800601eee8002002654800040800c7300792080062cb4c40014080085f001b4480a8081c07900014c800a080003b0800419090559000c08006d90031b0805ca8e24800ac08047dd00fa208078317d30002c01d6a8002204d424001201f59000620800d690245b480162d924000ae08008ef042e7c81325a3c00003c08001c14d0d78821e08002e700502c80965ef520042c08003d1155978803c08000c10307f080400490b000149c2e180010080229d047dd880a80805399001a288036081e29b000144800805756c003c080f359000104801c69c4bc0020080438d00049c800c09daa400c60800a9700b06880a8080db7300062880220f171c00a8235adc01b0021f24003e889088001c082afd7000210804202c60400140800ddb00a72c800682fcb800047011f00084075dc80012,
  0x80892d0004cc800408105a1004104803007ca4c0020080ab73000b3c801208cab9700002880340cb730007802fd60002a08001b708001f300e79d00d208c7480026082edb90002cc8052cc22f800241bec70002c0800acf4d8e6880580482e80038080a7e3006cf8807cbf2380003c5ed928002408001cf00ad4080680800595147890800c0800d4f0027b880f0080374501527884a2080004907856482060804ecd000ad8800c0801b25032b908030264b30000a0bf1fc00860800dbd280750807808033eb000560807623274c01f803312c001262b6e0001408227690004b880340c4c50004a080215f0043fc805a080b7ef00641880100b482800120811999000a448008a92d24003008003d1008024800c032924000433708c002408000c50db54c80aa0543f800d016240801a0082383f00009880cc08012b50431e0836c0801db70095f880640800a75036cc08026,
  0x8410cf0001f4804809faf4002a080ba250048b8807c080046301fb60805c080013d0ca05880220e92a4000e0814669002c788010080036d074268800e080155f34689480820800ec30018a8807408009eb15532082b002bb000212063c1c00460430500402080082752f32c8024080b21f00216c805a4cb150000608020ef00eb8c805c080178d004e64802a080004324c1288010311e38004e201fcc000c08000650912e4800e1d2228001e08001af080044901715d00820800db7002ef8801a4a3e54000c0803ebf0005cc801e92ac80007008000b3080010703bd61001a08006d34e046c8022080eabb005688804e080042500621c806c08436a900003c803c2800005306e348302080080f042ec8803c080009d03cdc0800a080e369000b7c8080a6880c009a0800d2109b6588042080380b005e5c803206983000524ea9bc006e03ccd0000a35e9a4001408065a1000424813e08004e11d92b88360080d70b00263881aa,
  0x804d2f000624805607c8a0028008008f50083a08078080079d013d1080067fb69c000c03f1a40050082f2400761575c0000268057c00d208002dd0133e880c60804a3901cebc83360822031000fe0804676c734000c2d9a5c001a553778000c5e6810001c080028d05e128802a080f5cf0009e48008c1721c002808091f9004ac480a208033f100180080da0800f952d63ec812608002a500ac00817a02690c01923f5ba8018402c8e00024080279b00d5a880060801d530035dc80123d0de8000c0801639003bd0807208002a505868c800c0801a89003444803c08052eb00210c80c60803e2f026b508108080010f08003df012e410008080003d191270802a32557c008415ba2c004e03b708004c347ee001400800125080013900f7a100040800943106818800c0c6000001e03d344009c0827dab00030c807a080b839004eb882880802e3701fce8815408191d7001c208032,
  0x34752c0042080a2bb002508801408004cd01df6080468d354c001e0839d5d000438801e08000c521b1b480f20fe9f8020a03a274030c081a10700034c800a083c22d00004881700801849029cd8800608001252a9c1c800404512c007e14b668007e1b5b8c009601c6e00078bef890000608006df002094803608001eb0541f8809c080002b986700800c043398001e0801a0500123c803c0b0a8400a801b4a4003c51e6f400120801fff0022c8800eccfe74000c0322fc002408073df0001f4800c096eb40016080930b0004688006080020b58839c805a0815be1002e68803e0800acf00f134805808017410fce0480b40800823045c54808a08000e31261e0804ac982b400f608012d1001420804c13a598022a0859ff900016c80043367d4000208023350006f88078064808001c0800293036780806c62d1f8001268e80c002c01cb5c0010,
  0x33320001608005c908005d10041dd000802da54014e0800eef17b818803c0864397000150806c08007611b5508807810f42800e026c8b8005a9872ec02c4068e6c01f00a76ec500000c8056080384b009c80802e9bba7c009619831800020991e4000c08012b500859c80280371c4001e082ed03000510801a080092b0156bc8030080351700a5f4801e0284800046080091d0134dc802a01e960003e02a2e4005a08026cb00f590804608056f30006b4807e05faa800420205140150082e6c300029481380802cb301b96c843ab85aa0006c0805cd70208b8801208038ff00a9c4808408002ab0057ac80240800ab500e26c804603da280042028e0c003208043eb000da0806a08008db0b01e4802c08004c17f058c800603fc28014e08001c900c66c804e08002f9043290804201fcec001edc12b0007a08081af001e64803c0815f3500035c8064085ba3f00003c8018,
  0x28002800222b5504005420af5400320800abd001a488172095109300000c80a41cbdb4016608038650296d082a230c97c001003fb4c00a20802f2701dc8880380328a8000cba2fc003f008bc5ff000020804808000d3156710801204e3bc006a5b3cc80030080035900c258803c0800ac100450080080800049109a50804616d58c002003c4540030080019903ce24801c23b85400201efa3c0004080155f01298480500800be972cc14800a0654300024080040f047ec880320800869008534809a08000ef1d769080a803e46000ec02fa68002408021f50c0ac0802809617c5000030804ab30744004269f338028e22155400b4c851b40040080008b08000e90bb86d003e08002870074f8800408001f3038d908096479bd4004a080300d008d50802808000e308000f10593414030080005308003fb0d00210018082ba8f00015080364ebea4009c0848a1f0000548176,
  0x827859000738802c080047f00e860802a0801ae3001694807208003d108004490055b9004610e7ec005608008239d16b0801c08018b30037988006088d1c001e192b10005a6652bc001a01dd08003a0895cb70000848060080081509c45c804e15bfe80074401f90000406a188003c0bc310004e081b49700012c80320801993002d50808e06f6b4004208031c7004230803e08024fb0109dc806672f45803de0804553000cf482b241b418000a5d5ff4001e06cfd800449b4b500028080004f0c0c6080d2080624b0053ac80480800df3455f64803208072710041a8803a0dc1f4003c0bc994004e080003d08002cf10200100a26b349c001805241c000608000a3067980808408051790004f880480800377078a0880300800f5b004ab8803c080a4ef002e50806c03cf78000e08227b1000fc480780f452c001802b36c000408009f708df9c807e02a5e80020,
  0x800a13002bb081ee025d2401f6082f3a10003a880a80800455080067900664901facb917400060803eb9005b78806a585084001208003b300c0c080680805a2901c0d0801609b9ae100000c800e0802ac50751b8802a080051b1e08d4803a053be0003808062ad00049080100800f670013b08068080112d00ad80800a080bb4f00150c800895b06c011a080041b011888809408001a336a800818e0800ce300268481420248a003081d2af001260803cc7018aac8174082eac007e1514e0007c08084af0003d88006081a8f70000b48078080010702001c80020800d550025b880240f98600052080280307eb9480541a3eec007e0800cbb0bfdd8800c01e480000808000a308001df1360f1003013c3d00060080014b28af90800a0801183001e9c804e0c4aa0001e080214f05aedc801a9d381000e203498c000807151c04ce01f84002820813c910013dc80100804b0b00102c805a08000ef0d0bd88018,
  0x80142f0ca5f08030080015d08002590c07b1008a08001b1080022d00f6b5015e08003ad2d08e083f608656c00ba2d934000ac0d8e28008c023410022e55903c004008105670012cc804208756bf000030805a02552400840800edb2702048014062494003a0803413000558800c080026509f60080140249c8004e0c8c1400104855a4005a1000017c6e388800e0802da900e92480100800e750a69bc803226619800300a68115000008801c087f9b70000f0819e083e93900039c81ee1d1698014e082059300093c81d6082d0010008f080ba02f95c0022333a680098040988000a08000670800133370f450006030228008608244f30000c480c40459fc00aa08025190597e0803c0813d330030988030080044f0dc0e881540801e7104ed20801802925000443a7348005439fa000088080082901b03080a22bff8c008c10bc1c001c080003d087dd480bc40037c000a,
  0x8011f5001608800e356dc400ba202bc80184bb63b001dc0800841007208815a081b4f1000b048014080047f01a32480220810d3f000648800ec10c840046080156b018630800e03a654006a08107c300012081e60801a0303f2f4802c08026b30146fc80360800e8f042410807001c770007e08145210001a480aa13696000f050bf4001c60800f4d001d7c800638fb08003602d774001402b6840024080013701ab1c80360803463005720801e5ab62c000a0534f000120800335080d9c808a0800a213f8a18824c1079400074185548019e0800223009884806409bf54500000c802c0803b1b00be3480c6084233b00019080646f3a380116080637d000aac80d214da88018c0804bbb0007c080303a12a000480801e07025c30802808516b500030080900802b6d0a2de0803c0802fab043188801808007cf008ad8807a080028d011dac80045301840018099e11500000c801e,
  0x80079d008f84803410949400080800445030304805a08a0b85000028804e08390c001601e5a0000e0801c8d04e20c804608000a70e0ce880680875af1000098802e0806fa30076148074081e0a900008c801e026408001e0801e1301e064801603bd00002401a7a8006611c5ec000209d815f000008805808008e902df78801e085aac005003c0dc002208017770b9f5881820801f1b00b1bc81440338440166080018d02e5c080261c72940004080187f00312c803c0801b7300381c827ca7b05c0264111564001e35d8e80024226cb000a218a7f4003c0e4ad4001808045d9001e6c800808028f703943c80600800d4f0026ec8070080457d02f1fc800e15a19800543eef30002a178a2c012a0801d710abc1880b408072f5012b40804a1969cc00844a030c00300800f95003f94808a0804a5d016d50803046549000221491cc0012,
  0x5e98580088977f88006e08001393fff04834235c3c804b60844489000134801c0800f6b0eb734800c26e23c0006080009534bc00800e7a79ec0006080b2630050c8801e083f10f000064801e06c8e0009a0802209011a848090081727900080480180898cdb000054801e080004908000ad2d0c610062029a7c006c0800529538f348028080014b4299fc802003e4f4006408001f7080026501647d001e0801127000ff0802a1a826c00060844585000270803e080394102065c8034093208f00000c8078084248100009c80320303f80042082562d00043c80e20800167a673d0835a0800e35007254801e242460045237cc840028080035900a0d4801a17eef8003c89d8000010080007f0800581032fa1000801fb10005e11ffac00a80806a37005514806802dcf4001c70005c001a0802d1f00d7088090c6d1780042080024b4272c480045b8bf400080801b23005bcc80280856c0b00003c8014,
  0x808f8d00242080880801877000990807ed07eec00aa02ef4001bc0800a57002258808a4460bc000c289fac00100c7ca4006e0334a00004052f980006080769f004434817408c709d0000548062080003d0c7e20803a0802b8d005574800c08011d1080e4480a82193e40068080808f0130dc85200803ca7000534818208000130c8e108018080496902fb40806a080027799bcf48080042d840004080cdfd0001d4807e80e128003628dfc400981e69c4003a0e3fb8000223c234003c0802f05000e14800a37b40800060813297000924809816a8840010194ea4001a0b6a3800300fc5d80100080463902a1388042080759100930c8074934c0c002808015171b81cc806c5959ec000e08000ad040148801c080009d080010d047c710014080009508004c103fbd9005a0800c1103230c808e083ebbd0000a880920fc1e400d208007c30d1ef0800c08006f7315b788030,
  0x9b21c4005608003970fe50080be08028bb00674480d4083c347000604804608010e70089d08062089b97d0000c480520804ccd00043881c408013f30081e0810c6cd608044c7f05d0007608058b500132c800e08241a90010e8802a0802bbd018eec809cc64fe40012080166f000e988016080125302e7ac80364fd0a000080800d13002f9080a00808285000630804208001390192b48036080031d0179a08006080027706a8cc8020081202b00017c8012037bb0000a14919c006008000830deda4814a0800cf11b42a8833c0800f4d024ab080140801b91004d988078023888001e0812cf7000b74804ea906a0003a0800043080059903eba501d0599c6c001c080052901433480200802813000b24819608012b3001f98815608100fd00012c800e5cf860002408013370063388030c376b800180800fa3002bb8800c0703d0004c08005db038bf88050080031d006928819e08001912ac02c800408003f1021eac8092083aff30000b08018,
  0x8244d50003e48086099c4e900001080360801a7b0a20dc803c0c5b9f50000048046080248500d08081202000007245f408072147414006e080024b08005e7012281006c9ee658009c09e815300001084060f006c00a29a79a0002c0a04f8007e080127d00233c803401cecc000808000bf08001610da355000c8f26b400605b9814003404a4840048080007fc5697c8012080327504f560807a941abc007e0805e57001030800c0802f4b0a30e880de08074b9009c94801608000e3080026b047071006820452002fa154d0c009a01c87800380800101054e98800c0813c7f001ab080580804d8d0012c0805c080952d0002788024080c8d5006ec0801607047c00680801039006f34807608017c9000fd8806e081237100010c802408024cd01dfb4807c1b9564002608091ed000910806408008dd1d91d880b408000c5044340800818c1f00156080065b01bc4c803a1d7990000c9e99b80020b94a280046,
  0x800d8d0039c880100803661003e5880440ab0800004a7da0800b4046cb005580800047080020b04ea21031808253f7000210801417aec800341355a00050080002b0f2f00802e2b50840026080076d6a3528804201bc5c001e080157f044e48801e08002c508007cd007c6500280800a8b026b2c80620880dad000038801c080001f08005cb079d11002602018c0042087216100004080300978e8f000020804e088c840016043cc8008a080042d132aa480320b2520001208099e5000304802454d424009a080068302d900801453bb58002208000a30b8a648042080652f000270824e3611bc045c080069d04535c801e01ad80003a22b54c00121000161012c7880180802cb3001458800e01a17c007e08271fd000b60801c080010f088b4881320800581020fc4800c08020ed04824c80140811117000f8c81203e4dcc00340ff99c0020080786d0075dc802e1c2d800014042b98002e,
  0x805035000bc88178081e9f500055881800843def000198800c080003508001cd10266100020dbc74001285469800b44f63700064080139d133c388062080595700ffbc800a08045e30007b0802002f210000c0654680070029718000609f81c00022dc27800520803847014c7c8014080169f011ccc806c06fc14000c08011ab003334800608009f50267a0801e0ebe74002806df74009e080c88f000298802a08013c317f8cc8016c84ac803300801e4f036f7881a60222f4011802349c019a081e90d000cf883d827b04800100c31680002080016f0147ac801036a914001a0819d650001a0801808002412b4890803c080020b011798800a08000c14f48d4800202d6e000280801dd71b0b70800c08016eb001a288002080383300055c80060800b89005f78800a081b0b90000b480180438cc001401b374007808a9a400400838179000084806e46de700024,
  0x1c7f801ae05a27c002c60873400420800bf5012460804265758400160808ce900c63080020569cc00a604f92001021746b4009608003f1006210801a2061a4002e161ca0002c12b07800240a03c000c04391c000101660e0001a08494390003f4805e080221b003450806e08009a300193480720805c7701783081f60800f290227dc8062bed54000be080094901175484b8083fa4500033480a80800ffb0050248016080205f0090d8807a15169c001607f998000e080d5f5000f34800c91fdd4001c08001b100dfbc8054080abfb00746480304691dc001419fd0c00040800c6101d8d4802608426bb0000b8800a729f6c007a0800a9f002cc0803c08006553e79b8804e08002f902585c802e08bc50002408010a501e2b88006080014b040efc803208300230006b8800c07b0800070080064d003d208180080696b01ae20848c0801d9f09b1a880b0,
  0x300e94006c080006b08331c8006080097102226080562f830c000a0839a000840dc698016801a7d800440802e3f005c80804e15badc00102a1efc003801e1f4014899b724011a080014b01ec3082d803712000187e71300058080075786f10080664dee8400088c36ec008a080bfcf0044f08064080121f0d3f9882180801307000ec880400213a8000208007d300800c803608003cb08003d7009ed900820348540014051f3401480fb8d4000c0800af3001ac4807432dfd40036020000005408374e30003388040080032b0905b880bc0800d0f39c1a080e856e9500050080aca9000590801208000530553fc802a039de800300804bdf001bf8824409e25002f0b213f0004c0801e2b0077e880428b5684001a0800ef90150e0801c085038009619740c001808009d92b787480620800b650131c8801208016eb01055c8006,
  0x290280050730778000a08df99d000024800208077f30025c0801008000c101b1208012080245f001074817408e1d9700003c802c0801d3f0020b480b22c6628003e66dd2c00e408008db00884c803c1b6914002eafc5c0019a1b3874009a086c280026cb3af4008201d8f8000e08004fd00c77c8088080003b043fbc801e080c25d0001e0801825c5f000240ca0f8005c9f45b0003c08036d1025978802808005a70071b8835002870801e0080163300917880460801cb700af8c803608001fd8200b0800603b22c001419150400180804a7d01da8c80060b9d20005808121db002af0800c0800eef01a748800e0801d2110ba248004080051700b19c8078c80a0c025408016e124dfdc80d277b3d8008a1a6f3c00160800161038028805a0630cc001a0800509007c1080d666965400500807b77001ba482580808803001b0480580b2e540030,
  0x80077307efc0808c0801093018de8803008000fb01e1588006c31474000cae815c001623707800060801223007b5480722418d8001e0800e2f003234803c080161311a63c804208001d308004cd00d0b1003c0800139012fa88386080747b01104480c608037ab043fc08084085833f00020880941a8b900020a7f210001e080085d0f17d482faa7f1e0012c080013901a7c8800a6adba400240800b8d00153c801807dbd4004805a11400180801997143e14807e080179f0d15808006080004303a3a4806208008ef584dd08004081a7d10021188012080c0bb001554802a2a6f9000440802c8103db0880c608a9fd90000c48118089691900005482ae08004cf166ab080e408000b3048fb880940800c61076b60800c03e598000208005f300ea34804e080122b1833b8807e02ab2400248eb8d4000a1e1ad000060800c5f06893480200801b830025ac84c20817d0d00014080e808044db00fab0800c1177380030,
  0x38960006a080683b0002c480124066c8012808001b101d6d880248e9b10005e082b6df00009c803c08009490a2984808c083463d0006948022032940001e080074f56e3ec801a080dc31002c9081b0082e41b00005082b20801871094ebc810208011f503bca88016080215f00120c8018100000d080015131380d407e0813ef10000f0803208086e9000cbc8124080130d001ca480a20800557005f4080c60802ed300afbc805c08bde9500005c805a14ea98001008092d700c1988090050f88005407086000181b47d0004408068ef003278806421af2000de2bf1f40014663644000609ce36700001080100d9d100006080004f079af48002080121f0be24080663454b4027008006a176e2d4809a080144500bbe08006080c5750018b4801e08018d90113e8826c0e0a40019e04976c01fc7ad924003c31428c002c0805a5b00bbac807608012bf17f3d08002080585501dd348042081d8550004888004,
  0x803f3d002654818608a904b000038809c080165501013080acd05348005a14a8dc0006080ec51000108801e0ae29400900801feb00f8dc803e08016f9001a80852662cb44008c9fc754001c0b1864001e0d8798002008052a500297880101b289800380e6d68001e08000c50af364807c080116f09e66480143ebaa4000a080a5d90054a8801802fad800300ad0e8005008017ff0793d8803c0824ee9000140813008006fd00d1a080920800c3120db2c8016082c00f0001b080a202024400f80808c9f0003bc801c08009c71f3a4c801e080008b02fe68806c080006703e430803e028d0c018408836dd000144823c04f31c03d86a84dc0018098397900001c802a08002f901dce0800a0800209015fcc801e0804b13000a50803c08037c900223880485d76080062080058102fe04803408001b121ac2c802a08bbd8007408022250006e0803a0800049080017b0fa91500a4043dec0042,
  0xc2d714002008009599dcf4c80de0801fff00263880ac080007f0800083025831021208031610608448022080028301960881a4082dd9100072080a480b64800522425740222080003508001bb124711000c067c08001a1311740084045754004e26a100001837723000ca0806b870039848062041a98003004116800485c0fc800240ac7c000340da0e80012085524004a35fba0002408735fd000058801608000670800095036f25001408f5fc001e0f741800043e5ec00050080071f02f320807c19678801584dc8d8023a0a31840066084e6770001e880469f4b6c001430194c00ba08000e502afd080940810ad70001c8803c2f53b0002008003290695f0813008006b902db108092ccc3ec001608000f100fc00801208044a500bbbc803208026cb0fe678801c08017a50282c080360800443066ad48080081e840030080b6ef002aec8060,
  0x8031ed007a6c80840800a9f012a6c80b4080014b0483bc8096bee4a8003a08002ef360eac80440800233015e0c801e08069e5016c70804808843dd000140805408013ed004778806c08008cb00c2c0800c41ec78001808d75800340801ce10087f0802001d2f0000a081e3a900069c8026034f3000360800ae71a4b84805a5860d000640800dbd10a4d8817605c55400facfc288002a70f47c0072673890002608015d7001a448012080154901fb80805408165c70002d8802226e55404f85b14cc02124fdf80002adc241c001617af00000608037f700639c8090080026500bbec804aac1740001803e230001207d53c00cc0b0d8c0028080099b04050c8096056da800067741ec000e744130003654bee40028073854000e080017b080040902c649003c0803139022de080880800b7b002370800e088cf1b00001c8060042c140028,
  0x22917c00ce08268cd00029880cc08000e5080015b0106a101c806af100244081a6a1000678806608022b707e48c8032080107902168880180802e01015c08802802fcb800600d3428005c039fe00102080086904a72c80120800cb500afa8800a0813391000e04803c080184300429c801819cbe400c6080006d080020b0da251005a38232c00800810e2b0001b4812c0801db300174480a608005fb02ce0880e42151f00102080008905f94c8020080033b72ba7c801028fdf400380b266c00780684ec00be080107b007a10825208016bd0638dc803c421a4c001e20d6d8002008043a90006b880fc080152500e6c0815a428bbc008408002bd350afc802c08007c3034324802e0800161014cd0804a092748f00001c80060800d8b014f5080360803e4100d1d4805a0956a1300001081e406b1d801aa08167d70000e4808c08002d7006854801801fcdc00521f948800081cbf28000c08004cf003b60801e,
  0x9a5428000608009f7002a948016b266e0006008082070016e0805c080023b08008c30087c900040801de100c720800e083262100043c806608023c9000b68802814a168000e080539f002fb4806418d46400966a6de8008004826800521ca01c0108852f24002c1be6a40028363174008c08077f900086c800a0807d1d00027080080800a6f09b140801e08006534bc8148082552a80005a080574d0123cc80480357fc00241fc31401323e61f002880800c83001f8081b8080103d009590817e34fe0c00d808020a1016c7480b42000007588e648030080144522a334803e08000fb035020801c7350a8005696ccac0018c7ea3c001608000712a5ee0802c0aa05ff000008803c080004308000ad043b11006a0800b11869ebc80fe0b17c000227918740002081cb73000578803a76689c00568657080024080022d31c6d08048038000001208004bd0130c48124,
  0x71750000c08039fb0009f8800a277b0c000808001614cc96c80480563140028088a4c03e0080018d021d3c800608020330485a8800a09fa7400368a9888004e01a63401d608000c708001bb03c44102c20800abd4a049c802a080484701ed9880180813c870001988026080d4b1000b9c800c44e57400046fdb24003e0822d1b000730802208014a1026b448054263fac00a208019310058208096080669700e574802608006419f6c28804008021c7103a28801a1b565400a6080122900e4a8802c08489bb00011080ae08166a500029c80c008001b108001cd038d65002403ae44002208076f100097880062013cc005498ac84000e08007c9a6f3b8831c419520028a71a004025e082d833000050825208116950002748010379bb40014143c14000a11dff0000c0c06780006080121d0719dc8006045720007e1cca6400480681e4000608001393c30a88038,
  0x8004fd12fbb880060800f4f134e74800c01af0400a2082657b00009080c6080b885000924801803624c0036133a88003c080831b002cd0804808067bd016bc08008080545300d190800c08047ed0117388126037b34007c084377700033c80208981cc006c14b5440136443010034208000970320ac8026080055700ed80801808026650423d0807c1708c8002a08003d10092f4802c033dfc00c6c7012000480b91b00040080586f0036908074049838001008000e5031128806e076e94000436dd94006208008e10d8920802808005f3031170818c0800c9503d0f88282080052f1bbb74800e085f183000158802258bffc0032080201b02339080360800bcb0192ec802a12077000108331f0002619903c0052080d16b001860800295d7ac002e080003b08004d50693010192080f2bf000b7c81bc02d3cc00fe03e5e800840316a000360802fc30017ec8042,
  0x670fa400081b844c006c0240ec004c089b8c02160800511008a9080ec0800607009278801c1473c0000c08007c9022fc8800e080139300127c801e17ad30004604be04021804b5fc0060080011901dd44829808016970e51f480a8691bcc0008080043f003aac821a0830ffb00045080147f0658000c080782b000230800a084f1e30000b480081e56840034080002f07d9c4802a08041bf032490804208116ab000bc4801408041b70004ac802a08007510156d0803408f8ffb00001880620869fc006408011391c418480681c98bc0046080b639000de080061350240012080657d00a890802a080046901604480200841a7100004c83b409c25c020a0802f4d0063e0813e1f5f7c032a0801a2f0066d08012041b8400221213680002080240b03074c80100e5ca4002602bb98006a081756d0002ac801e080040f2d9cd8801811608800662c6d84002a,
  0x800071048e00807c0952f8001e08006234356e480240c8e1401bc01e2dc00020800e8f3b0948801e01f0540028081098b00030c80a209fdde300001882a0080619d017a7881202c93e800140800b5162a8b0809c08020ef007c78805a0802a1d0ba17c8024095bb1500001c8022082ccb100064880601e15a800446646f00028b2f380002013dec00060129f80003a33d104003e0800b93644a1080e4541928007c0800059656eb0800c0bbd88003008031c7012cd8804808047230012a88062081108300029c81f2260de00172391c14001803036c00540800bf514de3480b61f58d8011a1475b403dc2b4904001e02ed10002ad5d86c0032025538002408e561f000070800a080022d00ad64800e081125d000160807e3e230c015408000ad045c9c805608026ad003ef0802e2ba28c00500857f65000064803408093e50007d48078,
  0x809ac7004d80827008001990175a0816e080029332ba54805865abf40018080e94b003ec480620809b6f000aa08028080008313ddf0803001b1b000b4b0f9b8001408001a58ce0a0802e0369cc00bc080edd700121c801602f6a000600803a030299a0804e07c5b40042080004f080011510b6014036080016f0800251042ead005602ebb800a8085dd15000098802808043f9007818805601da340016080138720067080544837c8004219772400a80a3314001408038ff00149c830413c20c016a02581000ee08086390006548032080253103b83082f20800e0923b224822a29f6c8000c1a13a0000408036310004988030080fae7000678806c0800da31c5de080020cb2e5b00000480160800e27004b9080141b40d80036989a34000a0326e8001a07cad4000612c2f80058080d6c30007c8804208002c503153c8074336184000a080dcf900214882240abfb001c8,
  0x2fdc000380e4e30000a08034ff04e714800c0839ab10002c4800808047990020e48094080134f00194480b6088b80010c08ea88003c340b9000061cf6bc002c08001a303d5dc800c08002f902614c800401b39c00320803173003a888046081c3390003cc800e0803ea10090e080ae080155f0696d4808801fb8401ee03ea28000c11f000001c6876d800d208003a16b076c800207b9a00190510f000342023cc400b0080281301760c801008bc2c000c08053ab01263c801a528dd000460803d9d0071f4804ac7aa7000282d4a40017402f92800860a243c00420801319012a88801208000df085054813608009a301c1b880263a3504002a09e753100000880246a89b000420800ce50ad74c806c08021e511dde4803008378bf000104824402592c0002327a180006b1059c00484c6774003c09e9503000014823a,
  0x8003df0040c880141aed800024021788002232a054015808002dd023ffc80300800d0f0284ec801829198c00180893dc90000448066080033b5f82c8801e080015101561c8018092e4c002e024090009e08020770007dc80ac17981400c62003d0003e0e57a4001e047f1800a803cf5800c408009eb0d92c0800e08092ad0024c481ceb55338044a080e2af000bfc8022de135000300817b4f0000f0807a080224b05bd5c80303e8474002813158c0018080357100603c800e59392000523847bc00a4a91b64002242ff30000601e7a4009c080018d020ea4804471dab4003c08156a700031c806a3bbab800060800425019794801e080033710dd30804e0800e9b018d7480608196cc00121389f00020081e335000170802208006dfa63f5c8072776538001470fac000dc3f352802967fbfdc038e,
  0x803f5f0009b8802410589000040800ceb1a9c8880666c03cc000e099532300002080400802a8302cbe080ae52d1e401220349c003360805e39001f3c84021397f0003608056c0076085a98b000228800608001c10d34f4800e080026b1e8030801e3ba16c00581b19bc00960211380036090234000e037df0003c2fed080060044998001c100003d81dec080380bfe90002e080326f01c464804201ce30000c08001bb0c4488804e3dfc5c002a07c15800b0d994480004da3280002456e218002a080065b04a31c809e100002f761d9880220801edd0075fc81ce080042500544880181000013ad57e880203583d8001c0a6e6000b0080071300de40801c08049370004988006442b24002016ecd400f00800a99007cc480700806a690046d480b428cdac042008010911224fc80243c3ccc003c080a43b0073d48036,
  0x5fcc8c001e11b918011808369050000a880140800c5b006b00807608002e3004d64803c080107308199c80080800823d8b6fc801208007eb02ac0880280806053004d88801a3de784013c080065515570c824e083041300019083367d92e4014a080006d146930802a10f39400ee080135700b6a0800208004a30fccbc801c31da5400080a35d400040ccb940024176cf400300929ce300000c802c08003a100658c804e14f7d0001c083a48001a01c4740088080004308001753c8afd0054083d69700024c807213810800200800e712ce0488004080002b3cde608056082a47900035c80e809e4abd00000c81742e6bb401a0080058101b27480b8080055d0076ec822e03a3b002240800bdd034648802808009efb05518802642aa4400060800565006800804e07bf1c004e0807a1b000e38801208002b3025ed4806a0813ccd002790804a0807e6b00991c806a0800b03b07ca88018cad1a80050,
  0x8363f50001e8801c080359b000e4080b408004cd0412c88066469c74002603154000e4080103f001dd8801801cce801c001c428013e0800049080037714867500c002f67c00140801d7d04e844802e0e5008001a0800e2f00369480224953f000780800059202fe0800e20807c000612c368008801c518004a083b0db0005fc8052080089b007ad0803e0802e01002174807812764c00480416bc00060801307091528835e08003e5078b3480120801d350c9b588030257fb8021e080aeb900a5dc81d412047c00ae039b08005a080371b00757c8028080097701bb4c800c0802e0301ac04800834612c00280927b2b000024805608004e1007340807008000c521066080b63e2ea400600c445c00ca0800b9b030a208008080149934d270806a0827b21000d14801e08000250800035b97901005a0a0abe700000c80a40801e0100148480e803968400a80556bc0096029c580092,
  0xd47b8c00185f326c00040802c230098648014230fec004c0800d4f05a5c480300800acf0049bc8024239b44015008003a90202bc82120803bb70161608012080162503effc802408002efa6317480220800b93028dd08032083565d00016c801ecdf3d0001c0908580192055dc40012080006d05703080180585600060080698900186080a20807aa1000504804e1f7700004e080694f00a494819e2b40e802cc39e4b0003c2883f8000a0df71c002a355e30007a0c351990000048006103db0004c08163db00022880240528f00086041bac018c3d2c8c01ea097ba800440801247007310800608024bb01ecc480b208004d50055e0806e0802149000f34803008d1695000064802808025b100d14c80de080b201002e38804408001d31f85b080b208004490389ac800e0826dbf0000b082682f5740004808039fb00eb50800208004270051ec802a0803373000ff880f0,
  0x80033b0134e8806e08003e501309c8082c4abf8002a0802e25018e4c802a08001cf036660801808010f12383b0807204830c004408008dd016634806408000a308002dd03519d000808017c906b914803c0800e87115ff4801e0fcae8002a53195c0034080983b00086480c66a76100026164b64001054a9bc0008080071f206d4c80521e4ad000b003caf000a0080002f08001f3089a31042808005577540a083420800e3b00d10c8040041cdc000c34ad54001a0802ff5000550801c08060790006a8809008025cf02434880140800907004bd0805ab4b2cc00300a86ec0016040d10008409c918003808009a308acc8803c08007c90dd3608022beae8c000e0d09c0001815bab0000a081d2c004408009d9004fc4800408051e30008dc800e3364100090080e17f00025081140807c07005e4880700800ae5af0c088398087a77100002881f80800be10026a8801c08006d300e7308026,
  0x3387800902e52d800a00eac78017c080097122abd080a0080f5950034b08006080286100230480d2080026b08004bd00b161002a080990d000384802a02b128001e08833f300006c803c0801c5503945c801a08018d7001ff08048080bb0900050080d008016690292e081c4080183b00e3a88168632f68026a26a2440078080c59f0006d480100801e2b00152480a80800df30eda8c8002041290003a086bed500006c800c0802f2700708c806c080439304794c8008243e0c002208006171e844880060803457000ce480960800095038d60802c25af18000401de800024085e17b0001c8803208010691c3db4808a79d840002808000b50a8ff0806c0871acb000168810808000df0800115013f0901d00811db500068880d8077828001c08007b503ba00800808045c70205308012080e8bd000a048046080666100c9c0800c0803095021d6886b02c4c68004c08ff2c9000030800e081884000a080013949a1008032037bbc003a,
  0x8004c74d719c8006024f5800b4081d0590000e08048080040f0046f0803c08006f1658d08801602a1a4007e08010a5001650819a98a40c01ae21cea00038683ff0043c08004c70295f88050087176b0000f88034050370002c080025100aa68801008018f51ebbf88012088a6cb000024804a08001af0800551008bc1001608010c100123c807e08000970800287076189000c037680007803753000500801949002110803002567000367968bc019ed884280214080042d269940802aa19c340006080082300be2080020800a8500f4248076080303b000d50800e0802d4900056c801608001c903cdc880628bc634001e31313800062ba4ac009a03c5b8003c080009701c2908032267d4c042a213f78005c0800137294a00801e34162400a808082b50006c48016082b4470008e8801e08036af010374801208004e100928880b0087f88000408047ed025680806e0800ceb001724801e,
  0x800139012414808021fb5c00060800737005a088052080f223000d5c803208044290140f080040801b6501300880960a8774007216cab8007a080042d00e68c80165bd1180032081a0830000a48426020c9802400800b2d00e948824608152210011cc80700496a40024d6464c0014082b0210000dc800a198a98003c08000fb96e8808030086a0c9000060800608006cd18029480180816cc001e0800b9b1f0a28806e08004a903338c80c4080d23b000ad48026080027709f2f880be046584007a0804e4f0073b88010080629f010e78822e080939500039c802012df54003a0823080066080dff10023dc8020020b940010259df4000208001af08003c700bb59001c08010a300903080140858849000098818a1923e404d0266564011e97eac800e0bf59b8001808034bb006938801008c88d5000018801a0804a81004aec803a08004930800653005d61002a08069d3000e4c8012080ede50020b8804a,
  0x3f1400018080594502fdb080282dc9c0000c0869863000078807a08a1a5f00002c8396300958005a034f6c02c812009c01460800035050288802e0803fd30091bc801899e4fc002c02f434002a0800de7001a00801008007cf43c56080360859deb000174802608001f3554e188028216fa8001e28680c0066033030003808001fd3f8fe0800a1b40a40014080416b0381bc80940802e3702a87c80900801039005e5c80aa0800dab3899a8824a113484021e0800a5777a5d8801eb2ba4c0048b1f89c001610000110800185117b41002607a27c001213259000042c3f8800260d337c001c01c41c000e0800071080017b067469017a0293fc037cb8e7bc0018a1ea0400320a9dd4b000008801608003b30a54ec80020800ddb4ee7f8800a4fee64000803dd24000401e54c004407ed1c00460805e39021a68801e08006bb08031c800c,
  0x8001b708004a900cbed001602bed80036804dec011c080235102d0c4800c08002a50e5144800a080013704345880180800295009d98800c3715e000260800527ad3954807e08000ad0182f8802e36b7e4003e0880389000040850a9caab4000c0800eb92a535c843c40830c003208003b909cd7880220806ebd001314801e080011b1abde8802a21c39c002c08859150000a4800a08000a7091218801e1f1e440014089849700002c802a447dc0000a0800083080015d02d925003279bc38000a084289b00003c80140806139002d8c803c1ee63c0022384390001ad99504001e08020270e65a0809a3dafdc003005bbfc0006733a40005001a660014a08001f319eebc80040803f3d02db94800608b59ab00001880900800257012018800cae48c00008080064d00e630802831a9a0001e66b22c003e0c90c80004083a187000420801e0800c9553df9c80180810645000444807a,
  0x80bacb00af4084da081f1390003d480540800233c72fd480122fbe4001c21de7e4001c080d21100012c8020080166d001574801c0824e710000b4804e09873000b4080031300de1880600bc8c800068ba22c005a08007c904fe48803008009ef68a0a8803224a5ac00160800f674511b8802601d87c00100811381001ee48030080022d019224804208456e300004880840e2a40002c566138010e08093f700998c801c088674000c080beb7002394800e79d6600060080020b00b6e0800a35e1940068080047f08004a300507500706459240224080260b01de248016080041b01e70886802db1680012033eec0042080187d0079c0802e19e7bc00180803c35001a6480061eea48007e20f3dc002c080298303ed94805e080043f140748801e080048b03bea4800c080003dd7a56480c212b4400004d23be8002a0ab4140020,
]

theorem S0 : RSFrame.seg 52999838000000 52999838997476 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410000404514504504014514414514514514510514504114510514414510514514514114114504114514514114114110514514114404514410514514514114404104410514514511555514114555515555514554555515555555555554511555555555551514554555555555555554555555555515555515555555555555555555555551455555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999837991808 0x0 D0 7642 = true := by decide +kernel

theorem F : RSFrame.finOK 52999838000000 52999839000000 52999838997476 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010410000404514504504014514414514514514510514504114510514414510514514514114114504114514514114114110514514114404514410514514514114404104410514514511555514114555515555514554555515555555555554511555555555551514554555555555555554555555555515555515555555555555555555555551455555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999838 * 1000000 ≤ n → n < 52999839 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999838000000 52999837991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999838 <= b) (hhi : b < 52999839) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999838 52999839 RSData.cov b hb hlo hhi
