-- Prove2me | Definitions.hex_d0.hex_c9.Def_RSFrame_grp14_lib
-- name    : RSFrame_grp14_lib
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-19T03:48:11.420299+00:00
-- url     : https://prove2.me/theorems/d0c9d9eb-e98e-519d-970a-6ac05dae9c4a
-- title:
--   RSFrame reusable block-certificate framework (grp14)
-- statement:
--   Reusable Lean framework for Pocklington block certificates: modular exponentiation, prime-of-coprime lemmas, segment/final soundness and coverage. No block-specific data.
-- source:
--   Richstein (2001) segmented sieve framework, generalized

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 1000000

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

/-- the top pool: the product of the primes up to `77383`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 77383]` shares a factor with it. -/
def PR : ℕ := 0x1ce8fbfc93c905f3924cc6424f3e823a5d276a493095f03a0f1d334697a2004c187eb9d1e2c882b0c7b63ca9daa7419e9112cd1a6c0c89e6c1f299a869944db96542cf0905d63cbdb4f7394d1ccdd03a3cc7a69556bb124ee20ca46384805c9cf611158fa62a5c07a7b951edb729d46ceb5c4bc6e35d965b7188c714294081b9bbce3d64dcd2ae3f7c54a0aea24e0bf86471c158ed7d92c8f646550a88a997562911a72be21c03e176511d080ec0a4f0b43c20fda76fb7a15ea4af6496b5ea4fed8f803348c104ba0dca9b7489abe9fdff4a91574f91b923d1dcb148253a672f67ef0a9f1bbcef8f1803cc7930599005a6599d366c791ecb2a5bd5ac9f840e9ff7b72db9d84138389d4aa199cb56e6783f93688071eb82105c976abcbea12160104a3126154cc9410b371bf5301310003d45265874f6d6d12e9c8226294f1115aacc5a87ba1c29317897f2b58e96859c177e67e05d308c61ef551f1bfca43ea55cf73637edbe4dd20c0c2a37d3b661e4cf63947e8182c26005348abdc129fc70ede802a6620c53ded6fcd80c95c9503422b12dcb8f70ef2acad47d13d00a0b8e4dc8e2d7e2d57e25d853876ffdc5ef0dc3032828d0b3837f3959187559b959c37624477b948ce94b854084154740af8106a6cbfc8ac19ba6a5b43c5162bc929e5478090f4f61dabe4d0694cff7d7ef5dedc164853ec5ea369214273840ee65c6a64e09e426321a7da7460d4c87f83ea2bba406e255159ebb2705cdcb7928c8cac3c9508756913fc2b9972fe0931ce4d930bb617632f2f8c85ebd9a536f5e02f7156c8a90c1df142d31bdb54a0e9b3bed468c7d3828db546f9571cf22fe598e741c7b0bb4899c67f6abf88278daa57f2e315c957b02a543451ae27bf5ced3aee1fa04ff04a182dfbf9800c59ab34024075b25305cb669d9b52307a0445ccfd5ac7742d6ae019d5f00a9ba768eba3efc39872057451e67adb21e7016200cf18e4e6911a2f02eddafd99b30d177efdea201d3fa01a779e333a8c08add676da02d727ddc6fddb78cdfdfe764f63214088b3cad903c355cb75a35600fc066dca23c5f10c22890b3f7a3b88e57eb0a0b5e365ab816c937896cda8db761e999b853a5fdeeedeab199e24a8725bb420d6058350be3cdfac803075ed3da4e005a8304fe32a8eb40fc6910c6675ae36a2db91d6b24dcddf4f287384eaad411cfc212a88dee9f539780d2ac587704e256ee53207b4ae77d5a4462a955caf2b2d9f1dd55fc1c8b9b01855b06d473a2fba600168b0897b17b4d08e71ea1a51ec8bf04cea2d5d3da8bda98b586beee090cb448600d6ae4ffb0d8f93471ce3334d522a4a97046faa34b85f6b3696fda68ddf202bb756d209f125d0ab08293f88c6d016d362e017ca6773b95704f3e493863c4a88e45d18c0f56553e7ab84539aeaaf3c38a83dcf1177ee8ba8481f987091290015fa77148c395c44d5cd4f9ff5e654aa96c5931bcdf79e8941bfd7e246158aa629e35d8f74d06fd7c6ca92ee4fe2b0c1c2446ffae8832fc228ad917dcb20caf510a66a38160e068ceeefb8e1fc96d77bc1220212117ba80f9332e631f14f3206d92666adae26e3322adf2042803a7a6591ffd9783d2ca80891980fd5f1671c0b61dc35e17712bc46465f5473e876d49035b7300ffbb4a492e7cc40c1c5ed8afd05ef3fb396634e1d3b2515fc7b570a2a5a53a8b7addce4498377aa495cea370c829f6644212309d843817de6b857c0a1cd41c177b20a86b751b51b6a50b3eb6665750bd97501ade5d68f5bdf19c4fbcab518e1f37698073efc3c43ed8962212f55d929e3fddcd0677829e6ca9eae01eb515e6bf73a042aed0c7f31cd1349ca3534815e4ab3ab51d41d9d50f9a5b2571638e4b3e9fa043e2e2d70486b56b7d495bf2fe9346634b03178ee136599338b259ab0bbd03eaa105df4cf0c08f882f7580b5ed99dc1173fddf872d5f78ba7202d2c4a87e5b14324d308ac037afab47de8d49531bbc66bbdcc87b4e2365e08a629497a4b557458c1ff9b131b992c97b4bf1ecd01e868984e6b8d7f29a079afbccb6f313b6fd2897e762f8ef69b9db787eaf41498532a823832e576e4d2ea0513fc2a64f6353db99c527c0f5ba8efda61a3577d6f0d198efc03b17d0fc19d6fe149f692410b9ce6c3f7bce3287029184f850c337dc961c1d3b7f4d719dc1ca71a9433149972bbd9fb241df9873a201b50b2b72cccb786d8c633666e8e5d86c53f1e4e2178a5ee2cf8a5a6e950bca7486307561c2ac1892abf131397d6834ca2e261b364557213527c081cc0cac257da685fd566de74694a24c90d2e97d52be576ed2d87af8ef748d365eb68c0ce27bf3f521ba00380430013e580452a65bbcbc55f706e97ff0e8f25c2fe5e7f60794d29054f22c4e6c1555f78100ab72875f62d4b830848a5d2b206e3c8987bc22ee55e0866b9830e8d8a0b1319e8ad637ff517422ba35290eaeb0c4700e761f8d3728a26ffa5a144abc9d71bdd82ca2da5b72d46cf577e898c6a5792b953219a09eb738a13cdcdf1ac8db43de73759c9f44005e5890148a965cfe5fd972730ca9ee0f3e8372609443cc6be887cb569c1ddaa10fbfaf69f1d225d67bcbaee400e5b471dcf667ce1bf1e09000422615af5a7b59ef86d1620e56226880086de9fb6138dd8d000d77eafe90d05c450d0dcac81ddfb1c5402057a84674c609e7e36b89ee39669ba36852295b0f1c5db5eb7e5cbe83f8c5e5a9ad222aaff3a8a9adf5422c1f23fed6c74cc0ff8b3d332951f4e7bd287472e6f2b16dc38802e6a4670bad76d32e61184ceb9e18145e8808dbb564fb87ebb8e9d9fe642147cd7bfa50043207026890c76f03c66eaf49dbef99dddea30e0afa4b7f6bac77fed1e2685d10d4fab8888908b91b3ff8175de92fb1ebef6f03dcb91f4c5726a810ddc9ede408bc14b6f9427229e6c16e2d74cbcc71e5630addae83d3fe7139037a6d9f87ff5a60f4d558e722642ba33858e5b1486bcf3aa4ab84a636455fede81686ef30bb90545a6ed76fd8b15a7cfdee637be7c79fe22495533958cb8745d0faf1f6cc3ccfeae4dd270a47667efc3856830ad18d1bd20e5a52eb5348443eaf4c5a07879d0ace8d1343722fd6df31c08aaf662e67ae7bceee0952e62a0f77900cbf698868ca2f66180f4f8c044495db69c468d5bfd7540383b0f94fad9b40e0fbb47665463eb650bb5a375a3532583c04c5ce3e280668d9525cabb5d3adce5c99f6d29d8c0c30400d8c6d581fc97f4ea8f6fbf25382817db13c4784e4c59c5aa047d3e1767a1608b4ab16200acaff456fdd54ded5ac01d383717fce5273dadc753d941e71c38686f7d01f08149506a4f56dfa091b7b0c7d5c6194675a53013111d9837b77bb8658453cac5c2e239cbeeb5e28ba380d819a28494e7a4f0e7c5461670e07b7a0f2bc2bd222dbe764bb291f9371985b450a5ad8ac3c1fc4098a5606dd18a98494158a9e4c9bc1c523c13594387412b2e313a5c64dbd8af484371f380de03be161e2bb634ae7463f8d0a692f54442f7d74afd246446f1ccdc22b6bb0adec52a7910a726ad4fc6faa1340340e439aba1a2ee77a7279f5b9992881086d49a2e2fcf8a01faf8fe3524051b8e4a66a856794e46f8f4b19bd35bd96a5160a977735b5f9f44ec007fb7a895e535e0c17004807ea7e8662bd89ea59376105d041ffb4b0dd2961ca73d3e8a6b3e586350b69784aa84c20ccc25c5b320ad902327c180c3acfba849d80681338d157c84dee0c639b6c2ab7c513f11145ccaa8d32be33d60f7c045a65da0dcaa76cc1ca996965bfc5527b7bccb5f6a7abf9dfe47007506e105a56317880dd70b33095162a19618058c12befff28802707dd96f9015e741b8712923cfa294de4e639444232dfb3f12637e92392c3ba909d63de99c7c5945f5cc3a3cbf1e01d20d813630a7daf03d3d9324826558c9d9466896eb799248fb1ecc34755a7ff62645055bacbe396c37f4a1f6e22e1e132e68f083d19f6f7712914087a41f475cbef745735eca042b0f824daa6aca9feb672a0c230a62647610712fe822589a9e9937281335ee14a31fb52a5b2df5ec4ad9d1257f6a72a1c18f04413263802a213e04692ee90f8868c14d36f2a9ce14974acc705071da2ee43433cb4bf9330be513264bdab97cdbbfa7581f9bd197d7f15986d235c176129192de1b2c1a942f98189190ec112b48be321f789b90886ed2f4f5ec03cdb659e2ec74015c6bbf0a512fc181276613e86e7f9944d86d886ce75a890fc744634411a303a4276e373c1302cfb279265f536f03b090f3d2ffeb2ba70cb193292fb358f6e7db4072d3b01cd4c4337479c8844af80c39af26e57b1107933da9dca77852ac2a70b7ddcc0cf9296f7fa99399d525851e45926f0fc62e2954fccc8cf75976fa2e4df8f6e9303a31537216637ba7c1fcaa10008b838f939083ba46b411f1d0af364fa16d3d216c6bced8665f2975b5e1ba85f3638b42131276e42d138970d6399475f7c84743d694cd70b56deb5a55987e7ae3b47aaba360c6f0429a5c98566e9f26cc36dbac2b4528d63fec59e53c7d04f9c2f96ce144ce8f1f6f1bf2a1dc8dea2a2507ebef76595a9e5a1d9f7742cca3eb9f5eb6157007e50a24ec417e856a63d1806bb32933544bc20440b21b595854c52b448d3f8e7fe451cc3c97b257414cfd83abf7b56c1600933cc849ece2a5ebe23703226edc9496b3d716020a98d5c39eea7c3f957b7ef4bc6f807f97be682af57d08054b3675946e37ffc2cfeb54b1c57cae079e42abfed9d480c6bd05551407b780367cd3cc9e6974f4afec94a7cdbafcbfd115b4e283279a84e8d81ef1d5d8160cddfafcecdc8739abb2862a752f446b608ea07b198bc9e9cfa82256654823999397add2be60fae17609c93addbbd7422ed51ef867f921cea8668589e999aedbdfe3d0b84a0088bd39c78d91296922ca195e0eff972dd39da8374f928de28e534bb4b890f094bb73b5a2bd0eba1c1bb9a6cdd3864f8a30825cbe04daa37584762d2556b4fbe0011f73e93332bea294218918fffe1847813f88faf4948f4c6c22dc2b17fdebf570b22bea9df541c9b961d31250d0a8c8f164fb5f18326d60de80a551d8471d4b3bc5e8bf9e013597f0c1136c75aec42d0aee13e7ed9d933e2796fff8c7fca71d4daa1cb37a4720995c234af1360c0a29a9f80dcb274c062760a3cfb012da3cb640ffe2c475edd2efc10772fa8508c62c3c758a645dcce8a6d7107e8bcf8090df73dd005ef583e6306c25d31d565e42f351c31535b7a32993c70afca87d9643944756627601aa985fe1cbe51350205173d719446f5c136b366bbe54b5ffb6def593b7ef514ef229f102729e8662b180a470d0d7246abb5add919a71baa7c06497019c4c59c4d9cc15836ae7f1567ef3e28da22d30405ceddf85bf5d05d69e95240f5ed09abfe396d2fa87e79a06fa9a18f8e17571951451c01577559ca663950562b80a0570b9dae6468ef19a8fe851cdb75536edba373fb5eb5703a2982b102305c601a56e80707a3a4fb2d61ff933a3645955cb377bacb97a6dce0cce7251c6852d4880c2d061eef2c9451d27aa97a0e1ed785cac043127298608d6d1dbcbda145abdcdf965521c3faac20a9e7c4079f838b11c91d0503dde7f25383a6d517cb40a1c689b792ed4877a4318c0f35ca859ca277c6029dbbe0466b0cc810a4bfd492e8bab53e740f92050dc0efbeb4431dc82569d59bafb92f775ce1592ec776e89b7be445698755ec98e6fa39b77e631979c9259abb5bd8bbc0ad77a2ee37f83fdd2a9b490f0b0d13e816317fcc3634610f68da394d0dd9d474798d5f5512ef0330cde3503654f95f3556bf4c34cf3b0b9c98075cb5a745a5373198d3f0c5484bc5257e9e7879b7b2a99bfe534a15083cd430bcad05347eb8c97525c69bc5ee537004a7d2c36f0d5d858da43d6756b444f91d61de1a9f9b0b6ebbf208248068a733fc9241908f9ee8d2be2f5eff0098764f5363eaee6635e94554d81449a188432769fe0e6f0f73bb710e34b5d35958171be8e0c5869e7ba74e6afdf04cfc8f812ce6a418725d2ba7c6033c282fe7c53d216e1246adf6a25df10af3b3f9ff7bdeadd87ad8ad70139c135d0215e61efa76b872e53d5a320687766a1a04be0132f03f8efc7cd0176f73cb8388e46633d11e6800b027b28df6416468a96bea9687a2cb99ee91dd6b00c6aeef8c04f667bb437f56a114079ad29e5ba84609466c99756444d2e1e700d43a357a266ec25f66c7775f277d11f7f4cf24ff998ec541865ef1527e2a0caf263335043364b4b4da87d03237ef08b6a83d60539a38ad0d2762728175e367f799f811cb289d03d196b496af191266a81b8b0db38ffe0ed101e185ba9f7818ca5b5cdaf5ded88578feccc252358912c08d464cbd168d6209f25900a549cf2bdba6fda345572cd27ec9f46f0c738f9e867e98df581cb59a7aa591bc967ed2947f4d21e876f18e4fe926bd99dacf251b88f628bbb3f85113af5611162d307fc979b629e235409ae07d408f8e74e190951ebbe98f49cbe10571aa8002c15589932c881bd54d043761d929f10f1e82e6e71c7638ff33ad0f049ce53800c5c906cf9caa7ff3f590726848a342a2c500ca136c0272e4c0ba4fb597265b137d08d79ca6ab874b39da539e580e8e7d610cc0f16635a5bec63d07ad3a4ecc2d2e2384aba326c5d25daeab871cf7e1a9a90afcff4e8377463a9edb768a77bbcd39774820f90ae432e4ecc1a5b20ac74b3ffb2353ac7bc90d82c604de62d61e81be5b613d8b231bce293d24243f4a26ea835efebaf01336855b4be7ca701d47694ffacbde0430b981c718274994147bf0bb5875a45cae4ce8a128b7d510292c1a88ebcb89bfea016a9d142937643252e160fd0bc7325e04a5e974da630e32f052454e6a589c16f2758a488664b04a62ba2165a1167078ef5842096dfcd73a1f874ddd060d7d61f1cd7e520bd0ebf31ddc1c4595ca0d8705663a89853a4b3fc73da1c5f274cdc9bf718e482d038dc29235b0ad11d123d80919f7ac3f041d047f9c9aff2c9679015e9ce84e2c761acc34ca12f447143fa2872b1f9bf9cd5983c308bbf0e008cd15b7a87a2347ab30c715db13cd59429badc014783e2c0aac6c6e61203854c6042970701809fa0bc6925bfb15f563c39ba8d3d46b2bf549c637bea66739dce369362591138242749bfa0a934f91d24aaaf4097ca5daa27deb519ecd97768ac160cf9cb3c3fdeaea1243f20ff26a87cd2a4f69bd964cdf31ccf9861898becb2347393f269d40d1a28e34b10471ff323403edc6de7706b4220d4ca0660cd99dce81b66776b7ce6db997c53b243e23d958edf48e0caf320060fe1e62916600af6297684ac093926a3d7ad56c0e22127385e3f69ba9a7c9bab2228ceb965b33d0f9937bcddc3b780015d6c1c2d33c291ec82c8a6cddfebaf267b200cb095d220561a77965b9e7299bf1bb8be51b9ef2b2723139d181b02968938c668477a0ee090127bd31697ad4080d27aaad30f88f113174842ccb451df7ddfe9a158486d920f2c6796debaa2e53a4bcd2394ccb73ab810e22dde2e99a6da093ba94145497a1f4e1ed072ec7f7cb35c58fc72218d12dd4c36c9efe96201571a197dae055e00776c2b3890553bddbc7dede9a27460f92b0205520e5421eaf62d8514fe1565f4ca7a624d64aeed300dc21fb6c6bafb4455cf57312b697c5fc57899ae703dbb517f0c44046f4becf7b6126dcf143a0c819ace3d6923c35d60945730c2576297f958957fe9def9d4f71addd4d28f56fdb851e579690e12892ffd8c9d73cfd1b3de3171742aae8d647579cfe0db1047e0f9d9671a3764309d6f18a67392b78a54e1303338717728ac40cfab0e0c575ee5fed11c4f2af2659965753aba11ecc931ef5c2ba39bc6d747d07c07276d0548b17a55ed2f315c0d5e33d8ececb62e3055990676158e5f1d2ced82d13198b8ec0ae63b16739e3898257c96e018f76e9afa54903e7269710934ffa20b4d3d55ea5008168559e02a8037e54ee311482e2e31c38497b167721544ac6e28069bd0335b4b4e3764e2e7c8d670615d7021366153cebdda916a0dbdf212a152836f26e78dc49f1b2d0f82d78b4be9da677e691daaa09ef8a83f8635d17c403d3c978eccbd35558dbddf449840cd7f26c5b3b36e304df8a72c42a7637498fd01ebdeb9b5978f4f8e104f045eb4ccb6f1b0bcced2a6ab597afd3f79f0421dd049254232af2a16d27522045c0a355b506e688b50d0fef9eca7fc1b788a6bf6a0bdcb836bb6d7e8fef4a385f69075c8c596b39c22c04eb4f6180e6d0c394ee548761008c31e5f26a358910226ded6d49dd176512a9a35d1cb1e814eecb53c3edc9b58444390fa997d387b7550dea2bd1f20fb9c25541cd0efdc97684e02285ce84255d0c8ca4cae9b17e203afa19f308b33f63529214b4103f27180520613b230fc426664847a6ee68d1f177864834c572ed0147b6fa8751fea6de19fbe3a3a8027a797501663fed0d14a62ef009b7d5fbd025bf9b67ff6eb4c1cc6c900880b3e60aef48f985388ed1753982005356092262aaeddee50a35f33f2b9efdfc2f671e98a3d2f60fb2f6f102646579c9c72e04305ca3b6a6711ba51c49801ca0d976d2ce4bccdb56da1401c04c8a2e1f8114dc346078e9bf135c85f84c61b6b59bb4dd4284e954263d66bc658ea0d2182a3c5127f16d30d9aa91beab76921d5c99bce94b1a4a76cd8a57961ed0bcad3c57e5e520d496d18d4dd7250c2206cb4a36d16bb9b44abf69bc6127f35ad33549843eda5553bd8df37421bb3f5904b3670e60821def0a3bcaae477e34e17bfed3b7f325c72a680b634dc6d151ace2c3fea3cbb2e19d998ded8fa646e130aaab9b9e07c7170eee97596e90ce87bdd5209f137904afe4366398b0e4a17df2b9627ca4210682e661390edecdd4b150670af05c86e2750f03fbffd5a49562e1bfa65567631851cde8f404bd9ddce1bc22681ceed7ed153e0b8e9ec67dc7c06ad3b6b471a4d870cd4d8349e30e5e66fa4e1aa170c87eb17462c71b0269a4786f0e1c7e0ef9efff42a72da9bafc3455340b09025815fc42d51b46f76a916e3fbe962ccc0512fafdf28644d44bee0cda8f0d17c50a6a2ee653e9b6f4fa7e2045bd0380876a91fa51fbbddafbc0df3e6e78261f71512c299c3e35ddc9ac6cf5e213d8943672fa4b56064b1acd38d91b1f9b47da834151168018bf3b037334f51cf9619d2ff2a4b115ae85f43b3ffc2f6673c9c63ae729dc9cae6c0d345300049d553f00e3693018e5ed9bcee36a1bb76bfc285b77766697ec7f413d8d054521d42476a22f18cf87f1bbcd495ddcc8a73548e3f0b39b94ecda20999330488ebf3f5e1b55f66c89c3c3da990da09a8558518b799330ed3a0ca5382e0ef9b19b5d9089a94d8de62d2417b0e3c996f07c2cbddcc9bab1f851d35e79454c003ccd6a5e0309df78da478b61943d2eedeee40bca4576ac6ecb54902991277a3db509dc59fa78aee8757362aa0fbdf90f4756dc72d5893ec1fdf326f88e622723a125bc6cb7cf086bd0ab00147946335f8bb9df26f4d203cd2277129819947e778dd6b7b0253469dafeb2ee550129fe4c25d859707f4125a55696c41c9a535be2e5531ba2c6602e3f2a6f71ba87c0f65d46db1a85f9d48731f4a09b4161ae780c2e49587dc6e305ed529bd588ee7e9938ebf01e9af4b7412e4b2145a0cbe78ac0d729bcb39f413659daed309646029a73990631c7b30f66dd5c3c576eb36d3d8b1f509d40b31c1dd8ce8957d620197938d74f051e1f7b43f289f087a2c20a41f694a0b8296dadd092d73eea004b8d0aa660a072d0ecf22395aa4b9c715d4767e1fa769614c9799d9a422a470d27288546dfe45f9a15c4f18cc8aa6a5193fa92a4bac47963d0b9fb4fbce0041704b5cb41068a7f2e05ad1f7435e86da7bf139b58e9ded4c4db98d28fe60084c84ab70bd59b572e44fbd03a0f30a9ef232abfd793975f8d13a1535618b41321af757bc1f89e145c923bbcfce78781d187cd00a53f26a7bf93f5fafd2e0c0db4627ce9f915812fa840e2d5d4f74e80c88d11b29b4e93d3a19413315d46abd20fc00e71df0352ef879d34c1eec995d4760e3307a90f6b9727fbc0cb1340ad7546c9869b357b11b6094bacbe61e2c266e5d1820da9ac6d32a63d25f0778ea2dfc5b7b659b94be2f67b67d71130c8a54c401246c544e806ac7011563cb3f97e8fdf57b9d80b9f9a4f6736ecb98cbd39a0080b18fc8a9a20c8b6a3bb75df9a94fdcb36d59076c4a9402e4249c554d339e2254436552973c1b95a7ae9668a05e41e158dd7daf448ba1ded221c5e8824b95f550fcd1f4db0c85aa52cdad2e89ccfb696a502fdd9f7e03c517684da2a99cf486c406685d8a3c02330a66b41c3e9d8e52a70c960a02af876e69251a95e47b4d857ae390f1305bf5130acc0d4e7eb0dacf635f73a5684b8fe89e6b70f209eb2688b94be358804d22413c2eb38ebab7d59c70601da9e1defcd2f4e8219cacfc943c089d21e0be72c81c7ca74babe6fb8320eb95512ba745737a91694cc6f6b186556b2d692a7dd190587552ed66f5b7ac6bd31233234362c4903b4e12ae030fd03399b20a3880aea86b46275b12ac2a0c8b144eac0397b310897247125a87ef881dcaaae50896257ad6a310ffd629b02ddc0e9c2b05482bc8e2c3c08d8db5d97706ac04b791e7d4955b8c97b90b81236f8763b1e4c1ba815ad166b676352fc61f2a10fe9e325e999f25cf400a52c6e19f96d89d86463b01928d97d8f1e93f15f512df83668608ae91162e700ab29a961f864042f1fbcdd9856401243a0883df405c8506d75b489e371cf00e435ffec49b6f5dcc2b485d9d644de1a84ad47cfe2346fc77b8edfe0dff71a45b62bb54983e1d90f3018ca44b6500d1e7cad40b1c9415bfd939f9f419ccea8ec38826c8fe5d9ebc41a66f1a8159ede92bd7326c4a6954629a1132289f087fec5289617e80ebf32efac6f6428decd02e13e49ef6abbb1a9fef284e13557f4d89e2b030124d84b48358cff84f0c599389dfeb1f1f73cc496ed9c34d90d805dcbf51d43c9a3e03289b91051bface9427ed192d5ac0d826df4c2d7cdda09c6f1248a0e8f16cb3b93191d19827088355aefdf35dfdcf74ff8eff1cbd47080cc17fc6fd43e23d8b34a1b8e6429ffd4dbc3c5f18e43de2ace13bec5f6f138f5f4ef086473cc4138424e08235ae5cbe721602b59ca52a45e57123887ab07718cd67c42e35af9c107d8467910e7932779e8b5c380f913381d2de73c6e2f8660cafcb6290c268926bfb08052417a61a3d114d8b0e386fedc0a1710709e644ad0b524707bf1706ba69cd48f55cc60236afdeb18da11bc6d51128838822a88d6054bfa549181b954d2aaba053d7be166d67ec628425ba62d627cd07c9606fc15b036afdd9a90935bb0eb1bbd09c06f643ec91379af8e942b12dc87e30ea577711dd058615aa8b82bbfd19b32ecf09fbc5115b9999f876045ad879bb8594fa52df13b030561d737ae449b900d651a715998555ff31d5fe0cbe086d5d7311b030229c56a19c578c8b69ad8f18f85cdb4043b42d531d831c09d8f4c97e38c5e8c6dbf7c8c11ba3c42a22669f81fca8b0ec3fe04f8f5a6cf83cb8087001fce39edf0dd6ec5f063789a939a0a065d9b434b32361b8d58a16b05084fa3a05d8384a43676e86e85fa9269ddb1bc18e77e222ee60b50f4dbf8dc5567ba5fa00347fda32c3ec60a1a00e5a2f9ec6f53a9d9cab42ba18f5cb2fdd60fc6646359de7751b0e81d4c74ac6e17e17386529ef39a8cf666c02b4859f353c72b140583c592a45878d18afcbf242e30dae8906c73000abe8667dcecc4a308501f04ddc610ab93c4b46026c7c859e2e88795a262a10f6c76db0cfc059a8fe9f3382ac11d13f206fd2aff06b1dbd4963477ab159432fe95732d11d466315e02a8618190b6a969f8fbdcbadb2ff49309caa50bf89bf1b5528cba30672910b33c657f2260eed5d20c85a25341eac7279c697618686ad80c9daad6dae46d36384d4071ecd021b68b0f773512137850cd25344627ecbe1f4a4cb8a50b6ec4452ea92abdf51ab95ecc5b782c7a4f9c972b92deac96a4690decf26586db8d3fe8515e2fa6758379438709bd8c09a8b957051bb7ab6b8b33df651493ea70ab2a50f9cc07cda7bddabcb93a0c46d9af30ff830037c1b60ea9e1c6fe8dba919e7c3d34bdc12399ba5091baf0525bdf615cbc9ce5b6ecc9ae319f344d8360c95cb05258ec78fdaf6ecf30e433d4ab597b8fc70f416dcd20c52b0806ca3dec3c6d1ff504984ee67ce8d638ed25dd4fe9c38ecd75bea9be2927c8d401f2a8472b0392412c0d9daacf7aaa6e61b1e615aea23581792d4d4101cbd8d0c835c135b489cbaea97378c06d3c4944da138964e65220c1189b414c1ab37b22f6854d28c1150f4af5975326b3466b5892625cdb82a0c481e1aaf08662bb8edffb4b6e5ebe6ab6d6621bf1bca44a818b795e543a4039ad2f5ac5c10be8339a70d2c150154d2ce15785bba3681006c67dfced2a34ccbd7168124b9b497c850d51d8201cbafefdb39682b5118d62eb1feba754eec723b53235decc5709d48bd31a311b785078fe1f6400967bdad0e6da810abdcb38efcef98aac2d751ed29236422005a8058755b0ebc95b3d4f942a65a51f424e2adc511359f4f75bd7f445517e132d49078073a50813aeab2ab1f3cf4efff80deed804d1b0d9396df9c8088273b7b5dbc566d2cdb8d19cf2077665da4a3848d7f79023194debc825888eee317eced74013929d9327d363bb9c7dd8c5cb081c03cc0b0e0e111d0d90a0f9d311225b4fdaec5e312ae7144cc3c3871d102bec7b332e26055f06e54bfbfe073b9bb392caf0e2e62d89bcbafdf8573a47eec6f9e6da3f246258df57c97db67630b6eff9f4f37d2361d225cbf8d2f8bc9a051ceb1f18f7f79135b835e44d7408d060e26d34d9b5ecb0fa1fb55d2e2ccb534fb4990927575482d4e991352e96f77cdfbb4db7ca99776e64ed68d0b78e75342aa0fb65771dd7cbd74d0692aa7883a6946d09ba3f7f6669babbbf2180fc668ab5d1bb331babb4b68b7914628456fd77996cac76ddf85ce04a061ac30770e2667206fd4c16f8ee0d3cc89af26a029c4ed6fd70b4ea729fa01b21b587cf78fe2f07470e0a94e0f5e290e6d7afc7c9d250c235f04b834049b050fad717f7b8bf8ef00d5af52f8f25bfb0b674356d5aee0bf2e2ab183ba15c1070996cf17f3870292be7e2bd1fdbe31c8f2ff7dfabb551799c4ecd12fc5bac4e5d89c538cb0339b34e6b6b4295f9071b9ee484d80c80d31d0e955a35d375f5e4b89bd4d4ee9f2852bdae38ad04102a6d6b1251bee68f61ffacb15c65ca7b1c184d89eca1b20a40488899a69b2cb1189b49889b6cb75e6f539c9961575d84cccd20b469e5ac34e5fe5ec24ba09af18ca63e4df7c5f3ae3fe4b028445343733b5a8d321a4ad2924e3ac7a4ae82befa12f64db2a79cb5d145e4da7acfe4fbb9f21d25cc0b899797f7bbc38d3945607985c75117b5d8efa86ea318ee3f97d7f4a539b09574a977baeccc86f725304494855bfa55bd09530869516e66bcf458558c38dd6f1daf775fef509f797d7436a0f5a82d0708643df7dee8f8de2f6ab4d6ca98568b7a34e3ba740aafcc9480952028122d39696e403af0fea9d06cf2ade89bf632a4876011343367c8752e89effb92dff7c441e788891b31b8f6c7e311da6ca7b57729705d3de594de10bb6d16721c41f7d9ffd7b8ff449b3fec2cb1876923333438db0840683397cd135358c0b95fb72fe57b3bbd1c0f92a24ae892778d7db35d985456dc3c494fa2deb8dc010ab5b8e2b11eea06c9f48b77ae7f19c74d31ec8da06ecd3f9d0d10ffd8423daa198ed9cd7b26a69c84ec61a33eeb094a5e38b7c7b4d00ef965da0cfc1518493e7801d0382639300fac3362e9b78946e8ea06b4598057b0c1e4e43f9ff799f740a11e35fa99ce01941e7a9f5ad9992b945ed8da6ecefa8c19ffd57936f1ad9b78ed22ef3262b668931e339238539f0b9290c439220c8422e344e5066702da12f65163eec0cc14110fc68ee27128de167658f40aadeb531fae6ebd388d49395fb0d38a36efaf7f4de062e2ad8381018b26ee55962aed6c7a113d02e30d2eef472e0aaf3adbec7bf3575849b272cd0e8f7dcd32d30191a5004e8e7154727b042618361f28057a1742be605acfa885b4fdf3d8d3cd5158f13231b1610162238faab7ea263baefea580af62663638e6849f86c7ff635220c5edacb4fedb57f4e180da00f4e8dc304d8eedf2d85f89c132bbace3d10e7693175b62cbb8bd4e6bcacebf7b000da7f9759a82a5978376b13705297d59f7ed9d2b553793f5613aa39be5a01b2f9b413adc8beb033b1bc3093d3d53cc33f0c293c024f9d7414a5be37ce36d4c095389d205de75e91e4e9d0092eaf4dc65cd7c18b35e7d1af293e3a0a58c0b6adec9b2822a2ab2a0de58f6f5bc7ee7cc6cc7d38c992c28d7c7682a942ffce1b0c45561a32012252caae33ebcfd67fe51d0380f4996b9dd04ef042d6228becfa713b5375c8c499855fe5b4fda072abdf5c6db30565a3fc56bcbe406c624fdd92136b9340e7fa1a62e3e7fb43aa95d9c6fa5f1c28c407f1682793d255c6f4691ffe88a226a7dcb5f8ba9376880347bdc517778575e4346c72debac1bd6c3298b4e8ae8ccf3b66c1b2b634fa6a3b40fbb1c607811d92caf2803b26150c759e1a27f4eebaa91b81962cc6ad35ba26c26ae888ad62819a4ed28d139124f81ca1cd1ddcb2259ee3e1a0a65a3bec0bca2b8a7ae0d6a67e0392328e87aee30c0616be93bea318e110747e52a7c92d90e5288e9a3b86edc53f3660ca55107bc4d40fcaba28b597621ba100054f537ebff00d3e4e253c70f5d7bee1e191d61e74b29e19e0d22d30e520356fbea55518907707ee9cf46d6ce59460ca7730b5c1bf1598183819a02d09fd648ef005b33cc1ccfb16bf6455d97828f57595f1fc6efd4d5b751a488890a976b42ac312178d3f629c6f00662c6e32d649c0e81ad05fd50ba946112228e72aab66719777df0c980f89cc5d253f7881c234849b9d6b6501bbd41b1012ec6936e4571244f827a1124c1c3f9cb5aff5f8d9f986707b85f21690039e5f16b3aca83c763ec94b8b4bad877891f39289adcc74cc1c3c16e9719b20cb60322fac832eb40cef92c9c2c81f7b342f81effa2398e6d771bdebc4d557e1ff6fbb367fb2eca53cdfc1fae5d089ba535ed3d9111e62dce41f2224d264d56ff1a3b8e2cb6f9ee4c4bff9b0968ea1ad960bdae47e17fa085b7a4a74f05e5b6b02aee5344ca9da865cc527c63a1ea21f0f7ad07582d08fc8eb7c1bdd22bfe11484ad10097057997bbc0fe109922a0695677f8eafffa5b7e6bec135d54479407135c88a5d09b3bf83ffd9e251100c350211d7c6ecee478da1c2212bb498b037abe339a86a5efabbbe007d10194737b93f66c95bcc05b797db18685925a1b464d0b265b905a48a923ef3705ffe88963eac410d31a6ce91a072987987848f716c6d09d06efbdeaa0dfa30b9435eecb2c143443e72c6710488a52b7e8f75bb007dcd6ddf37f57b7e33cfb0749862c50f1b2ad390c6e5be5fc9f9263f0645d7f6ea75824122dba5cc7186c62c207b7f36a8504222f4c87b853d9533938f100a66076d4750995f295ab75b6c3721a2252b55165ae0df41e5e20764aa4151f98b52401db4b00b96cee8791a5a7135cd1e185b900347792ded03114bb39694b17f0bb48355364de8d2e8e31612ba33b6ea80358c3bf52279cf4297be3e7b3ce32ef04bba3c6412b515e4af5d93d3805c720c20b6112436351fb7cfee1677a7ba04b0ae51d5f0a20b7f3666f7eab3dcb7bcad50dd824fa1f7e15c2c7c2597d66598c652863da01ad7761d8326bb5ba5bb468a5384e2de4df834e71c70e00eb51dd6fb14aa3e28deb600862297c5bbb4fb306c4090ab4343e82b6bae6d3113dda1063533606b732c576995065c039049c53c1a038cbf3a5131364259194de565489bbb2fe1c680a660434bb163994979ece438c2d386bfa4881459312083a7113f79a6a5929d5944ab369fb2cab257277ec341b47782a4371fb3d587aadf42b52e74444644c8cdcbf2bb711f0901b2441c8e74809a7f3661553494082df18ae8be3ab954d806be05763323514de4621b5c6d41c380d1930fdc221bfab85da836d0289bab21bfbeaca4b723bd8a838a6e427546f871c07815e4cf2cf400bfedecfa13ef3000bca322c4bb37967ebcbaa85ae8fef4e02b5c48d774a6209a263a21f91facb08f37274413a13f4b0842bbafd2c5f2cf7af8f1599a6a84c77a0eb1ed273d826cf7cc435c22cdb44564b72a83599ba0377c702cfa0f168c3f4c3aa0ee64306b82f72486f12df2c62ad455cd3a9135cf4b1abacab152f2efe73cfe95c8207e13132ae4e95b678c6cddbfb7e6f7ca6493cb800aae54e20ea0b0aaff131240edbfdb6c62ec99b68bd15b250e1d94d214346eb39b31190235d6b536348d93265603aa8aee2696d03f1a31b2241422841f7da43a00b72559f5d214a047338f259a9e2df6bf4ef744d61f764133ab41d18314c4b65755eda122ef533d73521ab00472f7cc1e6d8ddc0fa999bdad0b4d150c46a1edba58eb6b3501f2ee81ee2a51198234c0bcd2b4ec607275e2b32c2dfa2fe06c5370e9676f5e16471bb0ac9906b4fa735ea6c3be08773ae3bc5a9697fe790ed6b203645a50411b11b032c1d083f3cf769d4427c37305c9b4b1f764f26ed1c03ede711bc574eedc3deae4d86aea529b60d62aed8548aaffec1b915f86a8fcf4bc4f98d5a625e8fc803f7f43158e6a1788011e7c6c9cc3e8cfd6244a011d6ed69143d44df23351bd03f3e3d42338d7af8011dcca6e3f7e9de2587bc99ba74e6b26cb251c3a40f99d51a249ec4fac0f4e2446173704eb11229a980f0d2f25c4dbd9d8f7d9dec8082f2bcc3ce7345309631d615a1fd6e31e011eac71f6b86532793043d85286528ae407e3f8cf61ec0e6b91847a3e284ac60f3d9ce4b0c78b6f1ef08f5672244815d06785ab7ef1c55934a3c18f571412b4029a795dea3b8ae6aaebbc750d9677532149bcb3047520c3a8b05508e08a9e00e55680acc55e338dc8125ff61dc1c65f156b2b21da5b49da8a7bd3a7b725e2d92f98dd632d781d0fbc6e3256778c35161af00e1edd7203037b25981c3bd4a55780a9c4f05bf38e4095c923dae39ba9babbd96026dc0791cc3d21dea230f501e1d7eee953cd8466100a8996af6fcdb9f4474cb4022b99260286220524d304db0428e3bbb50057780ddc47beb4c3f0be40b84b209202532ddd9fc1d91f066ad176e7c4953cec4821806b2c0853475bad97971df46eb91169ea85dad62592d26ca25b471c8e859dbd4dc0d7290b3a14e52bfcf1e4c3d7826f7d044903e58c0283e1dd1c0eba33059709b4768f0d68057af6471d8fbf97b94d939efb0fcd1a151a57e56738ccccedb19e5307bf08a1795702a94f768e10151dfa5b5d85c8018183061fd7d66159637ed4e11a1616dc6a183c9f7393d96b4ee354e0c446822e3551d159c4ba8ef53738a038cee00acb94e86ed98d9276f38abbcec557d5eb20ea487aa419d3fa5c6cdbf7ab28c1f70a2992bf90657cc483d5f24fc5bfee011dfd86c6295b5ba2a99cfbf246d42e3582d0127df425ad98bf81e298c7b50e7b1253319691e7a2d449b9812f3961fe8ab4e339c61fe70f2975577e693e509dd606551f92d904fc4e18e9d8f988ee04c85f76ac10aaf45d58f283787483b4109f32542b47ced9079d2ee7125f03716281ea7962ddfe6dc1cdbd7017e595229977f3fc4e948a8e8e8b009cb748a23f3ac3e701c7dd60d4abe4b809d42c253c7af315240f2bcec41106db9b7052613a2dcb4a07ef4f1c7b32e25c513be06671e44c807d8648a8ea1ddba5d9c1e1624d77d1519eb1c72971bd47778b4e2b6704e6cf6df2d8838b055ce2201686858b78394215c99955faa6f87f8d85f9f3504f0d565ab5a1ed7e9b72abf2477127f5329914b6fb45b83f1abd29dfccb94eb4b42cb257f7c2a8f8bfe1ccc7e3b0486917ddc2e18acd030217e2179b72204475c769703d677d4142b98418ad7baa4bf4bc147423e494b16cda1bd3a410157d19791a89618e1ef0070150e9087b3c3d48de6655661c998c105b39e62e1adba6886c8bb28be17148b9858808da144d7cc319d428a0a2fc422fa0fd30cc92c54f9516d1dd202ec56934d38d34b84ebc2ee751e66b4cad661e6adb8c5100ad2661990c5aacef2bbc4826301ca4330a69a9fc0bcf96ca57cb7227fc7678e8f9f7683f9318ada2c8efc920b3df3d1435f1884779af25552f28a21f040b8c5c7f89c702ff0dcbc17c8eae83080efb22839ae0d3a352391b030ad66d939b8267cabd1bcde7875c167b9a1d58ca2b3c20158dfb30a39660d45414148010b3d853e4af835da6192dc20b5c5d57d8a2ee5e7b0f5fc73ae163a64b55f4d2ed98b9b24d044a635077f850573bcf3bcb56920ff33b0e04357e85c14bd90c1152c767f5e0468667fdc73fafd1cb5d64bf302fc17f51277fa5d0df989a65a1a9f87ca2a08e37393b6a367daeb279a16377a4b3a03f7d86a191242939cb6bff6cbf74dc9be31694f83d5f6071a74aefb7939f7c67a5e2c61ed345ba8f85fc1654c5aa5b1ed3b00c16fc2bfdff87b2c3ee68156899d95d23c7054ad2bcac295cee482042b1450a7666474a44d1cb8f2e257a49e7bb43e61d1117399a2dfa17d845ecd32c6b7ea56f9179f0da6f3e366d65e5aae48c81a9fd767e3b9387fe5f488ef4c4982029bdef03ef5121a030280eaa7f3fe0847ea80e8a4b716892bedb7047cf7da445ecf38a72448682f06d8750443e7a4319c9d596295baebe2e78105533fb272b9a18d77a722a00bda071b9eb9ff638be6e415625b5e95f5193402d40d3f1164b89bfed42c79422eb26c84fbfb4256e2529c52f2a2cd8181f7b2cc8eb8e16891e6b9f2e906981a9583bb4137d1341f374b96210f36b5a86fee949dd31a86faea7c1d5dfd7d5672fbf2926a0ad4c7030f683d544e1e5683b384ad381b9da553c3b5205b35e6354d32c43280150426dd60556d6148a9f2b64e8d6d3d39bccd736b9866f9db8fdbdd46af11a8c3c1e8847d816a8705c69b836d6fb8d4449a10fa905e3cc0a03fc12558cb371e9cc45fbe81b25a374d6d9471ede661946324cdbb21d9d839d00d6f8ca2cfb3ce2b5109f072808a9750fab1fab56d6e375d6da1f3d34a065746b780bea523ec86290482b7c1cb6081267109f443f6b14224e1b02d0819fc6ca08ba88a8bbaacfc609e0e77eaf9ee2bfe6e707bb7ddc87112c4fbca23aade4596fb6b4c5b5b98d6171a4968e3929878d77eaf3e2d60233a06232e25764bdc1328b6ae9cf9d2d317f521ddfe4da1da54d93c8adc25399e3f6c154b5e3f56eb062cf3e884c93bb884068ad3c0f84dd66e14695b17c8f8a4169231dd0e77f24f62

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

/-- every `i ∈ [2, 77383]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 77382 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 77384 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 77384 * 77384) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 77383 := by
    by_contra hc'
    have h1 : 77384 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 77382 PR_ok q.minFac (by omega) (by omega)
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
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177)
      (cond (Nat.blt f 42436) (Nat.factorial 205) (cond (Nat.blt f 77841) (Nat.factorial 278) PR)))))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 77384 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 5988283455 && Nat.beq (Nat.gcd f (fpool f)) 1)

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
    by_cases c5 : f < 42436
    · rw [blt_t c5, cond_true] at h3'
      exact prime_of_coprime_fact 205 42435 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c5, cond_false] at h3'
    by_cases c6 : f < 77841
    · rw [blt_t c6, cond_true] at h3'
      exact prime_of_coprime_fact 278 77840 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c6, cond_false] at h3'
    exact prime_of_coprime_PR 5988283455 f (by norm_num) h1' h2' h3'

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


