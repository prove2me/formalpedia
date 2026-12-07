-- Prove2me | Definitions.hex_e0.hex_e9.Def_CityRSA
-- name    : CityRSA
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:24:02.943736+00:00
-- url     : https://prove2.me/theorems/e0e97ed9-6603-54ca-93ed-5d1caef6673a
-- title:
--   RSA: keys, the RSA problem, factoring, hard-core bit encryption and RSA full-domain hash
-- statement:
--   Definitions for RSA in concrete-security form. All probabilities are uniform over finite types (`prob`).
--
--   - **Keys.** A `Key` consists of distinct primes $p,q$ and exponents $e,d$ with $ed\equiv 1 \pmod{\lambda(n)}$, where $n=pq$ and $\lambda(n)=\operatorname{lcm}(p-1,q-1)$ (`carmichael`).
--   - **Textbook RSA.** $\mathrm{Enc}(m)=m^e$ and $\mathrm{Dec}(c)=c^d$ in $\mathbb Z/n$.
--   - **RSA problem.** An inverter (`Inv n`) has finite nonempty coins and maps $(e,y)$ to a candidate $e$-th root. $\mathrm{Adv}^{\mathrm{rsa}}(A)=\Pr[A(e,x^e)^e=x^e]$ for a uniform unit $x$; `succOn` is the success probability on a fixed unit $y$.
--   - **Factoring.** A factoring algorithm outputs a number; $\mathrm{Adv}^{\mathrm{fac}}$ is the probability of a nontrivial factor of $n$.
--   - **Hard-core bit encryption.** For a predicate $h$, $\mathrm{Enc}(b;x)=(x^e,h(x)\oplus b)$ and $\mathrm{Dec}(c)=h(c_1^d)\oplus c_2$; CPA advantage $|\Pr[D(\mathrm{Enc}(0))=1]-\Pr[D(\mathrm{Enc}(1))=1]|$, hard-core advantage $|\Pr[B(x^e)=h(x)]-\tfrac12|$.
--   - **RSA full-domain hash.** Adaptive oracle computations (`OComp`). The random oracle is a uniform function $H\colon M\to(\mathbb Z/n)^\times$ on a finite message space; the signing oracle answers the first $q_S$ queries with $H(m)^d$. The forger wins if $\sigma^{*e}=H(m^*)$ and $m^*$ was not signed.
--   - **Fixed reductions.** `rsrRed` (random self-reduction $y\mapsto y r^e$), `ampRed` ($t$ independent tries with public checking), `facRed` (inverse exponent from a factor), `cpaRed` (hard-core predictor from a CPA adversary), `coronRed` (Coron's reduction: program $H(m)=y\,r(m)^e$ when the coin $c(m)\in\{0,\dots,N-1\}$ is $0$, else $r(m)^e$).
--   - **Algorithms.** `millerSplit` (Miller's splitting with a multiple of $\lambda(n)$), `factorFromPhi` (factoring $n$ from $\varphi(n)$), `hastad` (Chinese remaindering and integer $e$-th root).
-- source:
--   Rivest–Shamir–Adleman 1978; Miller 1976; Goldwasser–Micali 1984; Bellare–Rogaway 1993; Coron, CRYPTO 2000; Håstad 1988

import Mathlib

/-!
# RSA: textbook RSA, the RSA problem, factoring, and RSA full-domain-hash signatures

* An RSA key `Key` consists of distinct primes `p, q` and exponents `e, d` with
  `e * d ≡ 1 (mod λ(n))`, where `n = p * q` and `λ(n) = lcm(p - 1, q - 1)` is the Carmichael
  function. (Every key with `e * d ≡ 1 (mod φ(n))` is such a key, since `λ(n) ∣ φ(n)`.)
* Textbook RSA: `Enc(m) = m ^ e` and `Dec(c) = c ^ d` in `ZMod n`.
* Adversaries are computationally unbounded with finite, nonempty coin sets, and are indexed
  by the modulus `n` they attack (concrete, per-key security); all bounds are exact.
  Every bound below holds for every key, hence also on average over any key generator.
* Fixed reductions, defined before any adversary: the random self-reduction `rsrRed`, its
  `t`-fold repetition `ampRed`, the factoring-to-RSA reduction `facRed`, the hard-core-bit
  reduction `cpaRed`, and Coron's reduction `coronRed` for RSA full-domain hash.
* Algorithms: Miller's splitting procedure `millerSplit`, factoring from `φ(n)`
  (`factorFromPhi`) and Håstad's broadcast attack `hastad`.

All randomness is uniform over finite types.
-/

namespace CityRSA

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Keys and textbook RSA -/

/-- The Carmichael function of `p * q` for distinct primes `p, q`: `lcm(p - 1, q - 1)`. -/
def carmichael (p q : ℕ) : ℕ := Nat.lcm (p - 1) (q - 1)

/-- An RSA key: distinct primes `p, q` and exponents with `e * d ≡ 1 (mod λ(p q))`. -/
structure Key where
  p : ℕ
  q : ℕ
  e : ℕ
  d : ℕ
  hp : p.Prime
  hq : q.Prime
  hpq : p ≠ q
  hed : e * d ≡ 1 [MOD carmichael p q]

/-- The modulus `n = p * q` of a key. -/
def Key.n (k : Key) : ℕ := k.p * k.q

instance Key.neZero (k : Key) : NeZero k.n := ⟨Nat.mul_ne_zero k.hp.ne_zero k.hq.ne_zero⟩

/-- Textbook RSA encryption `m ↦ m ^ e` in `ZMod n`. -/
def rsaEnc (n e : ℕ) (m : ZMod n) : ZMod n := m ^ e

/-- Textbook RSA decryption `c ↦ c ^ d` in `ZMod n`. -/
def rsaDec (n d : ℕ) (c : ZMod n) : ZMod n := c ^ d

/-! ## The RSA problem -/

/-- An RSA inverter for modulus `n`: on public exponent `e` and `y ∈ ZMod n` it outputs a
candidate `e`-th root of `y`. -/
structure Inv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ℕ → ZMod n → ZMod n

attribute [instance] Inv.fintypeΩ Inv.nonemptyΩ

/-- RSA advantage: `Pr[A(e, x ^ e) ^ e = x ^ e]` for a uniform unit `x ∈ (ZMod n)ˣ`. -/
noncomputable def advRSA (k : Key) (A : Inv k.n) : ℝ :=
  prob (fun w : A.Ω × (ZMod k.n)ˣ =>
    (A.run w.1 k.e ((w.2 : ZMod k.n) ^ k.e)) ^ k.e = (w.2 : ZMod k.n) ^ k.e)

/-- Probability that the inverter `A` returns an `e`-th root of the fixed instance `y`. -/
noncomputable def succOn (k : Key) (A : Inv k.n) (y : (ZMod k.n)ˣ) : ℝ :=
  prob (fun ω : A.Ω => (A.run ω k.e (y : ZMod k.n)) ^ k.e = (y : ZMod k.n))

/-- **Random self-reduction.** Coins: `A`'s coins and a uniform unit `r`. On `y` it runs `A`
on `y * r ^ e` and divides the answer by `r`. -/
def rsrRed {n : ℕ} [NeZero n] (A : Inv n) : Inv n where
  Ω := A.Ω × (ZMod n)ˣ
  run w e y := A.run w.1 e (y * (w.2 : ZMod n) ^ e) * ((w.2⁻¹ : (ZMod n)ˣ) : ZMod n)

/-- **Amplification**: `t` independent runs of `rsrRed A`; output the first answer that is
an `e`-th root of `y` (checked publicly), or `0` if there is none. -/
def ampRed {n : ℕ} [NeZero n] (t : ℕ) (A : Inv n) : Inv n where
  Ω := Fin t → A.Ω × (ZMod n)ˣ
  run w e y :=
    (((List.finRange t).map (fun i => (rsrRed A).run (w i) e y)).find?
      (fun x => decide (x ^ e = y))).getD 0

/-! ## Factoring -/

/-- `g` is a nontrivial factor of `n`. -/
def IsNontrivialFactor (n g : ℕ) : Prop := 1 < g ∧ g < n ∧ g ∣ n

/-- **Factoring from `φ(n)`.** With `s = n + 1 - φ` (which is `p + q`) and
`r = ⌊√(s² - 4n)⌋` (which is `q - p`), output `((s - r) / 2, (s + r) / 2)`. -/
def factorFromPhi (n φ : ℕ) : ℕ × ℕ :=
  let s := n + 1 - φ
  let r := Nat.sqrt (s ^ 2 - 4 * n)
  ((s - r) / 2, (s + r) / 2)

/-- **Miller's splitting procedure.** Given `n`, a positive multiple `k` of `λ(n)` and a
unit `a`, write `k = 2 ^ s * t` with `t` odd and look for the first `i < s` such that
`x = a ^ (2 ^ i * t)` satisfies `x ≠ 1`, `x ≠ -1` and `x ^ 2 = 1`; output `gcd(x - 1, n)` for
it, and `1` if there is no such `i`. -/
def millerSplit (n k : ℕ) (a : ZMod n) : ℕ :=
  let s := k.factorization 2
  let t := k / 2 ^ s
  match (List.range s).find? (fun i => decide (a ^ (2 ^ i * t) ≠ 1 ∧ a ^ (2 ^ i * t) ≠ -1 ∧
      a ^ (2 ^ (i + 1) * t) = 1)) with
  | some i => Nat.gcd ((a ^ (2 ^ i * t) - 1 : ZMod n).val) n
  | none => 1

/-- A factoring algorithm for modulus `n`: outputs a candidate factor. -/
structure Fac (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ℕ

attribute [instance] Fac.fintypeΩ Fac.nonemptyΩ

/-- Factoring advantage: probability of outputting a nontrivial factor of `n`. -/
noncomputable def advFAC (k : Key) (F : Fac k.n) : ℝ :=
  prob (fun ω : F.Ω => IsNontrivialFactor k.n (F.run ω))

/-- **Factoring ⇒ RSA reduction.** Run `F`; if it returns a nontrivial factor `g`, set
`L = lcm(g - 1, n / g - 1)`, `d' = e⁻¹ mod L`, and output `y ^ d'`; otherwise output `0`. -/
def facRed {n : ℕ} (F : Fac n) : Inv n where
  Ω := F.Ω
  run ω e y :=
    if 1 < F.run ω ∧ F.run ω < n ∧ F.run ω ∣ n then
      y ^ (((e : ZMod (Nat.lcm (F.run ω - 1) (n / F.run ω - 1)))⁻¹).val)
    else 0

/-! ## Hard-core bit encryption -/

/-- Encrypt one bit `b` with coins `x ∈ (ZMod n)ˣ` and predicate `h`: `(x ^ e, h(x) ⊕ b)`. -/
def bitEnc {n : ℕ} (e : ℕ) (h : ZMod n → Bool) (x : (ZMod n)ˣ) (b : Bool) : ZMod n × Bool :=
  ((x : ZMod n) ^ e, xor (h x) b)

/-- Decrypt: `h(c₁ ^ d) ⊕ c₂`. -/
def bitDec {n : ℕ} (d : ℕ) (h : ZMod n → Bool) (c : ZMod n × Bool) : Bool :=
  xor (h (c.1 ^ d)) c.2

/-- A CPA adversary against bit encryption: on `e` and a ciphertext it outputs a guess. -/
structure CPAAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → ℕ → ZMod n × Bool → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- CPA advantage: `|Pr[D(Enc(0)) = 1] - Pr[D(Enc(1)) = 1]|`. -/
noncomputable def advCPA (k : Key) (h : ZMod k.n → Bool) (D : CPAAdv k.n) : ℝ :=
  |prob (fun w : D.Ω × (ZMod k.n)ˣ => D.guess w.1 k.e (bitEnc k.e h w.2 false) = true) -
    prob (fun w : D.Ω × (ZMod k.n)ˣ => D.guess w.1 k.e (bitEnc k.e h w.2 true) = true)|

/-- A hard-core-bit predictor: on `e` and `x ^ e` it guesses `h(x)`. -/
structure HCAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → ℕ → ZMod n → Bool

attribute [instance] HCAdv.fintypeΩ HCAdv.nonemptyΩ

/-- Hard-core advantage: `|Pr[B(x ^ e) = h(x)] - 1/2|` for a uniform unit `x`. -/
noncomputable def advHC (k : Key) (h : ZMod k.n → Bool) (B : HCAdv k.n) : ℝ :=
  |prob (fun w : B.Ω × (ZMod k.n)ˣ => B.guess w.1 k.e ((w.2 : ZMod k.n) ^ k.e) = h w.2) - 1 / 2|

/-- Hard-core reduction: pick a uniform bit `c`, run `D` on `(y, c)` and output `c ⊕ D(y, c)`. -/
def cpaRed {n : ℕ} (D : CPAAdv n) : HCAdv n where
  Ω := D.Ω × Bool
  guess w e y := xor w.2 (D.guess w.1 e (y, w.2))

/-! ## Oracle computations and RSA full-domain hash -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- A forger against RSA full-domain hash with modulus `n` and finite message space `M`.
On public exponent `e` it makes adaptive queries `.inl m` (hash of `m`) and `.inr m`
(signature on `m`) and outputs a message and a candidate signature. -/
structure Forger (n : ℕ) (M : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → ℕ → OComp (M ⊕ M) (ZMod n) (M × ZMod n)

attribute [instance] Forger.fintypeΩ Forger.nonemptyΩ

/-- Oracle of the EUF-CMA game for RSA-FDH with random oracle `H : M → (ZMod n)ˣ`. State =
list of messages signed so far. A hash query returns `H(m)`; the first `qS` signing queries
return `H(m) ^ d`; later signing queries return `0` and are not recorded. -/
def fdhO (k : Key) {M : Type} (qS : ℕ) (H : M → (ZMod k.n)ˣ) :
    List M → M ⊕ M → ZMod k.n × List M
  | L, .inl m => ((H m : ZMod k.n), L)
  | L, .inr m => if L.length < qS then ((H m : ZMod k.n) ^ k.d, L ++ [m]) else (0, L)

/-- The forger wins: its output `(m*, σ*)` verifies (`σ* ^ e = H(m*)`) and `m*` was not
signed. -/
def fdhWins (k : Key) {M : Type} [DecidableEq M] (qS : ℕ) (F : Forger k.n M)
    (w : F.Ω × (M → (ZMod k.n)ˣ)) : Prop :=
  let out := (F.comp w.1 k.e).run (fdhO k qS w.2) []
  out.1.2 ^ k.e = (w.2 out.1.1 : ZMod k.n) ∧ out.1.1 ∉ out.2

/-- EUF-CMA advantage of `F` against RSA-FDH with at most `qS` signing queries, for a
uniformly random function `H : M → (ZMod n)ˣ` (the random oracle). -/
noncomputable def advFDH (k : Key) {M : Type} [Fintype M] [DecidableEq M] (qS : ℕ)
    (F : Forger k.n M) : ℝ :=
  prob (fdhWins k qS F)

/-- Oracle simulated by Coron's reduction on instance `y`: with coins `c : M → Fin N` and
`r : M → (ZMod n)ˣ`, `H(m) = y * r(m) ^ e` if `c m = 0` and `H(m) = r(m) ^ e` otherwise;
signing queries on `m` with `c m ≠ 0` are answered `r(m)`, those with `c m = 0` with `0`;
the signing budget `qS` is enforced as in `fdhO`. -/
def coronO {n : ℕ} {M : Type} {N : ℕ} (qS e : ℕ) (y : ZMod n) (c : M → Fin N)
    (r : M → (ZMod n)ˣ) : List M → M ⊕ M → ZMod n × List M
  | L, .inl m => (if (c m).val = 0 then y * (r m : ZMod n) ^ e else (r m : ZMod n) ^ e, L)
  | L, .inr m =>
    if L.length < qS then (if (c m).val = 0 then 0 else (r m : ZMod n), L ++ [m]) else (0, L)

/-- **Coron's reduction** with bias `1 / N`: coins are the forger's coins, `c : M → Fin N`
and `r : M → (ZMod n)ˣ`; run the forger against `coronO` and output `σ* * r(m*)⁻¹`. -/
def coronRed {n : ℕ} [NeZero n] {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (qS : ℕ) (F : Forger n M) : Inv n where
  Ω := F.Ω × (M → Fin N) × (M → (ZMod n)ˣ)
  run w e y :=
    let out := (F.comp w.1 e).run (coronO qS e y w.2.1 w.2.2) []
    out.1.2 * (((w.2.2 out.1.1)⁻¹ : (ZMod n)ˣ) : ZMod n)

/-! ## Håstad's broadcast attack -/

/-- Combine `x ≡ a (mod n)` and `x ≡ b (mod m)` into a residue modulo `n * m`, using the
Bézout coefficients of `gcd(n, m) = n * gcdA + m * gcdB`. -/
def crt2 (a n b m : ℕ) : ℕ :=
  (((a : ℤ) * m * Nat.gcdB n m + (b : ℤ) * n * Nat.gcdA n m) % ((n * m : ℕ) : ℤ)).toNat

/-- Chinese remaindering of a list of (residue, modulus) pairs; returns (residue, product). -/
def crtList : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | (c, n) :: rest => (crt2 c n (crtList rest).1 (crtList rest).2, n * (crtList rest).2)

/-- Integer `e`-th root: the largest `x ≤ C` with `x ^ e ≤ C`. -/
def iroot (e C : ℕ) : ℕ := Nat.findGreatest (fun x => x ^ e ≤ C) C

/-- **Håstad's broadcast attack**: Chinese-remainder the ciphertexts, then take the integer
`e`-th root. -/
def hastad (e : ℕ) (cs : List (ℕ × ℕ)) : ℕ := iroot e (crtList cs).1

end CityRSA


