-- Prove2me | Definitions.hex_d0.hex_8c.Def_CityPaillier
-- name    : CityPaillier
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-06T16:35:41.319499+00:00
-- url     : https://prove2.me/theorems/d08cb731-d825-5f19-b453-a2dee6b296b7
-- title:
--   Paillier encryption, composite residuosity and Damgård–Jurik
-- statement:
--   Definitions for Paillier encryption, composite residuosity and the Damgård–Jurik generalisation.
--
--   * A **modulus** is $n = pq$ for distinct primes $p, q$ with $\gcd(n, (p-1)(q-1)) = 1$ (this forces $p, q$ odd); $\lambda = \operatorname{lcm}(p-1, q-1)$.
--   * $L(u) = \lfloor (u-1)/n \rfloor$ on natural numbers; a unit $r \in (\mathbb Z/n)^*$ is lifted to $\mathbb Z/n^s$ via its representative in $[0,n)$.
--   * **Paillier**: for a base $g \in \mathbb Z/n^2$, $\mathrm{Enc}_g(m; r) = g^m r^n \bmod n^2$ ($m \in \mathbb Z/n$, $r \in (\mathbb Z/n)^*$) and $\mathrm{Dec}_g(c) = L(c^\lambda \bmod n^2)\cdot L(g^\lambda \bmod n^2)^{-1} \bmod n$. $g$ is an *admissible base* if it is a unit and $L(g^\lambda \bmod n^2)$ is prime to $n$.
--   * **DCR**: a distinguisher's advantage is $|\Pr[B(r^n)=1] - \Pr[B(u)=1]|$ for $r \leftarrow (\mathbb Z/n)^*$, $u \leftarrow (\mathbb Z/n^2)^*$.
--   * **IND-CPA**: the adversary sees $g$, picks $(m_0, m_1)$, gets $\mathrm{Enc}_g(m_b; r)$ and guesses $b$; advantage $|2\Pr[\text{win}]-1|$. The fixed reduction `cpaRed` embeds a DCR challenge $z$ as $g^{m_b} z$.
--   * **Class / RSA[n,n]**: `advRoot` is the probability of computing an $n$-th root of $x^n \bmod n$; `advClass` the probability of recovering $m$ from $\mathrm{Enc}_g(m;r)$. The fixed reduction `classRed` (base $1+n$) computes $y = I(w \bmod n)$ and outputs $L(w \cdot y^{-n} \bmod n^2)$.
--   * **Damgård–Jurik**: $\mathrm{Enc}(m; r) = (1+n)^m r^{n^s} \bmod n^{s+1}$ for $m \in \mathbb Z/n^s$; decryption raises to $d = \lambda\,(\lambda^{-1} \bmod n^s)$ and runs the paper's iterative extraction algorithm (`djExtract`).
--
--   Adversaries are computationally unbounded with finite nonempty coin sets and are indexed by the modulus (concrete per-modulus security).
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999 (https://doi.org/10.1007/3-540-48910-X_16); I. Damgård and M. Jurik, A generalisation, a simplification and some applications of Paillier's probabilistic public-key system, PKC 2001 (https://doi.org/10.1007/3-540-44586-2_9), Section 3

import Mathlib

/-!
# Paillier encryption, composite residuosity and the Damgård–Jurik generalisation

References: P. Paillier, *Public-key cryptosystems based on composite degree residuosity
classes*, EUROCRYPT 1999; I. Damgård and M. Jurik, *A generalisation, a simplification and
some applications of Paillier's probabilistic public-key system*, PKC 2001.

* A `Modulus` is `n = p * q` for distinct primes `p, q` with `gcd(n, (p - 1)(q - 1)) = 1`;
  `λ = lcm(p - 1, q - 1)` is the Carmichael function of `n`.
* `liftU s r` lifts a unit `r ∈ (ZMod n)ˣ` to `ZMod (n ^ s)` via its canonical
  representative in `[0, n)`.
* Paillier encryption with base `g ∈ ZMod (n ^ 2)`: `enc g m r = g ^ m * r ^ n` for
  `m ∈ ZMod n`, `r ∈ (ZMod n)ˣ`; decryption `dec g c = L(c ^ λ) / L(g ^ λ) mod n` with
  `L(u) = (u - 1) / n` applied to the representative in `[0, n ^ 2)`.
  `ValidBase g` is Paillier's condition on `g`: `g` is a unit and `L(g ^ λ)` is prime to `n`.
* Adversaries are computationally unbounded with finite, nonempty coin sets, and are indexed
  by the modulus they attack (concrete, per-modulus security); all bounds are exact.
  Fixed reductions, defined before any adversary: `cpaRed` (IND-CPA ⇒ DCR) and `classRed`
  (computing composite residuosity classes from `n`-th roots modulo `n`).
* Damgård–Jurik: `djEnc s m r = (1 + n) ^ m * r ^ (n ^ s)` in `ZMod (n ^ (s + 1))` for
  `m ∈ ZMod (n ^ s)`, and `djDec` raises to `d = λ · (λ⁻¹ mod n ^ s)` and runs the paper's
  extraction algorithm `djExtract`.

All randomness is uniform over finite types.
-/

namespace CityPaillier

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Moduli -/

/-- The Carmichael function of `p * q` for distinct primes `p, q`: `lcm(p - 1, q - 1)`. -/
def carmichael (p q : ℕ) : ℕ := Nat.lcm (p - 1) (q - 1)

/-- A Paillier modulus: distinct primes `p, q` with `gcd(p q, (p - 1)(q - 1)) = 1`. -/
structure Modulus where
  p : ℕ
  q : ℕ
  hp : p.Prime
  hq : q.Prime
  hpq : p ≠ q
  hgcd : Nat.Coprime (p * q) ((p - 1) * (q - 1))

/-- The modulus `n = p * q`. -/
def Modulus.n (N : Modulus) : ℕ := N.p * N.q

/-- `λ = lcm(p - 1, q - 1)`. -/
def Modulus.lam (N : Modulus) : ℕ := carmichael N.p N.q

instance Modulus.neZeroPow (N : Modulus) (s : ℕ) : NeZero (N.n ^ s) :=
  ⟨pow_ne_zero _ (Nat.mul_ne_zero N.hp.ne_zero N.hq.ne_zero)⟩

instance Modulus.neZero (N : Modulus) : NeZero N.n :=
  ⟨Nat.mul_ne_zero N.hp.ne_zero N.hq.ne_zero⟩

/-- Paillier's function `L(u) = (u - 1) / n` (natural-number division). -/
def Lfun (n u : ℕ) : ℕ := (u - 1) / n

/-- Lift a unit modulo `n` to `ZMod (n ^ s)` via its representative in `[0, n)`. -/
def liftU {n : ℕ} (s : ℕ) (r : (ZMod n)ˣ) : ZMod (n ^ s) := ((r : ZMod n).val : ZMod (n ^ s))

/-! ## The Paillier cryptosystem -/

/-- Paillier's admissible bases: `g` is a unit modulo `n ^ 2` and `L(g ^ λ mod n ^ 2)` is
prime to `n` (equivalently, the order of `g` is a nonzero multiple of `n`). -/
def ValidBase (N : Modulus) (g : ZMod (N.n ^ 2)) : Prop :=
  IsUnit g ∧ Nat.Coprime (Lfun N.n (g ^ N.lam).val) N.n

/-- Paillier encryption of `m ∈ ZMod n` with randomness `r ∈ (ZMod n)ˣ`: `g ^ m * r ^ n`
in `ZMod (n ^ 2)`. -/
def enc (N : Modulus) (g : ZMod (N.n ^ 2)) (m : ZMod N.n) (r : (ZMod N.n)ˣ) :
    ZMod (N.n ^ 2) :=
  g ^ m.val * liftU 2 r ^ N.n

/-- Paillier decryption: `L(c ^ λ mod n ^ 2) * L(g ^ λ mod n ^ 2)⁻¹ mod n`. -/
def dec (N : Modulus) (g : ZMod (N.n ^ 2)) (c : ZMod (N.n ^ 2)) : ZMod N.n :=
  (Lfun N.n (c ^ N.lam).val : ZMod N.n) * ((Lfun N.n (g ^ N.lam).val : ZMod N.n))⁻¹

/-! ## Decisional composite residuosity and IND-CPA security -/

/-- A DCR distinguisher for modulus `n`: on input `z ∈ ZMod (n ^ 2)` it outputs a bit. -/
structure DCRAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → ZMod (n ^ 2) → Bool

attribute [instance] DCRAdv.fintypeΩ DCRAdv.nonemptyΩ

/-- DCR advantage: `|Pr[B(r ^ n) = 1] - Pr[B(u) = 1]|` for `r` uniform in `(ZMod n)ˣ`
(lifted to `ZMod (n ^ 2)`) and `u` uniform in `(ZMod (n ^ 2))ˣ`. -/
noncomputable def advDCR (N : Modulus) (B : DCRAdv N.n) : ℝ :=
  |prob (fun w : B.Ω × (ZMod N.n)ˣ => B.guess w.1 (liftU 2 w.2 ^ N.n) = true) -
    prob (fun w : B.Ω × (ZMod (N.n ^ 2))ˣ => B.guess w.1 (w.2 : ZMod (N.n ^ 2)) = true)|

/-- An IND-CPA adversary for modulus `n`: on public base `g` it chooses two messages, and on
`g` and the challenge ciphertext it outputs a guess. Both stages share the coins `Ω`. -/
structure CPAAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → ZMod (n ^ 2) → ZMod n × ZMod n
  guess : Ω → ZMod (n ^ 2) → ZMod (n ^ 2) → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- The IND-CPA game for public key `(n, g)`: coins `ω`, challenge bit `b` and encryption
randomness `r`; the adversary wins if it guesses `b` from `enc g m_b r`. -/
def cpaWins (N : Modulus) (g : ZMod (N.n ^ 2)) (A : CPAAdv N.n)
    (w : A.Ω × Bool × (ZMod N.n)ˣ) : Prop :=
  A.guess w.1 g (enc N g (if w.2.1 then (A.choose w.1 g).2 else (A.choose w.1 g).1) w.2.2)
    = w.2.1

/-- IND-CPA advantage `|2 Pr[win] - 1|`. -/
noncomputable def advCPA (N : Modulus) (g : ZMod (N.n ^ 2)) (A : CPAAdv N.n) : ℝ :=
  |2 * prob (cpaWins N g A) - 1|

/-- **IND-CPA ⇒ DCR reduction** (fixed, black-box in `A`). Coins: `A`'s coins and a bit `b`.
On `z`, embed it as the challenge `g ^ m_b * z` and output `1` iff `A` guesses `b`. -/
def cpaRed {n : ℕ} (g : ZMod (n ^ 2)) (A : CPAAdv n) : DCRAdv n where
  Ω := A.Ω × Bool
  guess w z :=
    decide (A.guess w.1 g (g ^ (if w.2 then (A.choose w.1 g).2 else (A.choose w.1 g).1).val * z)
      = w.2)

/-! ## Computing residuosity classes from `n`-th roots modulo `n` -/

/-- An `n`-th root finder modulo `n` (an RSA inverter for exponent `e = n`). -/
structure RootAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ZMod n → ZMod n

attribute [instance] RootAdv.fintypeΩ RootAdv.nonemptyΩ

/-- RSA[n, n] advantage: `Pr[I(x ^ n) ^ n = x ^ n]` for `x` uniform in `(ZMod n)ˣ`. -/
noncomputable def advRoot (N : Modulus) (I : RootAdv N.n) : ℝ :=
  prob (fun w : I.Ω × (ZMod N.n)ˣ =>
    (I.run w.1 ((w.2 : ZMod N.n) ^ N.n)) ^ N.n = (w.2 : ZMod N.n) ^ N.n)

/-- A class-computing algorithm: on `w ∈ ZMod (n ^ 2)` it outputs a candidate class. -/
structure ClassAdv (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ZMod (n ^ 2) → ZMod n

attribute [instance] ClassAdv.fintypeΩ ClassAdv.nonemptyΩ

/-- Class[n, g] advantage: probability of recovering `m` from `enc g m r` for `m` uniform in
`ZMod n` and `r` uniform in `(ZMod n)ˣ`. -/
noncomputable def advClass (N : Modulus) (g : ZMod (N.n ^ 2)) (C : ClassAdv N.n) : ℝ :=
  prob (fun w : C.Ω × ZMod N.n × (ZMod N.n)ˣ => C.run w.1 (enc N g w.2.1 w.2.2) = w.2.1)

/-- **Class ⇐ RSA[n, n] reduction** for base `1 + n` (fixed, black-box in `I`). On `w`,
compute `y = I(w mod n)`, lift `y` to `Y ∈ ZMod (n ^ 2)` via its representative in `[0, n)`,
and output `L(w * (Y ^ n)⁻¹)`. -/
def classRed {n : ℕ} (I : RootAdv n) : ClassAdv n where
  Ω := I.Ω
  run ω w :=
    let y := I.run ω ((w.val : ℕ) : ZMod n)
    let Y : ZMod (n ^ 2) := (y.val : ZMod (n ^ 2))
    (Lfun n (w * (Y ^ n)⁻¹).val : ZMod n)

/-! ## Damgård–Jurik -/

/-- Damgård–Jurik encryption with `g = 1 + n`: `(1 + n) ^ m * r ^ (n ^ s)` in
`ZMod (n ^ (s + 1))` for `m ∈ ZMod (n ^ s)`. -/
def djEnc (N : Modulus) (s : ℕ) (m : ZMod (N.n ^ s)) (r : (ZMod N.n)ˣ) :
    ZMod (N.n ^ (s + 1)) :=
  (1 + (N.n : ZMod (N.n ^ (s + 1)))) ^ m.val * liftU (s + 1) r ^ (N.n ^ s)

/-- One step (index `k`) of the inner loop of the Damgård–Jurik extraction algorithm at
level `j`, on state `(i, t₁, t₂)`:
`i := i - 1; t₂ := t₂ * i mod n ^ j; t₁ := t₁ - t₂ * n ^ (k - 1) / k! mod n ^ j`,
where `/ k!` is multiplication by the inverse of `k!` modulo `n ^ j`. -/
def djStep (n j k : ℕ) (st : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let i := st.1 - 1
  let t₂ := (st.2.2 * i) % ((n ^ j : ℕ) : ℤ)
  let t₁ := (st.2.1 - t₂ * (n : ℤ) ^ (k - 1) *
      (((Nat.factorial k : ZMod (n ^ j))⁻¹).val : ℤ)) % ((n ^ j : ℕ) : ℤ)
  (i, t₁, t₂)

/-- Level `j` of the extraction algorithm, from the current value `i` of the outer loop:
`t₁ := L(a mod n ^ (j + 1)); t₂ := i`, run the inner loop for `k = 2, …, j`, and return
the new value `i := t₁`. -/
def djLevel (n : ℕ) (a : ℕ) (j : ℕ) (i : ℤ) : ℤ :=
  (((List.range (j - 1)).map (· + 2)).foldl (fun st k => djStep n j k st)
    (i, (Lfun n (a % n ^ (j + 1)) : ℤ), i)).2.1

/-- **Damgård–Jurik extraction**: given `a = (1 + n) ^ m mod n ^ (s + 1)` (as its
representative), compute `m mod n ^ s` by running `djLevel` for `j = 1, …, s` from `i = 0`. -/
def djExtract (n s : ℕ) (a : ℕ) : ZMod (n ^ s) :=
  (((List.range s).map (· + 1)).foldl (fun i j => djLevel n a j i) (0 : ℤ) : ℤ)

/-- The decryption exponent `d = λ · (λ⁻¹ mod n ^ s)`, so that `d ≡ 0 (mod λ)` and
`d ≡ 1 (mod n ^ s)`. -/
def djD (N : Modulus) (s : ℕ) : ℕ := N.lam * (((N.lam : ZMod (N.n ^ s)))⁻¹).val

/-- Damgård–Jurik decryption: `djExtract (c ^ d mod n ^ (s + 1))`. -/
def djDec (N : Modulus) (s : ℕ) (c : ZMod (N.n ^ (s + 1))) : ZMod (N.n ^ s) :=
  djExtract N.n s (c ^ djD N s).val

end CityPaillier


