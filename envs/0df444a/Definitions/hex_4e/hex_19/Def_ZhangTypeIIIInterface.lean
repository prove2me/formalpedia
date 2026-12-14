-- Prove2me | Definitions.hex_4e.hex_19.Def_ZhangTypeIIIInterface
-- name    : ZhangTypeIIIInterface
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T15:52:47.961453+00:00
-- url     : https://prove2.me/theorems/4e19ee62-8e11-5750-8405-41ae97d8c014
-- title:
--   Zhang Type III interface (Lemma 12 sum and core bounds)
-- statement:
--   Definitions for the Type III estimate of Zhang (2014), §§3, 13–14:
--   the complete exponential sum T(k;m1,m2;q) of Lemma 12, the small-prime product
--   P0 of (2.10), and the two predicates packaging the Lemma 12 and (13.1) bounds.
--   Contains no theorem and no mathematical claim.  Matches Zhang (2014), §3
--   Lemma 12 and §§13–14.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface

namespace BoundedPrimeGap

/-!
  Interface for the Type III estimate of Zhang (2014), §13–§14.
  All declarations below are definitions only: no mathematical claim is made.
  `zhangT12` is the complete exponential sum T(k;m1,m2;q) of §3 Lemma 12;
  `zhangP0` is the small-prime product of (2.10); the two predicates package
  the Lemma 12 bound and the §13.1 core estimate so that the reduction chain
  can pass them as ordinary arguments.
-/

/-- Paper (2.10): D0 = exp(L1/k0), here L1 = log log x and k0 = 3500000. -/
noncomputable def zhangD0 (x : ℕ) : ℝ :=
  Real.exp (Real.log (Real.log (x : ℝ)) / (3500000 : ℝ))

/-- Paper (2.10): P0 = product of primes p <= D0. -/
noncomputable def zhangP0 (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ zhangD0 x), p

/-- Zhang §3 Lemma 12: T(k;m1,m2;q), written as a sum over ZMod q.  The
    restriction is (l(l+k),q)=1; for squarefree q this is units. -/
noncomputable def zhangT12 (q k m1 m2 : ℕ) [NeZero q] : ℂ :=
  ∑ l : ZMod q,
    if IsUnit l ∧ IsUnit (l + (k : ZMod q)) then
      ∑ t1 : ZMod q, ∑ t2 : ZMod q,
        ZMod.stdAddChar
          ((l : ZMod q) * (t1 : ZMod q)⁻¹ -
            ((l + (k : ZMod q)) : ZMod q) * (t2 : ZMod q)⁻¹ +
            (m1 : ZMod q) * (t1 : ZMod q)⁻¹ -
              (m2 : ZMod q) * (t2 : ZMod q)⁻¹)
    else 0

/-- Zhang (2014) §3 Lemma 12: ‖T(k;m1,m2;q)‖ <= (k,q)^{1/2} q^{3/2+eps}. -/
def TypeIII_Lemma12Bound (ε : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], Squarefree q → ∀ k m₁ m₂ : ℕ,
    ‖zhangT12 q k m₁ m₂‖ ≤
      (Nat.gcd k q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ ((3 : ℝ) / 2 + ε)

/-- Zhang (2014) (13.1): the Type III core deviation bound, with the paper's
    restrictions d coprime to c, x^{1/2-eps} < d < x^{1/2+2 varpi}, d | P(x),
    (d,P0) < D1. -/
def TypeIII_CoreBound (ε : ℝ) : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop,
    ∀ (γ : ℕ → ℝ) (d c : ℕ),
      IsTypeIII_Scale x γ →
      Nat.Coprime d c →
      (x : ℝ) ^ ((1 : ℝ) / 2 - ε) < (d : ℝ) →
      (d : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 2 + 2 * ((1 : ℝ) / 1168)) →
      d ∣ zhangP x →
      (Nat.gcd d (zhangP0 x) : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 1168) →
      |zhangDelta x d c γ| ≤ (x : ℝ) ^ (1 - ε / 2) / (d : ℝ)

end BoundedPrimeGap


