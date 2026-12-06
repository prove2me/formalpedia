-- Prove2me | Definitions.hex_06.hex_5b.Def_RNotes_PartI_Chapter01_Probe_class1
-- name    : RNotes_PartI_Chapter01_Probe_class1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:29:55.573025+00:00
-- url     : https://prove2.me/theorems/065b18de-1da6-5528-8422-7713d562dff2
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Probe_class1
-- statement:
--   Support module `RNotes.PartI.Chapter01.Probe_class1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Probe_class1 of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_95.hex_e7.Def_RNotes_PartI_Chapter01_Entry_1_2_2_Dissection

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: termwise class-1 dissection of `T(λ,r) = f(-r,-λr²)`.

Claim: `term(-r,-λr², 5n+1) = (-r)·term(-λ^15 r^50, -λ^10 r^25, n)`.

Both sides expand into the canonical monomial
`class1_CN = (-1)^(1+Tf+Tb) · λ^(15·Tf+10·Tb) · r^(1+50·Tf+25·Tb)`,
where `Tf = thetaForwardExponent n` and `Tb = thetaBackwardExponent n`.

Proof architecture (following the audit in chatgpt-answers/Q6988):

1. Unfold `ramanujanThetaTerm`, rewrite each negation as `(-1)·base`, and expand
   every product-power with `mul_pow` / collapse nested powers with `pow_mul`
   (exponents stay in `15·Tf`, `10·Tb`, `50·Tf`, `25·Tb` order).

2. Regroup the complex factors by base with `ring`.  The calc starts with `_` so
   that no associativity-pattern mismatch can arise.

3. Collapse each base (sign, λ, r) into a single power in a separate small
   `have`, using `rw [← pow_add]` inside a context where only one base occurs.
   On the `5n+1` (left) side the run-down order is sign, r, λ, so each of the
   verified Nat lemmas `class1_sign_nat`, `class1_exp_r_nat`,
   `class1_exp_lambda_nat` finds its intended, now-unique occurrence.

All exponents are ℕ powers, so no nonzero hypotheses are needed.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

namespace Entry_1_2_2_Probe

open RNotes.PartI.Chapter01.Entry_1_2_2

/-- The canonical monomial both sides of the class-1 termwise identity reduce
to: `(-1)^(1+Tf+Tb) · λ^(15·Tf+10·Tb) · r^(1+50·Tf+25·Tb)`. -/
def class1_CN (lambda r : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n)
    * lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n)
    * r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n)

/-- Sign powers on the left (class-1) side: two `(-1)` factors collapse to one,
and the exponent identity `class1_sign_nat` converts them to `n`-indices. -/
private lemma class1_lhs_sign (n : ℤ) :
    (-1 : ℂ) ^ thetaForwardExponent (5 * n + 1) *
      (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 1) =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, class1_sign_nat]

/-- λ powers on the left (class-1) side: the single backward power re-indexes
to `n` via `class1_exp_lambda_nat`. -/
private lemma class1_lhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ thetaBackwardExponent (5 * n + 1) =
    lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [class1_exp_lambda_nat]

/-- r powers on the left (class-1) side: the two r-powers collapse, and
`class1_exp_r_nat` converts the combined exponent to `n`-indices. -/
private lemma class1_lhs_r (r : ℂ) (n : ℤ) :
    r ^ thetaForwardExponent (5 * n + 1) * r ^ (2 * thetaBackwardExponent (5 * n + 1)) =
    r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
  rw [← pow_add, class1_exp_r_nat]

/-- LHS placement: the left side of `class1_T` reduces to `class1_CN`. -/
private theorem class1_T_lhs_eq (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1) =
      class1_CN lambda r n := by
  unfold class1_CN
  rw [ramanujanThetaTerm]
  -- -r = (-1)·r and -(λr²) = (-1)·(λr²); expand the product-powers.
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  rw [show (-(lambda * r ^ 2) : ℂ) = (-1 : ℂ) * (lambda * r ^ 2) by ring]
  simp only [mul_pow, pow_mul]
  -- Regroup the complex factors by base, then collapse each base separately.
  calc
    _ = ((-1 : ℂ) ^ thetaForwardExponent (5 * n + 1) *
          (-1 : ℂ) ^ thetaBackwardExponent (5 * n + 1)) *
        lambda ^ thetaBackwardExponent (5 * n + 1) *
        (r ^ thetaForwardExponent (5 * n + 1) * r ^ (2 * thetaBackwardExponent (5 * n + 1))) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) *
        r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
        rw [← class1_lhs_sign, ← class1_lhs_lambda, ← class1_lhs_r]

/-- Sign powers on the right side: the free leading `(-1) = (-1)^1` joins the
two `(-1)`-bases from the θ-terms, and no further re-indexing is needed. -/
private lemma class1_rhs_sign (n : ℤ) :
    (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
      (-1 : ℂ) ^ thetaBackwardExponent n =
    (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) := by
  rw [← pow_add, ← pow_add]

/-- λ powers on the right side: `λ^(15·Tf)` and `λ^(10·Tb)` collapse. -/
private lemma class1_rhs_lambda (lambda : ℂ) (n : ℤ) :
    lambda ^ (15 * thetaForwardExponent n) * lambda ^ (10 * thetaBackwardExponent n) =
    lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) := by
  rw [← pow_add]

/-- r powers on the right side: the free leading `r = r^1` joins `r^(50·Tf)`
and `r^(25·Tb)`. -/
private lemma class1_rhs_r (r : ℂ) (n : ℤ) :
    r ^ 1 * r ^ (50 * thetaForwardExponent n) * r ^ (25 * thetaBackwardExponent n) =
    r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
  rw [← pow_add, ← pow_add]

/-- RHS placement: the right side of `class1_T` reduces to `class1_CN`. -/
private theorem class1_T_rhs_eq (lambda r : ℂ) (n : ℤ) :
    (-r : ℂ) * ramanujanThetaTerm (-(lambda ^ 15 * r ^ 50)) (-(lambda ^ 10 * r ^ 25)) n =
      class1_CN lambda r n := by
  unfold class1_CN
  rw [ramanujanThetaTerm]
  -- Write the leading `-r` as `(-1)·r`.
  rw [show (-r : ℂ) = (-1 : ℂ) * r by ring]
  -- Rewrite the θ-term bases as `(-1)·(λ^e·r^f)` and expand every product-power,
  -- then collapse each nested power `(a^m)^n = a^(m·n)`.
  rw [show (-(lambda ^ 15 * r ^ 50) : ℂ) = (-1 : ℂ) * (lambda ^ 15 * r ^ 50) by ring]
  rw [show (-(lambda ^ 10 * r ^ 25) : ℂ) = (-1 : ℂ) * (lambda ^ 10 * r ^ 25) by ring]
  simp only [mul_pow]
  -- `pow_mul : a ^ (m * n) = (a ^ m) ^ n` expands; reverse it to collapse the
  -- nested powers `(λ^15)^Tf = λ^(15·Tf)` etc. produced by `mul_pow`.
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ = (-1 : ℂ) ^ 1 * r ^ 1 *
          ((-1 : ℂ) ^ thetaForwardExponent n * (lambda ^ (15 * thetaForwardExponent n) *
            r ^ (50 * thetaForwardExponent n))) *
          ((-1 : ℂ) ^ thetaBackwardExponent n * (lambda ^ (10 * thetaBackwardExponent n) *
            r ^ (25 * thetaBackwardExponent n))) := by
          simp only [pow_one]
          ring
    _ = ((-1 : ℂ) ^ 1 * (-1 : ℂ) ^ thetaForwardExponent n *
          (-1 : ℂ) ^ thetaBackwardExponent n) *
        (lambda ^ (15 * thetaForwardExponent n) * lambda ^ (10 * thetaBackwardExponent n)) *
        (r ^ 1 * r ^ (50 * thetaForwardExponent n) * r ^ (25 * thetaBackwardExponent n)) := by
        ring
    _ = (-1 : ℂ) ^ (1 + thetaForwardExponent n + thetaBackwardExponent n) *
        lambda ^ (15 * thetaForwardExponent n + 10 * thetaBackwardExponent n) *
        r ^ (1 + 50 * thetaForwardExponent n + 25 * thetaBackwardExponent n) := by
        rw [← class1_rhs_sign, ← class1_rhs_lambda, ← class1_rhs_r]

/-- Termwise class-1 dissection identity. -/
theorem class1_T (lambda r : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-r) (-(lambda * r ^ 2)) (5 * n + 1) =
      (-r : ℂ) * ramanujanThetaTerm (-(lambda ^ 15 * r ^ 50))
        (-(lambda ^ 10 * r ^ 25)) n := by
  exact (class1_T_lhs_eq lambda r n).trans (class1_T_rhs_eq lambda r n).symm

end Entry_1_2_2_Probe

end RNotes

end


