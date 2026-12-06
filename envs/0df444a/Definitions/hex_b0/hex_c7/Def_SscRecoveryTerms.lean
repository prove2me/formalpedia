-- Prove2me | Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms
-- name    : SscRecoveryTerms
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.863595+00:00
-- url     : https://prove2.me/theorems/b0c76902-d394-5862-8250-678c1575ed84
-- title:
--   Finite summation indices of Hermite recovery
-- statement:
--   The product grid indexes all Hermite summands at the origin and all partial sums in any accumulation order.

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

namespace Ssc.D1.RationalJet

/-- One summand of Hermite recovery at the origin, using the computed quotient jet.
The input precision may depend on the node; the outer residue is taken after adding. -/
def gridTerm {a : ℕ} (b : Grid a) (u M p : ℕ)
    (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t)) (t : Grid a) (i : ℕ) : ℚ :=
  let h := (3*M+u-1)/u
  let rep := centeredGridRep b
  gridWeight rep u h t*(quotientJet rep u h t (data t))[i]?.getD 0*(-(rep t:ℚ)/(2:ℚ)^(a+1))^i

/-- The finite terms included by the recovery formula. -/
def activeTerms {a : ℕ} (u h : ℕ) : Finset (Grid a × Fin (h*u)) :=
  Finset.univ.filter (fun x => x.1≠0 ∧ x.2.val<h*(u-gridLevel x.1))

end Ssc.D1.RationalJet


