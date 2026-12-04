-- Prove2me | Definitions.hex_49.hex_3b.Def_PiBaseB_ResearchPaperInterpolation
-- name    : PiBaseB_ResearchPaperInterpolation
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:50.158167+00:00
-- url     : https://prove2.me/theorems/493bc87e-0115-4510-a024-ed50433fdda0
-- title:
--   Polynomial interpolation with weighted formal jets
-- statement:
--   The interpolation map sends a polynomial subject to a weighted degree bound to its jets modulo the prescribed weighted ideals at all centers. A common height multiple clears the rational weights.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperInterpolation.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

open Filter OAI OAI.PiExponent
open scoped BigOperators

namespace PiNormality.PaperInterpolation

noncomputable section

/-- The space of prescribed packets is indexed by monomials of weight strictly below
the height. The source allows monomials of weight at most the height. -/
 def CoefficientInterpolation {m K : ℕ} (W V : Fin (m + 1) → ℚ) (sourceHeight : ℝ)
    (jetHeight : ℚ) (c : Fin K → Fin m → ℂ) : Prop :=
  Function.Surjective (fun P : {P : PiExponentApprox.FramePolynomial m //
      WeightedSliceDegree.SupportBound (fun i => (W i : ℝ)) sourceHeight P} =>
    fun j => JetGeometry.rationalCoefficientPacket V jetHeight (FormalLogJet.formalJet (c j) P.val))

/-- Surjectivity onto the series quotients by the ideals of monomials of weight
at least H, with the nonnegativity needed to define these ideals included. -/
def Interpolates {m K : ℕ} (W V : Fin (m + 1) → ℚ) (H : ℕ)
    (c : Fin K → Fin m → ℂ) : Prop :=
  ∃ hV : ∀ i, 0 ≤ V i, Function.Surjective
    (fun P : {P : PiExponentApprox.FramePolynomial m //
      WeightedSliceDegree.SupportBound (fun i => (W i : ℝ)) H P} =>
      fun j => Ideal.Quotient.mk (JetGeometry.rationalWeightedIdeal V hV H)
        (FormalLogJet.formalJet (c j) P.val))

/-- A common height step determined by the two weight vectors. -/
def heightMultiple {k : ℕ} (W V : Fin k → ℚ) : ℕ := by
  classical
  exact if h : (∀ i, 0 < W i) ∧ (∀ i, 0 < V i) then
    (WeightedGeometryScale.chooseScale W V h.1 h.2).radius else 1

 def fibreWeight {m : ℕ} (w : Fin m → ℚ) (j : ℕ) : ℚ :=
  if h : j < m then w ⟨j, h⟩ else 1

 def weightSequence {m : ℕ} (w : Fin m → ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => fibreWeight w j

/-- The product of the fibre weights with indices strictly before `i`. -/
def previousProduct {m : ℕ} (w : Fin m → ℚ) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.range i.val, (fibreWeight w j : ℝ)

end
end PiNormality.PaperInterpolation


