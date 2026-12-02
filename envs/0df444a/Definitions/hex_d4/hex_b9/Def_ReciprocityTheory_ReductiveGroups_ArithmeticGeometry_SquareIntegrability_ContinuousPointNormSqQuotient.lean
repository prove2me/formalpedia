-- Prove2me | Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:05:35.763794+00:00
-- url     : https://prove2.me/theorems/d4b9106d-d1b5-5bb7-b0a0-6e6566282ee9
-- title:
--   Continuous Point Norm Sq Quotient
-- statement:
--   Definitions and structural lemmas for Continuous Point Norm Sq Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
namespace Col
variable {E : Type} [Field E] [NumberField E]
def wc (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (c : Qc X I) (v : Vsp X.dim) : ℝ :=
  Real.exp (-(q * Real.pi) * ‖uc (IR I) v - uQ X I c‖ ^ 2)
def AE (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (v : Vsp X.dim) : ℝ≥0∞ :=
  ∑' c : Qc X I, ENNReal.ofReal (wc X I q c v)
instance (X : PT E) (I : Submodule ℤ (Vsp X.dim)) : Countable (Qc X I) :=
  (Submodule.mkQ_surjective (NIp X I)).countable
section Avg
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
def PhiE (v : Vsp X.dim) : ℝ≥0∞ :=
  ∑' c : Qc X I, ENNReal.ofReal (wc X I P.q c v *
    (YB hI hP P.q).ptN2 P.q β (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim))))
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
end Avg
section Fin
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP P.q).Sec P.q) {B : ℝ} (hB0 : 0 ≤ B)
  (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hβ hB0 hB
end Fin
end Col
end
end ReciprocityTheory.ChartRestriction.G.I2


