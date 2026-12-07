-- Prove2me | solution 2 for GlobalTheory.MaxCusp.isFreqZ_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:16.778495+00:00
-- url     : https://prove2.me/submissions/0d875e38-1a7d-46d1-8ee6-c55296144c8a

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
theorem solution (g : ℕ) : IsFreqZ (d := 2) X g = X.IsFreqZ g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
