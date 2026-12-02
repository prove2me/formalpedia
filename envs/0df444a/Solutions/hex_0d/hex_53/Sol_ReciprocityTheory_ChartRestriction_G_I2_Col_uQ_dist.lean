-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_dist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:00:03.159148+00:00
-- url     : https://prove2.me/submissions/bd117bfb-f36d-4958-ace3-7130ad9e5990

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Theorems.hex_8f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
variable {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {c c' : Qc X I} (h : c ≠ c') :
    Real.sqrt (b0 (E := E) P.q P.R0) ≤ dist (uQ X I c) (uQ X I c') := by
  have h1 := uQ_sep hI (sub_ne_zero.2 h)
  rw [dist_eq_norm, ← map_sub, ← Real.sqrt_sq (norm_nonneg (uQ X I (c - c')))]
  exact Real.sqrt_le_sqrt h1
end ReciprocityTheory.ChartRestriction.G.I2.Col
