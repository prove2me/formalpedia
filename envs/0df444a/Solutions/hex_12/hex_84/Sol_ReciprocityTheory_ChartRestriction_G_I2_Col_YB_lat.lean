-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.YB_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:38:17.584688+00:00
-- url     : https://prove2.me/submissions/d01823dc-db41-44c2-b5de-f7afb94800e3

import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound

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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
variable (hP : Ext.PackingCount)
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (q : ℕ) {t : EuclideanSpace ℂ (Fin (gB (IR I)))} : t ∈ lat (YB hI hP q).b ↔ t ∈ GB X I := by
  show t ∈ lat (bB hI hP) ↔ t ∈ GB X I
  rw [lat_bB]
end ReciprocityTheory.ChartRestriction.G.I2.Col
