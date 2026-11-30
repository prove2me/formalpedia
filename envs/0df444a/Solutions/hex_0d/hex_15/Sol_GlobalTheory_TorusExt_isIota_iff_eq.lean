-- Prove2me | solution 1 for GlobalTheory.TorusExt.isIota_iff_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:02:59.823108+00:00
-- url     : https://prove2.me/submissions/726733ed-e316-47a1-917d-7c997d687cf6

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Theorems.hex_c9.hex_d7.Thm_GlobalTheory_TorusExt_isIota_unique
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_TorusExt_isIota_iota

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
namespace GlobalTheory.TorusExt
theorem _root_.solution (hB : D.TauBimult) (x : D.X) (g : GtPtF D F) : GtPtF.IsIota x g ↔ g = iota hB F x :=
  ⟨fun h => isIota_unique h (isIota_iota hB x), fun h => h ▸ isIota_iota hB x⟩
end GlobalTheory.TorusExt
