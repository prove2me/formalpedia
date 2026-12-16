-- Prove2me | solution 1 for GlobalTheory.TwFam.AdicSum.van_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:22:58.924413+00:00
-- url     : https://prove2.me/submissions/3d2ef397-a5f3-40c2-a54e-e15b5940071b

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_8a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionLinearCombinationOfCompatibleThicke
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZero
import Theorems.hex_cc.hex_22.Thm_GlobalTheory_TwFam_AdicSum_thickMap_fst
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_BaseExpansionExists_thickMap_fst
import Theorems.hex_77.hex_17.Thm_GlobalTheory_FormalTower_thickMap_fst
import Theorems.hex_d8.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_thickMap_fst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
open GlobalTheory GlobalTheory.TwFam GlobalTheory.TwFam.AdicSum
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.TwFam.AdicSum
theorem _root_.solution (I : Ideal R) {D : DegPre R} {K : Type} [Fintype K] {φ : K → (D.P.A.left ⟶ D.P.A.left)} {ε : K → ℤ}
    (s : LB.Sec (LB.LinComb D.P.L φ ε)) (e : ℕ) (h : Van I s (e + 1)) : Van I s e := fun Z x z J hJ => by
  have := h Z (x ≫ thickMap R I e D.P.A) z J hJ
  rwa [Category.assoc, thickMap_fst] at this
end GlobalTheory.TwFam.AdicSum
