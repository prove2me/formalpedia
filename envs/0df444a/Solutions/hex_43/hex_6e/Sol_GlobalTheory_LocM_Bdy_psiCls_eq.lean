-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.psiCls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:29:23.111631+00:00
-- url     : https://prove2.me/submissions/f2daf5f5-842f-4ec2-853a-d97b2d9d4def

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_LocM_Bdy_toK_cls_eq
import Theorems.hex_9d.hex_13.Thm_GlobalTheory_PsiCoordLocal_exists_unit_of_coord
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_PsiCoordLocal_ne_zero_of_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution {χ : Dg.toPre.X} {r : R} (hr : PsiCoord Dg.toPre χ r) :
    psiCls Dg χ = toK r (GlobalTheory.PsiCoordLocal.ne_zero_of_coord hr) := by
  obtain ⟨u, hu⟩ := GlobalTheory.PsiCoordLocal.exists_unit_of_coord (coord_spec Dg χ) hr
  exact toK_cls_eq _ _ ⟨u, by rw [hu, mul_comm]⟩
end GlobalTheory.LocM.Bdy
