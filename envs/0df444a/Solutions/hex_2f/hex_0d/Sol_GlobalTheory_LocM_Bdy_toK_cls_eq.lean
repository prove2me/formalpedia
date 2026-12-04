-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.toK_cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:56.621147+00:00
-- url     : https://prove2.me/submissions/0281d89e-42cb-470a-b902-1793c36bc077

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff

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
omit [IsLocalRing R]
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : ∃ u : Rˣ, x * u = y) : (toK x hx : Cls R) = toK y hy := by
  obtain ⟨u, rfl⟩ := h
  exact cls_eq_iff.2 ⟨u, (map_mul _ _ _).symm⟩
end GlobalTheory.LocM.Bdy
