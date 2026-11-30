-- Prove2me | solution 1 for GlobalTheory.SecRingIso.sv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:08.870894+00:00
-- url     : https://prove2.me/submissions/2dbebb30-b6d4-4e9f-bf54-c6a318f81000

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {a : H0 L n} {b : H0 L m} {d : H0 L k} (h : ∀ j, fn d j = fn a j * fn b j) (r : Z ⟶ X) (z : Z)
    {j : Fin 1 → L.ι} (hj : r z ∈ ch L j) : sv r z d j = sv r z a j * sv r z b j :=
  (congrArg (gs r z _) (h j)).trans (gs_mul r z _ hj _ _)
end GlobalTheory.SecRingIso
