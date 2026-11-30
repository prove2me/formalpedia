-- Prove2me | solution 1 for GlobalTheory.SecRingIso.mem_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:34.710798+00:00
-- url     : https://prove2.me/submissions/6eed62f1-2d81-42cb-ac04-13aba3b8ad8e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_SecRingIso_exists_ch
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul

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
theorem _root_.solution {a : H0 L n} {b : H0 L m} {d : H0 L k} (h : ∀ j, fn d j = fn a j * fn b j) {x : X}
    (ha : x ∈ nonzeroLocus a) (hb : x ∈ nonzeroLocus b) : x ∈ nonzeroLocus d := by
  obtain ⟨j, hj⟩ := exists_ch ha
  refine (mem_iff d (𝟙 X) x hj).2 ?_
  rw [sv_mul h (𝟙 X) x hj]
  exact ((mem_iff a (𝟙 X) x hj).1 ha).mul ((mem_iff b (𝟙 X) x hj).1 hb)
end GlobalTheory.SecRingIso
