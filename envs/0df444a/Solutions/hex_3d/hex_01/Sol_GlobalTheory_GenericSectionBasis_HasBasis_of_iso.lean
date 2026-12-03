-- Prove2me | solution 1 for GlobalTheory.GenericSectionBasis.HasBasis.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:53.784336+00:00
-- url     : https://prove2.me/submissions/b31c3474-089c-4a6e-98ac-0e24cb3fd33d

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Theorems.hex_06.hex_76.Thm_GlobalTheory_GenericSectionBasis_exists_inv_iso
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_GenericGenerated_gs_secOfIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenericSectionBasis
variable {F : Type} [CommRing F] {X Y Y' Z : Scheme.{0}} {n : ℕ}
namespace GlobalTheory.GenericSectionBasis
namespace HasBasis
theorem _root_.solution {A B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (h : LBIso A B) {p : Y ⟶ Sp F}
    (H : HasBasis B p n) : HasBasis A p n := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw', e⟩ := exists_inv_iso w hw
  refine H.transfer hA hB (𝟙 Y) (𝟙 Y) (Category.id_comp _) p p (Category.id_comp _)
    (fun Z r z a b => (gm r z ((LB.div B A).U (b, a)) (w.s (b, a)))⁻¹) _ (fun _ _ h => h)
    (fun t => ⟨secOfIso t hw hA hB, fun Z r z a b ha hb => ?_⟩)
    (fun s => ⟨secOfIso s hw' hB hA, fun Z r z a b ha hb => ?_⟩)
  · rw [Category.comp_id] at hb ⊢
    exact GlobalTheory.GenericGenerated.gs_secOfIso w t hw hA hB a b r z ⟨ha, hb⟩
  · rw [Category.comp_id] at hb ⊢
    rw [GlobalTheory.GenericGenerated.gs_secOfIso w' s hw' hB hA b a r z ⟨hb, ha⟩, e Z r z a b ⟨ha, hb⟩, inv_inv,
      Units.inv_mul_cancel_left]
end HasBasis
end GlobalTheory.GenericSectionBasis
