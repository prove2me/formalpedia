-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.tr_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:27:51.979094+00:00
-- url     : https://prove2.me/submissions/3a8b7f41-7a7d-4e1a-992c-13fc8d20d914

import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Theorems.hex_9f.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tu_pull
import Theorems.hex_16.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_eq_tu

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Z : Scheme.{0}} (L : LB X)
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (h : Z ⟶ Y) {W : Y.Opens} {V : Z.Opens} (hV : V ≤ h ⁻¹ᵁ W) {ψ : Y ⟶ X} {a b : L.ι}
    (hW : W ≤ ψ ⁻¹ᵁ (L.U a ⊓ L.U b)) :
    res hV (pullU h W (tr L W ψ a b)) = tr L V (h ≫ ψ) a b := by
  rw [tr_eq_tu, tr_eq_tu]
  exact tu_pull (U := fun p : L.ι × L.ι => L.U p.1 ⊓ L.U p.2) (u := fun p => L.g p.1 p.2) h hV hW
end ReciprocityTheory.ChartRestriction.G.DVR
