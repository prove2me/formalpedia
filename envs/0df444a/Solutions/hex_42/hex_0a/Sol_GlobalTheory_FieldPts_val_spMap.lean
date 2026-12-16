-- Prove2me | solution 1 for GlobalTheory.FieldPts.val_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:37.318592+00:00
-- url     : https://prove2.me/submissions/5ce0213b-6244-4cd7-9b34-5935d2bcbe57

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpace
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImageStatement
import Definitions.hex_e8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMapFieldCancel
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceUniqueLiftAnyField
import Theorems.hex_85.hex_a7.Thm_GlobalTheory_FieldPts_comp_closedPoint
import Theorems.hex_3d.hex_8a.Thm_GlobalTheory_Adelic_LinSys_val_spMap_comp
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ZH_RatModel_val_of_notMem
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_ZH_RatModel_val_spMap_comp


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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle GlobalTheory.ZH
open GlobalTheory GlobalTheory.FieldPts
namespace GlobalTheory.FieldPts
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) {K L : Type} [Field K]
    [Field L] (ι : K →+* L) (p : Sp K ⟶ M.Z) (x : Ω) : M.val (spMap ι ≫ p) x = ι (M.val p x) := by
  by_cases hx : x ∈ M.O (p (IsLocalRing.closedPoint K))
  · have h1 := RatModel.val_spMap_comp (M := M) ι p (specializes_rfl) ⟨x, hx⟩
    rw [RatModel.valLoc_eq_val] at h1
    exact h1
  · rw [RatModel.val_of_notMem (IsLocalRing.closedPoint K) hx, map_zero]
    exact RatModel.val_of_notMem (IsLocalRing.closedPoint L) (by rwa [comp_closedPoint])
end GlobalTheory.FieldPts
