-- Prove2me | solution 1 for GlobalTheory.PolFan.Mark.Exist.cone_bal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:41.314193+00:00
-- url     : https://prove2.me/submissions/c8e0ab98-599e-4fc3-999f-80106f48efd0

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealCone
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BilinFormExistsPrimitiveOfNeZero
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditiveStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_PolFan_Mark_Exist_apply_of_cone
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_54.hex_2d.Thm_GlobalTheory_Forms_mem_balForms
import Theorems.hex_56.hex_72.Thm_GlobalTheory_PolFan_mem_balForms
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_TauTwist_IsScalarForm_mem_balForms
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.Mark
open GlobalTheory.PolFan.Mark.Exist
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
namespace GlobalTheory.PolFan.Mark.Exist
theorem _root_.solution {O : Type} [CommRing O] {bar : O → O} [Module O X] (hγ : ∀ i, γ i ∈ balForms bar X)
    {x : LinearMap.BilinForm ℤ X} (hx : InRCone γ x) : x ∈ balForms bar X := by
  obtain ⟨c, hc, h⟩ := hx
  rw [mem_balForms]
  refine ⟨fun y z => ?_, fun a y z => ?_⟩
  · have hr : (x y z : ℝ) = x z y := by
      rw [apply_of_cone h y z, apply_of_cone h z y]
      exact Finset.sum_congr rfl fun i _ => by rw [(mem_balForms.1 (hγ i)).1 y z]
    exact_mod_cast hr
  · have hr : (x (a • y) z : ℝ) = x y (bar a • z) := by
      rw [apply_of_cone h (a • y) z, apply_of_cone h y (bar a • z)]
      exact Finset.sum_congr rfl fun i _ => by rw [(mem_balForms.1 (hγ i)).2 a y z]
    exact_mod_cast hr
end GlobalTheory.PolFan.Mark.Exist
