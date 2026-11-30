-- Prove2me | solution 1 for GlobalTheory.TopMinorWedge.det_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:46.126057+00:00
-- url     : https://prove2.me/submissions/62bae3e4-0183-4a13-ac21-ea49b0dfb4da

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
import Theorems.hex_1a.hex_c0.Thm_GlobalTheory_det_mul_eq_sum_minors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.TopMinorWedge
namespace GlobalTheory.TopMinorWedge
theorem _root_.solution {n l : ℕ} (A : Matrix (Fin l) (Fin n) ℂ) (B : Matrix (Fin n) (Fin l) ℂ) :
    (A * B).det = ∑ I : BranchingSupport.Sub n l, (A.submatrix id (I.1.orderEmbOfFin I.2)).det *
      (B.submatrix (I.1.orderEmbOfFin I.2) id).det := by
  rw [GlobalTheory.det_mul_eq_sum_minors]
  exact Fintype.sum_equiv
    (⟨fun S => ⟨S.1, S.2⟩, fun S => ⟨S.1, S.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      Set.powersetCard (Fin n) l ≃ BranchingSupport.Sub n l) _ _ (fun _ => rfl)
end GlobalTheory.TopMinorWedge
