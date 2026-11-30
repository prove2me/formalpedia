-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameSmooth.contDiffOn_genProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:05.240147+00:00
-- url     : https://prove2.me/submissions/3d22de22-1088-4eca-aadd-5a95d129fac7

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
import Theorems.hex_1c.hex_2f.Thm_GlobalTheory_TorsionForm_FrameSmooth_contDiffOn_wedge
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul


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
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
namespace GlobalTheory.TorsionForm.FrameSmooth
theorem _root_.solution {m : ℕ} {φ : E → Matrix (Fin m) (Fin m) ℂ} (hφ : EntSmooth φ B)
    (S : Finset (Fin m)) : ContDiffOn ℝ ∞ (fun b => genProd (φ b) S) B := by
  unfold genProd
  induction (S.sort (· ≤ ·)) with
  | nil => exact contDiffOn_const
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact ContDiffOn.sum fun k _ => (hφ i k).smul (contDiffOn_wedge k ih)
end GlobalTheory.TorsionForm.FrameSmooth
