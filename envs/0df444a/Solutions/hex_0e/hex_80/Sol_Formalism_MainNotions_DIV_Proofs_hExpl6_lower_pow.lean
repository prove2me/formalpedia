-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.hExpl6_lower_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:13.167236+00:00
-- url     : https://prove2.me/submissions/644e482e-c8f1-4179-ac71-eeec91ca3542

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_bPol_le
import Theorems.hex_20.hex_40.Thm_Formalism_MainNotions_DIV_Proofs_hExpl6_lower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
namespace _root_.Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hTu : TuSize Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word),
      -(Formalism.BasicNotions.DV.hExpl6 (Fm.D x i) (Fm.L x i) (Fm.X x i) Fm.Csz u +
          Formalism.BasicNotions.DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))) ≤
        x ^ (9 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b := by
  obtain ⟨x0, h0⟩ := hExpl6_lower Fm hTu
  refine ⟨max x0 (max 9 (500 + 2 * |Fm.CTu| + 30 * |Fm.Csz|)), fun x hx hx1 i u => ?_⟩
  have hsc : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  have h1 := h0 x ((le_max_left _ _).trans hx) hx1 i u
  have h2 := bPol_le (Fm.sizes x hx1 i) (500 + 2 * |Fm.CTu| + 30 * |Fm.Csz|) 9
    (by rw [hsc]; exact (le_max_right _ _).trans hx)
  rw [hsc, hCt] at h2
  norm_num at h2
  linarith
end _root_.Formalism.MainNotions.DIV.Proofs
end Formalism.MainNotions.DIV.Proofs.HHParts
