-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.hExpl6_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:46.444752+00:00
-- url     : https://prove2.me/submissions/c3176403-82e4-40fc-9998-a059c665baed

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_e7.hex_06.Thm_Formalism_MainNotions_DIV_Proofs_hExpl6_lower_at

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
        (500 + 2 * |Fm.CTu| + 30 * |Fm.Csz|) * szPol (Fm.L x i) ^ 9 * (Fm.L x i).sc.b := by
  obtain ⟨x0, h0⟩ := hTu
  exact ⟨x0, fun x hx hx1 i u => hExpl6_lower_at (Fm.params x hx1 i) (Fm.sizes x hx1 i) Fm.CTu
    (h0 x hx i).2 (Fm.X x i) Fm.Csz u⟩
end _root_.Formalism.MainNotions.DIV.Proofs
end Formalism.MainNotions.DIV.Proofs.HHParts
