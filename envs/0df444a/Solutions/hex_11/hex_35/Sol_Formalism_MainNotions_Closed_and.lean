-- Prove2me | solution 1 for Formalism.MainNotions.Closed.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:01:47.947684+00:00
-- url     : https://prove2.me/submissions/09c180ea-4bfa-4e71-8b96-f5e43fa41598

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_78.hex_d7.Thm_Formalism_MainNotions_FamP_large_sup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
namespace Closed
theorem _root_.solution {𝒞 : FamClass} {P Q : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (hP : Closed 𝒞 P) (hQ : Closed 𝒞 Q) :
    Closed 𝒞 (fun Fm CH => P Fm CH ∧ Q Fm CH) := by
  obtain ⟨a, ha, hP⟩ := hP
  obtain ⟨b, hb, hQ⟩ := hQ
  refine ⟨min a b, lt_min ha hb, fun e he hle => ?_⟩
  obtain ⟨K, hK⟩ := hP e he (hle.trans (min_le_left _ _))
  obtain ⟨K', hK'⟩ := hQ e he (hle.trans (min_le_right _ _))
  exact ⟨K.sup K', fun Fm CH hc h =>
    ⟨hK Fm CH hc ((Fm.large_sup K K' CH).1 h).1, hK' Fm CH hc ((Fm.large_sup K K' CH).1 h).2⟩⟩
end Closed
end Formalism.MainNotions
