-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.curve_not_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:09.934196+00:00
-- url     : https://prove2.me/submissions/f0e3c3a8-c49e-4afb-b60b-35301ffcb1d4

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
namespace Formalism.L2.Th1.B.Iso
theorem _root_.solution : NotReduce := by
  intro G _ G1 β β' hβ hβ' hinj t0 t' t'' h0 h1 h2 h3 h4
  have key : t0 ∉ G1 := by
    intro hm
    have h5 : β' t0 = t'' := by rw [h0, map_add, h1, h2, zero_add]
    have h6 : t'' ∈ G1 := h5 ▸ hβ' t0 hm
    exact h3 (hinj t'' h6 h4)
  refine ⟨key, ?_⟩
  intro Q hQ hm
  exact key (hQ ▸ hβ Q hm)
end Formalism.L2.Th1.B.Iso
