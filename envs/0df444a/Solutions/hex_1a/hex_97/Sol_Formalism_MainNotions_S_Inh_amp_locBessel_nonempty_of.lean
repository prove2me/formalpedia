-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_locBessel_nonempty_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:28.764248+00:00
-- url     : https://prove2.me/submissions/e81e42da-efdd-47ac-92e2-29458d638fca

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_2f.hex_73.Thm_Formalism_MainNotions_S_Inh_amp_locBessel_exists_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {k r : ℕ} (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) (hlam : IsHCParam lam) (hz : inWb k r z ∧ 0 < Tz k r z)
    (hσ : amp_HDS k r ε lam) (hπ : amp_HType k r z u) (hW : amp_HHaarW k r z) : Nonempty (LocBessel k r) := by
  obtain ⟨L, -⟩ := amp_locBessel_exists_of ε lam z z u u 0 0 hlam hz hz hσ hπ hπ hW hW
  exact ⟨L⟩
end Formalism.MainNotions.S.Inh
