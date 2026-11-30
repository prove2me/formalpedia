-- Prove2me | solution 1 for Formalism.MainNotions.S.continuous_coefOn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:46:34.69394+00:00
-- url     : https://prove2.me/submissions/2ff9b86c-b33a-40f2-a788-c09a7372f9e0

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_99.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DvPosC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.S
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ)
    (v w : H) : Continuous (coefOn (ε := ε) σ v w) := by
  have h1 : Continuous fun g : Formalism.REAL.UJ ε => σ (umat g) v :=
    (hU.2.2 v).comp_continuous (Units.continuous_val.comp continuous_subtype_val) (fun g => g.2)
  exact continuous_const.inner h1
end Formalism.MainNotions.S
