-- Prove2me | solution 1 for Formalism.ExponentWindows.vecExt_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:35:55.641495+00:00
-- url     : https://prove2.me/submissions/ab394245-43aa-4fd9-9087-d303b294dfd3

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_53.hex_70.Thm_Formalism_ExponentWindows_vecExt_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (f : (Fin r → O) →ₗ[O] (Fin r → O)) (W : Submodule O (Fin r → O))
    (hf : ∀ v, f v ∈ W) (u : Fin r → PowerSeries O) : vecExt f u ∈ ext W := by
  rw [vecExt_eq_sum]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨f (Pi.single i 1), hf _, rfl⟩
end Formalism.ExponentWindows
