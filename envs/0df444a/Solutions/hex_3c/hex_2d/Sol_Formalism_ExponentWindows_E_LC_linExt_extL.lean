-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.linExt_extL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:51:39.279598+00:00
-- url     : https://prove2.me/submissions/8d694fb9-f87a-4f48-9954-6ce143eb8afe

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_b8.hex_8e.Thm_Formalism_ExponentWindows_E_CL_extL_cst
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply
import Theorems.hex_e3.hex_60.Thm_Formalism_ExponentWindows_linExt_cst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution {r₁ r₂ : ℕ} (lam : (Fin r₂ → O) →ₗ[O] O)
    (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (y : Fin r₁ → PowerSeries O) :
    linExt lam (extL prL y) = linExt (lam ∘ₗ prL) y := by
  classical
  have hy : y = ∑ i, y i • cst (Pi.single i (1 : O)) := by
    funext j
    simp [cst, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum, map_sum, linExt_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, CL.extL_cst, linExt_cst]
  rfl
end Formalism.ExponentWindows.E.LC
