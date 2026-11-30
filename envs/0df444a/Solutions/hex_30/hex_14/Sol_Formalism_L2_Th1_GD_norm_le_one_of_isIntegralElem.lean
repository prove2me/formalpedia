-- Prove2me | solution 1 for Formalism.L2.Th1.GD.norm_le_one_of_isIntegralElem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:59.037504+00:00
-- url     : https://prove2.me/submissions/44c0eb9e-0fce-4087-8b64-1b32c0a18fb4

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.Th1.GD
theorem _root_.solution {x : ℂ_[p]} (hx : (Int.castRingHom ℂ_[p]).IsIntegralElem x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨P, hP, hPx⟩ := hx
  have hx' : IsIntegral (NormedField.valuation (K := ℂ_[p])).integer x := by
    refine ⟨P.map (Int.castRingHom _), hP.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hPx]
    congr 1
  have h := (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral hx'
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply] at h
  exact_mod_cast h
end Formalism.L2.Th1.GD
