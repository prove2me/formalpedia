-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.IsHaarOn.smul_nnreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:46.568013+00:00
-- url     : https://prove2.me/submissions/b4e89700-6a91-441a-801b-6ebbf6536688

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure
namespace Formalism.MainNotions.BridgeCSB
namespace IsHaarOn
theorem _root_.solution {S : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn S μ) {a : ℝ≥0} (ha : a ≠ 0) :
    IsHaarOn S (a • μ) := by
  have := h.1
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro h0
    have h1 : (a • μ) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact ha (by exact_mod_cast h1)
    · exact h.2.1 (Measure.measure_univ_eq_zero.1 h1)
  · rw [Measure.smul_apply, h.2.2.1, smul_zero]
  · intro s hs
    rw [Measure.map_smul, h.2.2.2 s hs]
end IsHaarOn
end Formalism.MainNotions.BridgeCSB
