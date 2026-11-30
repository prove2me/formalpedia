-- Prove2me | solution 1 for GlobalTheory.T.exists_unitaryTorus_scale_besselCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:55.606696+00:00
-- url     : https://prove2.me/submissions/0702fca4-1794-415c-b620-2b8532192858

import Mathlib
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacterStatement
import Theorems.hex_71.hex_d7.Thm_GlobalTheory_TorusScale_exists_torus_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (c : ℂ), c ≠ 0 → ∃ t ∈ GG k r, (∀ n, n ∈ Nset k r ↔ t * n * t⁻¹ ∈ Nset k r) ∧ (∀ z, inWb k r z → t *ᵥ z = z ∧ (∀ h ∈ UWset k r z, t * h = h * t) ∧ ∀ n ∈ Nset k r, psi k r z cStd n = psi k r z c (t * n * t⁻¹)) ∧ ∀ a : Fin (r + 1), ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ≤ max (‖c‖ / 2) (2 / ‖c‖) ^ r ∧ ‖s‖⁻¹ ≤ max (‖c‖ / 2) (2 / ‖c‖) ^ r ∧ ∀ z, inWb k r z → t⁻¹ *ᵥ fvec k r z a = s • fvec k r z a := by
  first | exact @GlobalTheory.TorusScale.exists_torus_scale | exact GlobalTheory.TorusScale.exists_torus_scale | (intros; apply GlobalTheory.TorusScale.exists_torus_scale <;> assumption)
end _root_.GlobalTheory.T
