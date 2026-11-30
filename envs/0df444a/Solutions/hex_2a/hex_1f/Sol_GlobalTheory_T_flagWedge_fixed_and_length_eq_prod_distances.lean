-- Prove2me | solution 1 for GlobalTheory.T.flagWedge_fixed_and_length_eq_prod_distances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:49.128929+00:00
-- url     : https://prove2.me/submissions/fce0d58b-8251-4785-868d-142da5f6c70e

import Mathlib
import Definitions.hex_62.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistances
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_FlagPartialWedge_fixes_partial_wedge_and_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r l : ℕ) (hl : l ≤ r + 1) (z : Fin (2 * r + k + 1) → ℂ), Formalism.QuantumDeterminants.inWb k r z → (∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, cmp l s *ᵥ (wedge (fun a : Fin l => Formalism.QuantumDeterminants.fvec k r z (Fin.castLE hl a))) = (wedge (fun a : Fin l => Formalism.QuantumDeterminants.fvec k r z (Fin.castLE hl a)))) ∧ ∀ g ∈ GG k r, ∑ J, ‖(cmp l g⁻¹ *ᵥ (wedge (fun a : Fin l => Formalism.QuantumDeterminants.fvec k r z (Fin.castLE hl a)))) J‖ ^ 2 = ∏ a : Fin l, lenA k r z g (Fin.castLE hl a) ^ 2 := by
  first | exact @GlobalTheory.FlagPartialWedge.fixes_partial_wedge_and_length | exact GlobalTheory.FlagPartialWedge.fixes_partial_wedge_and_length | (intros; apply GlobalTheory.FlagPartialWedge.fixes_partial_wedge_and_length <;> assumption)
end _root_.GlobalTheory.T
