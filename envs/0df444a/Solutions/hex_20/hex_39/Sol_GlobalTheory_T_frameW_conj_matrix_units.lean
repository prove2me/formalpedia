-- Prove2me | solution 1 for GlobalTheory.T.frameW_conj_matrix_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:53:34.588066+00:00
-- url     : https://prove2.me/submissions/d027de5b-0616-42d3-a163-c3a9d5c0984d

import Mathlib
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnitsStatement
import Theorems.hex_91.hex_4d.Thm_GlobalTheory_CapFrame_frame_matrix_units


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
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Mx k r), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → PI.UpqRep.IsFrameW k r z g → IsUnit g ∧ (∀ a b : Fin (2 * r + k + 1), a < b → ¬ (r ≤ a.val ∧ b.val ≤ r + k) → (∀ i j : Fin (2 * r + k + 1), ¬ (i < j ∧ ¬ (r ≤ i.val ∧ j.val ≤ r + k)) → (g * Matrix.single a b (1 : ℂ) * g⁻¹) i j = 0) ∧ ‖Formalism.QuantumDeterminants.ell k r z (g * Matrix.single a b 1 * g⁻¹) - star (Formalism.QuantumDeterminants.ell k r z (-((Formalism.QuantumDeterminants.Hpk k r) * (g * Matrix.single a b (1 : ℂ) * g⁻¹)ᴴ * (Formalism.QuantumDeterminants.Hpk k r))))‖ = (if b.val = a.val + 1 ∧ (b.val < r ∨ r + k < a.val) then (1 : ℝ) else if (a.val + 1 = r ∧ b.val = r + k) ∨ (a.val = r + k ∧ b.val = r + k + 1) then Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) else 0)) ∧ (Formalism.FourierDecayAlt.Q.IsFrameOf k r [z] (fun i : Fin k => g *ᵥ Pi.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) 1) ∧ ∀ i j : Fin k, Formalism.FourierDecayAlt.Q.unitB (Formalism.QuantumDeterminants.Hpk k r) (fun i : Fin k => g *ᵥ Pi.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) 1) i j = g * Matrix.single ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) i) ((fun i : Fin k => (⟨r + i.val, by omega⟩ : Fin (2 * r + k + 1))) j) 1 * g⁻¹) ∧ g⁻¹ *ᵥ Formalism.QuantumDeterminants.fvec k r z 0 = (if r = 0 then ((Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) : ℝ) : ℂ) • Pi.single (Fin.last (2 * r + k)) 1 else Pi.single 0 1) ∧ gᵀ *ᵥ (flat k r (Formalism.QuantumDeterminants.fvec k r z 0)) = (if r = 0 then -((Real.sqrt (Formalism.QuantumDeterminants.Tz k r z) : ℝ) : ℂ) else 1) • Pi.single (Fin.last (2 * r + k)) 1 := by
  first | exact @GlobalTheory.CapFrame.frame_matrix_units | exact GlobalTheory.CapFrame.frame_matrix_units | (intros; apply GlobalTheory.CapFrame.frame_matrix_units <;> assumption)
end _root_.GlobalTheory.T
