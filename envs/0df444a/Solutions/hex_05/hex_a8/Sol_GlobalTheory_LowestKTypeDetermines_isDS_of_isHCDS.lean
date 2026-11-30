-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.isDS_of_isHCDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:07:01.691215+00:00
-- url     : https://prove2.me/submissions/0d7cf8d2-25cd-4d4a-ac3d-c12b81884f3a

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LowestKTypeDetermines_lowK_add
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_LowestKTypeDetermines_strictAnti_add_rho
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_LowestKTypeDetermines_nsq_add_cone
import Theorems.hex_b0.hex_2e.Thm_GlobalTheory_LowestKTypeDetermines_nsq_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace GlobalTheory.LowestKTypeDetermines
theorem _root_.solution {lam : Fin n → ℝ} (hl : IsHCParam lam) (h : IsHCDS ε lam σ) : IsDS ε lam σ := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, -, h1, h2⟩ := h
  refine ⟨c1, c2, c3, c4, c5, h1.exists, fun μ S hS => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2 μ S hS
  unfold vNormSq
  rw [add_right_comm, lowK_add]
  have := nsq_add_cone (strictAnti_add_rho hl.1).antitone hc
  linarith [nsq_nonneg (∑ a, ∑ b, (c a b : ℝ) • root a b)]
end GlobalTheory.LowestKTypeDetermines
