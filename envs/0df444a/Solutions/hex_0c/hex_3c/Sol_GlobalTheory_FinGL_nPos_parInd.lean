-- Prove2me | solution 1 for GlobalTheory.FinGL.nPos_parInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:35:23.536605+00:00
-- url     : https://prove2.me/submissions/61cb521d-d72f-4c41-b79b-51ca14f03e66

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_e2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEqStatement
import Definitions.hex_59.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerateStatement
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidalStatement
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidalStatement
import Definitions.hex_d2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityParabolicInduct
import Theorems.hex_5c.hex_1a.Thm_GlobalTheory_FinGL_finiteDimensional_coindV_blockTri
import Theorems.hex_9c.hex_a5.Thm_GlobalTheory_T_degenerateWhittakerDim_parabolicInduction_cuspidal
import Theorems.hex_7c.hex_1e.Thm_GlobalTheory_T_levi_whittaker_eq_one_of_cuspidal
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_T_symmetricPositionCharMultiplicity_eq_sum_degenerateWhittaker
import Theorems.hex_07.hex_23.Thm_GlobalTheory_T_symmetricPositionCharMultiplicity_succ_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinGL
open Formalism.L2.DIV Module
namespace GlobalTheory.FinGL
theorem _root_.solution (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (r : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := F) b) V) (hσ : IsCuspDatum b σ) (ρ k : ℕ) (h : ρ + k + 1 ≤ r) :
    nPos ψ (parInd b σ) ρ k = ∑ j ∈ Finset.range (k + 1), splitDoublingNBlock b j * gam (Fintype.card F) (k - j) := by
  have hfd := finiteDimensional_coindV_blockTri b σ
  induction ρ with
  | zero =>
    rw [GlobalTheory.T.symmetricPositionCharMultiplicity_eq_sum_degenerateWhittaker F ψ hψ r _ (parInd b σ) k (by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [GlobalTheory.T.degenerateWhittakerDim_parabolicInduction_cuspidal F ψ hψ r V b σ hσ j (Or.inl (by omega)), GlobalTheory.T.levi_whittaker_eq_one_of_cuspidal F ψ hψ r V b σ hσ, mul_one, mul_comm]
  | succ ρ ih =>
    rw [← GlobalTheory.T.symmetricPositionCharMultiplicity_succ_eq F ψ hψ r _ (parInd b σ) ρ k (by omega)]
    exact ih (by omega)
end GlobalTheory.FinGL
