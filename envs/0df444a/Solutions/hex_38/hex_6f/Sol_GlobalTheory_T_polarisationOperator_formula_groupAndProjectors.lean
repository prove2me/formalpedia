-- Prove2me | solution 1 for GlobalTheory.T.polarisationOperator_formula_groupAndProjectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:56:08.517499+00:00
-- url     : https://prove2.me/submissions/cbc2a8f2-9111-454f-80f5-42ae49e174b1

import Mathlib
import Definitions.hex_1e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectors
import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_9a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectorsStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d6.hex_a3.Thm_GlobalTheory_PolarFormula_polar_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame Formalism.CohomologicalDescent.LD GlobalTheory.CapelliLink
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (τ : ι) (M : ℕ) (a b : Fin N), ∃ F : FreeAlgebra O (Letter O N ι), ∀ (lam : ι → ℕ → ℕ) (P : ι → (Fin N → ℕ) → Module.End O (NablaT O N lam)), (∀ σ, Antitone (res N (lam σ))) → (∀ σ w, IsProj O N lam σ w (P σ w)) → ∑ c : Fin N, lam τ c ≤ M → ∀ x : ∀ σ, Formalism.GradedWeylDivisibility.dualWeyl O N N (res N (lam σ)), ∃ y : Formalism.GradedWeylDivisibility.dualWeyl O N N (res N (lam τ)), (y : MvPolynomial (Fin N × Fin N) O) = Formalism.GradedWeylDivisibility.rowDiv O a b 1 (x τ : MvPolynomial (Fin N × Fin N) O) ∧ evalE O N lam P F (PiTensorProduct.tprod O x) = PiTensorProduct.tprod O (Function.update x τ y) := by
  first | exact @GlobalTheory.PolarFormula.polar_formula | exact GlobalTheory.PolarFormula.polar_formula | (intros; apply GlobalTheory.PolarFormula.polar_formula <;> assumption)
end _root_.GlobalTheory.T
