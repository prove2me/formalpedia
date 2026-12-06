-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.bd_coord
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:27:48.526309+00:00
-- url     : https://prove2.me/submissions/e8c93697-60a5-490a-9266-8faac81f457e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_81.hex_8d.Thm_GlobalTheory_NormSum_Term_Bd_prod_coe
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem solution (D : D7) {a d n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (T : Tor D) (hT : ∀ τ x, T.emb τ x = embT D τ x)
    (Y : Set (Matrix (Fin d) (Fin a) D.host.E))
    (hL : ∀ k : GL3Theta.Idx D a d, ∃ (m : ℕ) (c : Fin m → Qbar) (y : Fin m → Matrix (Fin d) (Fin a) D.host.E),
        (∀ i, y i ∈ Y) ∧ (∀ i, ‖lam (c i)‖ ≤ A) ∧
        coordV D k = ∑ i, (c i : ℂ) • (fun τ s t => embT D τ (y i s t) : VC D a d))
    (φ : ContinuousMultilinearMap ℂ (fun _ : Fin n => VC D a d) ℂ)
    (h : ∀ y : Fin n → Matrix (Fin d) (Fin a) D.host.E, (∀ i, y i ∈ Y) → Bd lam B (φ fun i => embV D T (y i)))
    (f : Fin n → GL3Theta.Idx D a d) : Bd lam (A ^ n * B) (φ fun i => coordV D (f i)) := by
  choose m c y hy hc he using hL
  have h1 : (fun i => coordV D (f i)) = fun i => ∑ j, (c (f i) j : ℂ) • embV D T (y (f i) j) := by
    funext i
    rw [he]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext τ s t
    simp [embV, hT]
  rw [h1, φ.map_sum]
  refine Bd.sum (by positivity) _ _ fun r _ => ?_
  rw [φ.map_smul_univ, smul_eq_mul]
  exact (Bd.prod_coe (fun i => c (f i) (r i)) fun i => hc _ _).mul (h _ fun i => hy _ _)
