-- Prove2me | solution 1 for GlobalTheory.finrank_eig_of_trace_eq_mul_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:53:13.684096+00:00
-- url     : https://prove2.me/submissions/d351d184-320f-4081-9885-f5737354c2ff

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_4a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenDecompositionTraceMultipleStatement
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependentStatement
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOneStatement
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulMatrixRingHomTraceStatement
import Definitions.hex_de.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrRepEigenspacesSpanTopStatement
import Definitions.hex_a8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomUniqueAdicCompleteStatement
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepTraceEqMulAlgebraTraceDvr
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_T_dvr_rep_eigenspaces_span_top
import Theorems.hex_2b.hex_ef.Thm_GlobalTheory_T_eigen_decomposition_trace_multiple
import Theorems.hex_e7.hex_b8.Thm_GlobalTheory_T_eigenspaces_of_ring_homs_independent
import Theorems.hex_4c.hex_12.Thm_GlobalTheory_T_left_mul_eigenspace_finrank_one
import Theorems.hex_36.hex_ea.Thm_GlobalTheory_T_left_mul_matrix_ring_hom_trace
import Theorems.hex_18.hex_1f.Thm_GlobalTheory_T_padic_ring_hom_unique_adic_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ) (ρ : Λ →+* Matrix (Fin h) (Fin h) O), (∀ a, (ρ a).trace = (N : O) * padicToO p O (Algebra.trace ℤ_[p] Λ a)) → ∀ τ : Λ →+* O, Module.finrank C (eig C (⇑ρ) τ) = N := by
  intro p _ C _ _ _ v O _ _ _ _ hv Λ _ _ _ _ _ _ N h ρ hρ τ
  have hinj : Function.Injective (algebraMap O C) := hv.hom_inj
  haveI : Module.IsTorsionFree ℤ_[p] Λ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective ℤ_[p] Λ)
  haveI : Module.Free ℤ_[p] Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ_[p] Λ
  obtain ⟨⟨ρ', hρ'⟩, htr⟩ := GlobalTheory.T.left_mul_matrix_ring_hom_trace O ℤ_[p] Λ _ b (padicToO p O)
  have key := GlobalTheory.T.eigen_decomposition_trace_multiple C O Λ h _ N (⇑ρ) (⇑ρ') hinj
    (GlobalTheory.T.eigenspaces_of_ring_homs_independent C O Λ h ρ hinj)
    (GlobalTheory.T.dvr_rep_eigenspaces_span_top p C v O hv Λ h ρ)
    (GlobalTheory.T.eigenspaces_of_ring_homs_independent C O Λ _ ρ' hinj)
    (GlobalTheory.T.dvr_rep_eigenspaces_span_top p C v O hv Λ _ ρ')
    (fun a => by rw [hρ a, hρ', htr a]) τ
  have hτ : τ.comp (algebraMap ℤ_[p] Λ) = padicToO p O := (GlobalTheory.T.padic_ring_hom_unique_adic_complete p O).1 _
  have one := GlobalTheory.T.left_mul_eigenspace_finrank_one C O ℤ_[p] Λ _ b (padicToO p O) τ hτ
  rw [key, hρ', one, mul_one]
end GlobalTheory
