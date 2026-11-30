-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.oneVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:26.905024+00:00
-- url     : https://prove2.me/submissions/c4ed6aea-be36-463e-85fb-0cc022b834ab

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPullStatement
import Definitions.hex_40.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelTraceIntegrableStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEqStatement
import Definitions.hex_24.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseCommStatement
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearCombStatement
import Definitions.hex_48.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVector
import Theorems.hex_77.hex_66.Thm_GlobalTheory_T_heat_kernel_fundamental_domain_pull
import Theorems.hex_9c.hex_a0.Thm_GlobalTheory_T_heat_kernel_trace_integrable
import Theorems.hex_1c.hex_8e.Thm_GlobalTheory_T_mellin_derivative_linear_comb
import Theorems.hex_d3.hex_cd.Thm_GlobalTheory_T_phi_pull_base_comm
import Theorems.hex_2d.hex_d0.Thm_GlobalTheory_T_str_pull_operator_eq
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution : OneVector := by
  intro E _ _ _ g n B τ M j h hD β a b hb T ⟨F, ⟨D, hFD, hK⟩, hM⟩
  refine ⟨pullBaseL a T, ⟨fun u => pullBaseL a (F u), ⟨D, hFD, fun u hu => ?_⟩, fun S => ?_⟩, ?_, ?_⟩
  · obtain ⟨K, hKK, hF⟩ := hK u hu
    refine ⟨fun t z z' => pullOp a (K t z z'), GlobalTheory.T.heat_kernel_fundamental_domain_pull hD β a hb u D hFD K hKK, ?_⟩
    simp only [GlobalTheory.T.str_pull_operator_eq]
    rw [ContinuousLinearMap.integral_comp_comm _
      (GlobalTheory.T.heat_kernel_trace_integrable β b u D hD.2.1 hFD K hKK), GlobalTheory.T.phi_pull_base_comm, hF]
  · show IsMellinDeriv (fun u => pullBase a (F u) S) (pullBase a T S)
    unfold pullBase
    split_ifs
    · exact hM ∅
    · exact GlobalTheory.T.mellin_derivative_linear_comb Finset.univ a (fun i u => F u {i.castAdd n}) (fun i => T {i.castAdd n})
        fun i _ => hM _
    · exact GlobalTheory.T.mellin_derivative_linear_comb Finset.univ (fun k => star (a k)) (fun k u => F u {k.natAdd n})
        (fun k => T {k.natAdd n}) fun i _ => hM _
    · have e : ∀ y : Ext (n + n), ∑ i, ∑ k, a i * star (a k) * y {i.castAdd n, k.natAdd n} =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (a p.1 * star (a p.2)) *
            y {p.1.castAdd n, p.2.natAdd n} := fun y => by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      have e' : (fun u => ∑ i, ∑ k, a i * star (a k) * F u {i.castAdd n, k.natAdd n}) =
          fun u => ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (a p.1 * star (a p.2)) *
            F u {p.1.castAdd n, p.2.natAdd n} := funext fun u => e (F u)
      rw [e', e T]
      refine GlobalTheory.T.mellin_derivative_linear_comb (ι := Fin n × Fin n) _ _ (fun p u => F u {Fin.castAdd n p.1, Fin.natAdd n p.2}) (fun p => T {Fin.castAdd n p.1, Fin.natAdd n p.2}) ?_
      intro p _
      exact hM _
  · show pullBase a T ∅ = T ∅
    simp [pullBase]
  · show pullBase a T Finset.univ = _
    have h1 : (Finset.univ : Finset (Fin (1 + 1))) ≠ ∅ := Finset.univ_nonempty.ne_empty
    have h2 : (Finset.univ : Finset (Fin (1 + 1))) ≠ {Fin.castAdd 1 (0 : Fin 1)} := by
      intro h; have := Finset.mem_univ (Fin.natAdd 1 (0 : Fin 1)); rw [h] at this
      simp [Fin.ext_iff] at this
    have h3 : (Finset.univ : Finset (Fin (1 + 1))) ≠ {Fin.natAdd 1 (0 : Fin 1)} := by
      intro h; have := Finset.mem_univ (Fin.castAdd 1 (0 : Fin 1)); rw [h] at this
      simp [Fin.ext_iff] at this
    rw [pullBase, if_neg h1, if_neg h2, if_neg h3]
end GlobalTheory.TorsionForm.OneVec
