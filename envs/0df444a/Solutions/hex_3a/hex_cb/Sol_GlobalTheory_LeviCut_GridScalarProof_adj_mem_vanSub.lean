-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.adj_mem_vanSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:56.285695+00:00
-- url     : https://prove2.me/submissions/63e620e9-bedb-4a53-8c82-fb4127557283

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_b3.hex_e5.Thm_GlobalTheory_LeviCut_GridScalarProof_mem_vanSub
import Theorems.hex_f2.hex_be.Thm_GlobalTheory_LeviCut_GridScalarProof_isWt_shift
import Theorems.hex_c6.hex_40.Thm_GlobalTheory_LeviCut_GridScalarProof_sum_shift
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} (he : GlRel N e)
    {c d : ℕ} (hc : c < N) (hd : d < N) (hs : c ∈ s ↔ d ∈ s) {U : Module.End ℚ V}
    (hU : U ∈ vanSub N e lam s) : adj (e c d) U ∈ vanSub N e lam s := by
  rw [mem_vanSub] at hU ⊢
  intro μ x hx hlt
  have h2 : ∑ k ∈ s, (μ k + ((if k = c then 1 else 0) - (if k = d then 1 else 0))) < ∑ k ∈ s, lam k := by
    rw [sum_shift]
    by_cases h : c ∈ s
    · simp [h, hs.mp h, hlt]
    · simp [h, mt hs.mpr h, hlt]
  simp only [adj, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.mul_apply]
  rw [hU μ x hx hlt, map_zero, hU _ _ (isWt_shift he hc hd hx) h2, sub_zero]
end GlobalTheory.LeviCut.GridScalarProof
