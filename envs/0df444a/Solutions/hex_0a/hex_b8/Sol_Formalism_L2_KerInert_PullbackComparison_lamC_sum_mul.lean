-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.lamC_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:12:09.937487+00:00
-- url     : https://prove2.me/submissions/b6c7b6b7-f7b4-4ba7-8958-4c30824a3d71

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_a5.hex_47.Thm_Formalism_L2_KerInert_PullbackComparison_lamC_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {ι : Type*} (s : Finset ι) (x y : ι → ℂ)
    (hx : ∀ i, x i ∈ Qbar) (hy : ∀ i, y i ∈ Qbar) :
    lamC lam (∑ i ∈ s, x i * y i) = ∑ i ∈ s, lamC lam (x i) * lamC lam (y i) := by
  have e : (∑ i ∈ s, x i * y i) = algebraMap Qbar ℂ (∑ i ∈ s, (⟨x i, hx i⟩ : Qbar) * ⟨y i, hy i⟩) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    rfl
  rw [e, lamC_alg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← lamC_alg lam ⟨x i, hx i⟩, ← lamC_alg lam ⟨y i, hy i⟩]
  rfl
end Formalism.L2.KerInert.PullbackComparison
