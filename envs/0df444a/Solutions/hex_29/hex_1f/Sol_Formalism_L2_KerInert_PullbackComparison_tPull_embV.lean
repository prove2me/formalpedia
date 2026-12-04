-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.tPull_embV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:33:23.536596+00:00
-- url     : https://prove2.me/submissions/d597736d-c468-4e6d-9837-fa8cc10c62eb

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_e2.hex_3d.Thm_Formalism_L2_KerInert_PullbackComparison_map_star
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (B : Matrix (Fin N') (Fin N) D.host.E) :
    tPull D (tor0 D cc δ) γ γ' (embV D (tor0 D cc δ) B) = embV D (tor0 D cc δ) (star γ' * B * γ) := by
  funext τ
  show (Matrix.conjTranspose (γ'.map (embT D τ)) * Matrix.of (fun i j => embT D τ (B i j)) *
    γ.map (embT D τ) : Matrix _ _ ℂ) = Matrix.of (fun i j => embT D τ ((star γ' * B * γ) i j))
  rw [← Matrix.star_eq_conjTranspose, map_star]
  have h1 : Matrix.of (fun i j => embT D τ (B i j)) = B.map (embT D τ) := rfl
  have h2 : Matrix.of (fun i j => embT D τ ((star γ' * B * γ) i j)) = (star γ' * B * γ).map (embT D τ) := rfl
  rw [h1, h2, Matrix.map_mul, Matrix.map_mul]
end Formalism.L2.KerInert.PullbackComparison
