-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.gens_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:49.07156+00:00
-- url     : https://prove2.me/submissions/3b20077c-c4ef-4ac1-a8c2-8c126b0d2264

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_0c.hex_d7.Thm_Formalism_L2_KerInert_PullbackComparison_mem_smulLat
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h4 : star γ' * γ' = 1) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (A : Matrix (Fin N') (Fin N) D.host.E)
    (hA : ∀ x ∈ SDLat.smulLat γ M, A.mulVec x ∈ SDLat.smulLat γ' M') :
    ∀ y ∈ M, (star γ' * A * γ).mulVec y ∈ M' := by
  intro y hy
  obtain ⟨m', hm', he⟩ := (mem_smulLat γ' M' _).1 (hA (γ.mulVec y) ((mem_smulLat γ M _).2 ⟨y, hy, rfl⟩))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_mulVec, h4, Matrix.one_mulVec]
  exact hm'
end Formalism.L2.KerInert.PullbackComparison
