-- Prove2me | solution 2 for Formalism.L2.KerInert.PullbackComparison.mem_smulLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:55:46.109981+00:00
-- url     : https://prove2.me/submissions/169a32f8-f7f8-481c-8706-f8d559f81cbf

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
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
theorem solution {N : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (x : Fin N → D.host.E) : x ∈ SDLat.smulLat γ M ↔ ∃ y ∈ M, γ.mulVec y = x := by 
  exact Iff.rfl
