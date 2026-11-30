-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.closure_SAQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:06.599478+00:00
-- url     : https://prove2.me/submissions/f9adb786-6b65-4fa9-91c7-4fe75f1c80fd

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Theorems.hex_c9.hex_9d.Thm_GlobalTheory_CompanionTheory_PlaneSA_SAQ_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (s : Pl F),
    ∀ x ∈ closure (SAQ d β s), ∀ y ∈ closure (SAQ d β s), x * y ∈ closure (SAQ d β s) := by
  intro F _ _ d β s x hx y hy
  exact map_mem_closure₂ continuous_mul hx hy fun a ha b hb => SAQ_mul_mem ha hb
end GlobalTheory.CompanionTheory.PlaneSA
