-- Prove2me | solution 1 for GlobalTheory.T.quaternion_trace_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:27:47.567264+00:00
-- url     : https://prove2.me/submissions/00fe1ced-51ba-4404-8c66-89c6314b3d81

import Mathlib
import Definitions.hex_23.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionTraceOpen
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_b7.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionTraceOpenStatement
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_CompanionTheory_PlaneSA_re_normOne_open_of_sq_ne_one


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] [TopologicalSpace K] [IsTopologicalDivisionRing K] (d β : F)
  (a : Q d β K), qn a = 1 → a.re ^ 2 ≠ 1 →
  (∀ V ∈ 𝓝 (1 : K), ∀ᶠ x in 𝓝 (1 : K), ∃ μ ∈ V, μ ^ 2 = x) →
  ∀ U ∈ 𝓝 a, ∀ᶠ r in 𝓝 a.re, ∃ b ∈ U, qn b = 1 ∧ b.re = r := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.re_normOne_open_of_sq_ne_one | exact GlobalTheory.CompanionTheory.PlaneSA.re_normOne_open_of_sq_ne_one | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.re_normOne_open_of_sq_ne_one <;> assumption)
end _root_.GlobalTheory.T
