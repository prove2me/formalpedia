-- Prove2me | solution 1 for GlobalTheory.T.quaternion_anisotropic_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:26:53.210039+00:00
-- url     : https://prove2.me/submissions/d2712c62-c65b-4d22-9eda-e14d7d3e5736

import Mathlib
import Definitions.hex_c1.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTrace
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_cd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTraceStatement
import Theorems.hex_71.hex_42.Thm_GlobalTheory_CompanionTheory_PlaneSA_anis_trace_sq_sub_four_ne_sq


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
theorem _root_.solution : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F), (2 : K) ≠ 0 →
  (∀ x : Q d β K, qn x = 0 → x = 0) → ∀ b : Q d β K, qn b = 1 → b.re ^ 2 ≠ 1 →
  ∀ r : K, r ^ 2 ≠ (2 * b.re) ^ 2 - 4 := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.anis_trace_sq_sub_four_ne_sq | exact GlobalTheory.CompanionTheory.PlaneSA.anis_trace_sq_sub_four_ne_sq | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.anis_trace_sq_sub_four_ne_sq <;> assumption)
end _root_.GlobalTheory.T
