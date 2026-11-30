-- Prove2me | solution 1 for GlobalTheory.T.finite_place_norm_one_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:55.65044+00:00
-- url     : https://prove2.me/submissions/ed00db70-5e48-4dde-b8d5-b41563d15540

import Mathlib
import Definitions.hex_f8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupport
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Theorems.hex_47.hex_3d.Thm_GlobalTheory_CompanionTheory_PlaneSA_CptAdelic_isCompact_suppAt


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
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (S : Finset (Pl F)), (∀ s ∈ S, IsCompact {x : Q d β (Kp s) | qn x = 1}) → IsCompact (SuppAt d β (S : Set (Pl F))) := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.isCompact_suppAt | exact GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.isCompact_suppAt | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.CptAdelic.isCompact_suppAt <;> assumption)
end _root_.GlobalTheory.T
