-- Prove2me | solution 1 for GlobalTheory.T.quaternion_norm_one_conj_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:03:11.816974+00:00
-- url     : https://prove2.me/submissions/6e8881bd-d7e6-42c7-93e5-7d2d20afb315

import Mathlib
import Definitions.hex_be.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosure
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_0d.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionConjugateApproximationStatement
import Definitions.hex_80.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFiniteStatement
import Definitions.hex_0f.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjClosureStatement
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_CompanionTheory_PlaneSA_ConjStep_exists_conj_mem_closure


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
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ x : Q d β F, qn x = 0 → x = 0) →
  ∀ s w : Pl F, (∃ x : Q d β (Kp s), x ≠ 0 ∧ qn x = 0) → w ≠ s →
  ∀ a ∈ SuppAt d β {w}, (qmap (proj w) a).re ^ 2 ≠ 1 →
    ∃ c : (Q d β (AF F))ˣ, ((c⁻¹ : (Q d β (AF F))ˣ) : Q d β (AF F)) * a * (c : Q d β (AF F)) ∈ closure (SAQ d β s) := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.ConjStep.exists_conj_mem_closure | exact GlobalTheory.CompanionTheory.PlaneSA.ConjStep.exists_conj_mem_closure | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.ConjStep.exists_conj_mem_closure <;> assumption)
end _root_.GlobalTheory.T
