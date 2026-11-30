-- Prove2me | solution 1 for GlobalTheory.T.quaternion_isotropic_split_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:30:57.523848+00:00
-- url     : https://prove2.me/submissions/c001b6d5-4bc6-4a2c-8f36-228df782dd82

import Mathlib
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_f2.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegralStatement
import Definitions.hex_2a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMulStatement
import Definitions.hex_0b.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlacesStatement
import Definitions.hex_5b.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlacesStatement
import Theorems.hex_66.hex_60.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_strong_approx_split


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
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ r : F, r ^ 2 ≠ d) → β ≠ 0 →
  (∃ x : Q d β F, x ≠ 0 ∧ qn x = 0) → ∀ s : Pl F, QSA d β s := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.Split.strong_approx_split | exact GlobalTheory.CompanionTheory.PlaneSA.Split.strong_approx_split | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.Split.strong_approx_split <;> assumption)
end _root_.GlobalTheory.T
