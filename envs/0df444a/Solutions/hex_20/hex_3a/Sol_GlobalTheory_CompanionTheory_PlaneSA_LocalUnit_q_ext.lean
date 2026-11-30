-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.q_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:12.277161+00:00
-- url     : https://prove2.me/submissions/555f2560-4a17-4679-a9dc-34ba7895b4eb

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
import Theorems.hex_65.hex_7d.Thm_GlobalTheory_CompanionTheory_PlaneSA_adele_ext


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
theorem _root_.solution {a b : Q d β (AF F)} (h : ∀ u : Pl F, qmap (proj u) a = qmap (proj u) b) : a = b := by
  ext
  · exact adele_ext fun u => congrArg QuaternionAlgebra.re (h u)
  · exact adele_ext fun u => congrArg QuaternionAlgebra.imI (h u)
  · exact adele_ext fun u => congrArg QuaternionAlgebra.imJ (h u)
  · exact adele_ext fun u => congrArg QuaternionAlgebra.imK (h u)
end GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
