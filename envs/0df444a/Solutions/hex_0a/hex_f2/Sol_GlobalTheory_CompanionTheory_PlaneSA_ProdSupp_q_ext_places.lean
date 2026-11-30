-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.q_ext_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:50:41.901162+00:00
-- url     : https://prove2.me/submissions/c6cbf07e-57b5-41f1-a7ab-5ec7327aba1b

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Theorems.hex_65.hex_7d.Thm_GlobalTheory_CompanionTheory_PlaneSA_adele_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
theorem _root_.solution {x y : Q d β (AF F)} (h : ∀ u : Pl F, qmap (proj u) x = qmap (proj u) y) :
    x = y := by
  refine QuaternionAlgebra.ext (adele_ext fun u => ?_) (adele_ext fun u => ?_)
    (adele_ext fun u => ?_) (adele_ext fun u => ?_)
  · exact congrArg QuaternionAlgebra.re (h u)
  · exact congrArg QuaternionAlgebra.imI (h u)
  · exact congrArg QuaternionAlgebra.imJ (h u)
  · exact congrArg QuaternionAlgebra.imK (h u)
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
