-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.cont_toHA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:01:03.738626+00:00
-- url     : https://prove2.me/submissions/25e05206-4c04-42d9-9b2e-a4ced3c9bed8

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_cont_th
import Theorems.hex_a8.hex_19.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_cont_star
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.TwoQ
theorem _root_.solution (σ : E →ₐ[F] E) {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ) :
    Continuous fun x : {x : Q d β (AF F) // qn x = 1} => toHA σ hξ hσ x.1 x.2 := by
  have h : Continuous fun x : {x : Q d β (AF F) // qn x = 1} =>
      HA.mat (AF F) σ (J2 E β) (toHA σ hξ hσ x.1 x.2) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (cont_th ξ).comp continuous_subtype_val
    · exact (cont_th ξ).comp (cont_star.comp continuous_subtype_val)
  exact Continuous.subtype_mk (p := fun g => g ∈ HR (AF F) σ (J2 E β)) h (fun x => (toHA σ hξ hσ x.1 x.2).2)
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ
