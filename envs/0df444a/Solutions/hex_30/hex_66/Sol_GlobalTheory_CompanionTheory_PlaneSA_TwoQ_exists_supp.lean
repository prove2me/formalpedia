-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.exists_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:37:13.788853+00:00
-- url     : https://prove2.me/submissions/b16980b7-b8c1-4dd6-8c11-26cc860380cf

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_7a.hex_db.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_exists_of_mem
import Theorems.hex_40.hex_29.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_supp_of_toHA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic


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
theorem _root_.solution {b : Module.Basis (Fin 2) F E} {ξ : E} (hb0 : b 0 = 1) (hb1 : b 1 = ξ) (σ : E →ₐ[F] E)
    (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ)
    {T : Set (Pl F)} {δ : AF F} (hδ : ∀ u, u ∉ T → proj u δ = 0) {g : HA (AF F) σ (J2 E β)}
    (hg : g ∈ SUSupp σ (J2 E β) δ) :
    ∃ (x : Q d β (AF F)) (hx : qn x = 1), x ∈ SuppAt d β T ∧ g = toHA σ hξ hσ x hx := by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem hb0 hb1 σ hξ hσ g (StrongApprox.mem_SUAdelic.1 hg.1)
  exact ⟨x, hx, supp_of_toHA hb0 hb1 σ hξ hσ hδ hx hg, rfl⟩
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ
