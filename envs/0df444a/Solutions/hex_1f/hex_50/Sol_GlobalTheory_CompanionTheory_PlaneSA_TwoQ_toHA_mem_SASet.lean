-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.toHA_mem_SASet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:24.880056+00:00
-- url     : https://prove2.me/submissions/1a344ef6-7b75-4f5b-a0a0-ee53d9793975

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_mul
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_idem_proj
import Theorems.hex_5f.hex_f1.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_mem_supp
import Theorems.hex_44.hex_b7.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_toHA_rat
import Theorems.hex_e2.hex_7f.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_qn_rat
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
theorem _root_.solution (σ : E →ₐ[F] E) {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d) (hσ : σ ξ = -ξ)
    {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {ε : AF F} (hε : IsPlacesIdem S₁ S₂ ε)
    {s : Pl F} (hsS : s ∈ (S₁.disjSum S₂ : Finset (Pl F))) {y : Q d β (AF F)} (hy : qn y = 1)
    (hyS : y ∈ SAQ d β s) : toHA σ hξ hσ y hy ∈ Sa2.SASet σ (J2 E β) ε := by
  obtain ⟨γ, hγ, h, hh, e⟩ := hyS
  have hq : qn (rat γ : Q d β (AF F)) = 1 := qn_rat hγ
  have h1 := toHA_rat σ hξ hσ hγ hq
  have h2 : toHA σ hξ hσ h hh.1 ∈ SUSupp σ (J2 E β) ε :=
    toHA_mem_supp σ hξ hσ (T := {s}) (fun u hu => by
      rw [Set.mem_singleton_iff.1 hu]; exact (idem_proj hε s).1 hsS) hh hh.1
  exact ⟨_, h1, _, h2, toHA_mul σ hξ hσ hq hh.1 hy e⟩
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ
