-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Adelic.exists_integer_of_mem_integralFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:02.898937+00:00
-- url     : https://prove2.me/submissions/8a81d736-6716-4686-aad8-840338bff013

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_9c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdele
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic
namespace GlobalTheory.CompanionTheory.Adelic
theorem _root_.solution (K : Type) [Field K] [NumberField K] (x : K)
    (hx : algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ integralFiniteAdeles (𝓞 K) K) :
    ∃ a : 𝓞 K, (a : K) = x := by
  have hv : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := by
    intro v
    have h : Valued.v ((algebraMap K (FiniteAdeleRing (𝓞 K) K) x) v) ≤ 1 :=
      mem_integralFiniteAdeles.1 hx v
    have h2 : Valued.v ((algebraMap K (FiniteAdeleRing (𝓞 K) K) x) v) = v.valuation K x :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
    rwa [h2] at h
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x hv
  exact ⟨a, ha⟩
end GlobalTheory.CompanionTheory.Adelic
