-- Prove2me | solution 1 for GlobalTheory.T.integral_of_integral_finite_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:56.301667+00:00
-- url     : https://prove2.me/submissions/887d1850-c7bf-4856-8aa9-fbaa1940e4aa

import Mathlib
import Definitions.hex_9c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdele
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_CompanionTheory_Adelic_exists_integer_of_mem_integralFiniteAdeles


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (x : K), algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈ integralFiniteAdeles (𝓞 K) K → ∃ a : 𝓞 K, (a : K) = x := by
  first | exact @GlobalTheory.CompanionTheory.Adelic.exists_integer_of_mem_integralFiniteAdeles | exact GlobalTheory.CompanionTheory.Adelic.exists_integer_of_mem_integralFiniteAdeles | (intros; apply GlobalTheory.CompanionTheory.Adelic.exists_integer_of_mem_integralFiniteAdeles <;> assumption)
end _root_.GlobalTheory.T
