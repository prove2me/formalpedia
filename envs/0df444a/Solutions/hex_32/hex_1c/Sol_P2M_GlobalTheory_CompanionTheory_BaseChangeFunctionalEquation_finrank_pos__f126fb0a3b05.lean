-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_finrank_pos__f126fb0a3b05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:28.063679+00:00
-- url     : https://prove2.me/submissions/157215e1-c436-4038-aacf-a2f45af231af

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Mathlib
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
theorem _root_.solution (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] :
    0 < Module.finrank (Qv v) (Kv K w) := by
  have : Module.Finite (Qv v) (Kv K w) := inferInstance
  exact Module.finrank_pos
end GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
