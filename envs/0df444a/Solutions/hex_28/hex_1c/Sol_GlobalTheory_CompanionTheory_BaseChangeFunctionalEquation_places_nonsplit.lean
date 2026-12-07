-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.places_nonsplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:44.56371+00:00
-- url     : https://prove2.me/submissions/33fd8be9-5aae-44a5-90f2-fb2568931bc8

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Mathlib
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Theorems.hex_ee.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_sum_finrank__24fee0e4a70c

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
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (v : Pl) (w : PlK K)
    [i : w.asIdeal.LiesOver v.asIdeal] (hu : ∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) :
    Module.finrank (Qv v) (Kv K w) = 2 := by
  haveI : Unique (SemiLocal.PlacesOver K v) := ⟨⟨⟨w, i⟩⟩, fun x => Subtype.ext (hu x.1 x.2)⟩
  have hs := sum_finrank' h2 v
  rw [Fintype.sum_unique] at hs
  have : (default : SemiLocal.PlacesOver K v) = ⟨w, i⟩ := Subsingleton.elim _ _
  rw [this] at hs
  exact hs
end GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
