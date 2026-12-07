-- Prove2me | Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:36.600613+00:00
-- url     : https://prove2.me/theorems/99a5fcfe-6c03-54b4-b108-dfb703076538
-- title:
--   LFunction Equation Global
-- statement:
--   Definitions and structural lemmas for LFunction Equation Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LFunctionEquationGlobal.lean

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Mathlib
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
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
namespace GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation
section Trace
variable {K : Type} [Field K] [NumberField K]
abbrev aQ (p : Pl) (q : ℚ) : p.adicCompletion ℚ :=
  @algebraMap ℚ (p.adicCompletion ℚ) _ _ (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ p) q
end Trace
section Deg
variable {K : Type} [Field K] [NumberField K]
end Deg
section Places
variable {K : Type} [Field K] [NumberField K]
end Places
end GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation


