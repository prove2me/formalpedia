-- Prove2me | Definitions.hex_ca.hex_2e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_BaseChangeAssembly
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_BaseChangeAssembly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:50.833122+00:00
-- url     : https://prove2.me/theorems/ca2e1434-575e-5872-8eee-4bb5db9e5780
-- title:
--   Base Change Assembly
-- statement:
--   Definitions and structural lemmas for Base Change Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteThetaLifts/BaseChangeAssembly.lean

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open Ad3.R (G2 Jd md KA Set0 Coord LInv)
open scoped NumberField.AdeleRing ValuativeRel
namespace Ad3.K.QuadraticBaseChangeGL3
variable (K : Type) [Field K] [NumberField K]
def EULH : Prop := ∀ (DK : DatK K) (c : HeckeCharacter K) (S : Finset (PlK K)), DifferentiableOn ℂ (eulK DK c S) {s | 1 < s.re}
def TILI : Prop := Continuous (ti : G3 → G3) ∧ Continuous (ti : G2 → G2) ∧
  (∀ φ : G3 → ℂ, IsLeftInvariant φ → IsLeftInvariant (fun g => φ (ti g))) ∧
  (∀ θ : G2 → ℂ, LInv θ → LInv (fun h => θ (ti h))) ∧ ∀ h : G2, e3A (ti h) = ti (e3A h)
def BaseChangeAssembly : Prop := BCEX K → BCOF K → RationalPrimesBelowPlaces K → REGRP K → SphericalWhittakerAtOne → SPH K → CasselmanShalikaGL3GL2 K → TEST K → HOLV K → LFEV K → GLUE K →
  TSH → GAMB → THETA K → DEC → ENT → GFE → UNF → FAC K → EULH K → TILI →
  GL2LocalData.LocalFunctionalEquationFinite → GL2LocalData.WeilJLF → GL2LocalData.WeilJLS → GL2LocalData.LocalFunctionalEquationReal → R.G0 → R.G2a → Out2 K
end Ad3.K.QuadraticBaseChangeGL3


