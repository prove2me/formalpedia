-- Prove2me | solution 1 for GlobalTheory.T.cauchy_identity_schur_GL3_GL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:04.956982+00:00
-- url     : https://prove2.me/submissions/a6b1c31b-a194-4d90-9e54-35810b756509

import Mathlib
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
import Theorems.hex_9b.hex_04.Thm_GlobalTheory_CompanionTheory_CauchyUnit_cauchy_unit
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (x : Fin 3 → ℂˣ) (y : Fin 2 → ℂˣ) (X : ℂ), (∀ i, ‖(x i : ℂ)‖ = 1) → (∀ j, ‖(y j : ℂ)‖ = 1) → ‖X‖ < 1 → HasSum (fun p : ℕ × ℕ => Spherical.evalAt x (Spherical.schur ![((p.1 + p.2 : ℕ) : ℤ), (p.2 : ℤ), 0]) * Spherical.evalAt y (Spherical.schur ![((p.1 + p.2 : ℕ) : ℤ), (p.2 : ℤ)]) * X ^ (p.1 + 2 * p.2)) (∏ i, ∏ j, (1 - (x i : ℂ) * (y j : ℂ) * X)⁻¹) := by
  first | exact @GlobalTheory.CompanionTheory.CauchyUnit.cauchy_unit | exact GlobalTheory.CompanionTheory.CauchyUnit.cauchy_unit | (intros; apply GlobalTheory.CompanionTheory.CauchyUnit.cauchy_unit <;> assumption)
end _root_.GlobalTheory.T
