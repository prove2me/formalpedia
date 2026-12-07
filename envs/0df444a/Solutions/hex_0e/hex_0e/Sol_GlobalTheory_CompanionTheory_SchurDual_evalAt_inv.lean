-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchurDual.evalAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:56.52276+00:00
-- url     : https://prove2.me/submissions/90cc3f67-b8d6-4535-9f47-cd305d0d103c

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
import Theorems.hex_5c.hex_79.Thm_GlobalTheory_CompanionTheory_SchurDual_negHom_monomial
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_CompanionTheory_SchurDual_monomialChar_inv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_86.hex_74.Thm_GroundTheory_Automorphic_Spherical_evalAt_single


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurDual
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SchurDual
theorem _root_.solution (z : Fin n → ℂˣ) (p : LaurentRing n) :
    evalAt (fun i => (z i)⁻¹) p = evalAt z (negHom n p) := by
  have h : evalAt (fun i => (z i)⁻¹) = (evalAt z).comp (negHom n) := by
    refine AddMonoidAlgebra.algHom_ext (fun l => ?_) (Subsingleton.elim _ _)
    rw [AlgHom.comp_apply, negHom_monomial, evalAt_single, evalAt_single, monomialChar_inv]
  rw [h, AlgHom.comp_apply]
end GlobalTheory.CompanionTheory.SchurDual
