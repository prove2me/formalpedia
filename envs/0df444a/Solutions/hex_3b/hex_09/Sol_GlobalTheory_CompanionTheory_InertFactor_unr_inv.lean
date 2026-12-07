-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertFactor.unr_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:19.007495+00:00
-- url     : https://prove2.me/submissions/601f738d-ac64-4822-9863-5a84f5626f30

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Theorems.hex_e0.hex_86.Thm_GroundTheory_LocalField_isUnramifiedChar_iff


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertFactor
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
namespace GlobalTheory.CompanionTheory.InertFactor
theorem _root_.solution {μ : Eˣ →* ℂˣ} (h : IsUnramifiedChar μ) : IsUnramifiedChar μ⁻¹ :=
  isUnramifiedChar_iff.mpr fun u hu => by
    rw [MonoidHom.inv_apply, isUnramifiedChar_iff.mp h u hu, inv_one]
end GlobalTheory.CompanionTheory.InertFactor
