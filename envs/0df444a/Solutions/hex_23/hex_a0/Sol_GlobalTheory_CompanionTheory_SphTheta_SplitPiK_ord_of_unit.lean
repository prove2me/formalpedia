-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitPiK.ord_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:18.203567+00:00
-- url     : https://prove2.me/submissions/af907086-8903-4b19-ae26-ac2f5d93e759

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
import Theorems.hex_91.hex_41.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitPiK_modulus_of_unit
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitPiK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta.SplitPiK
theorem _root_.solution {u : F} (hu0 : u ≠ 0) (hu : u ∈ 𝒪[F]) (hv : u⁻¹ ∈ 𝒪[F]) : ord u = 0 :=
  (modulus_eq_one_iff.1 (modulus_of_unit hu0 hu hv)).2
end GlobalTheory.CompanionTheory.SphTheta.SplitPiK
