-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRWK.modulus_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:20.966089+00:00
-- url     : https://prove2.me/submissions/3f0e9483-648b-433d-b4d5-e1bffb043478

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_db.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilMaxCompactFixedVector
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_25.hex_2d.Thm_GroundTheory_LocalField_modulus_le_one_iff
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_one



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRWK
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {χ : AddChar F Circle}
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRWK
theorem _root_.solution {u v : F} (hu : u ∈ 𝒪[F]) (hv : v ∈ 𝒪[F]) (huv : u * v = 1) : modulus u = 1 := by
  have h1 := modulus_le_one_iff.2 hu
  have h2 := modulus_le_one_iff.2 hv
  have h3 : modulus u * modulus v = 1 := by rw [← modulus_mul, huv, modulus_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = modulus u * modulus v := h3.symm
    _ ≤ modulus u * 1 := by gcongr
    _ = modulus u := mul_one _
end GlobalTheory.CompanionTheory.SphTheta.SplitRWK
