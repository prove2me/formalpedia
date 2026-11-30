-- Prove2me | Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspace
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:08:50.051836+00:00
-- url     : https://prove2.me/theorems/8eea236e-ba27-4df5-8249-7792191bcbc7
-- title:
--   Det Conj On Matrices Killing Into Subspace
-- statement:
--   Definitions and structural lemmas for Det Conj On Matrices Killing Into Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetConjOnMatricesKillingIntoSubspace.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.HomConjDet
section General
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ U] [Module.Finite ℂ V]
end General
variable {n : ℕ}
def homMat (P Q : Submodule ℂ (Fin n → ℂ)) :
    (((Fin n → ℂ) ⧸ P) →ₗ[ℂ] Q) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.toMatrix' : ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
    LinearMap.llcomp ℂ _ _ _ Q.subtype ∘ₗ LinearMap.lcomp ℂ Q P.mkQ
end GlobalTheory.HomConjDet


