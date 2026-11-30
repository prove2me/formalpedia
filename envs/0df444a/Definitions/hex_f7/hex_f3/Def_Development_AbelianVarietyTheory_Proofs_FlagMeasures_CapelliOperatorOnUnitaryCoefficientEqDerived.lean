-- Prove2me | Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:47:16.587344+00:00
-- url     : https://prove2.me/theorems/f7f35d12-f6e9-4fbb-9751-359865b73ade
-- title:
--   Capelli Operator On Unitary Coefficient Eq Derived
-- statement:
--   Definitions and structural lemmas for Capelli Operator On Unitary Coefficient Eq Derived, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliOperatorOnUnitaryCoefficientEqDerived.lean

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.SmoothVecMod
noncomputable section
namespace GlobalTheory.CapelliCoef
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
def freeAct (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) :
    FreeAlgebra ℂ (Fin n × Fin n) →ₐ[ℂ] Module.End ℂ (smoothVec ε σ) :=
  FreeAlgebra.lift ℂ fun ab => unitAct hσ ab.1 ab.2
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def IsCoef (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (P : H →L[ℂ] Wp)
    (B : Wq →ₗ[ℂ] smoothVec ε σ) (f : Matrix (Fin n) (Fin n) ℂ → (Wq →L[ℂ] Wp)) : Prop :=
  ∀ g, inUJ ε g → ∀ w, f g w = P (σ g (B w))
end GlobalTheory.CapelliCoef
end


