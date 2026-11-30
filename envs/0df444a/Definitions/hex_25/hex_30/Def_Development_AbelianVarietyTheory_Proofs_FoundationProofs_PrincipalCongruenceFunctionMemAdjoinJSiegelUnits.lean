-- Prove2me | Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalCongruenceFunctionMemAdjoinJSiegelUnits
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:35:16.19796+00:00
-- url     : https://prove2.me/theorems/25309224-5637-592c-ab7d-6456d5de78ba
-- title:
--   Principal Congruence Function Mem Adjoin JSiegel Units
-- statement:
--   Definitions and structural lemmas for Principal Congruence Function Mem Adjoin JSiegel Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalCongruenceFunctionMemAdjoinJSiegelUnits.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruenceStatement
import Theorems.hex_42.hex_49.Thm_GlobalTheory_Glue_IsPlaceIn_stab
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
namespace GlobalTheory.KZ.FracGen
end GlobalTheory.KZ.FracGen
noncomputable section
namespace GlobalTheory.KZ.FracGen
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def rho (X : Tower Ω ε) : SL(2, ℤ) →* (X.K ≃ₐ[Ω] X.K) where
  toFun γ := X.sl (ofSL γ⁻¹)
  map_one' := by
    ext f
    simp [X.sl_one]
  map_mul' γ δ := by
    ext f
    simp only [mul_inv_rev, map_mul, AlgEquiv.mul_apply]
    exact X.sl_mul _ _ f
theorem rho_apply (X : Tower Ω ε) (γ : SL(2, ℤ)) (f : X.K) : rho X γ f = X.sl (ofSL γ⁻¹) f := rfl
def FM (X : Tower Ω ε) (M : ℕ) : IntermediateField Ω X.K :=
  IntermediateField.fixedField ((CongruenceSubgroup.Gamma M).map (rho X))
theorem mem_FM (X : Tower Ω ε) (M : ℕ) (f : X.K) : f ∈ FM X M ↔ Inv X (CongruenceSubgroup.Gamma M) f := by
  constructor
  · intro h γ hγ
    have := (IntermediateField.mem_fixedField_iff _ _).1 h (rho X γ⁻¹) ⟨γ⁻¹, inv_mem hγ, rfl⟩
    rw [rho_apply, inv_inv] at this
    exact this
  · intro h
    unfold FM
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨γ, hγ, rfl⟩
    exact h _ (inv_mem hγ)
theorem stab (X : Tower Ω ε) (M : ℕ) (γ : SL(2, ℤ)) {f : X.K} (hf : f ∈ FM X M) : rho X γ f ∈ FM X M := by
  rw [mem_FM] at hf ⊢
  intro δ hδ
  have hc : γ⁻¹ * δ * γ⁻¹⁻¹ ∈ CongruenceSubgroup.Gamma M :=
    (CongruenceSubgroup.Gamma_normal M).conj_mem δ hδ γ⁻¹
  rw [rho_apply, ← X.sl_mul, ← map_mul]
  have e : γ⁻¹ * δ = (γ⁻¹ * δ * γ⁻¹⁻¹) * γ⁻¹ := by group
  rw [e, map_mul, X.sl_mul, hf _ hc]
def rr (X : Tower Ω ε) (M : ℕ) (γ : SL(2, ℤ)) : FM X M →ₐ[Ω] FM X M :=
  ((rho X γ).toAlgHom.comp (FM X M).val).codRestrict (FM X M).toSubalgebra (fun x => stab X M γ x.2)
theorem rr_apply (X : Tower Ω ε) (M : ℕ) (γ : SL(2, ℤ)) (x : FM X M) : ((rr X M γ x : FM X M) : X.K) = rho X γ x := rfl
def rhoF (X : Tower Ω ε) (M : ℕ) : SL(2, ℤ) →* (FM X M ≃ₐ[Ω] FM X M) where
  toFun γ := AlgEquiv.ofAlgHom (rr X M γ) (rr X M γ⁻¹)
    (AlgHom.ext fun x => Subtype.ext (by
      simp only [AlgHom.comp_apply, rr_apply, AlgHom.id_apply]
      rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]))
    (AlgHom.ext fun x => Subtype.ext (by
      simp only [AlgHom.comp_apply, rr_apply, AlgHom.id_apply]
      rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]))
  map_one' := by
    ext x
    show rho X 1 x = x
    simp
  map_mul' γ δ := by
    ext x
    show rho X (γ * δ) x = rho X γ (rho X δ x)
    rw [map_mul, AlgEquiv.mul_apply]
end GlobalTheory.KZ.FracGen
noncomputable section
namespace GlobalTheory.KZ.FracGen
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end GlobalTheory.KZ.FracGen
namespace GlobalTheory.KZ.FracGen
end GlobalTheory.KZ.FracGen


