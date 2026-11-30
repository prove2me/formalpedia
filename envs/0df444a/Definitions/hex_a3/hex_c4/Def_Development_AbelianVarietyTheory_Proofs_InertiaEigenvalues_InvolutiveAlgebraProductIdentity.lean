-- Prove2me | Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:52:39.556189+00:00
-- url     : https://prove2.me/theorems/a3c44ca6-7d8c-583b-ab21-8e4930888f52
-- title:
--   Involutive Algebra Product Identity
-- statement:
--   Definitions and structural lemmas for Involutive Algebra Product Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
end Orb
variable {K : UQ}
theorem sigma_smul (B : InvAlg K) (a : K.O) : ∃ b : K.O, ∀ y, B.σ (a • y) = b • B.σ y := by
  obtain ⟨b, hb⟩ := K.c_int a
  refine ⟨b, fun y => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply K.O K.E B.A a,
    IsScalarTower.algebraMap_apply K.O K.E B.A b, B.σ_alg, hb]
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
structure Half (B : InvAlg K) (e : B.A) (π : B.A →ₐ[K.E] C) : Prop where
  idem : e * e = e
  swap : e + B.σ e = 1
  surj : Function.Surjective π
  ker : ∀ y, π y = 0 ↔ e * y = 0
  tr : ∀ y, Algebra.trace K.E B.A (e * y) = Algebra.trace K.E C (π y)
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
theorem ext (h : Half B e π) {y z : B.A} (h1 : π y = π z) (h2 : π (B.σ y) = π (B.σ z)) : y = z := by
  have a1 : e * (y - z) = 0 := (h.ker _).1 (by rw [map_sub, h1, sub_self])
  have a2 : e * B.σ (y - z) = 0 := (h.ker _).1 (by rw [map_sub, map_sub, h2, sub_self])
  have a3 : B.σ e * (y - z) = 0 := by
    have := congrArg B.σ a2
    rwa [map_mul, B.σ_σ, map_zero] at this
  have : y - z = 0 := by
    calc y - z = (e + B.σ e) * (y - z) := by rw [h.swap, one_mul]
    _ = 0 := by rw [add_mul, a1, a3, add_zero]
  exact sub_eq_zero.1 this
end Half
def img {B : InvAlg K} (π : B.A →ₐ[K.E] C) (L : Submodule K.O B.A) : Submodule K.O C :=
  L.map (π.restrictScalars K.O).toLinearMap
def dual (M : Submodule K.O C) : Submodule K.O C := (Algebra.traceForm K.E C).dualSubmodule M
def lift {B : InvAlg K} (π : B.A →ₐ[K.E] C) (M : Submodule K.O C) : Submodule K.O B.A where
  carrier := {y | π y ∈ M ∧ π (B.σ y) ∈ dual M}
  add_mem' := fun ha hb => ⟨by rw [map_add]; exact M.add_mem ha.1 hb.1,
    by rw [map_add, map_add]; exact (dual M).add_mem ha.2 hb.2⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun a y hy => by
    obtain ⟨b, hb⟩ := sigma_smul B a
    exact ⟨by rw [π.map_smul_of_tower]; exact M.smul_mem _ hy.1,
      by rw [hb, π.map_smul_of_tower]; exact (dual M).smul_mem _ hy.2⟩
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
end Half
theorem Half.prod {C₁ C₂ : Type} [CommRing C₁] [Algebra K.E C₁] [Module.Finite K.E C₁] [CommRing C₂]
    [Algebra K.E C₂] [Module.Finite K.E C₂] {B₁ B₂ : InvAlg K} {e₁ : B₁.A} {e₂ : B₂.A} {π₁ : B₁.A →ₐ[K.E] C₁}
    {π₂ : B₂.A →ₐ[K.E] C₂} (h₁ : Half B₁ e₁ π₁) (h₂ : Half B₂ e₂ π₂) :
    Half (B₁.prod B₂) ((e₁, e₂) : B₁.A × B₂.A) (π₁.prodMap π₂ : B₁.A × B₂.A →ₐ[K.E] C₁ × C₂) where
  idem := Prod.ext h₁.idem h₂.idem
  swap := Prod.ext h₁.swap h₂.swap
  surj := fun y => by
    obtain ⟨a, ha⟩ := h₁.surj y.1
    obtain ⟨b, hb⟩ := h₂.surj y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  ker := fun y => ⟨fun hy => Prod.ext ((h₁.ker y.1).1 (congrArg Prod.fst hy)) ((h₂.ker y.2).1 (congrArg Prod.snd hy)),
    fun hy => Prod.ext ((h₁.ker y.1).2 (congrArg Prod.fst hy)) ((h₂.ker y.2).2 (congrArg Prod.snd hy))⟩
  tr := fun y => by
    have h1 := Algebra.trace_prod_apply (R := K.E) (S := B₁.A) (T := B₂.A)
      (((e₁, e₂) : B₁.A × B₂.A) * (show B₁.A × B₂.A from y))
    have h2 := Algebra.trace_prod_apply (R := K.E) (S := C₁) (T := C₂) ((π₁ y.1, π₂ y.2))
    exact h1.trans ((congrArg₂ (· + ·) (h₁.tr y.1) (h₂.tr y.2)).trans h2.symm)
end GlobalTheory.UnitLemma.Swap


