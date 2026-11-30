-- Prove2me | solution 1 for GlobalTheory.IotaDet.exists_projector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:42.970124+00:00
-- url     : https://prove2.me/submissions/ea0be658-a372-4608-b66b-96a308ad2474

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_64.hex_28.Thm_GlobalTheory_IotaDet_exists_generator
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_IotaDet_aeval_eigen
import Theorems.hex_7e.hex_02.Thm_GlobalTheory_IotaDet_eigen_all
import Theorems.hex_78.hex_a6.Thm_GlobalTheory_IotaDet_padic_injective
import Theorems.hex_2e.hex_ac.Thm_GlobalTheory_IotaDet_minpoly_separable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (τ : Λ →+* O),
      (∀ c : ℤ_[p], τ (algebraMap ℤ_[p] Λ c) = GlobalTheory.Sandwich.padicToO p O c) →
      ∃ (a : Λ) (P : Polynomial C), ∀ (h : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O),
        (ρ 1 = 1) → (∀ x y, ρ (x * y) = ρ x * ρ y) → (∀ x y, ρ (x + y) = ρ x + ρ y) →
        (∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) →
        ∀ u : Fin h → C,
          Matrix.toLin' (Polynomial.aeval ((ρ a).map (algebraMap O C)) P) u ∈ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C ρ τ ∧
          (u ∈ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.eig C ρ τ → Matrix.toLin' (Polynomial.aeval ((ρ a).map (algebraMap O C)) P) u = u) := by
  intro p _ C _ _ _ v O _ _ _ _ hv Λ _ _ _ _ _ _ τ hτ
  obtain ⟨a, ha, hdeg⟩ := exists_generator p Λ
  letI : Algebra ℤ_[p] C := ((algebraMap O C).comp (padicToO p O)).toAlgebra
  let t : Λ →ₐ[ℤ_[p]] C := { (algebraMap O C).comp τ with
    commutes' := fun c => congrArg (algebraMap O C) (hτ c) }
  have hsep := minpoly_separable (algebraMap ℤ_[p] C) a
  set f := (minpoly ℤ_[p] a).map (algebraMap ℤ_[p] C) with hf
  have hroot : f.IsRoot (t a) := by
    rw [Polynomial.IsRoot, hf, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  have hg0 : g.eval (t a) ≠ 0 := by
    intro h0
    obtain ⟨g', hg'⟩ := Polynomial.dvd_iff_isRoot.2 h0
    exact Polynomial.not_isUnit_X_sub_C _ (hsep.squarefree _ ⟨g', by rw [hg, hg', mul_assoc]⟩)
  refine ⟨a, Polynomial.C (g.eval (t a))⁻¹ * g, fun h ρ h1 hmul hadd hsc u => ?_⟩
  have h0 : ρ 0 = 0 := by simpa using hadd 0 0
  let R : Λ →ₐ[ℤ_[p]] Matrix (Fin h) (Fin h) C :=
    { toFun := fun b => (ρ b).map (algebraMap O C)
      map_one' := by simp [h1]
      map_mul' := fun x y => by simp [hmul, Matrix.map_mul]
      map_zero' := by simp [h0]
      map_add' := fun x y => by simp [hadd, Matrix.map_add]
      commutes' := fun c => by
        rw [hsc]
        ext i k
        by_cases hik : i = k <;> simp [hik, Matrix.algebraMap_matrix_apply]
        rfl }
  have memE : ∀ w : Fin h → C, w ∈ eig C ρ τ ↔ ∀ b, Matrix.toLin' (R b) w = t b • w := by
    intro w
    simp only [eig, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    rfl
  change Matrix.toLin' (Polynomial.aeval (R a) _) u ∈ _ ∧
    (_ → Matrix.toLin' (Polynomial.aeval (R a) _) u = u)
  constructor
  · rw [memE]
    apply eigen_all (padic_injective _) a ha R t
    have hz : Polynomial.aeval (R a) f = 0 := by
      rw [hf, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have e : R a * Polynomial.aeval (R a) (Polynomial.C (g.eval (t a))⁻¹ * g) =
        t a • Polynomial.aeval (R a) (Polynomial.C (g.eval (t a))⁻¹ * g) := by
      rw [hg, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_mul, sub_eq_zero,
        ← Algebra.smul_def] at hz
      rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, mul_smul_comm, hz, smul_comm]
    rw [← Matrix.toLin'_mul_apply, e, map_smul, LinearMap.smul_apply]
  · intro hu
    rw [aeval_eigen _ _ u ((memE u).1 hu a)]
    simp [inv_mul_cancel₀ hg0]
end GlobalTheory.IotaDet
