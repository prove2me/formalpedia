-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_eq_mul_diagPow_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:41:47.206932+00:00
-- url     : https://prove2.me/submissions/ffe91414-b6c8-4ab5-8509-bf1e74becb46

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Theorems.hex_ee.hex_f8.Thm_GroundTheory_Automorphic_Parabolic_exists_eq_mul_diagonal_pow_mul_fintype
import Theorems.hex_8a.hex_c8.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_apply_of_ne
import Theorems.hex_88.hex_27.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_blocks
import Theorems.hex_04.hex_99.Thm_GroundTheory_Automorphic_Parabolic_blockAssemble_diagonal
import Theorems.hex_f3.hex_4e.Thm_GroundTheory_Automorphic_Parabolic_blocks_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ad.hex_ec.Thm_GroundTheory_Automorphic_GLnLocal_exists_pow_mul_mem_of_isCompact
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {m : GL (Fin n) F} (hm : m ∈ levi F n β) :
    ∃ μ : Fin n → ℤ, ∃ k₁ ∈ levi F n β ⊓ integralGL F n, ∃ k₂ ∈ levi F n β ⊓ integralGL F n,
      m = k₁ * Cartan.diagPow F n μ * k₂ := by
  classical
  have hϖ := Cartan.uniformizer_ne_zero F
  obtain ⟨t, ht⟩ := exists_pow_mul_mem_of_isCompact F n (isCompact_singleton (x := m))
  have ht' : ∀ i j, (uniformizer F : F) ^ t * m i j ∈ 𝒪[F] := ht m rfl
  let A : Matrix (Fin n) (Fin n) 𝒪[F] := Matrix.of fun i j => ⟨_, ht' i j⟩
  have hAmap : A.map (𝒪[F]).subtype = (uniformizer F : F) ^ t • (m : Matrix (Fin n) (Fin n) F) := by
    ext i j
    rfl
  have hm0 : ∀ i j, β i ≠ β j → (m : Matrix (Fin n) (Fin n) F) i j = 0 := mem_levi.1 hm
  have hminv0 : ∀ i j, β i ≠ β j → ((m⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = 0 :=
    mem_levi.1 ((levi F n β).inv_mem hm)
  have hA0 : ∀ i j, β i ≠ β j → A i j = 0 := by
    intro i j h
    apply Subtype.ext
    show (uniformizer F : F) ^ t * m i j = 0
    rw [hm0 i j h, mul_zero]

  have hblk : blocks β F (m : Matrix (Fin n) (Fin n) F) *
      blocks β F ((m⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1 := by
    rw [← blocks_mul hm0 hminv0, Units.mul_inv]
    funext a
    ext i j
    show (1 : Matrix (Fin n) (Fin n) F) i.1 j.1 = (1 : Matrix (Fiber β a) (Fiber β a) F) i j
    by_cases hij : i = j
    · rw [hij, one_apply_eq, one_apply_eq]
    · rw [one_apply_ne hij, one_apply_ne (fun e => hij (Subtype.ext e))]
  have hdet : ∀ a, (blocks β 𝒪[F] A a).det ≠ 0 := by
    intro a h
    have h1 := congrArg (𝒪[F]).subtype h
    rw [map_zero, RingHom.map_det] at h1
    have h2 : (RingHom.mapMatrix (𝒪[F]).subtype) (blocks β 𝒪[F] A a) =
        (uniformizer F : F) ^ t • blocks β F (m : Matrix (Fin n) (Fin n) F) a := by
      ext i j
      rfl
    rw [h2, det_smul] at h1
    have h3 : (blocks β F (m : Matrix (Fin n) (Fin n) F) a) *
        (blocks β F ((m⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a) = 1 :=
      congrFun hblk a
    have h4 := congrArg Matrix.det h3
    rw [det_mul, det_one] at h4
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hϖ)) (left_ne_zero_of_mul_eq_one h4) h1
  choose P Q e hPQ using fun a => exists_eq_mul_diagonal_pow_mul_fintype
    (irreducible_uniformizer F) (blocks β 𝒪[F] A a) (hdet a)
  let Ψ := blockAssemble β 𝒪[F]
  let PU : GL (Fin n) 𝒪[F] := Units.map Ψ.toMonoidHom (MulEquiv.piUnits.symm P)
  let QU : GL (Fin n) 𝒪[F] := Units.map Ψ.toMonoidHom (MulEquiv.piUnits.symm Q)
  let e' : Fin n → ℕ := fun i => e (blockOf β i) ⟨i, rfl⟩
  have hAeq : A = (PU : Matrix (Fin n) (Fin n) 𝒪[F]) *
      diagonal (fun i => (GLnLocal.uniformizer F) ^ e' i) * (QU : Matrix (Fin n) (Fin n) 𝒪[F]) := by
    have hb : blocks β 𝒪[F] A = (fun a => (P a : Matrix _ _ 𝒪[F])) *
        (fun a => diagonal fun i => (GLnLocal.uniformizer F) ^ e a i) * (fun a => (Q a : Matrix _ _ 𝒪[F])) := by
      funext a
      exact hPQ a
    have hPU : (PU : Matrix (Fin n) (Fin n) 𝒪[F]) = Ψ (fun a => (P a : Matrix _ _ 𝒪[F])) := rfl
    have hQU : (QU : Matrix (Fin n) (Fin n) 𝒪[F]) = Ψ (fun a => (Q a : Matrix _ _ 𝒪[F])) := rfl
    rw [hPU, hQU, ← blockAssemble_blocks hA0, hb, map_mul, map_mul, blockAssemble_diagonal]
  have hlevi : ∀ U : GL (Fin n) 𝒪[F], (∀ i j, β i ≠ β j → (U : Matrix (Fin n) (Fin n) 𝒪[F]) i j = 0) →
      integralGLHom F n U ∈ levi F n β ⊓ integralGL F n := by
    intro U hU
    refine ⟨mem_levi.2 fun i j h => ?_, ⟨U, rfl⟩⟩
    rw [integralGLHom_apply, hU i j h]
    rfl
  refine ⟨fun i => (e' i : ℤ) - t, integralGLHom F n PU,
    hlevi PU fun i j h => blockAssemble_apply_of_ne _ h, integralGLHom F n QU,
    hlevi QU fun i j h => blockAssemble_apply_of_ne _ h, ?_⟩
  have key := congrArg (RingHom.mapMatrix (𝒪[F]).subtype) hAeq
  simp only [map_mul, RingHom.mapMatrix_apply] at key
  rw [hAmap, diagonal_map (map_zero _)] at key
  have hdiag : (diagonal fun i => ((𝒪[F]).subtype (GLnLocal.uniformizer F ^ e' i))) =
      (uniformizer F : F) ^ t • diagonal fun i => (uniformizer F : F) ^ ((e' i : ℤ) - t) := by
    ext i j
    rw [Matrix.smul_apply, diagonal_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, map_pow, zpow_sub₀ hϖ, zpow_natCast, zpow_natCast,
        mul_div_cancel₀ _ (pow_ne_zero _ hϖ)]
      rfl
    · rw [smul_zero]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul] at key
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Cartan.coe_diagPow]
  exact smul_right_injective _ (pow_ne_zero t hϖ) key
end GroundTheory.Automorphic.Parabolic
