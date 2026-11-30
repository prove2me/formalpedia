-- Prove2me | Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
-- name    : GroundTheory_PAdicHodge_DMTeichBasic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:06:25.122672+00:00
-- url     : https://prove2.me/theorems/f918ae51-6a2a-4469-b6cc-0ff43bc2e9b6
-- title:
--   DMTeich Basic
-- statement:
--   Definitions and structural lemmas for DMTeich Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_1a.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_teich_mul
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_40.hex_a8.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_of_coeff_zero_eq_one
import Theorems.hex_f1.hex_df.Thm_GroundTheory_PAdicHodge_TeichLift_nontrivial_B
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_76.hex_8a.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_eq___pow_mul_577510a97fbc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable (T) in

theorem isUnit_of_red_ne_zero {x : Γ} (hx : T.red x ≠ 0) : IsUnit x := by
  have h1 : T.coeff (T.teich (T.red x)⁻¹ * x) 0 = 1 := by
    rw [T.coeff_teich_mul, T.coeff_zero, inv_mul_cancel₀ hx]
  exact isUnit_of_mul_isUnit_right (T.isUnit_of_coeff_zero_eq_one h1)
theorem nontrivial_Γ (T : TeichLift p L Γ) : Nontrivial Γ :=
  ⟨⟨0, 1, fun h => by have := congrArg T.red h; simp at this⟩⟩
variable (T) in

theorem isField_B : IsField T.B where
  exists_pair_ne := by have := T.nontrivial_B; exact ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro b hb
    obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π b
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact hb (T.eq_zero_of_mul_pow hx)
    obtain ⟨m, x', hxx', hx'0, -⟩ := T.exists_eq_π_pow_mul hx0
    obtain ⟨y, hy⟩ := (isUnit_of_red_ne_zero T hx'0).exists_right_inv
    refine ⟨algebraMap Γ T.B (T.π ^ N * y) * IsLocalization.Away.invSelf T.π ^ m, ?_⟩
    have hinv : algebraMap Γ T.B T.π * IsLocalization.Away.invSelf T.π = 1 :=
      IsLocalization.Away.mul_invSelf T.π
    calc b * (algebraMap Γ T.B (T.π ^ N * y) * IsLocalization.Away.invSelf T.π ^ m)
        = (b * algebraMap Γ T.B T.π ^ N) * algebraMap Γ T.B y *
            IsLocalization.Away.invSelf T.π ^ m := by rw [map_mul, map_pow]; ring
      _ = algebraMap Γ T.B (x' * y) *
            (algebraMap Γ T.B T.π * IsLocalization.Away.invSelf T.π) ^ m := by
          simp only [hx, hxx', map_mul, map_pow]; ring
      _ = 1 := by rw [hy, map_one, hinv, one_pow, one_mul]
noncomputable instance instFieldB : Field T.B := (isField_B T).toField
example : (instFieldB : Field T.B).toCommRing = (inferInstance : CommRing T.B) := rfl
structure FixedUnif (F : T.TeichFrob) where

  z : Γ
  isUnit_alt₂ : IsUnit z
  φ_fix : F.φ (T.π * z) = T.π * z
  a_pos : 0 < F.a
namespace FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)
def ϖ0 : Γ := T.π * U.z
def ϖ : T.B := algebraMap Γ T.B U.ϖ0
theorem ϖ0_mem_nonZeroDivisors : U.ϖ0 ∈ nonZeroDivisors Γ :=
  mul_mem T.π_mem_nonZeroDivisors U.isUnit_alt₂.mem_nonZeroDivisors
theorem ϖ0_ne_zero : U.ϖ0 ≠ 0 := by
  have := nontrivial_Γ T
  exact nonZeroDivisors.ne_zero U.ϖ0_mem_nonZeroDivisors
theorem ϖ_ne_zero : U.ϖ ≠ 0 := fun h =>
  U.ϖ0_ne_zero (T.algebraMap_injective (by rw [map_zero]; exact h))
theorem algebraMap_ϖ0 : algebraMap Γ T.B U.ϖ0 = U.ϖ := rfl
end FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
theorem exists_eq_pow_mul_unit {x : Γ} (hx : x ≠ 0) : ∃ (m : ℕ) (u : Γˣ), x = U.ϖ0 ^ m * u := by
  obtain ⟨m, x', hxx', hx'0, -⟩ := T.exists_eq_π_pow_mul hx
  obtain ⟨w, hw⟩ := U.isUnit_alt₂.exists_right_inv
  have hwu : IsUnit w := ⟨⟨w, U.z, by rw [mul_comm]; exact hw, hw⟩, rfl⟩
  refine ⟨m, (hwu.pow m).unit * (isUnit_of_red_ne_zero T hx'0).unit, ?_⟩
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, hxx', ϖ0]
  calc T.π ^ m * x' = T.π ^ m * (U.z * w) ^ m * x' := by rw [hw, one_pow, mul_one]
    _ = (T.π * U.z) ^ m * (w ^ m * x') := by ring
def IsInt (n : ℤ) (a : T.B) : Prop :=
  ∃ w : Γ, a = U.ϖ ^ n * algebraMap Γ T.B w
variable {U}
variable (U) in
theorem exists_unit_form (a : T.B) (ha : a ≠ 0) :
    ∃ (n : ℤ) (u : Γˣ), a = U.ϖ ^ n * algebraMap Γ T.B u := by
  obtain ⟨N, x, hx⟩ := IsLocalization.Away.surj T.π a
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact ha (T.eq_zero_of_mul_pow hx)
  obtain ⟨m, u, hxu⟩ := exists_eq_pow_mul_unit U hx0
  obtain ⟨w, hw⟩ := U.isUnit_alt₂.exists_right_inv
  have hπ : algebraMap Γ T.B T.π = U.ϖ * algebraMap Γ T.B w := by
    rw [← algebraMap_ϖ0, ← map_mul, ϖ0, mul_assoc, hw, mul_one]
  have hzw : algebraMap Γ T.B w * algebraMap Γ T.B U.z = 1 := by rw [← map_mul, mul_comm, hw, map_one]
  refine ⟨m - N, u * (U.isUnit_alt₂.unit) ^ N, ?_⟩
  rw [hπ, hxu, map_mul, map_pow, algebraMap_ϖ0, mul_pow] at hx
  have hϖN : U.ϖ ^ N ≠ 0 := pow_ne_zero _ U.ϖ_ne_zero
  have key : a * U.ϖ ^ N = U.ϖ ^ m * algebraMap Γ T.B u * algebraMap Γ T.B U.z ^ N := by
    calc a * U.ϖ ^ N = a * U.ϖ ^ N * (algebraMap Γ T.B w * algebraMap Γ T.B U.z) ^ N := by
          rw [hzw, one_pow, mul_one]
      _ = (a * (U.ϖ ^ N * algebraMap Γ T.B w ^ N)) * algebraMap Γ T.B U.z ^ N := by ring
      _ = _ := by rw [hx]
  have ha' : a = U.ϖ ^ m * algebraMap Γ T.B u * algebraMap Γ T.B U.z ^ N * (U.ϖ ^ N)⁻¹ := by
    rw [← key, mul_inv_cancel_right₀ hϖN]
  rw [ha', zpow_sub₀ U.ϖ_ne_zero, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, map_mul, map_pow, div_eq_mul_inv]
  ring
variable (U) in
open Classical in

noncomputable def ord (a : T.B) : ℤ :=
  if h : a = 0 then 0 else Classical.choose (exists_unit_form U a h)
variable (U) in
open Classical in

noncomputable def res (a : T.B) : L :=
  if h : IsInt U 0 a then T.red (Classical.choose h) else 0
section Matrix
variable {ι : Type*}
variable [Fintype ι]
noncomputable def matOp (A : Matrix ι ι Γ) (τ : Γ →+* Γ) : (ι → Γ) →+ (ι → Γ) where
  toFun x := A *ᵥ (fun i => τ (x i))
  map_zero' := by
    simp only [Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero A
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    simp
variable (T) in

def redV (x : ι → Γ) : ι → L := fun i => T.red (x i)
variable {e : ℕ}
variable (T) in

noncomputable def resOp (A : Matrix ι ι Γ) (e : ℕ) : (ι → L) →+ (ι → L) where
  toFun x := A.map T.red *ᵥ (fun i => x i ^ p ^ e)
  map_zero' := by
    rw [← Matrix.mulVec_zero (A.map T.red)]
    congr 1
    funext i
    simp [hp.out.ne_zero]
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    simp [add_pow_char_pow]
variable [IsAlgClosed L]
end Matrix
section Lattice
variable {H : Type*} [AddCommGroup H] [Module T.B H]
variable (T) in

noncomputable def ofCoord {n : ℕ} (b : Fin n → H) (x : Fin n → Γ) : H :=
  ∑ i, algebraMap Γ T.B (x i) • b i
end Lattice
end DMTeich
end GroundTheory.PAdicHodge


