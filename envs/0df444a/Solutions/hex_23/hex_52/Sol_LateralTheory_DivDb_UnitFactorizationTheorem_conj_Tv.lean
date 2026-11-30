-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.conj_Tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:19:25.265371+00:00
-- url     : https://prove2.me/submissions/2f7c18a4-0210-4ff3-a5c2-877d14484fdb

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_1f.hex_91.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_p
import Theorems.hex_fa.hex_af.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_p_Dg
import Theorems.hex_b7.hex_44.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_mul
import Theorems.hex_b7.hex_8a.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N}
variable {A : Subalgebra C (Mat C N)}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) {d : Fin n → C} (hd : ∀ j, d j ≠ 0) {u : Mat C N} (hu : u ∈ Tv A p) :
    Dg p d * u * Dg p d⁻¹ ∈ Tv A p := by
  have hdd : d * d⁻¹ = 1 := funext fun j => mul_inv_cancel₀ (hd j)
  have hdd' : d⁻¹ * d = 1 := funext fun j => inv_mul_cancel₀ (hd j)
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, j, k, hjk, rfl⟩ := hx
    apply Submonoid.subset_closure
    refine ⟨(d j * (d k)⁻¹) • a, A.smul_mem ha _, j, k, hjk, ?_⟩
    have e1 : Dg p d * (p j * a * p k) * Dg p d⁻¹ = (d j * (d k)⁻¹) • (p j * a * p k) := by
      rw [← mul_assoc, ← mul_assoc, Dg_p hp, mul_assoc _ (p k), p_Dg hp]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Pi.inv_apply]
      rw [mul_comm ((d k)⁻¹)]
    rw [mul_add, add_mul, mul_one, Dg_mul hp, hdd, Dg_one hp, e1, mul_smul_comm, smul_mul_assoc]
  | one => rw [mul_one, Dg_mul hp, hdd, Dg_one hp]; exact one_mem _
  | mul x y _ _ hx hy =>
    have h' : Dg p d⁻¹ * Dg p d = 1 := by rw [Dg_mul hp, hdd', Dg_one hp]
    have : Dg p d * (x * y) * Dg p d⁻¹ = (Dg p d * x * Dg p d⁻¹) * (Dg p d * y * Dg p d⁻¹) := by
      simp only [mul_assoc]; rw [← mul_assoc (Dg p d⁻¹) (Dg p d), h', one_mul]
    rw [this]; exact mul_mem hx hy
end LateralTheory.DivDb.UnitFactorizationTheorem
