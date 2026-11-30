-- Prove2me | solution 1 for LevelTowerAlt.LocFin.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:27.435778+00:00
-- url     : https://prove2.me/submissions/f25e3342-19a4-42e9-ba78-85e4d51ff685

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
import Theorems.hex_77.hex_68.Thm_LevelTowerAlt_LocFin_repr_sum
import Theorems.hex_08.hex_15.Thm_LevelTowerAlt_LocFin_eq_of_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
namespace LevelTowerAlt.LocFin
theorem _root_.solution (e : Module.Basis (Fin N) ℤ Λ) {v : Fin m → Λ} {A : Set Λ}
    (hA : ∀ x, x ∈ A ↔ ∃ y : Fin m → ℤ, ∑ i, y i • v i = x)
    (hsat : ∀ (x : Λ) (n : ℤ), n ≠ 0 → n • x ∈ A → x ∈ A)
    (hd : 0 < (coords e v * (coords e v)ᵀ).det) :
    ∃ Q : Matrix (Fin N) (Fin N) ℤ, (∀ i j, |Q i j| ≤ (coords e v * (coords e v)ᵀ).det) ∧
      A = {x | Q *ᵥ (fun k => e.repr x k) = (coords e v * (coords e v)ᵀ).det • fun k => e.repr x k} := by
  obtain ⟨B, hB⟩ : ∃ B, B = coords e v := ⟨_, rfl⟩
  have hr := repr_sum e v
  rw [← hB] at hd hr ⊢
  obtain ⟨d, hdd⟩ : ∃ d, d = (B * Bᵀ).det := ⟨_, rfl⟩
  rw [← hdd] at hd ⊢
  have hQB : Bᵀ * (B * Bᵀ).adjugate * B * Bᵀ = d • Bᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, adjugate_mul, ← hdd, Matrix.mul_smul, Matrix.mul_one]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Bᵀ * (B * Bᵀ).adjugate * B := ⟨_, rfl⟩
  have hQQ : Q * Q = d • Q := by
    calc Q * Q = (Bᵀ * (B * Bᵀ).adjugate * B * Bᵀ) * ((B * Bᵀ).adjugate * B) := by
          rw [hQ]; simp only [Matrix.mul_assoc]
      _ = d • Q := by rw [hQB, hQ, Matrix.smul_mul, Matrix.mul_assoc]
  have hQt : Qᵀ = Q := by
    rw [hQ, transpose_mul, transpose_mul, transpose_transpose, adjugate_transpose, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  refine ⟨Q, fun i j => ?_, ?_⟩
  · have h1 : ∑ k, Q i k ^ 2 = d * Q i i := by
      have := congrFun (congrFun hQQ i) i
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : Q k i = Q i k := by
        have := congrFun (congrFun hQt i) k
        rwa [transpose_apply] at this
      rw [this, sq]
    have h2 : ∀ k, Q i k ^ 2 ≤ d * Q i i := fun k => h1 ▸
      Finset.single_le_sum (f := fun k => Q i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h3 := h2 i
    have h4 := h2 j
    have h5 : Q i i ≤ d := by
      by_contra hc
      push Not at hc
      nlinarith
    have h6 : Q i j ^ 2 ≤ d ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq h6 hd.le
  · ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := (hA x).1 hx
      rw [hr, mulVec_mulVec, hQ, hQB, smul_mulVec]
    · intro hx
      refine hsat x d hd.ne' ((hA _).2 ⟨((B * Bᵀ).adjugate * B) *ᵥ (fun k => e.repr x k), ?_⟩)
      apply eq_of_repr e
      rw [hr, mulVec_mulVec, ← Matrix.mul_assoc, ← hQ, hx]
      funext k
      simp
end LevelTowerAlt.LocFin
