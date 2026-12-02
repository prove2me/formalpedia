-- Prove2me | solution 1 for UnitaryProducts.Paper.truncation_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:23:39.326155+00:00
-- url     : https://prove2.me/submissions/74274e50-2144-4d4f-923d-8d3dc5ef55d7

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_6e.hex_f9.Thm_UnitaryProducts_Paper_duhamel
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_89.hex_61.Thm_UnitaryProducts_norm_le_sparsity_mul_maxEntryNorm
public import Theorems.hex_c1.hex_d8.Thm_UnitaryProducts_norm_sub_le_sparsity_mul_maxEntryNorm
public import Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution :
    (∀ (E : 𝕄) (s : ℕ), E.IsHermitian → (sparsity s E).1 →
      ‖E‖ ≤ s * (sparsity s E).2) ∧
    (∀ (F : ℝ → ℝ), (∀ x, F (-x) = -F x) →
      ∀ A : 𝕄, A.IsHermitian →
      ((levelFunctionData F).1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (levelFunctionData F).1 A i j = 0) ∧
      ∀ s : ℕ, (sparsity s A).1 →
        ‖A-(levelFunctionData F).1 A‖ ≤
          s * (sparsity s (A-(levelFunctionData F).1 A)).2) ∧
    (∀ (H U : ℝ → 𝕄) (τ : ℕ → ℝ) (G : ℕ → 𝕄) (n : ℕ) (F : ℝ → ℝ),
      (∀ x, F (-x) = -F x) → 0 < n → (∀ j, 0 < τ j) →
      IsRegulated H 0 (UnitaryProducts.switchTime τ n) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (H t).IsHermitian) →
      IsEvolution H U 0 (UnitaryProducts.switchTime τ n) →
      (∀ j < n, ∀ t ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
        (levelFunctionData F).1 (H t) = G j) →
      ‖UnitaryProducts.pieceProduct τ G n-U (UnitaryProducts.switchTime τ n)‖ ≤
        ∫ t in (0:ℝ)..UnitaryProducts.switchTime τ n, ‖H t-(levelFunctionData F).1 (H t)‖) := by
  -- (2): `F 0 = 0` keeps zero entries zero, conjugate symmetry keeps `A^{(F)}` Hermitian, and the
  -- error is then `s`-sparse, so the Schur test applies to it.
  have point : ∀ (F : ℝ → ℝ), (∀ x, F (-x) = -F x) →
      ∀ A : 𝕄, A.IsHermitian →
      ((levelFunctionData F).1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (levelFunctionData F).1 A i j = 0) ∧
      ∀ s : ℕ, (sparsity s A).1 →
        ‖A-(levelFunctionData F).1 A‖ ≤
          s * (sparsity s (A-(levelFunctionData F).1 A)).2 := by
    intro F hodd A hA
    have hzero : F 0 = 0 := Function.Odd.map_zero hodd
    have hh := UnitaryProducts.scalarEntryMap_isHermitian F hodd hA
    have hz : ∀ i j, A i j = 0 → (levelFunctionData F).1 A i j = 0 := fun i j hij ↦
      Complex.ext (by simp [levelFunctionData, UnitaryProducts.scalarEntryMap, hij, hzero])
        (by simp [levelFunctionData, UnitaryProducts.scalarEntryMap, hij, hzero])
    exact ⟨hh, hz, fun s hs ↦ UnitaryProducts.norm_sub_le_sparsity_mul_maxEntryNorm hA hh hs.2 hz⟩
  -- (1) is the Schur test: `‖E‖` is at most the largest absolute row sum, at most `s‖E‖_max`.
  refine ⟨fun E s hE hs ↦ UnitaryProducts.norm_le_sparsity_mul_maxEntryNorm hE hs.2, point, ?_⟩
  -- (3): the truncated family is piecewise constant, hence regulated, and Hermitian by (2); its
  -- evolution `V` ends at the product (`regulated_evolution`), and `duhamel` compares `V` with `U`.
  intro H U τ G n F hodd hn hτ hreg hH hU hc
  have hFr : IsRegulated ((levelFunctionData F).2 H) 0 (UnitaryProducts.switchTime τ n) := by
    simpa only [UnitaryProducts.switchTime_zero] using
      piecewise_regulated ((levelFunctionData F).2 H) (UnitaryProducts.switchTime τ) G n hc
  have hT : 0 < UnitaryProducts.switchTime τ n := by
    exact Finset.sum_pos (fun j _ ↦ hτ j) (Finset.nonempty_range_iff.mpr hn.ne')
  obtain ⟨V, hV, _, _, hv⟩ := regulated_evolution hT
    (fun t ht ↦ (point F hodd (H t) (hH t ht)).1) hFr
  have hb := duhamel hT.le hreg hFr hU hV
  rwa [hv τ G n hτ rfl hc, norm_sub_rev] at hb
end UnitaryProducts.Paper
