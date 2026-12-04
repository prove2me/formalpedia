-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSubL.int_iff_rowKer
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:59:46.271293+00:00
-- url     : https://prove2.me/submissions/df2fa73f-a2d1-43f7-b2a6-6c0a5e7abb76

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
theorem solution [Fintype m] [DecidableEq m] {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset n) (y₀ : Matrix n m 𝒪[k])
    (κ : GL n 𝒪[k]) :
    (∀ i j, (((incG κ * torusElt k n ϖ (indic s))⁻¹).1 * inc y₀) i j ∈ 𝒪[k]) ↔
      LinearMap.range (red y₀).mulVecLin ≤ rowKer s κ := by
  classical
  have hI := Valuation.integer.integers (valuation k)
  have hD : ∀ (t : n → kˣ) (i j : n),
      ((diagT k n t : GL n k) : Matrix n n k) i j = if i = j then (t i : k) else 0 := by
    intro t i j
    simp only [diagT, leviEmb, leviTorus, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Matrix.blockDiagonal'_apply]
    by_cases h : i = j
    · subst h; simp [points, Matrix.GeneralLinearGroup.scalar]
    · have : ((points n).symm i).1 ≠ ((points n).symm j).1 := by simpa [points] using h
      simp [this, h]
  obtain ⟨P, hP⟩ : ∃ P : Matrix n m 𝒪[k], P = (κ⁻¹).1 * y₀ := ⟨_, rfl⟩
  have hL : ∀ i j, (((incG κ * torusElt k n ϖ (indic s))⁻¹).1 * inc y₀) i j =
      (((ϖ ^ indic s i)⁻¹ : kˣ) : k) * (P i j : k) := by
    intro i j
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have h1 : ((incG κ)⁻¹).1 * inc y₀ = inc P := by
      rw [← map_inv]
      simp only [inc, hP]
      rw [Matrix.map_mul]
      rfl
    rw [h1, torusElt, ← map_inv, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hD, if_pos rfl]; rfl
    · intro l _ hl; rw [hD, if_neg (Ne.symm hl), zero_mul]
    · simp
  have hR : LinearMap.range (red y₀).mulVecLin ≤ rowKer s κ ↔
      ∀ i j, i ∈ s → IsLocalRing.residue 𝒪[k] (P i j) = 0 := by
    rw [rowKer, LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
      LinearEquiv.map_eq_zero_iff, Matrix.mul_assoc, red, red, ← Matrix.map_mul, projE, ← hP]
    constructor
    · intro h i j hi
      have := congrFun (congrFun h i) j
      simpa [hi, Matrix.diagonal_mul] using this
    · intro h
      ext i j
      by_cases hi : i ∈ s
      · simp [hi, Matrix.diagonal_mul, h i j hi]
      · simp [hi, Matrix.diagonal_mul]
  rw [hR]
  simp only [hL]
  have hres : ∀ x : 𝒪[k], IsLocalRing.residue 𝒪[k] x = 0 ↔ valuation k (x : k) < 1 := by
    intro x
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx
      exact lt_of_le_of_ne (hI.map_le_one _) (fun h => hx (hI.isUnit_iff_valuation_eq_one.2 h))
    · intro hx hu
      have := hI.isUnit_iff_valuation_eq_one.1 hu
      change valuation k (x : k) = 1 at this
      rw [this] at hx; exact lt_irrefl _ hx
  constructor
  · intro h i j hi
    have := h i j
    rw [hres]
    simp only [indic, if_pos hi, zpow_one, Units.val_inv_eq_inv_val] at this
    rw [(valuation k).mem_integer_iff, map_mul, map_inv₀, hϖ,
      inv_mul_le_iff₀ uniformizer_pos, mul_one, le_uniformizer_iff] at this
    exact this
  · intro h i j
    by_cases hi : i ∈ s
    · simp only [indic, if_pos hi, zpow_one, Units.val_inv_eq_inv_val]
      rw [(valuation k).mem_integer_iff, map_mul, map_inv₀, hϖ,
        inv_mul_le_iff₀ uniformizer_pos, mul_one, le_uniformizer_iff]
      exact (hres _).1 (h i j hi)
    · simp only [indic, if_neg hi, zpow_zero, inv_one, Units.val_one, one_mul]
      exact (P i j).2
