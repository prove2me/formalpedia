-- Prove2me | solution 1 for CloningCopy.lemma_S4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:20:31.242766+00:00
-- url     : https://prove2.me/submissions/d1ed7ab5-7386-407a-8214-cdccaec6c9fa

import Mathlib
import Definitions.hex_52.hex_09.Def_CloningCopy_Weyl

noncomputable section

open MixedCloning.Optimal
open scoped TensorProduct

open CloningCopy

attribute [local instance] Classical.propDecidable

namespace P2M_2b089904

lemma card_cellsOfRowLens (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a ws ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint]
    · simp [ih]
    · rw [Finset.disjoint_left]
      intro c hc hc'
      simp at hc hc'
      obtain ⟨x, _, rfl⟩ := hc
      obtain ⟨a', b', _, h⟩ := hc'
      simp at h

lemma cellTensor_smul_one (L : YoungDiagram) (d : ℕ) (z : ℂ) :
    cellTensor L (z • (1 : Matrix (Fin d) (Fin d) ℂ)) = z ^ (Fintype.card (Cell L)) • 1 := by
  ext i j
  simp only [cellTensor, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp [Finset.prod_const]
  · obtain ⟨c, hc⟩ : ∃ c, i c ≠ j c := by
      by_contra hcon
      exact hij (funext fun c => not_not.mp fun h' => hcon ⟨c, h'⟩)
    rw [if_neg hij, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma polyRep_smul_one (L : YoungDiagram) (d : ℕ) (z : ℂ) :
    polynomialRepresentation L (z • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      z ^ (Fintype.card (Cell L)) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [polynomialRepresentation, LinearMap.comp_apply, cellTensor_smul_one, map_smul,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

lemma card_cell_shape {d : ℕ} (κ : Staircase d) :
    (Fintype.card (Cell (shape κ)) : ℤ) = size κ + d * (twist κ : ℤ) := by
  have h1 : Fintype.card (Cell (shape κ)) = ∑ i, shiftedRows κ i := by
    rw [Fintype.card_coe]
    show (YoungDiagram.cellsOfRowLens (List.ofFn (shiftedRows κ))).card = _
    rw [card_cellsOfRowLens, List.sum_ofFn]
  rw [h1]
  push_cast
  have h2 : ∀ i, ((shiftedRows κ i : ℕ) : ℤ) = κ.1 i + twist κ := by
    intro i
    have hle : (-κ.1 i).toNat ≤ twist κ :=
      Finset.le_sup (f := fun i => (-κ.1 i).toNat) (Finset.mem_univ i)
    have := Int.self_le_toNat (-κ.1 i)
    unfold shiftedRows
    omega
  simp only [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, size]

lemma weylAction_smul_one {d : ℕ} (κ : Staircase d) (z : ℂ) (hz : z ≠ 0) :
    weylAction κ (z • (1 : Matrix (Fin d) (Fin d) ℂ)) = (z ^ size κ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [weylAction, LinearMap.smul_apply, LinearMap.comp_apply, polyRep_smul_one,
    LinearMap.id_apply, map_smul, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, smul_smul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin]
  congr 1
  have hN := card_cell_shape κ
  have hs : size κ = ((Fintype.card (Cell (shape κ)) : ℕ) : ℤ) - ((d * twist κ : ℕ) : ℤ) := by
    push_cast
    linarith
  rw [hs, zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow, pow_mul, div_eq_mul_inv, mul_comm]

lemma unit_mem {d : ℕ} (z : ℂ) (hz : ‖z‖ = 1) :
    z • (1 : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  have : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [this, one_smul]

end P2M_2b089904

open P2M_2b089904

theorem solution (d : ℕ) (la nu mu : Staircase d) (h : 0 < cgMult la nu mu) :
    size mu = size la + size nu := by
  have hnt : Nontrivial (intertwiners mu la nu) := Module.nontrivial_of_finrank_pos h
  obtain ⟨T, hT⟩ := exists_ne (0 : intertwiners mu la nu)
  have hT2 : ∀ g : Matrix.unitaryGroup (Fin d) ℂ,
      (T : WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu) ∘ₗ
          weylAction mu (g : Matrix (Fin d) (Fin d) ℂ) =
        TensorProduct.map (weylAction la (g : Matrix (Fin d) (Fin d) ℂ))
          (weylAction nu (g : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ T := T.2
  have key : ∀ z : ℂ, ‖z‖ = 1 → z ^ size mu = z ^ (size la + size nu) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      exact zero_ne_one hz
    have hTg := hT2 ⟨_, unit_mem z hz⟩
    simp only [weylAction_smul_one _ _ hz0] at hTg
    rw [LinearMap.comp_smul, LinearMap.comp_id, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_comp,
      LinearMap.smul_comp, LinearMap.id_comp, smul_smul] at hTg
    have hT' : (T : WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu) ≠ 0 :=
      fun h' => hT (Subtype.ext h')
    rw [zpow_add₀ hz0]
    exact smul_left_injective ℂ hT' hTg
  by_contra hne
  have hn0 : size mu - (size la + size nu) ≠ 0 := sub_ne_zero.mpr hne
  set n := size mu - (size la + size nu) with hn
  set z : ℂ := Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) with hzdef
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have h1 := key z hz
  have e1 : z ^ n = 1 := by
    rw [hn, zpow_sub₀ hz0, h1, div_self (zpow_ne_zero _ hz0)]
  have e2 : z ^ n = -1 := by
    rw [hzdef, ← Complex.exp_int_mul]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have : (n : ℂ) * (((Real.pi / n : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  rw [e1] at e2
  norm_num at e2
