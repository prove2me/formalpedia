-- Prove2me | solution 1 for MFInterchange.lemma_D_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:15:07.871217+00:00
-- url     : https://prove2.me/submissions/c25c06fe-0339-41c9-8a54-2db4fc319d05

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_60.hex_57.Thm_MFInterchange_schur_dimension_one_box_bounds
import Theorems.hex_bb.hex_9c.Thm_MFInterchange_specht_dimension_one_box_bounds
import Theorems.hex_d1.hex_43.Thm_MFInterchange_theorem_3_5

open MFInterchange Matrix Finset
open QAlgorithms QAlgorithms.Schur
namespace InterchangePort

/-- Trace of a physical isotypic projector in terms of both Schur–Weyl factors. -/
theorem isotypic_dimension {d n : ℕ} (lam : Omega d n) :
    (Pi lam).trace = (dimV lam : ℂ) * (dimW lam : ℂ) := by
  classical
  have hl : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext x y
    simp [leftRegular, Matrix.one_apply]
  have char : spechtCharacter lam 1 = (dimW lam : ℂ) := by
    rw [spechtCharacter, hl, Matrix.one_mul]
    let W := spechtSpace lam
    let B := EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ
    have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun x hx => W.starProjection_eq_self_iff.mpr hx⟩
    have ht := proj.trace
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis] at ht
    change (spechtProjection lam).trace = (Module.finrank ℂ W : ℂ)
    rw [← ht]
    apply congrArg Matrix.trace
    ext x y
    simp [spechtProjection, LinearMap.toMatrix_apply, B, W, QAlgorithms.ket,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr]
  have h := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.2 (1 : Equiv.Perm (Fin n))
  have h1 : tensorPermutation d n 1 = 1 := by ext x y; rfl
  simpa only [h1, Matrix.one_mul, char,Pi,dimV] using h

end InterchangePort

open Finset Matrix MFInterchange
namespace InterchangePort

private theorem row_twice (i k : ℕ) :
    2 * ∑ j ∈ range k, ((j : ℝ) - i) = (k : ℝ)^2 - (2 * i + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, (by ring : ((k : ℝ) + 1)^2 - (2 * i + 1) * (k + 1) =
      ((k : ℝ)^2 - (2 * i + 1) * k) + 2 * (k - i))]

theorem energy_content {d n : ℕ} (lam : Omega d n) :
    energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := by
  classical
  have hmap : ∀ a ∈ lam.val.cells, a.1 ∈ range d := by
    rintro ⟨i,j⟩ hm
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hm).trans_le
      ((lam.val.colLen_anti 0 j (Nat.zero_le _)).trans lam.property.2))
  have hsum : 2 * (contentSum lam : ℝ) =
      ∑ i : Fin d, ((rows lam i : ℝ)^2 - (2 * (i : ℕ) + 1) * rows lam i) := by
    unfold contentSum
    push_cast
    rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
    change _ = ∑ i : Fin d, ((lam.val.rowLen i.val : ℝ)^2 -
      (2 * (i.val : ℝ) + 1) * (lam.val.rowLen i.val : ℝ))
    rw [Fin.sum_univ_eq_sum_range (fun j => (lam.val.rowLen j : ℝ)^2 -
      (2 * (j : ℝ) + 1) * (lam.val.rowLen j : ℝ))]
    apply sum_congr rfl
    intro i hi
    change 2 * ∑ c ∈ lam.val.row i, ((c.2 : ℝ) - c.1) = _
    rw [YoungDiagram.row_eq_prod, sum_product]
    simpa [rows] using row_twice i (lam.val.rowLen i)
  rw [sum_sub_distrib] at hsum
  unfold energy
  rw [show -(∑ i : Fin d, (rows lam i : ℝ)^2) +
      ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * rows lam i = -(2 * (contentSum lam : ℝ)) by linarith]
  ring
end InterchangePort

open MFInterchange
namespace InterchangePort

/-- The content contributed by the removed box lies between minus the height
and the width. Both endpoints are strict because cell coordinates start at zero. -/
theorem removed_content_bounds {d n : ℕ} (hn : 0 < n) {nu : Omega d (n-1)}
    {lam : Omega d n} (h : IsRemoval nu lam) :
    -(d : ℤ) < contentSum lam - contentSum nu ∧ contentSum lam - contentSum nu < n := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.exists_eq_insert_iff.mpr
    (show nu.val.cells ⊆ lam.val.cells ∧ nu.val.cells.card + 1 = lam.val.cells.card from
      ⟨h, by have h₁ := nu.property.1; have h₂ := lam.property.1; change nu.val.card + 1 = lam.val.card; omega⟩)
  have hal : a ∈ lam.val := by change a ∈ lam.val.cells; rw [←he]; simp
  have hi := (YoungDiagram.mem_iff_lt_colLen.mp
    (lam.val.up_left_mem (le_refl a.1) (Nat.zero_le a.2) hal)).trans_le lam.property.2
  have hj := (QAlgorithms.Schur.partition_cell_bound lam hal).2
  unfold contentSum
  rw [←he,Finset.sum_insert ha]
  omega

/-- Moving one box between diagrams with at most d rows and n boxes changes
the energy by strictly less than two when d ≤ n. -/
theorem adjacent_energy_bounds {d n : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    {lam mu : Omega d n} (h : Adj lam mu) : |energy mu - energy lam| < 2 := by
  obtain ⟨nu,hl,hm⟩ := h
  obtain ⟨hl₁,hl₂⟩ := removed_content_bounds hn hl
  obtain ⟨hm₁,hm₂⟩ := removed_content_bounds hn hm
  have hdif : -(2 * (n : ℤ)) < contentSum lam - contentSum mu ∧
      contentSum lam - contentSum mu < 2 * (n : ℤ) := by omega
  have hne : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : energy mu - energy lam = ((contentSum lam : ℝ) - contentSum mu) / n := by
    rw [energy_content,energy_content]
    ring
  rw [hs,abs_lt]
  constructor
  · apply (lt_div_iff₀ hne).mpr
    exact_mod_cast hdif.1
  · apply (div_lt_iff₀ hne).mpr
    exact_mod_cast hdif.2

/-- The thermal factor in the one-box rate is uniformly bounded on every edge. -/
theorem adjacent_metropolis_bounds {d n : ℕ} (hn : 0 < n) (hdn : d ≤ n) {β : ℝ}
    (hb : 0 ≤ β) {lam mu : Omega d n} (h : Adj lam mu) :
    Real.exp (-2 * β) ≤ DaviesMFHeis.metropolis β (energy mu - energy lam) ∧
    DaviesMFHeis.metropolis β (energy mu - energy lam) ≤ 1 := by
  have he := (abs_lt.mp (adjacent_energy_bounds hn hdn h)).2.le
  constructor
  · apply le_min
    · apply Real.exp_le_one_iff.mpr
      linarith
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left he hb]
  · apply min_le_left

end InterchangePort

open MFInterchange InterchangePort
open scoped ComplexOrder Matrix

private theorem positive_shape_dims {d n : ℕ} (lam : Omega d n) : 0 < dimV lam ∧ 0 < dimW lam := by
  have hp := KWSpectrum.Estimator.eq_2_4_projections lam
  have e : (Pi lam)ᴴ * Pi lam = Pi lam := by rw [show (Pi lam)ᴴ = Pi lam from hp.2.1]; exact hp.2.2.1
  have ht : (Pi lam).trace ≠ 0 := by
    rw [← e, ne_eq, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
    exact hp.1
  rw [isotypic_dimension] at ht
  constructor
  · by_contra! h
    exact ht (by simp [Nat.eq_zero_of_le_zero h])
  · by_contra! h
    exact ht (by simp [Nat.eq_zero_of_le_zero h])

theorem solution (d : ℕ) (hd : 3 ≤ d) (G : GellMann d) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (hn : d ≤ n) (lam μ : Omega d n) (hne : lam ≠ μ) (hadj : Adj lam μ) :
    Real.exp (-2 * β) / (d : ℝ) ^ 2 ≤ (chain G β n lam μ).re ∧ (chain G β n lam μ).re ≤ n := by
  obtain ⟨ν,hl,hm⟩ := hadj
  have hn₀ : 0 < n := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hV := schur_dimension_one_box_bounds hn₀ ν μ hm
  have hW := specht_dimension_one_box_bounds hn₀ ν lam hl
  have hV' : (0 : ℝ) < dimV ν := by exact_mod_cast (positive_shape_dims ν).1
  have hW' : (0 : ℝ) < dimW lam := by exact_mod_cast (positive_shape_dims lam).2
  have v1 : 1 / (d : ℝ) ≤ (dimV μ : ℝ) / dimV ν := by
    apply (div_le_div_iff₀ hd' hV').2
    simpa [mul_comm] using (show (dimV ν : ℝ) ≤ d * (dimV μ : ℝ) by exact_mod_cast hV.2)
  have v2 : (dimV μ : ℝ) / dimV ν ≤ d := (div_le_iff₀ hV').2 (by exact_mod_cast hV.1)
  have w1 : 1 / (n : ℝ) ≤ (dimW ν : ℝ) / dimW lam := by
    apply (div_le_div_iff₀ hn' hW').2
    simpa [mul_comm] using (show (dimW lam : ℝ) ≤ n * (dimW ν : ℝ) by exact_mod_cast hW.2)
  have w2 : (dimW ν : ℝ) / dimW lam ≤ 1 := (div_le_iff₀ hW').2 (by simpa using (show (dimW ν : ℝ) ≤ dimW lam by exact_mod_cast hW.1))
  have hg := adjacent_metropolis_bounds hn₀ hn hβ.le ⟨ν,hl,hm⟩
  have hg₀ : 0 ≤ DaviesMFHeis.metropolis β (energy μ - energy lam) := (Real.exp_pos _).le.trans hg.1
  have hrate := (theorem_3_5 d n (by omega) (by omega) G (DaviesMFHeis.metropolis β)).2.1 lam μ ν hne hl hm
  unfold chain
  rw [hrate,Complex.ofReal_re]
  constructor
  · calc
      _ = Real.exp (-2*β) * ((n : ℝ) / d) * (1 / d) * (1 / n) := by field_simp
      _ ≤ _ := by gcongr; exact hg.1
  · calc
      _ ≤ 1 * ((n : ℝ) / d) * d * 1 := by gcongr; exact hg.2
      _ = _ := by field_simp
