-- Prove2me | solution 1 for LefebvreVariations.sphere_packing_constant_dim6_lower
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:00:41.038992+00:00
-- url     : https://prove2.me/submissions/c3b10783-8d2a-464b-a9de-7bf063aaff22

import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Theorems.hex_1d.hex_08.Thm_SpherePackingLattice_density_at_least_of_basis


open scoped InnerProductSpace

set_option autoImplicit false

namespace SpherePackingLattice

/-- A basis whose Gram matrix is twice an integral matrix with diagonal entries two
    generates a unit-ball packing. -/
theorem of_even_gram (n : ℕ)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (G : Fin n → Fin n → ℤ)
    (hG : ∀ i j, ⟪b i, b j⟫_ℝ = 2 * (G i j : ℝ))
    (hdiag : ∀ i, G i i = 2) :
    IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  have generator_inner (v : E) (hv : v ∈ L) (j : Fin n) :
      ∃ k : ℤ, ⟪v, b j⟫_ℝ = 2 * (k : ℝ) := by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨G i j, hG i j⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      refine ⟨a + c, ?_⟩
      rw [inner_add_left, ha, hc]
      push_cast
      ring
    | smul a x _ hx =>
      obtain ⟨k, hk⟩ := hx
      refine ⟨a * k, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hk]
      push_cast
      ring
  have lattice_inner (u v : E) (hu : u ∈ L) (hv : v ∈ L) :
      ∃ k : ℤ, ⟪u, v⟫_ℝ = 2 * (k : ℝ) := by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j, rfl⟩ := h
      exact generator_inner u hu j
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      refine ⟨a + c, ?_⟩
      rw [inner_add_right, ha, hc]
      push_cast
      ring
    | smul a x _ hx =>
      obtain ⟨k, hk⟩ := hx
      refine ⟨a * k, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hk]
      push_cast
      ring
  have self_inner (v : E) (hv : v ∈ L) :
      ∃ k : ℤ, ⟪v, v⟫_ℝ = 4 * (k : ℝ) := by
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨1, by rw [hG i i, hdiag i]; norm_num⟩
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨c, hc⟩ := ihy
      obtain ⟨t, ht⟩ := lattice_inner x y hx hy
      refine ⟨a + c + t, ?_⟩
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm x y, ha, hc, ht]
      push_cast
      ring
    | smul a x _ hx =>
      obtain ⟨k, hk⟩ := hx
      refine ⟨a ^ 2 * k, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, hk]
      push_cast
      ring
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := self_inner (x - y) (sub_mem hx hy)
  have hnonzero : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hkR : (0 : ℝ) < (k : ℝ) := by
    rw [real_inner_self_eq_norm_sq] at hk
    nlinarith only [hk, sq_pos_of_ne_zero hnonzero]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have hkI : (0 : ℤ) < k := by exact_mod_cast hkR
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [real_inner_self_eq_norm_sq] at hk
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

end SpherePackingLattice



open Module MeasureTheory
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

namespace SpherePackingLattice

/-- Add a row of minus halves to a basis of type D, with one new coordinate of size t.
    This gives the bases used for E₆ and E₇. -/
theorem exceptional_basis (k : ℕ) (D : Matrix (Fin k) (Fin k) ℤ) (t : ℝ)
    (ht : 0 < t) (hdet : D.det = 2)
    (hdiag : ∀ i, ∑ j, D i j ^ 2 = 2)
    (hrow : ∀ i, Even (∑ j, D i j))
    (htop : (k : ℝ) / 4 + t ^ 2 = 2) :
    ∃ b : Basis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))),
      IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin (k + 1)))) ∧
        ZLattice.covolume (Submodule.span ℤ (Set.range b)) =
          Real.sqrt 2 ^ (k + 1) * (2 * t) := by
  classical
  choose s hs using hrow
  let I := Fin k ⊕ Fin 1
  let e : I ≃ Fin (k + 1) := finSumFinEquiv
  let A : Matrix I I ℝ :=
    Matrix.fromBlocks (D.map (Int.cast : ℤ → ℝ)) 0
      (Matrix.of fun _ _ => -1 / 2) (Matrix.of fun _ _ => t)
  let G (i j : I) : ℤ := match i, j with
    | .inl a, .inl b => ∑ u, D a u * D b u
    | .inl a, .inr _ => -s a
    | .inr _, .inl b => -s b
    | .inr _, .inr _ => 2
  have hGA (i j : I) : ∑ u : I, A i u * A j u = (G i j : ℝ) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [A, G, I, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Int.cast_sum]
      | inr j =>
        have hh : (∑ u, (D i u : ℝ)) = (s i : ℝ) + (s i : ℝ) := by exact_mod_cast hs i
        simp only [A, G, I, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Int.cast_neg]
        rw [← Finset.sum_mul, hh]
        ring
    | inr i =>
      cases j with
      | inl j =>
        have hh : (∑ u, (D j u : ℝ)) = (s j : ℝ) + (s j : ℝ) := by exact_mod_cast hs j
        simp only [A, G, I, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, Int.cast_neg]
        rw [← Finset.mul_sum, hh]
        ring
      | inr j =>
        change (∑ u : Fin k ⊕ Fin 1, A (.inr i) u * A (.inr j) u) = 2
        simp only [A, I, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_one, one_mul]
        nlinarith only [htop]
  have hGdiag (i : I) : G i i = 2 := by
    cases i with
    | inl i => simpa only [G, pow_two] using hdiag i
    | inr i => rfl
  let W (i : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (fun u => Real.sqrt 2 * A (e.symm i) (e.symm u))
  have hWgram (i j : Fin (k + 1)) : ⟪W i, W j⟫_ℝ = 2 * (G (e.symm i) (e.symm j) : ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, W, star_trivial, Pi.star_apply]
    have hsum :
        (∑ u : Fin (k + 1), A (e.symm i) (e.symm u) * A (e.symm j) (e.symm u)) =
          ∑ u : I, A (e.symm i) u * A (e.symm j) u :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    calc
      _ = 2 * ∑ u : Fin (k + 1), A (e.symm i) (e.symm u) * A (e.symm j) (e.symm u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        have ht2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc _ = (Real.sqrt 2) ^ 2 * (A (e.symm i) (e.symm u) * A (e.symm j) (e.symm u)) := by ring
             _ = _ := by rw [ht2]
      _ = _ := by rw [hsum, hGA]
  have hA : A.det = 2 * t := by
    dsimp [A]
    rw [Matrix.det_fromBlocks_zero₁₂, ← Int.cast_det, hdet, Matrix.det_fin_one]
    norm_num
  have hWdet : (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis.det W =
      Real.sqrt 2 ^ (k + 1) * (2 * t) := by
    rw [Basis.det_apply]
    have hMat : (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis.toMatrix W =
        (Real.sqrt 2 • Matrix.reindex e e A).transpose := by
      ext i j
      simp [Basis.toMatrix_apply, W, Matrix.reindex_apply]
    rw [hMat, Matrix.det_transpose, Matrix.det_smul, Matrix.det_reindex_self, hA, Fintype.card_fin]
  have hdetPos : 0 < Real.sqrt 2 ^ (k + 1) * (2 * t) :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) (mul_pos (by norm_num) ht)
  have hlin : LinearIndependent ℝ W :=
    ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis (v := W)).mpr
      (by rw [hWdet]; exact isUnit_iff_ne_zero.mpr hdetPos.ne')).1
  let b := basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
  have hb : ⇑b = W := by simp [b]
  refine ⟨b, ?_, ?_⟩
  · apply of_even_gram (k + 1) b (fun i j => G (e.symm i) (e.symm j)) _ (fun i => hGdiag _)
    intro i j
    rw [hb]
    exact hWgram i j
  · let L := Submodule.span ℤ (Set.range b)
    change ZLattice.covolume L = _
    rw [ZLattice.covolume_eq_det_mul_measureReal L volume (b.restrictScalars ℤ)
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis]
    have h : ((↑) ∘ (b.restrictScalars ℤ) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) = W := by
      ext1 i
      simp [Basis.restrictScalars_apply, hb]
    rw [h, hWdet, abs_of_pos hdetPos,
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).volume_parallelepiped]
    simp

end SpherePackingLattice



open scoped BigOperators ENNReal
open Module MeasureTheory Metric

set_option autoImplicit false

namespace SpherePackingLattice

private def d5Rows : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, 0, 0, 0;
     0, 1, -1, 0, 0;
     0, 0, 1, -1, 0;
     0, 0, 0, 1, -1;
     0, 0, 0, 1, 1]

private theorem e6_basis :
    ∃ b : Basis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)),
      IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 6))) ∧
        ZLattice.covolume (Submodule.span ℤ (Set.range b)) = 8 * Real.sqrt 3 := by
  have ht : 0 < Real.sqrt 3 / 2 := by positivity
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨b, hP, hvol⟩ := exceptional_basis 5 d5Rows (Real.sqrt 3 / 2) ht
    (by decide +kernel)
    (by intro i; fin_cases i <;> decide +kernel)
    (by intro i; fin_cases i <;> norm_num [d5Rows, Fin.sum_univ_succ])
    (by norm_num only [Nat.cast_ofNat]; nlinarith only [hsq])
  refine ⟨b, hP, hvol.trans ?_⟩
  rw [show 5 + 1 = 2 * 3 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
  ring

private theorem ball_volume_six :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) = Real.pi ^ 3 / 6 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hg : Real.Gamma 4 = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  have hs : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  norm_num only [Nat.cast_ofNat]
  rw [hg, hs]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem e6_lower_bound :
    ENNReal.ofReal (Real.pi ^ 3 / (48 * Real.sqrt 3)) ≤ spherePackingConstant 6 := by
  obtain ⟨b, hP, hvol⟩ := e6_basis
  have h := SpherePackingLattice.density_at_least_of_basis 6 (by decide) b hP
  rw [ball_volume_six, hvol] at h
  convert h using 2
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  field_simp <;> norm_num

end SpherePackingLattice


theorem solution : ENNReal.ofReal (Real.pi ^ 3 / (48 * Real.sqrt 3)) ≤ spherePackingConstant 6 := SpherePackingLattice.e6_lower_bound