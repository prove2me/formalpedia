-- Prove2me | solution 1 for LefebvreVariations.minkowski_hlawka_dim_three
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:17:42.740069+00:00
-- url     : https://prove2.me/submissions/e1539a02-4844-4656-9edf-ebd1235346b4

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds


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



open scoped BigOperators ENNReal
open Module MeasureTheory Metric Filter Topology

set_option autoImplicit false

theorem SpherePackingLattice.lattice_density_at_least_of_basis
    (n : ℕ) (hn : 0 < n) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hP : IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ZLattice.covolume (Submodule.span ℤ (Set.range b))) ≤ latticePackingConstant n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let V : ℝ≥0∞ := volume (ball (0 : E) 1)
  let d : ℝ := volume.real (closedBall (0 : E) 1) / ZLattice.covolume L
  let K (c : ℝ) : ℕ := Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ c} ∩ L : Set E)
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have set_eq (r : ℝ) (hr : 0 ≤ r) :
      {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ r ^ n} = closedBall (0 : E) r := by
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hr hn0]
  have one_set : {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ 1} = closedBall (0 : E) 1 := by
    simpa using set_eq 1 zero_le_one
  have hK : Tendsto (fun c : ℝ => (K c : ℝ) / c) atTop (𝓝 d) := by
    have hk := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ)
      (F := fun x : E => ‖x‖ ^ n) (fun _ _ _ _ => Set.mem_univ _)
      (fun x r hr => by
        dsimp [E]
        simp only [finrank_euclideanSpace_fin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow])
      (by rw [one_set]; exact isBounded_closedBall)
      (by rw [one_set]; exact measurableSet_closedBall)
      (by rw [one_set, frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
    simpa only [one_set] using hk
  have hshift : Tendsto (fun R : ℝ => (R - 1) ^ n) atTop atTop :=
    (tendsto_pow_atTop hn0).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hrel : Tendsto (fun R : ℝ => (1 - R⁻¹) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow n
  have hlimit : Tendsto (fun R : ℝ => (K ((R - 1) ^ n) : ℝ) / R ^ n) atTop (𝓝 d) := by
    have hprod := (hK.comp hshift).mul hrel
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have h₁ : R ≠ 0 := by linarith
    have h₂ : R - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    have hh : 1 - R⁻¹ = (R - 1) / R := by field_simp
    rw [hh, div_pow]
    field_simp

  have packing_bound : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
        ≤ volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) / volume (ball (0 : E) R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hr : 0 ≤ R - 1 := by linarith
    have hRpos : 0 < R := by linarith
    have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
    have hfin : (closedBall (0 : E) (R - 1) ∩ L).Finite :=
      ZSpan.setFinite_inter b isBounded_closedBall
    let S := hfin.toFinset
    have hcard : K ((R - 1) ^ n) = S.card := by
      change Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ (R - 1) ^ n} ∩ L : Set E) = S.card
      rw [set_eq _ hr, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hsub : (⋃ x ∈ S, ball x 1) ⊆ (⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hx' := hfin.mem_toFinset.mp hx
      refine ⟨Set.mem_biUnion hx'.2 hyx, ?_⟩
      rw [mem_ball_zero_iff]
      have hxR : ‖x‖ ≤ R - 1 := mem_closedBall_zero_iff.mp hx'.1
      have hxy : ‖y - x‖ < 1 := (dist_eq_norm y x) ▸ (show dist y x < 1 from hyx)
      linarith [norm_le_norm_sub_add y x]
    have hdisj : (S : Set E).PairwiseDisjoint (fun x => ball x 1) := by
      intro x hx y hy hxy
      apply ball_disjoint_ball
      have hx' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)).2
      have hy' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hy)).2
      linarith [hP hx' hy' hxy]
    have hμ : (K ((R - 1) ^ n) : ℝ≥0∞) * V ≤
        volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) := by
      rw [hcard]
      calc
        (S.card : ℝ≥0∞) * V = ∑ x ∈ S, volume (ball x 1) := by
          simp [Measure.addHaar_ball_center volume _ (1 : ℝ), V]
        _ = volume (⋃ x ∈ S, ball x 1) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
        _ ≤ _ := measure_mono hsub
    calc
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
          = ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / volume (ball (0 : E) R) := by
        symm
        rw [Measure.addHaar_ball_of_pos volume _ hRpos, finrank_euclideanSpace_fin]
        change ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / (ENNReal.ofReal (R ^ n) * V) = _
        rw [ENNReal.mul_div_mul_right _ _ hV0 hVfin,
          ENNReal.ofReal_div_of_pos (pow_pos hRpos _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.div_le_div_right hμ _

  have hlim : ENNReal.ofReal d ≤ upperDensity (L : Set E) := by
    unfold upperDensity
    rw [← (ENNReal.tendsto_ofReal hlimit).limsup_eq]
    exact limsup_le_limsup packing_bound
  let G : AddSubgroup E := L.toAddSubgroup
  have hspan : Submodule.span ℝ (G : Set E) = ⊤ := ZSpan.span_top b
  exact hlim.trans (le_iSup_of_le G (le_iSup_of_le hP (le_iSup_of_le hspan le_rfl)))




open Module MeasureTheory Metric
open scoped BigOperators ENNReal InnerProductSpace

set_option autoImplicit false

namespace SpherePackingLattice

private theorem basis_of_rows (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, b i = WithLp.toLp 2 (A i)) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |A.det| := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let W (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i)
  let std := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdet : std.det W = A.det := by
    rw [Basis.det_apply]
    have hMat : std.toMatrix W = A.transpose := by
      ext i j
      simp [Basis.toMatrix_apply, std, W]
    rw [hMat, Matrix.det_transpose]
  have hlin : LinearIndependent ℝ W :=
    ((Basis.is_basis_iff_det std (v := W)).mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr hA)).1
  let b := basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
  have hb : ⇑b = W := by simp [b]
  refine ⟨b, fun i => congrFun hb i, ?_⟩
  let L := Submodule.span ℤ (Set.range b)
  change ZLattice.covolume L = _
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume (b.restrictScalars ℤ) std]
  have h : ((↑) ∘ (b.restrictScalars ℤ) : Fin n → EuclideanSpace ℝ (Fin n)) = W := by
    ext1 i
    simp [Basis.restrictScalars_apply, hb]
  rw [h, hdet, measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
    measureReal_def]
  simp [std, OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped]

private theorem packing_from_rows (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) (hgram : ∀ i j, (∑ k, A i k * A j k) = 2 * (G i j : ℝ))
    (hdiag : ∀ i, G i i = 2) :
    ∃ b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |A.det| := by
  obtain ⟨b, hb, hc⟩ := basis_of_rows n hn A hA
  refine ⟨b, of_even_gram n b G (fun i j => ?_) hdiag, hc⟩
  rw [hb i, hb j, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [dotProduct, Pi.star_apply, star_trivial, mul_comm] using hgram i j

private theorem cubic_density : ENNReal.ofReal (Real.pi / 6) ≤ latticePackingConstant 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let G : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, 0; 0, 2, 0; 0, 0, 2]
  have hdet : A.det = 8 := by norm_num [A, Matrix.det_smul]
  obtain ⟨b, hP, hcov⟩ := packing_from_rows 3 (by decide) A G (by rw [hdet]; norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, G, Fin.sum_univ_succ, Matrix.one_apply, Matrix.smul_apply])
    (by intro i; fin_cases i <;> decide +kernel)
  have hvol : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
    have hg : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
      rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hs : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
    norm_num only [Nat.cast_ofNat]
    rw [hg, hs]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp [show Real.sqrt Real.pi ≠ 0 by positivity]
  have h := lattice_density_at_least_of_basis 3 (by decide) b hP
  rw [hcov, hdet, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num), hvol] at h
  convert h using 2
  ring

private theorem zeta_two_shift : (∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  simpa using h

theorem minkowski_three :
    ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 3) / (2 : ℝ) ^ (3 - 1)) ≤
      latticePackingConstant 3 := by
  have hs (p : ℕ) (hp : 1 < p) : Summable (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ p) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
  have hcomp : (∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 3) ≤ (∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2) := by
    apply Summable.tsum_le_tsum _ (hs 3 (by decide)) (hs 2 (by decide))
    intro n
    apply one_div_le_one_div_of_le (by positivity)
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact pow_le_pow_right₀ hn (by decide)
  apply le_trans _ cubic_density
  apply ENNReal.ofReal_le_ofReal
  rw [zeta_two_shift] at hcomp
  rw [show (2 : ℝ) ^ (3 - 1 : ℕ) = 4 by norm_num]
  nlinarith only [hcomp, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_four.le)]

end SpherePackingLattice


theorem solution : ENNReal.ofReal ((∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 3) / (2 : ℝ) ^ (3 - 1)) ≤
      latticePackingConstant 3 := SpherePackingLattice.minkowski_three