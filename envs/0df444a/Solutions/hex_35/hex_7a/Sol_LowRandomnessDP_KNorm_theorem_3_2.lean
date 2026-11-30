-- Prove2me | solution 1 for LowRandomnessDP.KNorm.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:58:41.12537+00:00
-- url     : https://prove2.me/submissions/9b722b61-4d9f-4f8b-8aa0-c05c2a95675f

import Theorems.hex_43.hex_f4.Thm_LowRandomnessDP_KNorm_lemma_3_1
import Theorems.hex_6a.hex_23.Thm_ModernConvex_Ellipsoids_lowner_fritz_john
import Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm
open Matrix

namespace LRDP_J32

theorem transport {d : ℕ} (K K' : Set (Vec d)) (e : Vec d ≃ Vec d)
    (hiso : ∀ y y', kNorm K (e y - e y') = kNorm K' (y - y'))
    (P' : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP' : IsMSSP K' P' k ρ)
    (hc : P'.cells.Countable) :
    ∃ P : CellPartition d, IsMSSP K P k ρ ∧ P.cells.Countable := by
  have hback : ∀ c : Set (Vec d), e.symm ⁻¹' (e ⁻¹' c) = c := by
    intro c; ext z; simp
  have hfwd : ∀ c : Set (Vec d), e ⁻¹' (e.symm ⁻¹' c) = c := by
    intro c; ext z; simp
  let P : CellPartition d :=
    { cells := {c | e ⁻¹' c ∈ P'.cells}
      nonempty := by
        intro c hc
        obtain ⟨y, hy⟩ := P'.nonempty _ hc
        exact ⟨e y, hy⟩
      covers_uniquely := by
        intro x
        obtain ⟨c', ⟨hc', hx⟩, huniq⟩ := P'.covers_uniquely (e.symm x)
        refine ⟨e.symm ⁻¹' c', ⟨?_, hx⟩, ?_⟩
        · show e ⁻¹' (e.symm ⁻¹' c') ∈ P'.cells
          rw [hfwd]; exact hc'
        · rintro c₂ ⟨h2, hx2⟩
          have : e ⁻¹' c₂ = c' := huniq _ ⟨h2, by simpa using hx2⟩
          rw [← this, hback]
      representative := fun c => e (P'.representative ⟨e ⁻¹' c.1, c.2⟩)
      representative_mem := fun c => P'.representative_mem ⟨e ⁻¹' c.1, c.2⟩ }
  obtain ⟨hd, hρ, hsc⟩ := hP'
  refine ⟨P, ⟨hd, hρ, fun ℓ h1 h2 => ?_⟩, ?_⟩
  · obtain ⟨hk0, -, hsec1, hcnt⟩ := hsc ℓ h1 h2
    refine ⟨hk0, hρ, ?_, ?_⟩
    · intro c x hx
      have hx' : e.symm x ∈ (⟨e ⁻¹' c.1, c.2⟩ : P'.Cell).val := by
        show e (e.symm x) ∈ c.1; simpa using hx
      have := hsec1 ⟨e ⁻¹' c.1, c.2⟩ (e.symm x) hx'
      have h := hiso (P'.representative ⟨e ⁻¹' c.1, c.2⟩) (e.symm x)
      simp only [Equiv.apply_symm_apply] at h
      show kNorm K (e (P'.representative ⟨e ⁻¹' c.1, c.2⟩) - x) ≤ ρ
      rw [h]; exact this
    · intro v t ht
      let g : P.Cell → P'.Cell := fun c => ⟨e ⁻¹' c.1, c.2⟩
      have ginj : Function.Injective g := by
        intro c₁ c₂ h
        apply Subtype.ext
        have : e ⁻¹' c₁.1 = e ⁻¹' c₂.1 := congrArg Subtype.val h
        rw [← hback c₁.1, ← hback c₂.1, this]
      have := hcnt (e.symm v) (t.map ⟨g, ginj⟩) (by
        intro i hi
        rw [Finset.mem_map] at hi
        obtain ⟨c, hc, rfl⟩ := hi
        obtain ⟨x, hx, hxv⟩ := ht c hc
        refine ⟨e.symm x, ?_, ?_⟩
        · show e (e.symm x) ∈ c.1; simpa using hx
        · have h := hiso (e.symm x) (e.symm v)
          simp only [Equiv.apply_symm_apply] at h
          rw [← h]; exact hxv)
      simpa using this
  · refine (hc.image (fun c' => e.symm ⁻¹' c')).mono ?_
    intro c hc'
    exact ⟨e ⁻¹' c, hc', hback c⟩

theorem body_preimage {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (A : Matrix (Fin d) (Fin d) ℝ) (hu : IsUnit A.det) :
    IsBody {y : Vec d | A *ᵥ y ∈ K} := by
  have hAinv : ∀ z : Vec d, A *ᵥ (A⁻¹ *ᵥ z) = z := by
    intro z; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hinvA : ∀ z : Vec d, A⁻¹ *ᵥ (A *ᵥ z) = z := by
    intro z; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  obtain ⟨hc, hcv, hsym, habs⟩ := hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : {y : Vec d | A *ᵥ y ∈ K} = (fun x => A⁻¹ *ᵥ x) '' K := by
      ext y
      constructor
      · intro hy; exact ⟨A *ᵥ y, hy, hinvA y⟩
      · rintro ⟨x, hx, rfl⟩
        show A *ᵥ (A⁻¹ *ᵥ x) ∈ K
        rw [hAinv]; exact hx
    rw [this]
    exact hc.image (Continuous.matrix_mulVec continuous_const continuous_id)
  · exact hcv.linear_preimage (Matrix.mulVecLin A)
  · intro x
    show A *ᵥ x ∈ K ↔ A *ᵥ (-x) ∈ K
    rw [Matrix.mulVec_neg]; exact hsym _
  · intro x
    obtain ⟨t, ht, z, hz, hx⟩ := habs (A *ᵥ x)
    refine ⟨t, ht, A⁻¹ *ᵥ z, ?_, ?_⟩
    · show A *ᵥ (A⁻¹ *ᵥ z) ∈ K
      rw [hAinv]; exact hz
    · rw [← hinvA x, hx, Matrix.mulVec_smul]

theorem gauge_preimage {d : ℕ} (K : Set (Vec d)) (A : Matrix (Fin d) (Fin d) ℝ) (y : Vec d) :
    kNorm {y : Vec d | A *ᵥ y ∈ K} y = kNorm K (A *ᵥ y) := by
  unfold kNorm
  rw [gauge_def', gauge_def']
  congr 1
  ext r
  simp [Matrix.mulVec_smul]

theorem john_sandwich {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, IsUnit A.det ∧
      euclideanBall d 1 ⊆ {y : Vec d | A *ᵥ y ∈ K} ∧
      {y : Vec d | A *ᵥ y ∈ K} ⊆ euclideanBall d (Real.sqrt d) := by
  obtain ⟨-, -, -, -, -, hmem, -, ⟨cc, hcc, hle⟩, -⟩ := Aux.kNorm_basic K hK
  have hsolid : ModernConvex.Ellipsoids.IsSolid K := by
    refine ⟨hK.1.isClosed, hK.1.isBounded, hK.2.1, ⟨0, ?_⟩⟩
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.2 hcc)) ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    apply (hmem x).2
    have := hle x
    have : cc * ‖x‖ < cc * cc⁻¹ := mul_lt_mul_of_pos_left hx hcc
    rw [mul_inv_cancel₀ hcc.ne'] at this
    linarith [hle x]
  obtain ⟨⟨⟨E, hE, -⟩, hmain⟩, -⟩ := ModernConvex.Ellipsoids.lowner_fritz_john K hsolid
  have hE2 := hE
  obtain ⟨⟨A, c, hdet, rfl⟩, hEK, -⟩ := hE2
  have hcs : ModernConvex.Ellipsoids.IsCentralSymmetric K :=
    ⟨0, fun x hx => by simpa using (hK.2.2.1 x).1 hx⟩
  have hout := (hmain A c hdet hE).2 hcs
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hinj : ∀ y y' : Vec d, A *ᵥ y = A *ᵥ y' → y = y' := by
    intro y y' h
    have := congrArg (fun z => A⁻¹ *ᵥ z) h
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at this
    exact this
  refine ⟨A, hu, ?_, ?_⟩
  · intro y hy
    have hyy : y ⬝ᵥ y ≤ 1 := by
      have h0 : 0 ≤ ∑ j, (y j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have h1 : Real.sqrt (∑ j, (y j) ^ 2) ≤ 1 := hy
      have h2 : ∑ j, (y j) ^ 2 ≤ 1 := by
        have := Real.sq_sqrt h0
        nlinarith [Real.sqrt_nonneg (∑ j, (y j) ^ 2)]
      simpa [dotProduct, sq] using h2
    have hp : A *ᵥ y + c ∈ K := hEK ⟨y, hyy, rfl⟩
    have hm : A *ᵥ (-y) + c ∈ K := hEK ⟨-y, by simpa using hyy, rfl⟩
    have hm' : -(A *ᵥ (-y) + c) ∈ K := (hK.2.2.1 _).1 hm
    have := hK.2.1 hp hm' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    show A *ᵥ y ∈ K
    convert this using 1
    ext i
    simp [Matrix.mulVec_neg]
    ring
  · intro y hy
    have hx : A *ᵥ y ∈ K := hy
    obtain ⟨u, hu1, hxu⟩ := hout hx
    obtain ⟨v, hv1, hxv⟩ := hout ((hK.2.2.1 _).1 hx)
    set w : Vec d := (1 / 2 : ℝ) • (u - v) with hw
    have hAy : A *ᵥ y = A *ᵥ (Real.sqrt d • w) := by
      have h1 := congrFun hxu
      have h2 := congrFun hxv
      ext i
      have a := h1 i
      have b := h2 i
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub, hw, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at a b ⊢
      linear_combination (a - b) / 2
    have hyw : y = Real.sqrt d • w := hinj _ _ hAy
    have hww : ∑ j, (w j) ^ 2 ≤ 1 := by
      have hu' : ∑ j, u j * u j ≤ 1 := by simpa [dotProduct] using hu1
      have hv' : ∑ j, v j * v j ≤ 1 := by simpa [dotProduct] using hv1
      have : ∑ j, (w j) ^ 2 ≤ ∑ j, (u j * u j + v j * v j) / 2 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        nlinarith [sq_nonneg (u j + v j)]
      rw [← Finset.sum_div, Finset.sum_add_distrib] at this
      linarith
    show Real.sqrt (∑ j, (y j) ^ 2) ≤ Real.sqrt d
    apply Real.sqrt_le_sqrt
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : ∑ j, (y j) ^ 2 = d * ∑ j, (w j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hyw, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hd0]
    rw [this]
    nlinarith

end LRDP_J32

open LRDP_J32 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 0 < d → ∀ K : Set (Vec d), IsBody K →
      ∀ ρ : ℝ, 0 < ρ → ∃ (P : CellPartition d) (k : ℕ → ℕ),
        IsMSSP K P k ρ ∧ RateBound C d k ∧ P.cells.Countable := by
  obtain ⟨C, hC, h31⟩ := lemma_3_1
  refine ⟨C, hC, ?_⟩
  intro d hd K hK ρ hρ
  obtain ⟨A, hu, hin, hout⟩ := john_sandwich K hK
  obtain ⟨P', k, hP', hrate, hcount⟩ :=
    h31 d hd {y : Vec d | A *ᵥ y ∈ K} (body_preimage K hK A hu) hin hout ρ hρ
  let e : Vec d ≃ Vec d :=
    { toFun := fun y => A *ᵥ y
      invFun := fun x => A⁻¹ *ᵥ x
      left_inv := fun y => by
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      right_inv := fun x => by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] }
  have hiso : ∀ y y', kNorm K (e y - e y') = kNorm {y : Vec d | A *ᵥ y ∈ K} (y - y') := by
    intro y y'
    rw [gauge_preimage]
    show kNorm K (A *ᵥ y - A *ᵥ y') = _
    rw [Matrix.mulVec_sub]
  obtain ⟨P, hP, hPc⟩ := transport K _ e hiso P' k ρ hP' hcount
  exact ⟨P, k, hP, hrate, hPc⟩
