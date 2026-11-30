-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.Sm_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:33:34.411263+00:00
-- url     : https://prove2.me/submissions/632cde56-4398-4945-8960-301910145aed

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_b4.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopCut
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open scoped ComplexOrder

theorem aux_gram_mul {n : ℕ} (Z u : Matrix (Fin n) (Fin n) ℂ) : CutEXMT.gram (Z * u) = uᴴ * CutEXMT.gram Z * u := by
  unfold CutEXMT.gram
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem aux_blk_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    blkJ (CutEXMT.gram Z) j = (Matrix.of fun a (b : Fin j) => Z a (Fin.castLE j.isLt.le b))ᴴ *
      Matrix.of fun a (b : Fin j) => Z a (Fin.castLE j.isLt.le b) := by
  ext a b
  simp [blkJ, CutEXMT.gram, Matrix.mul_apply, conjTranspose_apply]

theorem aux_blk_det {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (j : Fin n) : (blkJ (CutEXMT.gram Z) j).det ≠ 0 := by
  have hu : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr hZ)
  have h1 : (CutEXMT.gram Z).PosDef := by
    unfold CutEXMT.gram
    exact Matrix.PosDef.conjTranspose_mul_self Z (Matrix.mulVec_injective_of_isUnit hu)
  have h2 : (blkJ (CutEXMT.gram Z) j).PosDef := by
    have : blkJ (CutEXMT.gram Z) j = (CutEXMT.gram Z).submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le) := rfl
    rw [this]
    exact h1.submatrix (Fin.castLE_injective _)
  exact ne_of_gt h2.det_pos

theorem aux_sum_lt {n : ℕ} (j : Fin n) (f : Fin n → ℂ) (h0 : ∀ i : Fin n, j.val < i.val → f i = 0) :
    ∑ i, f i = (∑ a : Fin j.val, f (Fin.castLE j.isLt.le a)) + f j := by
  have h1 : ∑ i, f i = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), f i + f j := by
    have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < j.val), f i = f j := by
      apply Finset.sum_eq_single j
      · intro b hb hbj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        apply h0
        have : b.val ≠ j.val := fun h => hbj (Fin.ext h)
        omega
      · intro h; exact absurd (by simp) h
    rw [← this, Finset.sum_filter_add_sum_filter_not]
  rw [h1]
  congr 1
  symm
  refine Finset.sum_bij (fun a _ => Fin.castLE j.isLt.le a) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact a.isLt
  · intro a _ b _ h; exact Fin.castLE_injective _ h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a _; rfl

theorem aux_Wm_UT {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Wm Z ∈ Formalism.FourierDecayAlt.C2.UTset n := by
  constructor
  · intro i j h
    have h1 : ¬ i.val < j.val := by
      have : j.val < i.val := h
      omega
    have h2 : i ≠ j := fun e => by subst e; exact lt_irrefl _ h
    simp only [Wm, Matrix.of_apply, dif_neg h1, if_neg h2]
  · intro i
    simp [Wm]

theorem aux_Wm_spec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (l j : Fin n) (hlj : l.val < j.val) :
    (CutEXMT.gram Z * Wm Z) l j = 0 := by
  rw [Matrix.mul_apply, aux_sum_lt j]
  · have hd : IsUnit (blkJ (CutEXMT.gram Z) j).det := isUnit_iff_ne_zero.mpr (aux_blk_det hZ j)
    have e1 : ∀ a : Fin j.val, Wm Z (Fin.castLE j.isLt.le a) j = -(((blkJ (CutEXMT.gram Z) j)⁻¹ *ᵥ colJ (CutEXMT.gram Z) j) a) := by
      intro a
      have : (Fin.castLE j.isLt.le a).val < j.val := a.isLt
      simp only [Wm, Matrix.of_apply, dif_pos this]
      rfl
    have e2 : Wm Z j j = 1 := (aux_Wm_UT Z).2 j
    simp only [e1, e2, mul_neg, mul_one, Finset.sum_neg_distrib]
    have e3 : ∑ a : Fin j.val, CutEXMT.gram Z l (Fin.castLE j.isLt.le a) * ((blkJ (CutEXMT.gram Z) j)⁻¹ *ᵥ colJ (CutEXMT.gram Z) j) a
        = (blkJ (CutEXMT.gram Z) j *ᵥ ((blkJ (CutEXMT.gram Z) j)⁻¹ *ᵥ colJ (CutEXMT.gram Z) j)) ⟨l.val, hlj⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1
    rw [e3, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    have : colJ (CutEXMT.gram Z) j ⟨l.val, hlj⟩ = CutEXMT.gram Z l j := rfl
    rw [this]; ring
  · intro i hi
    rw [(aux_Wm_UT Z).1 i j hi, mul_zero]

theorem aux_Wm_unique {n : ℕ} {Z V : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (hV : V ∈ Formalism.FourierDecayAlt.C2.UTset n)
    (hlow : ∀ l j : Fin n, l.val < j.val → (CutEXMT.gram Z * V) l j = 0) : V = Wm Z := by
  ext i j
  by_cases h : i.val < j.val
  · have key : ∀ M : Matrix (Fin n) (Fin n) ℂ, M ∈ Formalism.FourierDecayAlt.C2.UTset n → (∀ l : Fin n, l.val < j.val → (CutEXMT.gram Z * M) l j = 0) →
        blkJ (CutEXMT.gram Z) j *ᵥ (fun a => M (Fin.castLE j.isLt.le a) j) = -colJ (CutEXMT.gram Z) j := by
      intro M hM hz
      funext b
      have hb : (Fin.castLE j.isLt.le b).val < j.val := b.isLt
      have := hz _ hb
      rw [Matrix.mul_apply, aux_sum_lt j _ (fun i hi => by rw [hM.1 i j hi, mul_zero]), hM.2 j, mul_one] at this
      have e : (blkJ (CutEXMT.gram Z) j *ᵥ fun a => M (Fin.castLE j.isLt.le a) j) b
          = ∑ a : Fin j.val, CutEXMT.gram Z (Fin.castLE j.isLt.le b) (Fin.castLE j.isLt.le a) * M (Fin.castLE j.isLt.le a) j := rfl
      rw [e]
      show _ = -(CutEXMT.gram Z (Fin.castLE j.isLt.le b) j)
      exact eq_neg_of_add_eq_zero_left this
    have k1 := key V hV (fun l hl => hlow l j hl)
    have k2 := key (Wm Z) (aux_Wm_UT Z) (fun l hl => aux_Wm_spec hZ l j hl)
    have hu : IsUnit (blkJ (CutEXMT.gram Z) j) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (aux_blk_det hZ j))
    have := Matrix.mulVec_injective_of_isUnit hu (k1.trans k2.symm)
    have := congrFun this ⟨i.val, h⟩
    exact this
  · rcases lt_or_eq_of_le (not_lt.mp h) with h' | h'
    · rw [hV.1 i j h', (aux_Wm_UT Z).1 i j h']
    · have : j = i := Fin.ext h'
      subst this
      rw [hV.2, (aux_Wm_UT Z).2]

theorem aux_UT_bt {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset n) : u.BlockTriangular id :=
  fun i j h => hu.1 i j h

theorem aux_UT_det {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset n) : u.det = 1 := by
  rw [Matrix.det_of_upperTriangular (aux_UT_bt hu)]
  exact Finset.prod_eq_one (fun i _ => hu.2 i)

theorem aux_UT_mul {n : ℕ} {u v : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset n) (hv : v ∈ Formalism.FourierDecayAlt.C2.UTset n) : u * v ∈ Formalism.FourierDecayAlt.C2.UTset n := by
  constructor
  · intro i j h
    exact (aux_UT_bt hu).mul (aux_UT_bt hv) h
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu.2, hv.2, mul_one]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h | h
      · rw [hu.1 i b h, zero_mul]
      · rw [hv.1 b i h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem aux_UT_inv {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ} (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset n) : u⁻¹ ∈ Formalism.FourierDecayAlt.C2.UTset n := by
  have hd : IsUnit u.det := by rw [aux_UT_det hu]; exact isUnit_one
  have : Invertible u := Matrix.invertibleOfIsUnitDet u hd
  have hbt : (u⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular (aux_UT_bt hu)
  refine ⟨fun i j h => hbt h, fun i => ?_⟩
  have h1 : (u⁻¹ * u) i i = 1 := by rw [Matrix.nonsing_inv_mul u hd, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hu.2, mul_one] at h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · rw [hbt (show id b < id i from h), zero_mul]
    · rw [hu.1 b i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem aux_Wm_mul {n : ℕ} {Z u : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (hu : u ∈ Formalism.FourierDecayAlt.C2.UTset n) :
    Wm (Z * u) = u⁻¹ * Wm Z := by
  have hd : IsUnit u.det := by rw [aux_UT_det hu]; exact isUnit_one
  have hZu : (Z * u).det ≠ 0 := by rw [Matrix.det_mul, aux_UT_det hu, mul_one]; exact hZ
  symm
  refine aux_Wm_unique hZu (aux_UT_mul (aux_UT_inv hu) (aux_Wm_UT Z)) (fun l j hlj => ?_)
  have e : CutEXMT.gram (Z * u) * (u⁻¹ * Wm Z) = uᴴ * (CutEXMT.gram Z * Wm Z) := by
    rw [aux_gram_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u u⁻¹, Matrix.mul_nonsing_inv u hd, Matrix.one_mul]
  rw [e, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  by_cases hb : b.val ≤ l.val
  · have : b.val < j.val := lt_of_le_of_lt hb hlj
    rw [aux_Wm_spec hZ b j this, mul_zero]
  · have : l < b := not_le.mp hb
    rw [conjTranspose_apply, hu.1 b l this, star_zero, zero_mul]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
theorem _root_.solution {Z u : Matrix (Fin n) (Fin n) ℂ} (hZ : Z.det ≠ 0) (hu : u ∈ C2.UTset n) :
    Sm (Z * u) = Sm Z * u  := by
  unfold Sm
  rw [aux_Wm_mul hZ hu, Matrix.adjugate_mul_distrib]
  congr 1
  have hd : u.det = 1 := aux_UT_det hu
  have hd' : IsUnit u.det := by rw [hd]; exact isUnit_one
  have hi : (u⁻¹).det = 1 := by
    rw [Matrix.det_nonsing_inv, hd]; simp
  have h1 : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u hd'
  have h2 : (u⁻¹).adjugate * u⁻¹ = 1 := by rw [Matrix.adjugate_mul, hi, one_smul]
  calc (u⁻¹).adjugate = (u⁻¹).adjugate * (u⁻¹ * u) := by rw [h1, Matrix.mul_one]
    _ = u := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

