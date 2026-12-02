-- Prove2me | solution 2 for BookProof.FockWeightedSchur.dGammaOp_coreRelBound_w
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:54.811001+00:00
-- url     : https://prove2.me/submissions/53740897-cfe0-421c-a206-feb9a7c25570

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.dGammaOp_coreRelBound_w
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Theorems.hex_bb.hex_f9.Thm_BookProof_FockWeightedSchur_wrow_le
import Theorems.hex_de.hex_62.Thm_BookProof_FockWeightedSchur_wcol_le
import Theorems.hex_90.hex_c7.Thm_BookProof_FockWeightedSchur_ndeg_le_wdeg
import Theorems.hex_fa.hex_0f.Thm_BookProof_FockWeightedSchur_wdeg_nonneg
import Theorems.hex_84.hex_08.Thm_BookProof_FockWeightedSchur_diagMax_wSym_eq
import Theorems.hex_1a.hex_54.Thm_BookProof_FockWeightedSchur_normSq_toLp_wgt
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FockWeightedSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}
private theorem more_weighted_sector {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (L : Finset ℕ) (col : ℕ → ℕ → ℂ)
    (w : ℕ → ℝ) (K n S : ℝ) (a b : ℕ → F) (v : F)
    (hw : ∀ k, 0 < w k) (hK : 0 ≤ K) (hn : 0 ≤ n) (hS : 0 ≤ S)
    (hexp : (inner ℂ v v : ℂ) =
      ∑ k ∈ L, ∑ j ∈ L, (starRingEnd ℂ) (col k j) * inner ℂ (a k) (b j))
    (hschur : ∑ k ∈ L, ∑ j ∈ L,
      (‖col k j‖ / w k) * ((w k * ‖a k‖) * ‖b j‖) ≤
      K * (Real.sqrt (∑ k ∈ L, (w k * ‖a k‖) ^ 2) *
        Real.sqrt (∑ j ∈ L, ‖b j‖ ^ 2)))
    (hsu : ∑ k ∈ L, (w k * ‖a k‖) ^ 2 = S)
    (hsv : ∑ j ∈ L, ‖b j‖ ^ 2 = n * ‖v‖ ^ 2) :
    ‖v‖ ^ 2 ≤ K ^ 2 * (n * S) := by
  have hbound : ‖v‖ ^ 2 ≤ ∑ k ∈ L, ∑ j ∈ L,
      ‖col k j‖ * (‖a k‖ * ‖b j‖) := by
    have h0 : ((‖v‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ L, ∑ j ∈ L, (starRingEnd ℂ) (col k j) * inner ℂ (a k) (b j) := by
      rw [← hexp, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h1 : ‖v‖ ^ 2 = ‖(∑ k ∈ L, ∑ j ∈ L,
        (starRingEnd ℂ) (col k j) * inner ℂ (a k) (b j) : ℂ)‖ := by
      rw [← h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [h1]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  have hchange : (∑ k ∈ L, ∑ j ∈ L, ‖col k j‖ * (‖a k‖ * ‖b j‖)) =
      ∑ k ∈ L, ∑ j ∈ L, (‖col k j‖ / w k) * ((w k * ‖a k‖) * ‖b j‖) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [ne_of_gt (hw k)]
  rw [hchange] at hbound
  have hsqrtv : Real.sqrt (n * ‖v‖ ^ 2) = Real.sqrt n * ‖v‖ := by
    rw [Real.sqrt_mul hn, Real.sqrt_sq (norm_nonneg _)]
  rw [hsu, hsv, hsqrtv] at hschur
  let C : ℝ := K * (Real.sqrt S * Real.sqrt n)
  have hC : 0 ≤ C := mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg S) (Real.sqrt_nonneg n))
  have hkey : ‖v‖ ^ 2 ≤ C * ‖v‖ := by
    calc
      ‖v‖ ^ 2 ≤ K * (Real.sqrt S * (Real.sqrt n * ‖v‖)) := hbound.trans hschur
      _ = C * ‖v‖ := by dsimp [C]; ring
  have hv : ‖v‖ ≤ C := by
    nlinarith [norm_nonneg v]
  calc
    ‖v‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg v]
    _ = K ^ 2 * (n * S) := by
      dsimp [C]
      rw [mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hn]
      ring

private theorem more_sum_wsq_normSq_annA {u : FockAlg} {L : Finset ℕ} (hL : modes u ⊆ L) :
    ∑ k ∈ L, w k ^ 2 * ‖toLp (annA k u)‖ ^ 2 = ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2 := by
  classical
  simp_rw [normSq_annA, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsub : α.support ⊆ L := fun k hk =>
    hL (support_subset_modes hα hk)
  rw [← Finset.sum_mul]
  congr 1
  exact (Finsupp.sum_of_support_subset α hsub (fun k n => w k ^ 2 * (n : ℝ))
    (by simp)).symm

private theorem more_normSq_dGamma_le_of_sector (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hrow : WRowBound w col K) (hcolg : WColBound w col K) (hK0 : 0 ≤ K)
    {n : ℕ} {u : FockAlg} (hu : InSector n u) :
    ‖toLp (dGamma col u)‖ ^ 2 ≤ K ^ 2 * ((n : ℝ) * ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2) := by
  classical
  let v : FockAlg := dGamma col u
  let L : Finset ℕ := closureModes col u v
  let S : ℝ := ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2
  have hwpos (k : ℕ) : 0 < w k := lt_of_lt_of_le zero_lt_one (hw k)
  have hexp : (inner ℂ (toLp v) (toLp v) : ℂ) =
      ∑ k ∈ L, ∑ j ∈ L, (starRingEnd ℂ) ((col k) j) *
        inner ℂ (toLp (annA k u)) (toLp (annA j v)) :=
    inner_dGamma_left col u v (modes_left_subset_closure col u v)
      (col_support_subset_closure col u v)
  have hschur := schur_test (L := L) (m := fun k j => ‖(col k) j‖ / w k)
    (x := fun k => w k * ‖toLp (annA k u)‖)
    (y := fun j => ‖toLp (annA j v)‖) (K := K)
    (fun k j => div_nonneg (norm_nonneg _) (le_of_lt (hwpos k)))
    (fun k => mul_nonneg (le_of_lt (hwpos k)) (norm_nonneg _))
    (fun j => norm_nonneg _) hK0
    (fun k => BookProof.FockWeightedSchur.wrow_le hw hrow k L)
    (fun j => BookProof.FockWeightedSchur.wcol_le hw hherm hcolg j L)
  have hsu : ∑ k ∈ L, (w k * ‖toLp (annA k u)‖) ^ 2 = S := by
    simpa only [mul_pow, S] using
      (more_sum_wsq_normSq_annA (w := w) (modes_left_subset_closure col u v))
  have hsv : ∑ j ∈ L, ‖toLp (annA j v)‖ ^ 2 = (n : ℝ) * ‖toLp v‖ ^ 2 :=
    sum_normSq_annA_of_sector (dGamma_inSector col hu) (modes_right_subset_closure col u v)
  have hS : 0 ≤ S := by
    rw [← hsu]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  exact more_weighted_sector L (fun k j => (col k) j) w K (n : ℝ) S
    (fun k => toLp (annA k u)) (fun j => toLp (annA j v)) (toLp v)
    hwpos hK0 (Nat.cast_nonneg n) hS hexp hschur hsu hsv

private theorem more_sector_weight_sum {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (weight : ι → ℝ) (u : ι →₀ ℂ) :
    (∑ n ∈ u.support.image deg, (n : ℝ) *
      ∑ a ∈ (u.filter fun a => deg a = n).support,
        weight a * ‖(u.filter fun a => deg a = n) a‖ ^ 2) =
      ∑ a ∈ u.support, (deg a : ℝ) * weight a * ‖u a‖ ^ 2 := by
  classical
  have hpart (n : ℕ) :
      (∑ a ∈ (u.filter fun a => deg a = n).support,
        weight a * ‖(u.filter fun a => deg a = n) a‖ ^ 2) =
      ∑ a ∈ u.support.filter (fun a => deg a = n), weight a * ‖u a‖ ^ 2 := by
    rw [Finsupp.support_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.mp ha).2]
  calc
    (∑ n ∈ u.support.image deg, (n : ℝ) *
        ∑ a ∈ (u.filter fun a => deg a = n).support,
          weight a * ‖(u.filter fun a => deg a = n) a‖ ^ 2) =
      ∑ n ∈ u.support.image deg, ∑ a ∈ u.support.filter (fun a => deg a = n),
        (deg a : ℝ) * weight a * ‖u a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hpart n, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
          exact (mul_assoc _ _ _).symm
    _ = ∑ a ∈ u.support, (deg a : ℝ) * weight a * ‖u a‖ ^ 2 :=
      Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem deg ha) _

private theorem more_weight_bound (n : ℕ) (w : ℝ) (h : (n : ℝ) ≤ w) (hw : 0 ≤ w) :
    (n : ℝ) * w ≤ (w + 1) ^ 2 := by
  calc
    (n : ℝ) * w ≤ w * w := mul_le_mul_of_nonneg_right h hw
    _ ≤ (w + 1) ^ 2 := by nlinarith

private theorem more_norm_from_square (x y K : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hsq : x ^ 2 ≤ K ^ 2 * y ^ 2) : x ≤ K * y := by
  have hR : 0 ≤ K * y := mul_nonneg hK hy
  have hsq' : x ^ 2 ≤ (K * y) ^ 2 := by simpa only [mul_pow] using hsq
  nlinarith

private theorem more_normSq_dGamma_le_w (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hrow : WRowBound w col K) (hcolg : WColBound w col K) (hK0 : 0 ≤ K) (u : FockAlg) :
    ‖toLp (dGamma col u)‖ ^ 2 ≤ K ^ 2 * ∑ α ∈ u.support, wSym w α ^ 2 * ‖u α‖ ^ 2 := by
  classical
  let D : Finset ℕ := u.support.image ndeg
  have hsplit : dGamma col u = ∑ n ∈ D, dGamma col (sectorPart n u) := by
    conv_lhs => rw [← sum_sectorPart u]
    rw [map_sum]
  have hsec : ∀ n ∈ D, InSector n (dGamma col (sectorPart n u)) := fun n _ =>
    dGamma_inSector col (sectorPart_inSector n u)
  rw [hsplit, normSq_sum_of_sectors _ hsec]
  have hterm : ∀ n ∈ D, ‖toLp (dGamma col (sectorPart n u))‖ ^ 2 ≤
      K ^ 2 * ((n : ℝ) * ∑ α ∈ (sectorPart n u).support,
        wdeg w α * ‖sectorPart n u α‖ ^ 2) := by
    intro n hn
    exact more_normSq_dGamma_le_of_sector hw hherm hrow hcolg hK0 (sectorPart_inSector n u)
  have hsum : (∑ n ∈ D, (n : ℝ) * ∑ α ∈ (sectorPart n u).support,
      wdeg w α * ‖sectorPart n u α‖ ^ 2) =
      ∑ α ∈ u.support, (ndeg α : ℝ) * wdeg w α * ‖u α‖ ^ 2 := by
    simpa only [sectorPart, D] using (more_sector_weight_sum ndeg (wdeg w) u)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, hsum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  refine Finset.sum_le_sum fun α hα => ?_
  have hweight : (ndeg α : ℝ) * wdeg w α ≤ wSym w α ^ 2 := by
    exact more_weight_bound (ndeg α) (wdeg w α)
      (BookProof.FockWeightedSchur.ndeg_le_wdeg hw α)
      (BookProof.FockWeightedSchur.wdeg_nonneg (w := w) α)
  exact mul_le_mul_of_nonneg_right hweight (sq_nonneg ‖u α‖)

theorem solution (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hrow : WRowBound w col K) (hcolg : WColBound w col K) (hK0 : 0 ≤ K) :
    CoreRelBound (wSym w) (dGammaOp col) K := by
  classical
  intro x
  let u : FockAlg := fockEquiv.symm x
  have h1 : (dGammaOp col x : Fock) = toLp (dGamma col u) := coe_dGammaOp col x
  have h2 : (diagMax (wSym w) (inclC (wSym w) x) : Fock) = toLp (wgt w u) :=
    BookProof.FockWeightedSchur.diagMax_wSym_eq (w := w) x
  have hbound := more_normSq_dGamma_le_w hw hherm hrow hcolg hK0 u
  rw [← BookProof.FockWeightedSchur.normSq_toLp_wgt (w := w) u] at hbound
  rw [h1, h2]
  exact more_norm_from_square ‖toLp (dGamma col u)‖ ‖toLp (wgt w u)‖ K
    (norm_nonneg _) (norm_nonneg _) hK0 hbound
