-- Prove2me | solution 1 for Auto.corollary_2_3_capFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:44.561377+00:00
-- url     : https://prove2.me/submissions/cd1ee0d2-bbef-477c-8f36-302f2919f481

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_bc.hex_6b.Thm_Auto_orderedSuperorthogonal_of_coneSector
public import Theorems.hex_ec.hex_48.Thm_Auto_extraCancellation_of_capSector
public import Theorems.hex_c9.hex_ec.Thm_Auto_capSector_subset_coneSector
public import Theorems.hex_65.hex_d5.Thm_Auto_corollary_2_3


set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
namespace Auto
theorem _root_.solution {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hmono : ∀ m n : Fin M, m < n → 11 * w ≤ c n - c m)
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n))) :
    ∫ x, bigV (fun n x ↦ f n x) x ^ 2 ∂(MeasureTheory.volume :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
      ≤ 4 * pow4S MeasureTheory.volume (fun n x ↦ f n x) := by
  -- the ordered superorthogonality hypothesis (1.2), through Lemma 3.1
  have hcone : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ coneSector 1 w (capInterval w (c n)) :=
    fun n ↦ (hsupp n).trans (capSector_subset_coneSector _)
  have hgap : ∀ m n : Fin M, m < n →
      ∀ s ∈ capInterval w (c m), ∀ t ∈ capInterval w (c n), 2 * w ≤ t - s := by
    rintro m n hmn s ⟨hs1, hs2⟩ t ⟨ht1, ht2⟩
    have := hmono m n hmn
    linarith
  have h12 := orderedSuperorthogonal_of_coneSector (by norm_num : (0:ℝ) < 1) hw hgap f hcone
  -- the extra cancellation (2.9)
  have habs : ∀ i j : Fin M, i ≠ j → 11 * w ≤ |c i - c j| := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := hmono i j h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have := hmono j i h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h29 := extraCancellation_of_capSector hw habs f hsupp
  exact corollary_2_3 h12 h29
end Auto
