-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:18.994538+00:00
-- url     : https://prove2.me/submissions/cf9a4d73-58d5-4dff-b8ad-4d95bf374b92

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Theorems.hex_4b.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_exists_sign
import Theorems.hex_1d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_exists_perm_ext
import Theorems.hex_49.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_sum_mul_adjugate
import Theorems.hex_c2.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_sum_smul_coefM
import Theorems.hex_3c.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_movM_of_not_range
import Theorems.hex_c9.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_movM_of_not_mem
import Theorems.hex_c6.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_movM_apply
import Theorems.hex_78.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_det_one_add_movM_ne
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
private theorem core_lemma (R : Finset (Fin N)) (e : Fin m → Fin N) (ε : Fin N → Fin m → ℂ)
    (π : Equiv.Perm (Fin N)) (I₀ : Finset (Fin N)) (w : Finset (Fin N) → ℂ) :
    grMat ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id π.symm)
      (fun I => (coefM R e ε I).submatrix id π.symm) I₀ w =
      (1 + movM R e ε (fun I => w I / w I₀)).submatrix id π.symm := by
  rw [← sum_smul_coefM]
  ext r c
  simp only [grMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution (j : ℕ) (A S I₀ : Finset (Fin N)) (hS : S ⊆ A) (hI : I₀ ⊆ A) (hc : I₀.card = S.card)
    (hin : ∀ a ∈ A, ∀ b ∈ A, ((a : ℕ) < N - j ↔ (b : ℕ) < N - j))
    (hout : ∀ a ∈ A, ∀ b, b ∉ A → ¬ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)) :
    ∃ (C : Matrix (Fin N) (Fin N) ℂ) (B : Finset (Fin N) → Matrix (Fin N) (Fin N) ℂ),
      ∀ (h : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (w : Finset (Fin N) → ℂ), IsBlockDiag j h → a ≠ 0 →
        (∀ I, I.card = S.card → I ⊆ A → w I = a * minorIJ h I S) → w I₀ ≠ 0 →
        IsBlockDiag j (grMat C B I₀ w) ∧ (grMat C B I₀ w).det ≠ 0 ∧
          ∀ I, minorIJ (grMat C B I₀ w) I S * w I₀ = a * minorIJ h I S := by
  set e : Fin S.card → Fin N := ⇑(I₀.orderEmbOfFin hc) with he_def
  set f : Fin S.card → Fin N := ⇑(S.orderEmbOfFin rfl) with hf_def
  have he : Function.Injective e := (I₀.orderEmbOfFin hc).injective
  have hf : Function.Injective f := (S.orderEmbOfFin rfl).injective
  have heI : ∀ s, e s ∈ I₀ := fun s => Finset.orderEmbOfFin_mem I₀ hc s
  have hfS : ∀ s, f s ∈ S := fun s => Finset.orderEmbOfFin_mem S rfl s
  have heA : ∀ s, e s ∈ A := fun s => hI (heI s)
  have hfA : ∀ s, f s ∈ A := fun s => hS (hfS s)
  obtain ⟨π, hπ, hπout, hπA⟩ := exists_perm_ext A e f he hf heA hfA
  set R : Finset (Fin N) := A \ I₀ with hR_def
  have hR : ∀ r ∈ R, ∀ s, r ≠ e s := by
    intro r hr s hrs
    exact (Finset.mem_sdiff.mp hr).2 (by rw [hrs]; exact heI s)
  have hupd : ∀ r ∈ R, ∀ s, Function.Injective (Function.update e s r) := by
    intro r hr s x y hxy
    have hrI : r ∉ I₀ := (Finset.mem_sdiff.mp hr).2
    simp only [Function.update_apply] at hxy
    split_ifs at hxy with hx hy hy
    · rw [hx, hy]
    · exact absurd (show r ∈ I₀ by rw [hxy]; exact heI y) hrI
    · exact absurd (show r ∈ I₀ by rw [← hxy]; exact heI x) hrI
    · exact he hxy
  have hex : ∀ (r : Fin N) (s : Fin S.card), ∃ c : ℂ, r ∈ R → ∀ h : Matrix (Fin N) (Fin N) ℂ,
      (h.submatrix (Function.update e s r) (S.orderEmbOfFin rfl)).det = c * minorIJ h (rowsOf e r s) S := by
    intro r s
    by_cases hr : r ∈ R
    · obtain ⟨c, hc'⟩ := exists_sign S (Function.update e s r) (hupd r hr s)
      exact ⟨c, fun _ => hc'⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose ε hε using hex
  refine ⟨(1 : Matrix (Fin N) (Fin N) ℂ).submatrix id π.symm, fun I => (coefM R e ε I).submatrix id π.symm, ?_⟩
  intro h a w hbd ha hw hw0
  have hG := core_lemma R e ε π I₀ w
  set u : Finset (Fin N) → ℂ := fun I => w I / w I₀ with hu_def
  rw [hG]
  have hGe : ∀ r c, ((1 + movM R e ε u).submatrix id π.symm) r c = (1 + movM R e ε u) r (π.symm c) :=
    fun r c => rfl
  have hw0' : w I₀ = a * (h.submatrix e f).det := by
    rw [hw I₀ hc hI, minorIJ, dif_pos hc]
  have hD : (h.submatrix e f).det ≠ 0 := by
    intro h0
    apply hw0
    rw [hw0', h0, mul_zero]
  have hX : ∀ r s, (1 + movM R e ε u) r (e s) = ((h.submatrix id f) * (h.submatrix e f)⁻¹) r s := by
    intro r s
    rw [Matrix.add_apply]
    by_cases hrA : r ∈ A
    · by_cases hrI : r ∈ I₀
      · obtain ⟨s', rfl⟩ : ∃ s', e s' = r := by
          have hmem : r ∈ Set.range e := by
            rw [he_def, Finset.range_orderEmbOfFin]
            exact hrI
          exact hmem
        rw [movM_of_not_mem R e ε u _ _ (fun h' => (Finset.mem_sdiff.mp h').2 hrI), add_zero]
        have hre : ((h.submatrix id f) * (h.submatrix e f)⁻¹) (e s') s =
            ((h.submatrix e f) * (h.submatrix e f)⁻¹) s' s := rfl
        rw [hre, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD)]
        simp [Matrix.one_apply, he.eq_iff]
      · have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨hrA, hrI⟩
        rw [Matrix.one_apply_ne (hR r hrR s), zero_add, movM_apply R he ε u hrR s]
        have hupdrow : (h.submatrix e f).updateRow s (fun t => h r (f t)) =
            h.submatrix (Function.update e s r) f := by
          ext x t
          by_cases hx : x = s
          · subst hx
            simp [Matrix.updateRow_apply]
          · simp [Matrix.updateRow_apply, Function.update_apply, hx]
        have hprod : ((h.submatrix id f) * (h.submatrix e f)⁻¹) r s =
            Ring.inverse (h.submatrix e f).det * (h.submatrix (Function.update e s r) f).det := by
          rw [Matrix.mul_apply, Matrix.inv_def, ← hupdrow, ← sum_mul_adjugate, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, id]
          ring
        have hcard : (rowsOf e r s).card = S.card := by
          rw [rowsOf, Finset.card_image_of_injective _ (hupd r hrR s), Finset.card_univ, Fintype.card_fin]
        have hsub : rowsOf e r s ⊆ A := by
          intro x hx
          simp only [rowsOf, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨y, rfl⟩ := hx
          rw [Function.update_apply]
          split_ifs
          · exact hrA
          · exact heA y
        rw [hprod, hε r s hrR h, Ring.inverse_eq_inv, hu_def]
        dsimp only
        rw [hw _ hcard hsub, hw0']
        field_simp
    · rw [Matrix.one_apply_ne (fun hre => hrA (by rw [hre]; exact heA s)),
        movM_of_not_mem R e ε u r _ (fun h' => hrA (Finset.mem_sdiff.mp h').1), add_zero,
        Matrix.mul_apply]
      symm
      apply Finset.sum_eq_zero
      intro t _
      simp only [Matrix.submatrix_apply, id]
      rw [hbd r (f t) (fun hh => hout (f t) (hfA t) r hrA hh.symm), zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [hGe, Matrix.add_apply]
    have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) x (π.symm y) = 0 := by
      apply Matrix.one_apply_ne
      intro hx
      have hy : π x = y := by rw [hx, Equiv.apply_symm_apply]
      apply hxy
      by_cases hxA : x ∈ A
      · rw [← hy]
        exact hin x hxA (π x) (hπA x hxA)
      · rw [hπout x hxA] at hy
        rw [hy]
    have h2 : movM R e ε u x (π.symm y) = 0 := by
      by_cases hxR : x ∈ R
      · apply movM_of_not_range
        intro s hs
        apply hxy
        have hyf : y = f s := by rw [← hπ s, ← hs, Equiv.apply_symm_apply]
        rw [hyf]
        exact hin x (Finset.mem_sdiff.mp hxR).1 (f s) (hfA s)
      · exact movM_of_not_mem R e ε u x _ hxR
    rw [h1, h2, add_zero]
  · rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
    refine mul_ne_zero ?_ (det_one_add_movM_ne R e ε u hR)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with hs | hs <;> rw [hs] <;> norm_num
  · intro I
    by_cases hIc : I.card = S.card
    · simp only [minorIJ, dif_pos hIc]
      rw [← hf_def]
      have hsub : ((1 + movM R e ε u).submatrix id π.symm).submatrix (I.orderEmbOfFin hIc) f =
          (h.submatrix (I.orderEmbOfFin hIc) f) * (h.submatrix e f)⁻¹ := by
        ext x s
        have h1 : π.symm (f s) = e s := by rw [← hπ s, Equiv.symm_apply_apply]
        rw [Matrix.submatrix_apply, hGe, h1, hX]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
      rw [hsub, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hw0']
      field_simp
    · simp only [minorIJ, dif_neg hIc]
      ring
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
