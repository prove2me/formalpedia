-- Prove2me | solution 1 for AutobidSPPE.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:43.951178+00:00
-- url     : https://prove2.me/submissions/bf85d26e-6ff2-43a7-baf5-1557f0d9bbec

import Mathlib
import Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
import Definitions.hex_f7.hex_7f.Def_AutobidSPPE_Lib_DiffB
import Definitions.hex_dc.hex_9e.Def_AutobidSPPE_Lib_LA
import Definitions.hex_3d.hex_6d.Def_AutobidSPPE_spendJac
import Definitions.hex_83.hex_04.Def_AutobidSPPE_Lr
import Definitions.hex_a0.hex_60.Def_AutobidSPPE_rhoMin
import Definitions.hex_2a.hex_3d.Def_AutobidSPPE_varrho

namespace AutobidSPPE.B1
open AutobidSPPE

theorem jac_props {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    HasFDerivAt (fun z : Fin n → ℝ => fun i => endpointSpend z i)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (spendJac y))) y ∧
      (∀ i, ∑ j, spendJac y i j * y j = endpointSpend y i) ∧
      (∀ i j, j ≠ i → y i ≤ y j → spendJac y i j * y j = - endpointSpend y i) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, max (spendJac y i j * y j) 0 ≤
        endpointSpend y i - endpointSpend y i ^ 2 / y i) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, |spendJac y i j| ≤ 1) ∧
      (∀ i, 0 ≤ spendJac y i i ∧ spendJac y i i ≤ 1) := by
  obtain ⟨J, hJ, h1⟩ := ES_jac hn y hy
  have hEq : spendJac y = J := by
    unfold spendJac
    rw [hJ.fderiv]
    simp
  rw [hEq]
  exact ⟨hJ, h1⟩

theorem own_hasDeriv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (a : ℝ) (w : Fin n → ℝ) (ha : 0 < a)
    (hw : ∀ j, j ≠ i → 0 < w j) :
    HasDerivAt (fun b => endpointSpend (Function.update w i b) i)
      (spendJac (Function.update w i a) i i) a := by
  have hpos : ∀ j, 0 < Function.update w i a j := by
    intro j; by_cases h : j = i
    · subst h; simp [ha]
    · simp [Function.update_of_ne h, hw j h]
  have hF := (jac_props hn _ hpos).1
  have hg := hasDerivAt_update w i a
  have hc := hF.comp_hasDerivAt a hg
  have := (hasDerivAt_pi.1 hc) i
  have key : (LinearMap.toContinuousLinearMap (Matrix.toLin' (spendJac (Function.update w i a))))
      (Pi.single i 1) i = spendJac (Function.update w i a) i i := by
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [key] at this
  exact this

theorem upd_pos {n : ℕ} (i : Fin n) (a : ℝ) (w : Fin n → ℝ) (ha : 0 < a)
    (hw : ∀ j, j ≠ i → 0 < w j) : ∀ j, 0 < Function.update w i a j := by
  intro j; by_cases h : j = i
  · subst h; simp [ha]
  · simp [Function.update_of_ne h, hw j h]

theorem own_deriv_lower {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (a : ℝ) (w : Fin n → ℝ) (ha : 0 < a)
    (hw : ∀ j, j ≠ i → 0 < w j) :
    endpointSpend (Function.update w i a) i ^ 2 / a ^ 2 ≤ spendJac (Function.update w i a) i i := by
  have hd := own_hasDeriv hn i a w ha hw
  set f := fun b => endpointSpend (Function.update w i b) i with hf
  set s := endpointSpend (Function.update w i a) i
  have hT : Filter.Tendsto (slope f a) (nhdsWithin a (Set.Ioi a))
      (nhds (spendJac (Function.update w i a) i i)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ (fun x hx => ne_of_gt (Set.mem_Ioi.1 hx)))
  have hR : Filter.Tendsto (fun b => s ^ 2 / (a * b)) (nhdsWithin a (Set.Ioi a))
      (nhds (s ^ 2 / (a * a))) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.mul Filter.tendsto_id)
      (by positivity)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b in nhdsWithin a (Set.Ioi a), s ^ 2 / (a * b) ≤ slope f a b := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hab : a < b := hb
    have hpos := upd_pos i a w ha hw
    have h := ES_own_lower (Function.update w i a) (fun j => (hpos j).le) i a b ha hab.le
    simp only [Function.update_idem] at h
    rw [slope_def_field, div_le_div_iff₀ (mul_pos ha (by linarith)) (by linarith)]
    simp only [hf]
    nlinarith [h]
  have := le_of_tendsto_of_tendsto hR hT hev
  calc s ^ 2 / a ^ 2 = s ^ 2 / (a * a) := by ring
    _ ≤ _ := this

end AutobidSPPE.B1

open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    (∀ (i : Fin n) (a : ℝ) (w : Fin n → ℝ), 0 < a → (∀ j, j ≠ i → 0 < w j) →
      0 < deriv (fun b => endpointSpend (Function.update w i b) i) a ∧
      deriv (fun b => endpointSpend (Function.update w i b) i) a ≤ 1 ∧
      endpointSpend (Function.update w i a) i ^ 2 / a ^ 2 ≤
        deriv (fun b => endpointSpend (Function.update w i b) i) a) ∧
    (∀ (i : Fin n) (a : ℝ) (w w' : Fin n → ℝ), 0 < a → (∀ j, j ≠ i → 0 < w j) →
      (∀ j, j ≠ i → 0 < w' j) →
      |endpointSpend (Function.update w i a) i - endpointSpend (Function.update w' i a) i| ≤
        ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖) ∧
    (∀ y y' : Fin n → ℝ, (∀ j, 0 < y j) → (∀ j, 0 < y' j) → ∀ i,
      |endpointSpend y i - endpointSpend y' i| ≤ 2 * ‖y - y'‖) ∧
    (∀ y : Fin n → ℝ, (∀ j, 0 < y j) →
      (∀ i j, |spendJac y i j| ≤ 1) ∧ ∀ i, ∑ j, |spendJac y i j| ≤ 2) ∧
    (∀ (i : Fin n) (w w' : Fin n → ℝ), (∀ j, j ≠ i → 0 < w j) → (∀ j, j ≠ i → 0 < w' j) →
      |endpointResponse vbar ρ w i - endpointResponse vbar ρ w' i| ≤
        supU vhat ^ 2 / ρ i ^ 2 * ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖) ∧
    (∀ y ∈ endpointBox vbar ρ, ∀ z ∈ endpointBox vbar ρ,
      ‖(fun i => endpointResponse vbar ρ y i) - (fun i => endpointResponse vbar ρ z i)‖ ≤
        Lr vhat ρ * ‖y - z‖) := by
  open AutobidSPPE.B1 in
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a w ha hw
    have hd := own_hasDeriv hn i a w ha hw
    rw [hd.deriv]
    have hl := own_deriv_lower hn i a w ha hw
    have hs := ES_pos hn _ (upd_pos i a w ha hw) i
    have hJ := ((jac_props hn _ (upd_pos i a w ha hw)).2.2.2.2.2 i).2
    refine ⟨lt_of_lt_of_le (by positivity) hl, hJ, hl⟩
  · intro i a w w' ha hw hw'
    have h := ES_rival_lip (Function.update w i a) (Function.update w' i a)
      (fun j => (upd_pos i a w ha hw j).le) (fun j => (upd_pos i a w' ha hw' j).le) i (by simp)
    refine le_trans h ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Pi.sub_apply, Function.update_of_ne hj]
      exact norm_le_pi_norm (fun j : {j : Fin n // j ≠ i} => w j - w' j) ⟨j, hj⟩
  · intro y y' hy hy' i
    exact ES_lip2 y y' (fun j => (hy j).le) (fun j => (hy' j).le) i
  · intro y hy
    obtain ⟨-, -, -, -, hrow, hdiag⟩ := jac_props hn y hy
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [abs_of_nonneg (hdiag j).1]; exact (hdiag j).2
      · exact le_trans (Finset.single_le_sum (f := fun j => |spendJac y i j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)) (hrow i)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), abs_of_nonneg (hdiag i).1]
      linarith [hrow i, (hdiag i).2]
  · intro i w w' hw hw'
    exact EB_lip hn vbar vhat ρ hvbar hρ i w w' hw hw'
  · intro y hy z hz
    refine (pi_norm_le_iff_of_nonneg (by
      have := (Lr_spec (by omega) vhat ρ (fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2) hρ).1
      positivity)).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact EB_lip_box hn vbar vhat ρ hvbar hρ y z hy hz i
