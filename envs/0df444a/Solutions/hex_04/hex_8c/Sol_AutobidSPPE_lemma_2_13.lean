-- Prove2me | solution 1 for AutobidSPPE.lemma_2_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:05:43.918802+00:00
-- url     : https://prove2.me/submissions/1d63575b-cd30-4cc7-8e60-2fa62eb482b4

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

namespace AutobidSPPE.B1

theorem det_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (d e : ι → ℝ) :
    (Matrix.of fun a b => d a * A a b * e b).det = (∏ a, d a) * A.det * ∏ a, e a := by
  have : (Matrix.of fun a b => d a * A a b * e b) = Matrix.diagonal d * A * Matrix.diagonal e := by
    ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

theorem M_apply {n : ℕ} (s y : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.diagonal (fun i => (s i)⁻¹) * J * Matrix.diagonal y) i j = (s i)⁻¹ * (J i j * y j) := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

end AutobidSPPE.B1

open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    ∀ y ∈ endpointBox vbar ρ,
      let M : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.diagonal (fun i => (endpointSpend y i)⁻¹) * spendJac y * Matrix.diagonal y
      (∀ i : Fin n,
        1 - ∑ j ∈ Finset.univ.erase i, max (M i j) 0 =
          M i i - ∑ j ∈ Finset.univ.erase i, max (-M i j) 0 ∧
        endpointSpend y i / y i ≤ M i i - ∑ j ∈ Finset.univ.erase i, max (-M i j) 0) ∧
      ∀ I : Finset (Fin n), I.Nonempty → (∀ i ∈ I, rhoMin ρ / 2 ≤ endpointSpend y i) →
        varrho vhat ρ ^ I.card ≤
          (M.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det ∧
        varrho vhat ρ ^ (2 * I.card) ≤
          ((spendJac y).submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det := by
  intro y hy
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  have hyp : ∀ j, 0 < y j := fun j => (box_pos vbar ρ hvb hρ y hy j).2.1
  have hs : ∀ j, 0 < endpointSpend y j := fun j => ES_pos hn y hyp j
  obtain ⟨-, hE, hU, hP, -, -⟩ := B1.jac_props hn y hyp
  set J := spendJac y with hJdef
  set s : Fin n → ℝ := fun j => endpointSpend y j with hsdef
  intro M
  have hM : ∀ i j, M i j = (s i)⁻¹ * (J i j * y j) := fun i j => B1.M_apply s y J i j
  refine ⟨fun i => ?_, fun I hI hIs => ?_⟩
  · have hsi := hs i
    have hsum : ∑ j, M i j = 1 := by
      simp only [hM]
      rw [← Finset.mul_sum, hE i]; exact inv_mul_cancel₀ hsi.ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have hsplit : ∑ j ∈ Finset.univ.erase i, M i j =
        ∑ j ∈ Finset.univ.erase i, max (M i j) 0 - ∑ j ∈ Finset.univ.erase i, max (-M i j) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => (max_zero_sub_max_neg_zero_eq_self (M i j)).symm)
    have hpos : ∑ j ∈ Finset.univ.erase i, max (M i j) 0 =
        (s i)⁻¹ * ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hM, mul_max_of_nonneg _ _ (inv_nonneg.2 hsi.le), mul_zero]
    have hb : (s i)⁻¹ * ∑ j ∈ Finset.univ.erase i, max (J i j * y j) 0 ≤ 1 - s i / y i := by
      have := mul_le_mul_of_nonneg_left (hP i) (inv_nonneg.2 hsi.le)
      refine le_trans this (le_of_eq ?_)
      simp only [hsdef]
      field_simp
    constructor
    · linarith
    · show s i / y i ≤ _
      linarith
  · have hU0 := supU_spec (by omega) vhat hvh
    have hR0 := rhoMin_spec (by omega) ρ hρ
    have hv0 := varrho_spec (by omega) vhat ρ hvh hρ
    have hrow : ∀ i ∈ I, varrho vhat ρ ≤ s i / y i := by
      intro i hi
      have h1 := hIs i hi
      have hyU : y i ≤ supU vhat :=
        le_trans (box_pos vbar ρ hvb hρ y hy i).2.2.1 (le_trans (hvbar i).2 (hU0.2 i))
      calc varrho vhat ρ ≤ rhoMin ρ / (2 * supU vhat) := hv0.2.2
        _ = (rhoMin ρ / 2) / supU vhat := by ring
        _ ≤ s i / supU vhat := div_le_div_of_nonneg_right h1 hU0.1.le
        _ ≤ s i / y i := div_le_div_of_nonneg_left (hs i).le (hyp i) hyU
    have hdet := det_jac_ge y s J hyp hE hU hP I (fun i _ => hs i)
    set Q : ℝ := ∏ x : I, (s x / y x) with hQ
    have hQpos : 0 < Q := Finset.prod_pos (fun x _ => div_pos (hs x) (hyp x))
    have hQge : varrho vhat ρ ^ I.card ≤ Q := by
      have : ∏ _x : I, varrho vhat ρ ≤ Q :=
        Finset.prod_le_prod (fun _ _ => hv0.1.le) (fun x _ => hrow x x.2)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using this
    have hprod : ∏ i ∈ I, (s i / y i) ^ 2 = Q ^ 2 := by
      rw [Finset.prod_pow, hQ]
      congr 1
      exact (Finset.prod_coe_sort I (fun i => s i / y i)).symm
    rw [hprod] at hdet
    have hMsub : M.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n)) =
        Matrix.of fun (a b : I) => (s a)⁻¹ * (J.submatrix (fun x : I => (x : Fin n))
          (fun x : I => (x : Fin n))) a b * y b := by
      ext a b; simp [hM]; ring
    have hdetM : (M.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det =
        (J.submatrix (fun x : I => (x : Fin n)) (fun x : I => (x : Fin n))).det / Q := by
      rw [hMsub, B1.det_scale, hQ, Finset.prod_div_distrib, Finset.prod_inv_distrib]
      have : (∏ x : I, y x) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => (hyp x).ne')
      have : (∏ x : I, s x) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun x _ => (hs x).ne')
      field_simp
    constructor
    · rw [hdetM, le_div_iff₀ hQpos]
      calc varrho vhat ρ ^ I.card * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hQge hQpos.le
        _ = Q ^ 2 := by ring
        _ ≤ _ := hdet
    · calc varrho vhat ρ ^ (2 * I.card) = (varrho vhat ρ ^ I.card) ^ 2 := by ring
        _ ≤ Q ^ 2 := pow_le_pow_left₀ (pow_nonneg hv0.1.le _) hQge 2
        _ ≤ _ := hdet
