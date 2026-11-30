-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertFixedCountCrossingBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:25:42.13614+00:00
-- url     : https://prove2.me/submissions/8166627a-0fe2-45ca-841c-26413e60efff

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin
import Theorems.hex_cb.hex_6a.Thm_Kyprianou_Ch06_WorkerA_bertLargestMarkExponentialBound
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Separate a distinguished iid mark and integrate the remaining product. -/
theorem local_distinguished_product (F : Measure Real) [IsProbabilityMeasure F]
    (n : Nat) (i : Fin (n+1)) (H : Real → ENNReal)
    (g : Real → Real → ENNReal) (hH : Measurable H)
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ z : Fin (n+1) → Real,
      H (z i) * ∏ j : Fin n, g (z i) (z (i.succAbove j))
        ∂Measure.pi (fun _ => F)) =
      ∫⁻ x, H x * (∫⁻ y, g x y ∂F)^n ∂F := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Real) i
  let G (p : Real × (Fin n → Real)) :=
    H p.1 * ∏ j : Fin n, g p.1 (p.2 j)
  have hgx (x : Real) : Measurable (g x) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := by
    apply (hH.comp measurable_fst).mul
    apply Finset.measurable_prod
    intro j _
    exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => F) i
  change (∫⁻ z, G (e z) ∂Measure.pi (fun _ : Fin (n+1) => F)) = _
  rw [he.lintegral_comp hG,lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ z : Fin n → Real, H x * ∏ j : Fin n, g x (z j)
    ∂Measure.pi (fun _ => F)) = _
  have hm : Measurable (fun z : Fin n → Real => ∏ j : Fin n, g x (z j)) := by
    exact Finset.measurable_prod _ (fun j _ => (hgx x).comp (measurable_pi_apply j))
  rw [lintegral_const_mul _ hm]
  congr 1
  have hi : iIndepFun (fun j : Fin n => fun z : Fin n → Real => g x (z j))
      (Measure.pi (fun _ => F)) :=
    iIndepFun_pi (fun _ => (hgx x).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun j => (hgx x).comp (measurable_pi_apply j))]
  have hterm (j : Fin n) : (∫⁻ z : Fin n → Real, g x (z j)
    ∂Measure.pi (fun _ => F)) = ∫⁻ y, g x y ∂F :=
      (measurePreserving_eval (fun _ : Fin n => F) j).lintegral_comp (hgx x)
  simp_rw [hterm]
  simp

/-- Integrate the largest-mark exponential estimate over a fixed iid mark count. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 < x) (n : Nat) (y : Real) (hy : 0 ≤ y) :
    (∫⁻ z : Fin (n+1) → Real,
        (if y < ∑ i, z i then (1 : ENNReal) else 0)
        ∂Measure.pi (fun _ => F)) ≤
      ((n+1 : Nat) : ENNReal) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (1-y/x)) *
          (∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F)^n ∂F := by
  classical
  let H (x : Real) := ENNReal.ofReal (Real.exp (1-y/x))
  let g (x u : Real) := ENNReal.ofReal (Real.exp (min x u / x))
  let M := Measure.pi (fun _ : Fin (n+1) => F)
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hg : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry,g]
    fun_prop
  have hp : ∀ᵐ z ∂M, ∀ i : Fin (n+1), 0 < z i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin (n+1) => F) i).quasiMeasurePreserving.ae hF
  let E (i : Fin (n+1)) (z : Fin (n+1) → Real) :=
    H (z i) * ∏ j : Fin n, g (z i) (z (i.succAbove j))
  have hE (i : Fin (n+1)) : Measurable (E i) := by
    apply (hH.comp (measurable_pi_apply i)).mul
    apply Finset.measurable_prod
    intro j _
    change Measurable (fun z : Fin (n+1) → Real => g (z i) (z (i.succAbove j)))
    dsimp [g]
    fun_prop
  have hpoint : ∀ᵐ z ∂M,
      (if y < ∑ i, z i then (1 : ENNReal) else 0) ≤ ∑ i, E i z := by
    filter_upwards [hp] with z hz
    have he := Kyprianou.Ch06.WorkerA.bertLargestMarkExponentialBound (n+1) z y hz hy
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)] at hh
    have hl : ENNReal.ofReal (if y < ∑ i, z i then (1 : Real) else 0) =
        (if y < ∑ i, z i then (1 : ENNReal) else 0) := by split <;> simp_all
    rw [hl] at hh
    refine hh.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    have hx : z i ≠ 0 := ne_of_gt (hz i)
    have harg :
        ((∑ j : Fin (n+1), min (z i) (z j)) - y) / z i =
          (1-y/z i) + ∑ j : Fin n, min (z i) (z (i.succAbove j)) / z i := by
      rw [Fin.sum_univ_succAbove _ i, min_self, sub_div, add_div,
        div_self hx, Finset.sum_div]
      ring
    rw [harg,Real.exp_add,Real.exp_sum,ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  change (∫⁻ z, (if y < ∑ i, z i then (1 : ENNReal) else 0) ∂M) ≤ _
  calc
    _ ≤ ∫⁻ z, ∑ i, E i z ∂M := lintegral_mono_ae hpoint
    _ = ∑ i, ∫⁻ z, E i z ∂M := lintegral_finsetSum _ (fun i _ => hE i)
    _ = _ := by
      have he (i : Fin (n+1)) : (∫⁻ z, E i z ∂M) =
          ∫⁻ x, H x * (∫⁻ u, g x u ∂F)^n ∂F :=
        local_distinguished_product F n i H g hH hg
      simp_rw [he]
      simp [H,g]
