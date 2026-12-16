-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLine_nonpos_of_linear_abs_pde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:51:15.416859+00:00
-- url     : https://prove2.me/submissions/21f8cd5f-3adf-4b42-a051-592601322091

import Definitions.hex_87.hex_c6.Def_Chemotaxis_Paper1_WholeLineCauchySpaceTimeMaximum
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    {T A K L : ℝ} {d : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcont : Continuous (fun z : ℝ × ℝ => d z.1 z.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, d t x ≤ A)
    (hinit : ∀ x, d 0 x ≤ 0)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => d s x)
        (deriv (fun s : ℝ => d s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => d t y)
        (deriv (fun y : ℝ => d t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => d s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x +
          K * |deriv (fun y : ℝ => d t y) x| + L * |d t x|) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, d t x ≤ 0 := by
  let D : ℝ := L + 1
  let E : ℝ → ℝ := fun t => Real.exp (-(D * t))
  let r : ℝ → ℝ → ℝ := fun t x => E t * d t x
  let F : ℝ → ℝ := fun s => L * |s| - D * s
  have hD : 0 < D := by dsimp [D]; linarith
  have hE0 : ∀ t, 0 < E t := fun t => Real.exp_pos _
  have hEone : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ 1 := by
    intro t ht
    dsimp [E]
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hD.le ht.1))
  have hcontr : Continuous (fun z : ℝ × ℝ => r z.1 z.2) := by
    have hEcont : Continuous E := by
      dsimp [E]
      fun_prop
    exact (hEcont.comp continuous_fst).mul hcont
  have hupperr : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, r t x ≤ A := by
    intro t ht x
    calc
      r t x = E t * d t x := rfl
      _ ≤ E t * A := mul_le_mul_of_nonneg_left (hupper t ht x) (hE0 t).le
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right (hEone t ht) hA
      _ = A := one_mul _
  have hinitr : ∀ x, r 0 x ≤ 0 := by
    intro x
    simpa [r, E] using hinit x
  have hEderiv : ∀ t, HasDerivAt E (-D * E t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -(D * s)) (-D) t := by
      have hsimpa := ((hasDerivAt_id t).const_mul D).neg; simp only [id_eq, mul_one] at hsimpa ⊢;
      exact hsimpa
    simpa [E, mul_comm] using hlin.exp
  have htimer : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => r s x)
        (deriv (fun s : ℝ => r s x) t) t := by
    intro t x ht
    have hraw := (hEderiv t).mul (htime (t := t) (x := x) ht)
    exact hraw.differentiableAt.hasDerivAt
  have hspace1r : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => r t y)
        (deriv (fun y : ℝ => r t y) x) x := by
    intro t x ht
    have hraw := (hspace1 (t := t) (x := x) ht).const_mul (E t)
    simpa [r] using hraw.differentiableAt.hasDerivAt
  have hderivr : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → ∀ y,
      deriv (fun z : ℝ => r t z) y =
        E t * deriv (fun z : ℝ => d t z) y := by
    intro t ht y
    have hraw := (hspace1 (t := t) (x := y) ht).const_mul (E t)
    exact hraw.deriv
  have hspace2r : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => r t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x) x := by
    intro t x ht
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => r t z) y) =
        fun y => E t * deriv (fun z : ℝ => d t z) y := by
      funext y
      exact hderivr ht y
    rw [hfun]
    exact ((hspace2 (t := t) (x := x) ht).const_mul
      (E t)).differentiableAt.hasDerivAt
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hFstrict : 0 < wholeLineSlabSup T r →
      F (wholeLineSlabSup T r) < 0 := by
    intro hsup
    dsimp [F, D]
    rw [abs_of_pos hsup]
    linarith
  have hpder : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => r s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x +
          K * |deriv (fun y : ℝ => r t y) x| + F (r t x) := by
    intro t x ht
    have hEt0 : 0 < E t := hE0 t
    have hrt : deriv (fun s : ℝ => r s x) t =
        -D * r t x + E t * deriv (fun s : ℝ => d s x) t := by
      have hraw := (hEderiv t).mul (htime (t := t) (x := x) ht)
      convert hraw.deriv using 1 <;> (try rfl)
      dsimp [r]
      ring
    have hrx : deriv (fun y : ℝ => r t y) x =
        E t * deriv (fun y : ℝ => d t y) x := hderivr ht x
    have hrxabs : |deriv (fun y : ℝ => r t y) x| =
        E t * |deriv (fun y : ℝ => d t y) x| := by
      rw [hrx, abs_mul, abs_of_pos hEt0]
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => r t z) y) =
        fun y => E t * deriv (fun z : ℝ => d t z) y := by
      funext y
      exact hderivr ht y
    have hrxx : deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x =
        E t * deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x := by
      rw [hfun]
      exact ((hspace2 (t := t) (x := x) ht).const_mul (E t)).deriv
    have hrabs : |r t x| = E t * |d t x| := by
      rw [show r t x = E t * d t x from rfl, abs_mul, abs_of_pos hEt0]
    have hscaled := mul_le_mul_of_nonneg_left
      (hpde (t := t) (x := x) ht) hEt0.le
    rw [hrt, hrxx, hrxabs]
    dsimp [F]
    rw [hrabs]
    nlinarith
  have hrsup : wholeLineSlabSup T r ≤ 0 :=
    wholeLineSlabSup_le_of_scalar_pde hT hK hcontr hupperr hinitr
      hFcont hFstrict htimer hspace1r hspace2r hpder
  intro t ht x
  have hrle : r t x ≤ wholeLineSlabSup T r :=
    le_wholeLineSlabSup hT.le hupperr ht x
  have hr0 : r t x ≤ 0 := hrle.trans hrsup
  dsimp [r] at hr0
  exact nonpos_of_mul_nonpos_left (by simpa [mul_comm] using hr0) (hE0 t)
