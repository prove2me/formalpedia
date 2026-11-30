-- Prove2me | solution 1 for CarlssonPartition.Approx.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:00.043279+00:00
-- url     : https://prove2.me/submissions/a4a9d175-392c-40d6-a6b4-0d656447bdb6

import Mathlib
import Definitions.hex_22.hex_a6.Def_CarlssonPartition_Equitable_Setting

open Filter Topology MeasureTheory

open CarlssonPartition

open CarlssonPartition.Equitable

/-- Theorem 5 (p. 10): a partition equitable in demand mass, in `∬ √f` and in the radial
load `∬ ‖x - x0‖ f` gives an asymptotically optimal region partitioning policy when every
vehicle follows the optimal single-vehicle policy in its subregion. As in the published
Theorem 6, Theorem 3 of Bertsimas and van Ryzin enters through the delivery-time functions:
`Tstar` is the benchmark of Theorem 3 for the whole fleet, and `T i a` is the delivery time
of district `i` at its OWN arrival rate `a` (Theorem 3 with one vehicle). The fleet sum
evaluates it at `a = lamSub lam (Rs i)`. Its connection
to the stochastic model is the one the paper itself makes: the source characterizes the
benchmark `T(π*)` and each district's optimal single-vehicle policy only through Theorem 3.
Capacity `q = 1` is excluded explicitly (`2 ≤ q`): there Theorem 3's leading term is zero,
so its ratio hypotheses cannot hold and the source's proof (pp. ec4–ec5) divides by zero. -/
theorem solution (I : CarlssonPartition.Equitable.Instance) (hI : I.Standing) (hq : 2 ≤ I.q)
    (Rs : Fin I.m → Set Plane) (hP : I.IsPartition Rs)
    (h0 : ∀ i, (∫ x in Rs i, I.f x) = 1 / (I.m : ℝ))
    (h1 : ∀ i, (∫ x in Rs i, Real.sqrt (I.f x)) =
      (1 / (I.m : ℝ)) * ∫ x in I.R, Real.sqrt (I.f x))
    (h2 : ∀ i, (∫ x in Rs i, ‖x - I.x0‖ * I.f x) =
      (1 / (I.m : ℝ)) * ∫ x in I.R, ‖x - I.x0‖ * I.f x)
    (Tstar : ℝ → ℝ)
    (hstar : Tendsto (fun lam => Tstar lam / I.bvrLeading I.m lam I.R I.f)
      (I.heavy I.m I.R I.f) (𝓝 1))
    (T : Fin I.m → ℝ → ℝ)
    (hT : ∀ i, Tendsto
      (fun a => T i a / I.bvrLeading 1 a (Rs i) (I.fSub (Rs i)))
      (I.heavy 1 (Rs i) (I.fSub (Rs i))) (𝓝 1)) :
    Tendsto (fun lam => (∑ i, I.pr (Rs i) * T i (I.lamSub lam (Rs i))) / Tstar lam)
      (I.heavy I.m I.R I.f) (𝓝 1) := by
        have hm1 : 1 ≤ I.m := hI.2.2.2.2.2.2.1
        have hm : (I.m : ℝ) ≠ 0 := by positivity
        have hmpos : (0 : ℝ) < I.m := by positivity
        have hpr : ∀ i, I.pr (Rs i) = 1 / (I.m : ℝ) := fun i => h0 i
        have hW : ∀ i lam, I.workload 1 (I.lamSub lam (Rs i)) (Rs i) (I.fSub (Rs i))
            = I.workload I.m lam I.R I.f := by
          intro i lam
          have hint : (∫ x in Rs i, ‖x - I.x0‖ * I.fSub (Rs i) x)
              = (I.m : ℝ) * ∫ x in Rs i, ‖x - I.x0‖ * I.f x := by
            rw [← integral_const_mul]
            congr 1; funext x
            simp only [Instance.fSub, hpr i]
            field_simp
          simp only [Instance.workload, Instance.lamSub, hpr i, hint, h2 i]
          field_simp
          ring
        have hB : ∀ i lam, I.bvrLeading 1 (I.lamSub lam (Rs i)) (Rs i) (I.fSub (Rs i))
            = I.bvrLeading I.m lam I.R I.f := by
          intro i lam
          have hint : (∫ x in Rs i, Real.sqrt (I.fSub (Rs i) x))
              = Real.sqrt (I.m : ℝ) * ∫ x in Rs i, Real.sqrt (I.f x) := by
            rw [← integral_const_mul]
            congr 1; funext x
            simp only [Instance.fSub, hpr i]
            rw [div_div_eq_mul_div, div_one, Real.sqrt_mul' _ hmpos.le, mul_comm]
          have hs : Real.sqrt (I.m : ℝ) ^ 2 = I.m := Real.sq_sqrt hmpos.le
          unfold Instance.bvrLeading
          rw [hW i lam, hint, h1 i, mul_pow, hs]
          simp only [Instance.lamSub, hpr i]
          field_simp
          ring
        have hmap : ∀ i, Tendsto (fun lam => I.lamSub lam (Rs i)) (I.heavy I.m I.R I.f)
            (I.heavy 1 (Rs i) (I.fSub (Rs i))) := by
          intro i
          unfold Instance.heavy
          rw [tendsto_comap_iff]
          have : ((fun lam => I.workload 1 lam (Rs i) (I.fSub (Rs i))) ∘
              (fun lam => I.lamSub lam (Rs i))) = fun lam => I.workload I.m lam I.R I.f := by
            funext lam; exact hW i lam
          rw [this]
          exact tendsto_comap
        have hTi : ∀ i, Tendsto (fun lam => T i (I.lamSub lam (Rs i)) / I.bvrLeading I.m lam I.R I.f)
            (I.heavy I.m I.R I.f) (𝓝 1) := by
          intro i
          have := (hT i).comp (hmap i)
          refine this.congr ?_
          intro lam
          simp only [Function.comp, hB i lam]
        have hsum : Tendsto (fun lam => (1 / (I.m : ℝ)) *
            ∑ i, T i (I.lamSub lam (Rs i)) / I.bvrLeading I.m lam I.R I.f)
            (I.heavy I.m I.R I.f) (𝓝 ((1 / (I.m : ℝ)) * ∑ _i : Fin I.m, (1 : ℝ))) :=
          (tendsto_finsetSum _ (fun i _ => hTi i)).const_mul _
        have hval : (1 / (I.m : ℝ)) * ∑ _i : Fin I.m, (1 : ℝ) = 1 := by
          simp; field_simp
        rw [hval] at hsum
        have hdiv := hsum.div hstar one_ne_zero
        rw [div_one] at hdiv
        have hev : ∀ᶠ lam in I.heavy I.m I.R I.f, Tstar lam / I.bvrLeading I.m lam I.R I.f ≠ 0 :=
          hstar.eventually_ne one_ne_zero
        refine hdiv.congr' ?_
        filter_upwards [hev] with lam hl
        have hb : I.bvrLeading I.m lam I.R I.f ≠ 0 := by
          intro h; apply hl; rw [h, div_zero]
        have ht : Tstar lam ≠ 0 := by
          intro h; apply hl; rw [h, zero_div]
        simp only [hpr, Pi.div_apply]
        rw [← Finset.sum_div, ← Finset.mul_sum]
        field_simp
