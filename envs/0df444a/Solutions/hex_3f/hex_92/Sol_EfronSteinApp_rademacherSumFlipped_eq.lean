-- Prove2me | solution 1 for EfronSteinApp.rademacherSumFlipped_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:43.513995+00:00
-- url     : https://prove2.me/submissions/443c0612-d4fe-41f6-85cb-e176cd05245d

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) :
    rademacherSumFlipped ε i ω =
    (√n)⁻¹ * (∑ j : Fin n, if j = i then -ε i ω else ε j ω) := by
  unfold rademacherSumFlipped rademacherSum
  -- S_n - 2εᵢ/√n = (√n)⁻¹ * (∑ε_j - 2εᵢ) = (√n)⁻¹ * ∑(if j=i then -εᵢ else εⱼ)
  have hsum : ∑ j : Fin n, (if j = i then -ε i ω else ε j ω) =
              (∑ j : Fin n, ε j ω) - 2 * ε i ω := by
    rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
    have herase : (Finset.univ.erase i).sum (fun j : Fin n => ε j ω) + ε i ω =
                  (Finset.univ : Finset (Fin n)).sum (fun j => ε j ω) :=
      Finset.sum_erase_add Finset.univ (fun j : Fin n => ε j ω) (Finset.mem_univ i)
    linarith [herase]
  rw [hsum]
  ring
end EfronSteinApp
