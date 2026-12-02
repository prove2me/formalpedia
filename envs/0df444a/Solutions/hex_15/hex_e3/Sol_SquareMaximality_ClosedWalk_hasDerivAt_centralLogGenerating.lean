-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.hasDerivAt_centralLogGenerating
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:01.638927+00:00
-- url     : https://prove2.me/submissions/ad8d5e98-f724-4b7f-b14b-4a80f2b16bde

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma centralRatio_nonneg (n : ℕ) : 0 ≤ centralRatio n := by
  exact div_nonneg (by positivity) (by positivity)
private lemma centralRatio_le_one (n : ℕ) : centralRatio n ≤ 1 := by
  dsimp [centralRatio]
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow n
private lemma hasDerivAt_boundaryCentralTerm (n : ℕ) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ boundaryCentralCoeff n * z ^ (n + 1))
      (centralRatio (n + 1) * t ^ n) t := by
  apply ((hasDerivAt_pow (n + 1) t).const_mul (boundaryCentralCoeff n)).congr_deriv
  dsimp [boundaryCentralCoeff]
  field_simp
  simp
private lemma boundaryCentralDeriv_norm_le {r t : ℝ} (_hr0 : 0 ≤ r)
    (ht : t ∈ Set.Ioo (-r) r) (n : ℕ) :
    ‖centralRatio (n + 1) * t ^ n‖ ≤ r ^ n := by
  have habs : |t| ≤ r := (abs_lt.2 ht).le
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (centralRatio_nonneg _), norm_pow,
    Real.norm_eq_abs]
  calc
    centralRatio (n + 1) * |t| ^ n ≤ 1 * r ^ n := by
      gcongr
      · exact centralRatio_le_one _
    _ = r ^ n := one_mul _
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {t : ℝ} (ht : |t| < 1) :
    HasDerivAt centralLogGenerating
      (∑' n : ℕ, centralRatio (n + 1) * t ^ n) t := by
  let r : ℝ := (|t| + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have htr : t ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo, ← abs_lt]
    dsimp [r]
    linarith
  have hu : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℕ ↦ r ^ n)
    (g := fun (n : ℕ) (z : ℝ) ↦ boundaryCentralCoeff n * z ^ (n + 1))
    (g' := fun (n : ℕ) (z : ℝ) ↦ centralRatio (n + 1) * z ^ n)
    (t := Set.Ioo (-r) r) (y₀ := 0) (y := t)
    hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun n z _ ↦ hasDerivAt_boundaryCentralTerm n z)
    (fun n z hz ↦ boundaryCentralDeriv_norm_le hr0 hz n)
    (by simp [hrpos]) (by simp) htr
  change HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, boundaryCentralCoeff n * z ^ (n + 1))
    (∑' n : ℕ, centralRatio (n + 1) * t ^ n) t
  exact hderiv
end SquareMaximality.ClosedWalk
