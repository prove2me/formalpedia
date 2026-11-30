-- Prove2me | solution 1 for ExoticMean.HahnBanach.Averager.cesaro_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:00.69014+00:00
-- url     : https://prove2.me/submissions/17387ee7-2351-44ed-8155-4fc922c39c41

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open ExoticMean.HahnBanach.Averager
variable {R : Action E} {e : E} {V : Submodule ℝ E}
namespace ExoticMean.HahnBanach.Averager
theorem _root_.solution (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (a : ℝ) (N : ℕ) (hN : 0 < N) (x : E) :
    (cesaro R e V he hV a N hN).op (R.T a x - x) =
      (N : ℝ)⁻¹ • (R.T ((N : ℝ) * a) x - x) := by
  have telescoping : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, R.T ((k : ℝ) * a) (R.T a x - x)) =
        R.T ((n : ℝ) * a) x - x := by
    intro n
    induction n with
    | zero => simp [R.zero_apply]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, map_sub, ← R.add_apply]
      have harg : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by
        push_cast
        ring
      rw [harg]
      abel
  change ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, R.T ((k : ℝ) * a)) (R.T a x - x) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [telescoping]
end ExoticMean.HahnBanach.Averager
