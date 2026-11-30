-- Prove2me | solution 1 for ExoticMean.HahnBanach.difference_annihilable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:48.341428+00:00
-- url     : https://prove2.me/submissions/a08b758a-aee6-495e-91da-4c419d9e4d13

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Theorems.hex_37.hex_6c.Thm_ExoticMean_HahnBanach_Averager_cesaro_difference_bound

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open ExoticMean ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace ExoticMean.HahnBanach
theorem _root_.solution (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V) (a : ℝ) (x : E) :
    R.T a x - x ∈ annihilable R e V := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖ / ε)
  have hNr : 0 < (N : ℝ) :=
    lt_of_le_of_lt (div_nonneg (by positivity) hε.le) hN
  have hNnat : 0 < N := by exact_mod_cast hNr
  refine ⟨Averager.cesaro R e V he hV a N hNnat, ?_⟩
  apply (Averager.cesaro_difference_bound R e V he hV a N hNnat x).trans_lt
  apply (div_lt_iff₀ hNr).mpr
  have h := (div_lt_iff₀ hε).mp hN
  simpa [mul_comm] using h
end ExoticMean.HahnBanach
