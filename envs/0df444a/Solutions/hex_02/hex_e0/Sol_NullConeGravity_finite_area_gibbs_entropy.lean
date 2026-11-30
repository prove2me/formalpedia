-- Prove2me | solution 1 for NullConeGravity.finite_area_gibbs_entropy
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:37:42.424621+00:00
-- url     : https://prove2.me/submissions/6e09fd5c-56de-4076-b7bd-d336ded81999

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Definitions.hex_a3.hex_20.Def_FuchsThesis_Types_entropy
import Theorems.hex_db.hex_6c.Thm_GirthBethe_Sharp_gibbs_entropy_identity

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) :
    let Z := ∑ i, Real.exp (-s i)
    let p := fun i => Real.exp (-s i) / Z
    0 < Z ∧ (∑ i, p i) = 1 ∧
      FuchsThesis.Types.entropy p = (∑ i, p i * s i) + Real.log Z := by
  classical
  intro Z p
  let w : ι → ℝ := fun i => Real.exp (-s i)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun i _ => Real.exp_pos (-s i)) Finset.univ_nonempty
  have hp : (∑ i, p i) = 1 := by
    change (∑ i, w i / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  refine ⟨hZ, hp, ?_⟩
  have hEntropy := GirthBethe.Sharp.gibbs_entropy_identity w
    (fun i => (Real.exp_pos (-s i)).le) hZ
  change FuchsThesis.Types.entropy p =
    Real.log Z - ∑ i, p i * Real.log (Real.exp (-s i)) at hEntropy
  simp only [Real.log_exp, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at hEntropy
  rw [hEntropy, add_comm]
