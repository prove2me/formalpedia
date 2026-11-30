-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushWeight_support_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:46:22.232796+00:00
-- url     : https://prove2.me/submissions/1a2c0938-acb7-4ff4-8c56-57c27858456a

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution (f : AddMonoidAlgebra ℝ G) (z : G) :
    pushWeight f.coeff.support (⇑f.coeff) id z = f.coeff z := by
  simp only [pushWeight, id]
  by_cases hz : z ∈ f.coeff.support
  · rw [Finset.sum_eq_single z (fun j hj hjz => absurd (Finset.mem_filter.mp hj).2 hjz)
      (fun hz' => (hz' (Finset.mem_filter.mpr ⟨hz, rfl⟩)).elim)]
  · rw [Finsupp.notMem_support_iff.mp hz]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    exact absurd (hj2 ▸ hj1) hz
end SumsDifferences.CoupledEntropy
