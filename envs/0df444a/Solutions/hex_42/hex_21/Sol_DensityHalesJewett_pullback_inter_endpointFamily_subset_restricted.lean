-- Prove2me | solution 1 for DensityHalesJewett.pullback_inter_endpointFamily_subset_restricted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:45.389467+00:00
-- url     : https://prove2.me/submissions/aae4923b-1967-4416-929b-beb03c4a1efd

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by
  intro x hx
  obtain ⟨hxpull, hxinter⟩ := Finset.mem_inter.mp hx
  simp only [restrictedParameterWords, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c hc
  let p : Combinatorics.Line (Fin (k + 1)) (Fin m) := {
    idxFun := fun i ↦ if x i = Fin.last k then none else some (x i)
    proper := ⟨c, if_pos hc⟩
  }
  have hp_last : p (Fin.last k) = x := by
    funext i
    by_cases hi : x i = Fin.last k <;>
      simp only [p, Combinatorics.Line.coe_apply, hi, ↓reduceIte, Option.getD_none,
        Option.getD_some]
  have hp_cast (i : Fin k) : p i.castSucc = replaceLastLetter i x := by
    funext j
    by_cases hj : x j = Fin.last k <;>
      simp only [p, replaceLastLetter, Combinatorics.Line.coe_apply, hj, ↓reduceIte,
        Option.getD_none, Option.getD_some]
  obtain ⟨a, ha⟩ := hfree (Subspace.composeLine V p)
  apply ha
  rw [Subspace.composeLine_apply]
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [hp_cast]
    have hi := IsInsensitive.mem_intersection.mp hxinter i
    simpa only [endpointFamily, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · rw [hp_last]
    simpa only [pullback, Finset.mem_filter, Finset.mem_univ, true_and] using hxpull
end DensityHalesJewett
