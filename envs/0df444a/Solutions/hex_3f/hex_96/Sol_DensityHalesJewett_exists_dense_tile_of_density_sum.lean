-- Prove2me | solution 1 for DensityHalesJewett.exists_dense_tile_of_density_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:34.660555+00:00
-- url     : https://prove2.me/submissions/8daffa5d-757f-40f1-8b90-25ee045e097d

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Theorems.hex_a1.hex_51.Thm_DensityHalesJewett_Subspace_dens_inter_range_eq_relativeDensity_mul_range

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k d m n : ℕ}
    {δ : ℝ} (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (𝒱 : Finset (Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin m)))
    (h𝒱 : 𝒱.Nonempty)
    (hsum : (δ + Parameters.γ k δ / 2) *
        ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) ≤
      ∑ W ∈ 𝒱, ((pullback V A ∩ Subspace.range W).dens : ℝ)) :
    ∃ W ∈ 𝒱,
      δ + Parameters.γ k δ / 2 ≤
        (Subspace.relativeDensity W (pullback V A) : ℝ) := by
  by_contra! h
  apply (not_lt_of_ge hsum)
  calc
    (∑ W ∈ 𝒱, ((pullback V A ∩ Subspace.range W).dens : ℝ)) <
        ∑ W ∈ 𝒱, (δ + Parameters.γ k δ / 2) *
          ((Subspace.range W).dens : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty h𝒱
      intro W hW
      rw [Subspace.dens_inter_range_eq_relativeDensity_mul_range]
      apply mul_lt_mul_of_pos_right (h W hW)
      exact_mod_cast Finset.dens_pos.mpr
        ⟨W (fun _ ↦ 0), Subspace.mem_range.mpr ⟨fun _ ↦ 0, rfl⟩⟩
    _ = (δ + Parameters.γ k δ / 2) *
        ∑ W ∈ 𝒱, ((Subspace.range W).dens : ℝ) := by
      rw [Finset.mul_sum]
end DensityHalesJewett
