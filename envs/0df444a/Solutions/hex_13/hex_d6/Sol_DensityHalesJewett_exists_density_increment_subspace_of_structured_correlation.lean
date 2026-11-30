-- Prove2me | solution 1 for DensityHalesJewett.exists_density_increment_subspace_of_structured_correlation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:24.04469+00:00
-- url     : https://prove2.me/submissions/0b7c3794-1005-4871-ac5f-c43d60f0b20e

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Theorems.hex_21.hex_14.Thm_DensityHalesJewett_exists_finite_structured_tiling
public import Theorems.hex_41.hex_83.Thm_DensityHalesJewett_structured_tiling_density_sum
public import Theorems.hex_3f.hex_96.Thm_DensityHalesJewett_exists_dense_tile_of_density_sum
public import Theorems.hex_ad.hex_ec.Thm_DensityHalesJewett_Subspace_relativeDensity_compose

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k d m n : ℕ}
    (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_tiling : IsInsensitive.intersectionTilingBound k k d
      (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (D : Fin k → Finset (Fin m → Fin (k + 1)))
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by
  obtain ⟨𝒱, h𝒱, hcontained, hpairwise, huncovered⟩ :=
    exists_finite_structured_tiling hk hDHJ hd hδ₀ hδ₁ hm_tiling D hD hDdense
  obtain ⟨W, _, hW⟩ :=
    exists_dense_tile_of_density_sum A V 𝒱 h𝒱 <|
      structured_tiling_density_sum hk hδ₀ A V D hDdense hcorrelation 𝒱
        hcontained hpairwise huncovered
  refine ⟨Subspace.compose V W, ?_⟩
  rwa [Subspace.relativeDensity_compose]
end DensityHalesJewett
