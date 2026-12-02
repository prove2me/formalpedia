-- Prove2me | solution 1 for UnitaryProducts.Paper.arcEigenvalueCount_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:37.980813+00:00
-- url     : https://prove2.me/submissions/094af2f2-61f8-4999-b1f5-67312b358826

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
public import Theorems.hex_b8.hex_0a.Thm_UnitaryProducts_Paper_charpoly_evol_roots

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open Classical
namespace UnitaryProducts.Paper
theorem _root_.solution (Λ : 𝕄) (hΛ : Λ.IsHermitian) (α β : ℝ) :
    arcEigenvalueCount (UnitaryProducts.evol Λ 1) α β =
      (Finset.univ.filter (fun i ↦ ∃ θ ∈ Ioo α β,
        Complex.exp (-I*(θ:ℂ)) = Complex.exp (-I*(hΛ.eigenvalues i:ℂ)))).card := by
  classical
  unfold arcEigenvalueCount
  rw [charpoly_evol_roots Λ hΛ, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun i _ ↦
    ⟨fun ⟨θ, hθ, he⟩ ↦ ⟨θ, hθ, he.symm⟩, fun ⟨θ, hθ, he⟩ ↦ ⟨θ, hθ, he.symm⟩⟩
end UnitaryProducts.Paper
