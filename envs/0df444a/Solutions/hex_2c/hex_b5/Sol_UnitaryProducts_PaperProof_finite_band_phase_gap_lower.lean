-- Prove2me | solution 1 for UnitaryProducts.PaperProof.finite_band_phase_gap_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:47:32.093406+00:00
-- url     : https://prove2.me/submissions/9406bf53-67f2-43b0-bbc5-358b72ab5e34

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
public import Theorems.hex_6b.hex_1b.Thm_UnitaryProducts_PaperProof_band_phase_gap_lower

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) (hR : Sᶜ.Nonempty)
    {w γ : ℝ} (hwidth : ∀ i j, |θ i - θ j| ≤ w)
    (hgap : ∀ i ∈ S, ∀ j ∈ Sᶜ, γ ≤ |θ i - θ j|) :
    min (2 * π - w) γ ≤ S.inf' hS (fun i ↦ Sᶜ.inf' hR
      (fun j ↦ angularDistance (θ i) (θ j))) := by
  apply Finset.le_inf'
  intro i hi
  apply Finset.le_inf'
  intro j hj
  exact band_phase_gap_lower (hwidth i j) (hgap i hi j hj)
end UnitaryProducts.PaperProof
