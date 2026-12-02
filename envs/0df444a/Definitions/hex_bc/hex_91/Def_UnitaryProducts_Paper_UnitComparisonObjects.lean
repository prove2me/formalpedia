-- Prove2me | Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
-- name    : UnitaryProducts_Paper_UnitComparisonObjects
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:56.839335+00:00
-- url     : https://prove2.me/theorems/bc91b445-8576-575b-90a7-49f2f301f5df
-- title:
--   Unit Comparison Objects
-- statement:
--   Definitions and structural lemmas for Unit Comparison Objects, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/UnitComparisonObjects.lean

module
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def unitMultiplierDomain (x : ℂ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → x ≠ 2 * Real.pi * m
def unitComparisonObjects :
    ({x : ℂ // unitMultiplierDomain x} → ℂ) ×
      ((Ω : 𝕄) → (hΩ : Ω.IsHermitian) →
        (∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * Real.pi) → 𝕄 → 𝕄) :=
  (fun x ↦ WalkCut.complexFrameMult x,
    fun Ω hΩ _ E ↦ UnitStepsProse.complexSpectralMultiplier Ω hΩ
      (fun x ↦ WalkCut.complexFrameMult (x : ℂ)) E)
def paperFrameOp (Ω E : 𝕄) : 𝕄 :=
  if hΩ : Ω.IsHermitian then
    if hw : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * Real.pi then
      unitComparisonObjects.2 Ω hΩ hw E
    else 0
  else 0
end UnitaryProducts.Paper


