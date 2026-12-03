-- Prove2me | Definitions.hex_3d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T23:02:00.93815+00:00
-- url     : https://prove2.me/theorems/3deb4448-45b0-5f7b-b745-8f556012b7dd
-- title:
--   Root Height Difference Bound
-- statement:
--   Definitions and structural lemmas for Root Height Difference Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootHeightDifferenceBound.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_7f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Ht.CloseHt
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
section Places
variable {L : Type} [Field L] [NumberField L]
end Places
section Join
variable {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  [∀ k, Fintype (ι₁ k)] [∀ k, Fintype (ι₂ k)]
end Join
section Embed
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {L : Type} [Field L]
end Embed
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
def lineDefect (M R : RootModel Ψ N) (t : ℝ) (j : Option (Ψ × Fin N)) :
    ((Σ k, joinIdx M.ι R.ι k) → ℂ) → ℝ := fun Z =>
  Real.log ((M.line t j).h fun p => Z (joinInl M.ι R.ι p)) -
    Real.log ((R.line 1 j).h fun p => Z (joinInr M.ι R.ι p))
end GlobalTheory.CompanionTheory.Ar.Ht.CloseHt


