-- Prove2me | Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:34.661684+00:00
-- url     : https://prove2.me/theorems/308a52f2-1cf0-5d6f-9684-21c642c8611f
-- title:
--   Number Field
-- statement:
--   Definitions and structural lemmas for Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NumberField.lean

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top
structure RootFlat {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : RootModel Ψ N) (τ : Ψ) where
  F : Type
  [field : Field F]
  [numberField : NumberField F]
  φ : F →+* M.Ω
  overInt : OverInt M.y φ
  A : HermLine M.ι
  A_smooth : IsSmoothHerm A
  S : FlatHerm M.y φ A
  deg : ∑ i, M.xdeg (τ, i) = A.a
  v : ℝ → ((Σ k, M.ι k) → ℂ) → ℝ
  v_inv : ∀ t (c : M.K → ℂ) z, (∀ k, c k ≠ 0) → v t (fun p => c p.1 * z p) = v t z
  v_smooth : ∀ t, SmoothFn (v t)
  prod : ∀ t, 0 < t → ∀ z ∈ mcPts M.P, ∏ i, (M.x t (τ, i)).h z = A.h z * Real.exp (-v t z)
  small : ∀ m : Ψ × Fin N →₀ ℕ, m.degree = dimFl Ψ N →
    Tendsto (fun t => ptsIntegral M.P (pot (monoLines (M.line t) (m.mapDomain some) (dimFl Ψ N))) (v t))
      (𝓝[>] 0) (𝓝 0)
attribute [instance] RootFlat.field RootFlat.numberField
def RootFlat.ht {Ψ : Type} [Fintype Ψ] {N : ℕ} {M : RootModel Ψ N} {τ : Ψ} (R : RootFlat M τ) : ℝ := R.S.ht
def NearRecord (N : ℕ) (bad : Finset ℕ) (rd Lval h : ℝ) : Prop :=
  ∃ (hrec : ℝ) (d v : ℕ → ℝ), |hrec| ≤ N * (3 / 2 * Real.log rd + |Lval| / 2) ∧ h = hrec + ∑ p ∈ bad, d p ∧
    (∀ p ∈ bad, 0 ≤ v p ∧ |d p| ≤ (N / ((p : ℝ) - 1) + N * v p) * Real.log p) ∧
    ∑ p ∈ bad, v p * Real.log p ≤ Real.log rd
end GlobalTheory.CompanionTheory.Ar.Flat


