-- Prove2me | Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:49.483981+00:00
-- url     : https://prove2.me/theorems/0f31b7eb-873a-53e0-b486-d5674939cf96
-- title:
--   Ar Mono Reline
-- statement:
--   Definitions and structural lemmas for Ar Mono Reline, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ArMonoReline.lean

import Mathlib
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isConj_pull
import Theorems.hex_55.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isSmoothHerm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.Link
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
def reline (M : RootModel Ψ N) (xdeg : Ψ × Fin N → M.K → ℤ) (x : ℝ → Ψ × Fin N → HermLine M.ι)
    (x_deg : ∀ t r, (x t r).a = xdeg r) (x_smooth : ∀ t r, IsSmoothHerm (x t r))
    (x_conj : ∀ t r, IsConjInvariantH (x t r)) (A : HermLine M.ι) (A_smooth : IsSmoothHerm A)
    (A_conj : IsConjInvariantH A) : RootModel Ψ N :=
  { M with xdeg := xdeg, x := x, x_deg := x_deg, x_smooth := x_smooth, x_conj := x_conj, A := A,
           A_smooth := A_smooth, A_conj := A_conj }
def pullModel (M₀ : RootModel Ψ N) {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
    (y : (Σ k, J k) → Ω) (ha : IsArithVar (mCoordIdeal y) (dimFl Ψ N + 1)) (hb : Birational y)
    {κ : M₀.K → K} {v : (Σ k, M₀.ι k) → Σ k, J k} (hv : IsBlockMap κ v) (δ : ℕ) (hδ : 0 < δ) : RootModel Ψ N where
  K := K
  ι := J
  Ω := Ω
  y := y
  arith := ha
  birational := hb
  xdeg r := pullDeg κ (M₀.xdeg r)
  x t r := pullHerm hv (M₀.x t r)
  x_deg t r := by
    show pullDeg κ (M₀.x t r).a = _
    rw [M₀.x_deg]
  x_smooth t r := Chg.isSmoothHerm_pull hv (M₀.x_smooth t r)
  x_conj t r := Chg.isConj_pull hv (M₀.x_conj t r)
  kA := M₀.kA
  kA_pos := M₀.kA_pos
  A := pullHerm hv M₀.A
  A_smooth := Chg.isSmoothHerm_pull hv M₀.A_smooth
  A_conj := Chg.isConj_pull hv M₀.A_conj
  δ := δ
  δ_pos := hδ
end GlobalTheory.CompanionTheory.Ar.Top.Link


