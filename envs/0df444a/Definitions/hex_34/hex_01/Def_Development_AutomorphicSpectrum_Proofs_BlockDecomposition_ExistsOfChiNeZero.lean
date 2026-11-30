-- Prove2me | Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:51.461166+00:00
-- url     : https://prove2.me/theorems/3401bdbe-b940-55af-a241-c2ffd9ef19cc
-- title:
--   Exists Of Chi Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Of Chi Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
def val (ω : HeckeCharacter k) (u : (FiniteAdeleRing (𝓞 k) k)ˣ) : ℂ := (ω.toIdele (ofFinite u) : ℂ)
def chi (ω : HeckeCharacter k) (M : ℕ) (a : FiniteAdeleRing (𝓞 k) k) : ℂ :=
  if h : ∃ u ∈ finiteIntegralUnits k, InM M (a - (u : FiniteAdeleRing (𝓞 k) k)) then
    val ω h.choose else 0
structure Lvl (ω : HeckeCharacter k) (M₀ M : ℕ) : Prop where
  dvd : M₀ ∣ M
  cond : ∀ u ∈ finiteIntegralUnits k, InM M₀ ((u : FiniteAdeleRing (𝓞 k) k) - 1) →
    ω.toIdele (ofFinite u) = 1
def gFun {ι : Type} (ω : HeckeCharacter k) (M : ℕ) (i₀ : ι) (x : ι → FiniteAdeleRing (𝓞 k) k) : ℂ :=
  if (∀ j, x j ∈ OH k) ∧ (∀ j, j ≠ i₀ → InM M (x j)) then chi ω M (x i₀) else 0
end GlobalTheory.CompanionTheory.RgEisFin


