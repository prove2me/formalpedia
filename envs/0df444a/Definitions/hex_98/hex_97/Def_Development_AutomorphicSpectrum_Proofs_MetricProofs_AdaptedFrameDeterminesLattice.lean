-- Prove2me | Definitions.hex_98.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLattice
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameDeterminesLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T17:28:32.214905+00:00
-- url     : https://prove2.me/theorems/989723e7-285a-5c5d-8dfe-1f1ee4322f7d
-- title:
--   Adapted Frame Determines Lattice
-- statement:
--   Definitions and structural lemmas for Adapted Frame Determines Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameDeterminesLattice.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ] {F : UnivFam E Ψ j j' n g Λ}
namespace LatEmb
variable (C : LatEmb F)
def latPt (x : Λ) : Ψ → Fin (j + j') → ℂ := ∑ k, ((C.lam.repr x k : ℤ) : ℝ) • C.bas k
def aPart (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) (y : Ψ → Fin (j + j') → ℂ) (τ : Ψ) : Fin (j + j') → ℂ :=
  A τ *ᵥ Sum.elim (fun i => (C.cinv (A τ) τ *ᵥ y τ) (Sum.inl i)) 0
def bPart (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) (y : Ψ → Fin (j + j') → ℂ) (τ : Ψ) : Fin (j + j') → ℂ :=
  A τ *ᵥ Sum.elim 0 (fun i => (C.cinv (A τ) τ *ᵥ y τ) (Sum.inr i))
def cxStr (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ) (y : Ψ → Fin (j + j') → ℂ) (τ : Ψ) : Fin (j + j') → ℂ :=
  (-Complex.I) • C.aPart A y τ + Complex.I • C.bPart A y τ
end LatEmb
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict


