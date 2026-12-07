-- Prove2me | Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:38.43473+00:00
-- url     : https://prove2.me/theorems/e1c89506-f55f-5d35-9122-f0c77e4d9296
-- title:
--   Invariance Rational To Real Symplectic
-- statement:
--   Definitions and structural lemmas for Invariance Rational To Real Symplectic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvarianceRationalToRealSymplectic.lean

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaRR.RatDense
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Sp Sp.mat den moeb)
variable {g : ℕ}
abbrev Par (g : ℕ) : Type := (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℂ
def numC (Γ : Par g) (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Matrix.of Γ).toBlocks₁₁ * τ + (Matrix.of Γ).toBlocks₁₂
def denC (Γ : Par g) (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Matrix.of Γ).toBlocks₂₁ * τ + (Matrix.of Γ).toBlocks₂₂
def quotC (x : Par g × symMat g) : Fin g → Fin g → ℂ :=
  numC x.1 (tauU x.2) * (denC x.1 (tauU x.2))⁻¹
def actC (Γ : Par g) (s : symMat g) : symMat g := symPart (quotC (Γ, s))
def ofSp (γ : Sp g) : Par g := fun i j => ((γ.1 i j : ℝ) : ℂ)
section Smooth
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ}
end Smooth
end GlobalTheory.ThetaRR.RatDense
namespace GlobalTheory.ThetaRR
end GlobalTheory.ThetaRR


