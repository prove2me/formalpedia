-- Prove2me | Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:18:13.65513+00:00
-- url     : https://prove2.me/theorems/a10fea1f-ae32-5dbf-b3cc-a44d6a0b4f51
-- title:
--   Has Base Degree Setting
-- statement:
--   Definitions and structural lemmas for Has Base Degree Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/HasBaseDegreeSetting.lean

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.Top
def hhFl (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (II : IntersectionSystem) : RP Ψ N →ₗ[ℝ] ℝ :=
  (basisMonomials (Ψ × Fin N) ℝ).constr ℝ fun m => (-1) ^ m.degree * hFlMono Ψ N II m
def HhTestBound {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (j : ℕ) (hh : RP Ψ N → ℝ) : Prop :=
  hh (testPoly j) ≤ ((dimX Ψ N j : ℝ) + 1) * testDeg Ψ N j *
    (Fintype.card Ψ * ((min j (N - j) : ℕ) / 2 * Real.log (N + 1)))
def RootTower.HasBaseDegreeSetting {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (T : RootTower Ψ N)
    (II : IntersectionSystem) (Ch Cu rd Lval : ℝ) (B : ℕ) (c : T.Comp) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (ι : K → Type) (_ : ∀ k, Fintype (ι k)) (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ Ω)
    (E : Ψ → Type) (_ : ∀ τ, AddCommGroup (E τ)) (_ : ∀ τ, Module Ω (E τ)) (D : ComponentData II Ψ K ι Ω E)
    (O Lt : Type) (_ : CommRing O) (_ : AddCommGroup Lt) (_ : Module O Lt) (X : ComponentSetting D O Lt),
    D.N = N ∧ D.j = T.j ∧ X.rd = rd ∧ X.Lval = Lval ∧
    CuspBundlePos X ∧ MUConjInvariant X ∧ HtInterior Ch X ∧ HtBoundary Ch X ∧ CuspMean Cu X ∧ 0 < degMu X.H ∧
    ArLimExists X.H X.S B ∧
    T.PPc II B c (testPoly T.j) = slX X B * (((dimX Ψ N T.j : ℝ) + 1) * (T.vol c * testDeg Ψ N T.j))
end GlobalTheory.CompanionTheory.Ar.Top


