-- Prove2me | Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:16:54.26225+00:00
-- url     : https://prove2.me/theorems/edd52c71-7fac-59cb-b16f-abffebdf0e66
-- title:
--   Curve Semi Abelian Conjecture
-- statement:
--   Definitions and structural lemmas for Curve Semi Abelian Conjecture, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/CurveSemiAbelianConjecture.lean

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFFCurve
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Conj
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Crv
def CurveSemiAbelianConjecture : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0), PowFns t →
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p], 2 < p →
    ∀ (C : ACurve K) (z : Sp K ⟶ X0) (Y : CurveIn C z), Nonempty C.I →
      (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → (∀ i, FibPF t (centre (Y.x i))) →
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (M : LieModel t.G z V)
      (r : 𝓞 E →+* Module.End K V), M.IsActOf t.act.act r →
    ∀ (T : Type) [Fintype T] (χ : T ⊕ T → (𝓞 E →+* k)), IsSplit χ →
      (∀ τ a, χ (Sum.inr τ) a = χ (Sum.inl τ) (H.bar a)) →
    ∀ (j q : ℕ) (w : T → ℕ → ℝ) (W L : T → ℕ → Submodule K V), 1 ≤ j → 1 ≤ q →
      (∀ τ, W τ 0 = ⊥) → (∀ τ, L τ 0 = ⊥) →
      (∀ τ, W τ j = eigSp r ((algebraMap k K).comp (χ (Sum.inl τ)))) →
      (∀ τ, L τ q = eigSp r ((algebraMap k K).comp (χ (Sum.inr τ)))) → GapCond p j q w →
      0 ≤ lmuNum j q w (fun τ i => (subDeg C (Y.lieLat M) (W τ i) : ℝ))
        (fun τ i => (subDeg C (Y.lieLat M) (L τ i) : ℝ))
end GlobalTheory.CompanionTheory.Ar.Conj


