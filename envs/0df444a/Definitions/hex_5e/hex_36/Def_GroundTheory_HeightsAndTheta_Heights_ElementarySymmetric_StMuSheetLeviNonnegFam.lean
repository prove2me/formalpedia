-- Prove2me | Definitions.hex_5e.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StMuSheetLeviNonnegFam
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StMuSheetLeviNonnegFam
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:27:45.022169+00:00
-- url     : https://prove2.me/theorems/5e365b96-ec71-5e45-b8ec-2694c77c54c7
-- title:
--   St Mu Sheet Levi Nonneg Fam
-- statement:
--   Definitions and structural lemmas for St Mu Sheet Levi Nonneg Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StMuSheetLeviNonnegFam.lean

import Mathlib
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Definitions.hex_17.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StStokesLimitFam
import Definitions.hex_e6.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuSheetLeviNonneg
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
def MuSheetLeviNonnegFam.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (X : ComponentFamilySetting D)
    (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ)),
    IsGoodProj (mCoordIdeal D.y) Q →
      ∀ᵐ y : Fin D.n → ℂ, ∀ (w : ((k : K) → ι k) → ℂ) (γ : (Fin D.n → ℂ) → (Σ k, ι k) → ℂ),
        IsSheet (mCoordIdeal D.y) Q y w γ →
          ContDiffAt ℝ 2 (fun y' => phMu X.H (γ y')) y ∧
            ∀ v : Fin D.n → ℂ, 0 ≤ leviForm (fun y' => phMu X.H (γ y')) y v
section Bridge
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K]
  {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type}
  [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E}
  {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
end Bridge
namespace Line
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
end Line
end GroundTheory.Heights₂.Heights.NineStatements


