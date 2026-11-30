-- Prove2me | Definitions.hex_68.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaAdditiveRelations
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaAdditiveRelations
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T02:58:55.97685+00:00
-- url     : https://prove2.me/theorems/685ef082-0ad9-4e75-a26f-ac258ca9b514
-- title:
--   Theta Additive Relations
-- statement:
--   Definitions and structural lemmas for Theta Additive Relations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/ThetaAdditiveRelations.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaAdditiveRelations
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
  {La : Type} [AddCommGroup La] [Module (𝓞 E) La] {g : ℕ}
structure TieBy (A : TorusAt X x) (w0 : 𝓞 E) (φ : La ≃ₗ[𝓞 E] X.Λ) (Pm : La →+ (Fin g → ℂ))
    (Hm : Matrix (Fin g) (Fin g) ℂ) (χ θ : (Fin g → ℂ) → ℂ)
    (β : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] Vsp A.T.dim) : Prop where

  unit : ∀ τ i, ‖dmin X.Gm x τ i‖ = 1
  bij : Function.Bijective β

  lattice : ∀ a, β (Pm a) = A.φ (φ a : Fin r → E)

  form : ∀ z w, hermForm Hm z w = starRingEnd ℂ (Hf (β z) (β w))

  theta : ∀ z, θ z = starRingEnd ℂ (A.s fun _ => β z)

  semi : ∀ a, χ (Pm a) = (A.T.eps (β (Pm a)) : ℂ)

  rankOne_base_weight_eq_cmTheta : A.w0 = w0
def Comparison₂ (A : TorusAt X x) (w0 : 𝓞 E) (φ : La ≃ₗ[𝓞 E] X.Λ) (Pm : La →+ (Fin g → ℂ))
    (Hm : Matrix (Fin g) (Fin g) ℂ) (χ θ : (Fin g → ℂ) → ℂ) : Prop :=
  ∃ β : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] Vsp A.T.dim, TieBy A w0 φ Pm Hm χ θ β
def FramePhase (A : TorusAt X x) : Prop :=
  ∀ τ a, hermC τ.1 X.Gm (col (mat x τ) a) (A.e τ a) = ((ReciprocityTheory.ChartRestriction.G.FD.sgn X.p0 a : ℝ) : ℂ)
namespace TieBy
variable {A : TorusAt X x} {w0 : 𝓞 E} {φ : La ≃ₗ[𝓞 E] X.Λ} {Pm : La →+ (Fin g → ℂ)}
  {Hm : Matrix (Fin g) (Fin g) ℂ} {χ θ : (Fin g → ℂ) → ℂ}
  {β β' : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] Vsp A.T.dim}
end TieBy
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaAdditiveRelations


