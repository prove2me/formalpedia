-- Prove2me | Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:20:48.13448+00:00
-- url     : https://prove2.me/theorems/66c49bec-5e74-58e6-bcaa-a09b72c15028
-- title:
--   Cons Agree
-- statement:
--   Definitions and structural lemmas for Cons Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ConsAgree.lean

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier
namespace GlobalTheory.ConsGeo
abbrev gpt (X : Scheme.{0}) [IsIntegral X] : Sp X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)
def embDeg {K L : Type} [Field K] [Field L] (θ : K →+* L) : ℕ := letI := θ.toAlgebra; Module.finrank K L
def DvrAgree {X₁ X₂ : Scheme.{0}} [IsIntegral X₁] [IsIntegral X₂] (θ : X₂.functionField →+* X₁.functionField)
    (D₁ : CartierDiv X₁) (D₂ : CartierDiv X₂) : Prop :=
  ∀ R : ValuationSubring X₁.functionField, IsDiscreteValuationRing R → ∀ (a : Sp R ⟶ X₁) (b : Sp R ⟶ X₂),
    spMap R.subtype ≫ a = gpt X₁ → spMap R.subtype ≫ b = spMap θ ≫ gpt X₂ →
    ∀ (g₁ : X₁.functionFieldˣ) (g₂ : X₂.functionFieldˣ), D₁.IsEqn (a (closedPoint R)) g₁ →
      D₂.IsEqn (b (closedPoint R)) g₂ → R.valuation g₁ = R.valuation (θ g₂)
end GlobalTheory.ConsGeo
end


