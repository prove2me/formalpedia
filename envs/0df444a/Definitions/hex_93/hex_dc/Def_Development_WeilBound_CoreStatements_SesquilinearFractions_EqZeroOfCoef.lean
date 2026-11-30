-- Prove2me | Definitions.hex_93.hex_dc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_EqZeroOfCoef
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_EqZeroOfCoef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:17:01.028037+00:00
-- url     : https://prove2.me/theorems/93dcc73c-a2de-5f8d-b37c-e3d9dd7d37ea
-- title:
--   Eq Zero Of Coef
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Coef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/EqZeroOfCoef.lean

import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace PositivityTheory.Xgf.DPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
variable {Ix : Type} [Fintype Ix] (x : Ix → D.La) (hx : LinearIndependent (𝓞 E) x) (n : ℕ)
  (hn : ∀ y : D.La, n • y ∈ Submodule.span (𝓞 E) (Set.range x))
def toSpan : D.La →ₗ[𝓞 E] Submodule.span (𝓞 E) (Set.range x) where
  toFun y := ⟨n • y, hn y⟩
  map_add' y y' := Subtype.ext (smul_add _ _ _)
  map_smul' c y := Subtype.ext (smul_comm n c y)
def coef : D.La →ₗ[𝓞 E] (Ix →₀ 𝓞 E) := hx.repr ∘ₗ toSpan D x n hn
end PositivityTheory.Xgf.DPer
end


