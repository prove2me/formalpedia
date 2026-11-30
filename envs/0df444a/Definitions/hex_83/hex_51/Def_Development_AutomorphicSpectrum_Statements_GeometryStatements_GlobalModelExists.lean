-- Prove2me | Definitions.hex_83.hex_51.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GlobalModelExists
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_GlobalModelExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:00.853755+00:00
-- url     : https://prove2.me/theorems/8351eb3f-de3a-5d6c-a3a0-07df5f62cd9e
-- title:
--   Global Model Exists
-- statement:
--   Definitions and structural lemmas for Global Model Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/GlobalModelExists.lean

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
def GlobalModelExists : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (D : Datum H)
    (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)),
    IsGlobal Xo l c Y ∧ GlobalTheory.CompanionTheory.Ar.SplitComps Y ∧ Nonempty Y.X ∧ 1 ≤ D.p ∧ 1 ≤ D.q
end GlobalTheory.CompanionTheory.Ar.Top


