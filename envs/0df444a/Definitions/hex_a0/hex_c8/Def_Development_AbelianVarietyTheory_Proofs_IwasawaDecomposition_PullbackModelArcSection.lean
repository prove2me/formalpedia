-- Prove2me | Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSection
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcSection
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:42:10.940016+00:00
-- url     : https://prove2.me/theorems/a0c8c539-5a81-5ac3-86a1-469f94942051
-- title:
--   Pullback Model Arc Section
-- statement:
--   Definitions and structural lemmas for Pullback Model Arc Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcSection.lean

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcComparisonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.PolArc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {W : ValuationSubring ℂ}
end SlopeTestRemainingChoices
end GlobalTheory.PolArc


