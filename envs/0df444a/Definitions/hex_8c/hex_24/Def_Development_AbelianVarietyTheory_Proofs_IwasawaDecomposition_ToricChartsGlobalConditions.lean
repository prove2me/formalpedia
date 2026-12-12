-- Prove2me | Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToricChartsGlobalConditions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:15:43.116994+00:00
-- url     : https://prove2.me/theorems/8c24498d-5f51-5497-8898-9d1f14d241fb
-- title:
--   Toric Charts Global Conditions
-- statement:
--   Definitions and structural lemmas for Toric Charts Global Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ToricChartsGlobalConditions.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_3b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrLiftThroughEtaleChartStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialFormOnChartRingStatement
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.GenFan.PhiOrder
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end SlopeTestRemainingChoices
section Cases
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end Cases
section Chart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
end Chart
end GlobalTheory.GenFan.PhiOrder


