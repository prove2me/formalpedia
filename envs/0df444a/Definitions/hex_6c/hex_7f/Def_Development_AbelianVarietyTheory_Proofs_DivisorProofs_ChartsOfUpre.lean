-- Prove2me | Definitions.hex_6c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartsOfUpre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartsOfUpre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T22:55:34.075469+00:00
-- url     : https://prove2.me/theorems/6c7f4dd0-9df0-5050-bf45-b54e0f5cd12c
-- title:
--   Charts Of Upre
-- statement:
--   Definitions and structural lemmas for Charts Of Upre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartsOfUpre.lean

import Mathlib
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_0a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VanishingIdealComapOfIsOpenImmersion
import Definitions.hex_b9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionCompIso
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorArcBlowup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UChartOf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.UChartOf
namespace GlobalTheory.UChartOf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.UChartOf


