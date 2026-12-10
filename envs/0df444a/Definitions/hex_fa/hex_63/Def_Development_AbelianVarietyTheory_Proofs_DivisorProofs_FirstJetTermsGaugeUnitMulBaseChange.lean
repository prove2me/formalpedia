-- Prove2me | Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstJetTermsGaugeUnitMulBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstJetTermsGaugeUnitMulBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:11:58.165031+00:00
-- url     : https://prove2.me/theorems/fa6387be-8e03-502a-9792-c8ca7baa2a5d
-- title:
--   First Jet Terms Gauge Unit Mul Base Change
-- statement:
--   Definitions and structural lemmas for First Jet Terms Gauge Unit Mul Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstJetTermsGaugeUnitMulBaseChange.lean

import Mathlib
import Definitions.hex_d5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeWchart
import Definitions.hex_67.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueLinCombChangeOfChartsStatement
import Definitions.hex_e5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValueLinCombChangeOfChartsStatement
import Definitions.hex_f3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionUnitPowValueAtPointCocycleStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberFieldPointMemOpenOfReductionStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueLinearRelationLinCombStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.MBLow.TanGauge
end GlobalTheory.MBLow.TanGauge
end


