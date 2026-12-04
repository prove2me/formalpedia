-- Prove2me | Definitions.hex_cc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChangeStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:22.018558+00:00
-- url     : https://prove2.me/theorems/cc810ebf-8827-5bfa-b84e-b65f12f1fb02
-- title:
--   Moduli Laws Coefficient Field Change Statement
-- statement:
--   Definitions and structural lemmas for Moduli Laws Coefficient Field Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuliLawsCoefficientFieldChangeStatement.lean

import Mathlib
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal


