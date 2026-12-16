-- Prove2me | Definitions.hex_d9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:16:44.230553+00:00
-- url     : https://prove2.me/theorems/d939daf8-b53f-5810-be7f-6a2a5d5429e1
-- title:
--   Low Definition From Anchor
-- statement:
--   Definitions and structural lemmas for Low Definition From Anchor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowDefinitionFromAnchor.lean

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuLowerBoundLastIndexStatement
import Definitions.hex_7e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoDefiniteBoundGeAnchoredMainTermSubCrudeErrorsStatement
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDimensionLogBoundStatement
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovTop.DefLow
end GlobalTheory.CovTop.DefLow
end


