-- Prove2me | Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeightStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:09:30.759253+00:00
-- url     : https://prove2.me/theorems/ee1d2216-ecda-5005-a71a-a7041524b9fc
-- title:
--   Row Div Row Weight Statement
-- statement:
--   Definitions and structural lemmas for Row Div Row Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowDivRowWeightStatement.lean

import Mathlib
import Definitions.hex_5c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeight
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_6d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosOkId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO GlobalTheory.ValCmp


