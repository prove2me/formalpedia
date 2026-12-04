-- Prove2me | Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:43:47.679405+00:00
-- url     : https://prove2.me/theorems/cff79689-0736-5fff-ba9e-025649eaed64
-- title:
--   Prime Conditions Selected Set
-- statement:
--   Definitions and structural lemmas for Prime Conditions Selected Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeConditionsSelectedSet.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical


