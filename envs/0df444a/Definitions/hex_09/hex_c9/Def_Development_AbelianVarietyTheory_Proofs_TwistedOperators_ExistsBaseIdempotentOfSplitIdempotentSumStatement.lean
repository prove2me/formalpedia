-- Prove2me | Definitions.hex_09.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSumStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:55:45.647427+00:00
-- url     : https://prove2.me/theorems/09c9f4a9-f7cb-5146-b10c-df7c4e7af597
-- title:
--   Exists Base Idempotent Of Split Idempotent Sum Statement
-- statement:
--   Definitions and structural lemmas for Exists Base Idempotent Of Split Idempotent Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsBaseIdempotentOfSplitIdempotentSumStatement.lean

import Mathlib
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseIdempotentOfSplitIdempotentSum
import Mathlib
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOOneResGCompl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open Formalism.IndefR.Fin.LevelGroupLemmas (resG detAt)


