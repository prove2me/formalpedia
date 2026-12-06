-- Prove2me | Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUAlphaH
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUAlphaH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:59:13.782738+00:00
-- url     : https://prove2.me/theorems/f42f35cb-4bd0-5ecc-a9ba-b71fb237b03e
-- title:
--   Exists Hecke UAlpha H
-- statement:
--   Definitions and structural lemmas for Exists Hecke UAlpha H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeUAlphaH.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_21.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFinPartILocFEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
namespace GlobalTheory.FunObj.SqNum
end GlobalTheory.FunObj.SqNum


