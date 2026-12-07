-- Prove2me | Definitions.hex_11.hex_6a.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoUnit
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:25:43.219221+00:00
-- url     : https://prove2.me/theorems/116a1946-0ea4-525f-acde-30e28f81408b
-- title:
--   Stage Geo Unit
-- statement:
--   Definitions and structural lemmas for Stage Geo Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StageGeoUnit.lean

import Mathlib
import Definitions.hex_b7.hex_bd.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop
open GlobalTheory.AdelicU (splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StageGeo
end GlobalTheory.StageGeo


