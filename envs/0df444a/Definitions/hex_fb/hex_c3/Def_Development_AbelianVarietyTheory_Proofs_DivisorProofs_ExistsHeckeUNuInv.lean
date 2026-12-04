-- Prove2me | Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:33:58.855719+00:00
-- url     : https://prove2.me/theorems/fbc3e663-d1f1-5c4a-b771-4782246c36d4
-- title:
--   Exists Hecke UNu Inv
-- statement:
--   Definitions and structural lemmas for Exists Hecke UNu Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeUNuInv.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHCharN
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnitsStatement
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterTrivialSubfieldKillsIdeleNormsStatement
import Definitions.hex_87.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedInertKillsUnitsStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomRanksSumLeTwoExponentAddCentreStatement
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvHasInfinityTypeCmTypeStatement
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvUnramifiedOverInertPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
namespace GlobalTheory.BottomNu
end GlobalTheory.BottomNu


