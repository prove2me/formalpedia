-- Prove2me | Definitions.hex_05.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTenth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTenth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T22:54:12.399012+00:00
-- url     : https://prove2.me/theorems/05cd204e-5a2f-5293-a799-d839df40098e
-- title:
--   Character Sum Local Constant Tenth
-- statement:
--   Definitions and structural lemmas for Character Sum Local Constant Tenth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantTenth.lean

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeterminingLattice
import Definitions.hex_d7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogClassNumberAtLe
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
namespace GlobalTheory.ChainClassNumbers
end GlobalTheory.ChainClassNumbers


