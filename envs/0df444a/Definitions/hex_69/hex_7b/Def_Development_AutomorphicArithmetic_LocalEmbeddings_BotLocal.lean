-- Prove2me | Definitions.hex_69.hex_7b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotLocal
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_BotLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:41.532012+00:00
-- url     : https://prove2.me/theorems/697b1dd0-a85f-561e-9e7c-9e4fb6ab0e6f
-- title:
--   Bot Local
-- statement:
--   Definitions and structural lemmas for Bot Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotLocal.lean

import Mathlib
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotCoord
import Definitions.hex_c3.hex_dd.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMaxCompactEqFrameGramSplitBasis
import Definitions.hex_4d.hex_ce.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalCharConductorLeOfHeckeExponent
import Definitions.hex_69.hex_c2.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsScaledStandardPairSectionsOfMaxCompactTran
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawCharacterConductorAtRamifiedPlaceStatement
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
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
namespace GlobalTheory.BotMatch
variable {D : D7}
end GlobalTheory.BotMatch
end


