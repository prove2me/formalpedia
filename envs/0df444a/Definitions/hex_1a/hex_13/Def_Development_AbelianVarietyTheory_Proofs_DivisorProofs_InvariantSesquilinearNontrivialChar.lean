-- Prove2me | Definitions.hex_1a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearNontrivialChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearNontrivialChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:41.014375+00:00
-- url     : https://prove2.me/theorems/1a137156-d527-5aaf-bb24-f93d153dadc2
-- title:
--   Invariant Sesquilinear Nontrivial Char
-- statement:
--   Definitions and structural lemmas for Invariant Sesquilinear Nontrivial Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSesquilinearNontrivialChar.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearNontrivialCharacterStatement
import Definitions.hex_20.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuationStatement
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCosetStatement
import Definitions.hex_eb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxSeparationStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.OffDiagVanish
end GlobalTheory.OffDiagVanish


