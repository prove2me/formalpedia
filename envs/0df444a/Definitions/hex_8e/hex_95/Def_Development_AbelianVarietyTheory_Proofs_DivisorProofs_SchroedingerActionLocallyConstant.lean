-- Prove2me | Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:51:48.61909+00:00
-- url     : https://prove2.me/theorems/8e952037-6d83-54f8-99ad-1ec6c4d2d644
-- title:
--   Schroedinger Action Locally Constant
-- statement:
--   Definitions and structural lemmas for Schroedinger Action Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerActionLocallyConstant.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
namespace GlobalTheory.SchrLocConst
open Filter Topology
end GlobalTheory.SchrLocConst


