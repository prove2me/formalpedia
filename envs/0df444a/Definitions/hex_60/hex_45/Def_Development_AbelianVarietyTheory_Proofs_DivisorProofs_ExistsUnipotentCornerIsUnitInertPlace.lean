-- Prove2me | Definitions.hex_60.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentCornerIsUnitInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentCornerIsUnitInertPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:39.390089+00:00
-- url     : https://prove2.me/theorems/60452f4b-6f9c-5707-8154-7cd1150ae605
-- title:
--   Exists Unipotent Corner Is Unit Inert Place
-- statement:
--   Definitions and structural lemmas for Exists Unipotent Corner Is Unit Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentCornerIsUnitInertPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_ee.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicGraphUnitaryIsUnitLowerBlockStatement
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceTransversalOfLocalCoreStatement
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfSkewUnipotentMemDoubledLatticeStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertTransv
end GlobalTheory.InertTransv


