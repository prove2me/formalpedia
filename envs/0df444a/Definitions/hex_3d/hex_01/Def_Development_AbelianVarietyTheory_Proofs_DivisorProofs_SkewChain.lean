-- Prove2me | Definitions.hex_3d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewChain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewChain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:07.292413+00:00
-- url     : https://prove2.me/theorems/3d01a28d-c56b-5e1c-a9a3-85c5df437b3b
-- title:
--   Skew Chain
-- statement:
--   Definitions and structural lemmas for Skew Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewChain.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneComplementIdeal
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
namespace GlobalTheory.ThK.SkewChain
open GlobalTheory.ThK.TowerInt
end GlobalTheory.ThK.SkewChain
end


