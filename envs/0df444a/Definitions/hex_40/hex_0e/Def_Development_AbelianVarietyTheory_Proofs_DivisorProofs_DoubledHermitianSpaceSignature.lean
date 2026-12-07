-- Prove2me | Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignature
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:51:12.373781+00:00
-- url     : https://prove2.me/theorems/400eda9e-9ad2-51ed-bdf4-94c45cc1f1e1
-- title:
--   Doubled Hermitian Space Signature
-- statement:
--   Definitions and structural lemmas for Doubled Hermitian Space Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledHermitianSpaceSignature.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_5e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSetting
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory.ThK.DblKer GlobalTheory.DblWeilCoord
noncomputable section
namespace GlobalTheory.DblHerm
end GlobalTheory.DblHerm


