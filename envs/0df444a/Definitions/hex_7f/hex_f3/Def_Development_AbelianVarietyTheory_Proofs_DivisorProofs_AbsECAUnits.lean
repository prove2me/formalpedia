-- Prove2me | Definitions.hex_7f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsECAUnits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsECAUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:20:13.529487+00:00
-- url     : https://prove2.me/theorems/7ff3a4d6-1263-5117-ad82-92490e198f1e
-- title:
--   Abs ECAUnits
-- statement:
--   Definitions and structural lemmas for Abs ECAUnits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsECAUnits.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
namespace GlobalTheory
end GlobalTheory


