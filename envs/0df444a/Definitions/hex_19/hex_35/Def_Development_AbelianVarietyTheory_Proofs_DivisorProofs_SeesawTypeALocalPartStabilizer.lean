-- Prove2me | Definitions.hex_19.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartStabilizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:18:38.621012+00:00
-- url     : https://prove2.me/theorems/193520ef-2a97-543b-a346-ec587876697a
-- title:
--   Seesaw Type ALocal Part Stabilizer
-- statement:
--   Definitions and structural lemmas for Seesaw Type ALocal Part Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeALocalPartStabilizer.lean

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_2d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactLocalSchwartzStatement
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairLocalPartCaseAStatement
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleAbsPowerIntegrableStatement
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
noncomputable section
namespace GlobalTheory.ConeInteg
end GlobalTheory.ConeInteg
end


