-- Prove2me | Definitions.hex_8f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:51:41.300485+00:00
-- url     : https://prove2.me/theorems/8fd7b302-7839-52c8-968d-7470d8d76182
-- title:
--   Config BLocal Part Stabilizer
-- statement:
--   Definitions and structural lemmas for Config BLocal Part Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartStabilizer.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_cd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstantStatement
import Definitions.hex_e4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstantStatement
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlaceStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.LemF
end GlobalTheory.ThK.LemF
end


