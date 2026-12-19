-- Prove2me | Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfHyp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:58:56.228089+00:00
-- url     : https://prove2.me/theorems/65dcbd11-a547-57e3-a2e6-f10e5d70a25b
-- title:
--   Cone Law Second Of Hyp
-- statement:
--   Definitions and structural lemmas for Cone Law Second Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawSecondOfHyp.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_21.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegralStatement
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentityStatement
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
namespace GlobalTheory.ThK.LemF
end GlobalTheory.ThK.LemF
end


