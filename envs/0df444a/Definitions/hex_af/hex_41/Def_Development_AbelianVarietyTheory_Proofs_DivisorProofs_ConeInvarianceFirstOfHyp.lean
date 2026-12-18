-- Prove2me | Definitions.hex_af.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfHyp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T12:27:43.324807+00:00
-- url     : https://prove2.me/theorems/af41c198-3d80-5a29-97e6-202cd0e7a79d
-- title:
--   Cone Invariance First Of Hyp
-- statement:
--   Definitions and structural lemmas for Cone Invariance First Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeInvarianceFirstOfHyp.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_de.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizerStatement
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenTriplesStatement
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTripleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
end GlobalTheory.ThK.LemF


