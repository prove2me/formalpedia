-- Prove2me | Definitions.hex_95.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartTheta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T11:45:21.595224+00:00
-- url     : https://prove2.me/theorems/95676899-8eaa-5d51-89b0-04c7dfd50e62
-- title:
--   Config ALocal Part Theta
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartTheta.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfHyp
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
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
namespace GlobalTheory.ThK.InfUnipA
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ThK.InfUnipA


