-- Prove2me | Definitions.hex_c1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalZetaIdentityShift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalZetaIdentityShift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:36:10.906874+00:00
-- url     : https://prove2.me/theorems/c1478d01-18e4-5b3f-bc3d-038b4c4a9878
-- title:
--   Matched Local Zeta Identity Shift
-- statement:
--   Definitions and structural lemmas for Matched Local Zeta Identity Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedLocalZetaIdentityShift.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplitStatement
import Definitions.hex_61.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneScalarIdentityStatement
import Definitions.hex_c4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneScalarRelationStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKOrthACusp
end GlobalTheory.ThKOrthACusp


