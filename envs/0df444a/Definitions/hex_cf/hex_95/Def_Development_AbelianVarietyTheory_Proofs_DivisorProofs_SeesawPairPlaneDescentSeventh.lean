-- Prove2me | Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSeventh
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSeventh
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:50:22.24401+00:00
-- url     : https://prove2.me/theorems/cf952d80-ec81-596c-a7fd-732d5c103177
-- title:
--   Seesaw Pair Plane Descent Seventh
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Plane Descent Seventh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSeventh.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFourthStatement
import Definitions.hex_1d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEleventhStatement
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairHyperbolicPlane
import Definitions.hex_b5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTwelfthStatement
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
noncomputable section
namespace GlobalTheory.ThKBoundW
end GlobalTheory.ThKBoundW
end


