-- Prove2me | Definitions.hex_d1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalAction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:03.265732+00:00
-- url     : https://prove2.me/theorems/d1f52b20-5dfa-5713-9054-904a3e490bd5
-- title:
--   Line Stabilizer Orthogonal Action
-- statement:
--   Definitions and structural lemmas for Line Stabilizer Orthogonal Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerOrthogonalAction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IwStabCoord
open Matrix GlobalTheory.ThK.UnipDom
end GlobalTheory.IwStabCoord


