-- Prove2me | Definitions.hex_63.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSixthForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSixthForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:35:34.511623+00:00
-- url     : https://prove2.me/theorems/634031a2-1c9d-539b-8907-91f6228b4767
-- title:
--   Seesaw Type BTriple Sixth Form
-- statement:
--   Definitions and structural lemmas for Seesaw Type BTriple Sixth Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleSixthForm.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_0c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfPrintsStatement
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Definitions.hex_38.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdCommOne
import Definitions.hex_17.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlace
import Definitions.hex_8d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPositionTwo
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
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
open scoped Classical
namespace GlobalTheory.ConeStabLv
end GlobalTheory.ConeStabLv


