-- Prove2me | Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:35.615106+00:00
-- url     : https://prove2.me/theorems/5baab525-a86f-5aea-9f68-0c6ff696e2be
-- title:
--   Config BTriple Compare Statement
-- statement:
--   Definitions and structural lemmas for Config BTriple Compare Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBTripleCompareStatement.lean

import Mathlib
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompare
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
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
open GlobalTheory.Doubling (absE)


