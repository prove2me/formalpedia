-- Prove2me | Definitions.hex_12.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxThetaStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:41:02.065613+00:00
-- url     : https://prove2.me/theorems/12b4f7fa-0b5d-571b-8b2c-930d87394155
-- title:
--   Unitary Finite Local Approx Theta Statement
-- statement:
--   Definitions and structural lemmas for Unitary Finite Local Approx Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFiniteLocalApproxThetaStatement.lean

import Mathlib
import Definitions.hex_ef.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteLocalApproxTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


