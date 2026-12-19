-- Prove2me | Definitions.hex_2f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactorStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T13:53:05.934877+00:00
-- url     : https://prove2.me/theorems/2f81e953-b41c-5314-9019-f22676fa094f
-- title:
--   Config ATriple Eigen Factor Statement
-- statement:
--   Definitions and structural lemmas for Config ATriple Eigen Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleEigenFactorStatement.lean

import Mathlib
import Definitions.hex_d5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactor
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


