-- Prove2me | Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerLeftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerLeftStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:31:29.914135+00:00
-- url     : https://prove2.me/theorems/2d02d51e-f9d1-5407-a6f2-1da8faae2b80
-- title:
--   Config BHaar Stabilizer Left Statement
-- statement:
--   Definitions and structural lemmas for Config BHaar Stabilizer Left Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBHaarStabilizerLeftStatement.lean

import Mathlib
import Definitions.hex_fd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerLeft
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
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
open GlobalTheory.ConeSmallUnf


