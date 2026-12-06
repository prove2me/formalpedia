-- Prove2me | Definitions.hex_47.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEigenIsotropicVectorLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEigenIsotropicVectorLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:00:34.896643+00:00
-- url     : https://prove2.me/theorems/472c7db8-3fa9-5826-b759-fad2b2d39cdb
-- title:
--   Unitary Eigen Isotropic Vector Local Statement
-- statement:
--   Definitions and structural lemmas for Unitary Eigen Isotropic Vector Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryEigenIsotropicVectorLocalStatement.lean

import Mathlib
import Definitions.hex_2c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEigenIsotropicVectorLocal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


