-- Prove2me | Definitions.hex_b8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumFixedAlmostAllPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumFixedAlmostAllPlacesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T00:12:17.981878+00:00
-- url     : https://prove2.me/theorems/b88d557d-3afa-545a-b844-7d9ffe54b686
-- title:
--   Vacuum Fixed Almost All Places Statement
-- statement:
--   Definitions and structural lemmas for Vacuum Fixed Almost All Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumFixedAlmostAllPlacesStatement.lean

import Mathlib
import Definitions.hex_6b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumFixedAlmostAllPlaces
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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


