-- Prove2me | Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:47:26.538122+00:00
-- url     : https://prove2.me/theorems/da371b64-cbe9-59af-8919-9016d3465ef5
-- title:
--   Exists Lattice Vectors Form One Statement
-- statement:
--   Definitions and structural lemmas for Exists Lattice Vectors Form One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeVectorsFormOneStatement.lean

import Mathlib
import Definitions.hex_cf.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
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


