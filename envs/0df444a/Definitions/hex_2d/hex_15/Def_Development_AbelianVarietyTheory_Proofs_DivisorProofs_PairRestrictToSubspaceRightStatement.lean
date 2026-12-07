-- Prove2me | Definitions.hex_2d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRightStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:19.923204+00:00
-- url     : https://prove2.me/theorems/2d159e57-4058-5c27-b3c0-1023f23ef5c4
-- title:
--   Pair Restrict To Subspace Right Statement
-- statement:
--   Definitions and structural lemmas for Pair Restrict To Subspace Right Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRightStatement.lean

import Mathlib
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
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
open GlobalTheory.Doubling (absE)


