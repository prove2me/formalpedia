-- Prove2me | Definitions.hex_29.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGoodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGoodStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T17:23:59.451911+00:00
-- url     : https://prove2.me/theorems/29af2914-f34c-596e-b6a6-31a5c65ebfd9
-- title:
--   Models Pair Plane Adapted Good Statement
-- statement:
--   Definitions and structural lemmas for Models Pair Plane Adapted Good Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsPairPlaneAdaptedGoodStatement.lean

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsPairPlaneAdaptedGood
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
open GlobalTheory.Doubling (absE)


