-- Prove2me | Definitions.hex_a2.hex_2a.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentSchwartzLocallyConstant
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnipotentSchwartzLocallyConstant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:36:36.48473+00:00
-- url     : https://prove2.me/theorems/a22a1d57-8047-5a27-881d-ecc931b7ccb7
-- title:
--   Unipotent Schwartz Locally Constant
-- statement:
--   Definitions and structural lemmas for Unipotent Schwartz Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentSchwartzLocallyConstant.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


