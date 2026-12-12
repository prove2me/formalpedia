-- Prove2me | Definitions.hex_7b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaAdditiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaAdditiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:41.18393+00:00
-- url     : https://prove2.me/theorems/7b66089b-0773-5d67-a077-ffd3d3872c6a
-- title:
--   Anisotropic Theta Additive Statement
-- statement:
--   Definitions and structural lemmas for Anisotropic Theta Additive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaAdditiveStatement.lean

import Mathlib
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaAdditive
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


