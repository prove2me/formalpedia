-- Prove2me | Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrixStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:50:13.298646+00:00
-- url     : https://prove2.me/theorems/d6be58e2-d040-5afc-b57e-52d32aa7168a
-- title:
--   Arch Bound Linear Matrix Statement
-- statement:
--   Definitions and structural lemmas for Arch Bound Linear Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundLinearMatrixStatement.lean

import Mathlib
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrix
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix


