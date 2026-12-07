-- Prove2me | Definitions.hex_08.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzOperatorIntertwines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzOperatorIntertwines
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:13.623492+00:00
-- url     : https://prove2.me/theorems/087932d9-060e-5811-aed5-b3dd8f4e04d2
-- title:
--   Config BSchwartz Operator Intertwines
-- statement:
--   Definitions and structural lemmas for Config BSchwartz Operator Intertwines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBSchwartzOperatorIntertwines.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelAlt
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerArchimedean
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_99.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetSubspaceStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianEqStatement
import Definitions.hex_de.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianIntersectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


