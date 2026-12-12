-- Prove2me | Definitions.hex_28.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianLatticeThetaIntegralBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianLatticeThetaIntegralBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:00.836583+00:00
-- url     : https://prove2.me/theorems/28ca277f-c83d-5295-a5b1-7e6220b6a833
-- title:
--   Lagrangian Lattice Theta Integral Bound Statement
-- statement:
--   Definitions and structural lemmas for Lagrangian Lattice Theta Integral Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianLatticeThetaIntegralBoundStatement.lean

import Mathlib
import Definitions.hex_68.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianLatticeThetaIntegralBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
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
open scoped Classical


