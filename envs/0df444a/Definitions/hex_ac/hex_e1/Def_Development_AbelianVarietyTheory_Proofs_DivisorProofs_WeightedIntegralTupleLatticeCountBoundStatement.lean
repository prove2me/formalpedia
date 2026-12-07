-- Prove2me | Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralTupleLatticeCountBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralTupleLatticeCountBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:54:03.079456+00:00
-- url     : https://prove2.me/theorems/ace1f4c3-4c14-573f-8ef3-3d49b0104f45
-- title:
--   Weighted Integral Tuple Lattice Count Bound Statement
-- statement:
--   Definitions and structural lemmas for Weighted Integral Tuple Lattice Count Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralTupleLatticeCountBoundStatement.lean

import Mathlib
import Definitions.hex_38.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralTupleLatticeCountBound
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


