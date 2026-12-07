-- Prove2me | Definitions.hex_d9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFinPartInCompactBoundedDenominator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFinPartInCompactBoundedDenominator
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:13:03.727654+00:00
-- url     : https://prove2.me/theorems/d9db96cb-0d92-5fd8-bf08-be0fcdc8e6c1
-- title:
--   Rational Fin Part In Compact Bounded Denominator
-- statement:
--   Definitions and structural lemmas for Rational Fin Part In Compact Bounded Denominator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalFinPartInCompactBoundedDenominator.lean

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharAnnihilatorOpenSubgroupFinPartCompact
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntegralOfMemIntAE
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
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
noncomputable section
set_option synthInstance.maxHeartbeats 160000
namespace GlobalTheory.BoundedDen
end GlobalTheory.BoundedDen


