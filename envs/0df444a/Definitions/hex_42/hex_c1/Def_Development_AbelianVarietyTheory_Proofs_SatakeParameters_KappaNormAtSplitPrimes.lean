-- Prove2me | Definitions.hex_42.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaNormAtSplitPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaNormAtSplitPrimes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:20:30.36012+00:00
-- url     : https://prove2.me/theorems/42c1c720-2150-5ed5-80fd-1e9fbf7e47ec
-- title:
--   Kappa Norm At Split Primes
-- statement:
--   Definitions and structural lemmas for Kappa Norm At Split Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KappaNormAtSplitPrimes.lean

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace GlobalTheory
end GlobalTheory


