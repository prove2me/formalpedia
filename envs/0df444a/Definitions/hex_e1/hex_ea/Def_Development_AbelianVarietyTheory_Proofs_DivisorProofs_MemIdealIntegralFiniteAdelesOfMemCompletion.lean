-- Prove2me | Definitions.hex_e1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralFiniteAdelesOfMemCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIdealIntegralFiniteAdelesOfMemCompletion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:52.396215+00:00
-- url     : https://prove2.me/theorems/e1ead1e1-ddc9-5872-a072-64790a2a63a7
-- title:
--   Mem Ideal Integral Finite Adeles Of Mem Completion
-- statement:
--   Definitions and structural lemmas for Mem Ideal Integral Finite Adeles Of Mem Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIdealIntegralFiniteAdelesOfMemCompletion.lean

import Mathlib
import Definitions.hex_6f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IpEqZeroOfHeisEigen
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_ac.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOfFinitePartPowerInverse
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory.SqTop (modT)
open GlobalTheory.BottomIPData (sfB)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat IsFockVec IsSphOff volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip)
open GlobalTheory.Core.Rk.IP (openOff integrand wcoef)
open GlobalTheory.StdLoc (glVol blockIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormRatio
open scoped nonZeroDivisors
open GlobalTheory.CosetOrth
namespace GlobalTheory.CosetOrth
end GlobalTheory.CosetOrth


