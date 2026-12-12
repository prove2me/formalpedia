-- Prove2me | Definitions.hex_d7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitaryStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:02:39.842491+00:00
-- url     : https://prove2.me/theorems/d7d76cf7-bbf7-5c90-a887-fbc628ed3e65
-- title:
--   Siegel Weil Doubled Space Of Standard Unitary Statement
-- statement:
--   Definitions and structural lemmas for Siegel Weil Doubled Space Of Standard Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelWeilDoubledSpaceOfStandardUnitaryStatement.lean

import Mathlib
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitary
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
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
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


