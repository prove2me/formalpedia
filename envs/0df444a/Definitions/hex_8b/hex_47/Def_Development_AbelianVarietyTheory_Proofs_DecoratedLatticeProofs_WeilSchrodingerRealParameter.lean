-- Prove2me | Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:26:43.760917+00:00
-- url     : https://prove2.me/theorems/8b474927-d217-5a48-a97a-ce4d4dee0a86
-- title:
--   Weil Schrodinger Real Parameter
-- statement:
--   Definitions and structural lemmas for Weil Schrodinger Real Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilSchrodingerRealParameter.lean

import Mathlib
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValueZeroParabolic
import Definitions.hex_24.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousWeilSchrodingerStandardUnnEvalZeroStatement
import Definitions.hex_f4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockVectorSchrodingerModelIsKFiniteStatement
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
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
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StdUnn.SiegelSection
end GlobalTheory.StdUnn.SiegelSection


