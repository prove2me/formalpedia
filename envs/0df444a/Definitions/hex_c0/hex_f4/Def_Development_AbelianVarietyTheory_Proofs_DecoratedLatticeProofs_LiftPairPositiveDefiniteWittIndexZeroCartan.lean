-- Prove2me | Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartan
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftPairPositiveDefiniteWittIndexZeroCartan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T00:50:09.748486+00:00
-- url     : https://prove2.me/theorems/c0f49729-5d7b-563e-9679-747337d48db1
-- title:
--   Lift Pair Positive Definite Witt Index Zero Cartan
-- statement:
--   Definitions and structural lemmas for Lift Pair Positive Definite Witt Index Zero Cartan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LiftPairPositiveDefiniteWittIndexZeroCartan.lean

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_21.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicityMapValueKFiniteMemCuspFormsStatement
import Definitions.hex_66.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowestKTypeMemDiscreteSeriesKFiniteVectorsStatement
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.LiftRows GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexOrder
namespace GlobalTheory.PairSetting
end GlobalTheory.PairSetting


