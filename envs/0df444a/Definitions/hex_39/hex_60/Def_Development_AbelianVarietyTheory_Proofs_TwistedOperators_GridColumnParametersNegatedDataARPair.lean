-- Prove2me | Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:07.078498+00:00
-- url     : https://prove2.me/theorems/3960a92a-0166-5f8c-8347-1c38f48cd57b
-- title:
--   Grid Column Parameters Negated Data ARPair
-- statement:
--   Definitions and structural lemmas for Grid Column Parameters Negated Data ARPair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridColumnParametersNegatedDataARPair.lean

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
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
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
namespace GlobalTheory.NegPair
def desc (T : Finset ℚ) : List ℚ := (T.sort (· ≤ ·)).reverse
def lowS (S : SPar) (c : ℚ) : Finset ℚ := (S.filter fun p => p.2 = true ∧ p.1 < c).image fun p => c - p.1
def highS (S : SPar) (c : ℚ) : Finset ℚ := (S.filter fun p => p.2 = true ∧ c < p.1).image fun p => c - p.1
def negS (S : SPar) (c : ℚ) : Finset ℚ := (S.filter fun p => p.2 = false).image fun p => c - p.1
end GlobalTheory.NegPair
namespace GlobalTheory.NegPair
open GlobalTheory.Grid
end GlobalTheory.NegPair
namespace GlobalTheory.NegPair
open GlobalTheory.Grid
end GlobalTheory.NegPair
namespace GlobalTheory.NegPair
open GlobalTheory.Grid
end GlobalTheory.NegPair
namespace GlobalTheory.NegPair
open GlobalTheory.Grid
end GlobalTheory.NegPair
namespace GlobalTheory.NegPair
open GlobalTheory.Grid
end GlobalTheory.NegPair


