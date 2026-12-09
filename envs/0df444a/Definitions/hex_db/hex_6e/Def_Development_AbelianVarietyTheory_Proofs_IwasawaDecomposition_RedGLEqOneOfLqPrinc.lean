-- Prove2me | Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T17:43:38.412987+00:00
-- url     : https://prove2.me/theorems/db6e4733-2897-5a5b-bf11-3a5f1ecd36ba
-- title:
--   Red GLEq One Of Lq Princ
-- statement:
--   Definitions and structural lemmas for Red GLEq One Of Lq Princ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RedGLEqOneOfLqPrinc.lean

import Mathlib
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
import Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
import Definitions.hex_0a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedPointClassesBijectiveDoubleCosets
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabIffMemConj
import Definitions.hex_90.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsK1PointCongruent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open Formalism.L2.Theta GlobalTheory.Mem.Th Filter Topology MeasureTheory
open GlobalTheory.Mem.ColAd GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2.TC
open Formalism.MainNotions Formalism.L2.Ker Formalism.UG GlobalTheory.Mem.Col2.TopCh
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TopStepPrimes
open IsDedekindDomain.HeightOneSpectrum GlobalTheory.TopStep
end GlobalTheory.TopStepPrimes


