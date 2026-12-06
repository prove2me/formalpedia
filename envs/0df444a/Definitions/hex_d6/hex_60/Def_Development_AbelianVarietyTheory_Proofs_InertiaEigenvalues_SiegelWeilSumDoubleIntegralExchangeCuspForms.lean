-- Prove2me | Definitions.hex_d6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilSumDoubleIntegralExchangeCuspForms
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilSumDoubleIntegralExchangeCuspForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:08:00.500462+00:00
-- url     : https://prove2.me/theorems/d660f4de-ddc0-5b83-93af-1db92d5d2570
-- title:
--   Siegel Weil Sum Double Integral Exchange Cusp Forms
-- statement:
--   Definitions and structural lemmas for Siegel Weil Sum Double Integral Exchange Cusp Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilSumDoubleIntegralExchangeCuspForms.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_9b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermStronglyMeasurableStatement
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CountableDoubledHermitianLagrangiansStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
namespace GlobalTheory.RallisExch
end GlobalTheory.RallisExch
namespace GlobalTheory.RallisExch
open scoped GlobalTheory.GaugeEx
end GlobalTheory.RallisExch


