-- Prove2me | Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianTermDependsOnlyOnIsotropicMeans
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianTermDependsOnlyOnIsotropicMeans
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:58.637062+00:00
-- url     : https://prove2.me/theorems/b4a2f40d-e57b-5477-a037-49c0d481a194
-- title:
--   Doubled Lagrangian Term Depends Only On Isotropic Means
-- statement:
--   Definitions and structural lemmas for Doubled Lagrangian Term Depends Only On Isotropic Means, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DoubledLagrangianTermDependsOnlyOnIsotropicMeans.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_dc.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntegrandPeriodic
import Definitions.hex_97.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedFrameOfIsotropicColumnsStatement
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFundamentalDomainEqIteratedRationalSplitStatement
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
noncomputable section
namespace GlobalTheory.LagMeans
end GlobalTheory.LagMeans
end


