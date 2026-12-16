-- Prove2me | Definitions.hex_40.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Zact
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_Zact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:19:16.514495+00:00
-- url     : https://prove2.me/theorems/40db566f-4586-500e-8c00-b18e91cdba93
-- title:
--   Zact
-- statement:
--   Definitions and structural lemmas for Zact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/Zact.lean

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_ca.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridRouteKernelEqDetCharactersMulThetaKerneStatement
import Definitions.hex_1a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernelStatement
import Definitions.hex_dd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFramesStatement
import Definitions.hex_ad.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFramesStatement
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSeesawHermitianTripleGridSquareOfStandingStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.SquareDict
end GlobalTheory.SquareDict
end


