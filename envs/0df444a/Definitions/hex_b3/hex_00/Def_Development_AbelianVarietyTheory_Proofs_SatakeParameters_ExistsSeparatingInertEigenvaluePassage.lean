-- Prove2me | Definitions.hex_b3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSeparatingInertEigenvaluePassage
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSeparatingInertEigenvaluePassage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:31:52.690418+00:00
-- url     : https://prove2.me/theorems/b300ef67-9577-52e5-bb27-a73d066765c2
-- title:
--   Exists Separating Inert Eigenvalue Passage
-- statement:
--   Definitions and structural lemmas for Exists Separating Inert Eigenvalue Passage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSeparatingInertEigenvaluePassage.lean

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertTypeEigenvaluesIffLabelEigensystemsRowsStatement
import Definitions.hex_aa.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LiftInertEigenvaluesIffThetaImageEigensystemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TrPass
end GlobalTheory.TrPass
namespace GlobalTheory.TrPass
end GlobalTheory.TrPass
end


