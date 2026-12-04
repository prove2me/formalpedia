-- Prove2me | Definitions.hex_87.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisIntegrandFactorisesOnLevelCoset
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisIntegrandFactorisesOnLevelCoset
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:56:04.109274+00:00
-- url     : https://prove2.me/theorems/87ed8692-c021-594b-b5e3-9afb1c846adc
-- title:
--   Rallis Integrand Factorises On Level Coset
-- statement:
--   Definitions and structural lemmas for Rallis Integrand Factorises On Level Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RallisIntegrandFactorisesOnLevelCoset.lean

import Mathlib
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulRankWLt
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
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
namespace GlobalTheory.RawLift.Pointwise
end GlobalTheory.RawLift.Pointwise
end


