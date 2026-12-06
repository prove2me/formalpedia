-- Prove2me | Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOneOfMemLocalUnitBallSide
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOneOfMemLocalUnitBallSide
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:52.731359+00:00
-- url     : https://prove2.me/theorems/814cb50d-816c-5d9e-b524-ebc82a4048ea
-- title:
--   Norm Le One Of Mem Local Unit Ball Side
-- statement:
--   Definitions and structural lemmas for Norm Le One Of Mem Local Unit Ball Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLeOneOfMemLocalUnitBallSide.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_31.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulMemSupLatticeOfMemLocalUnitBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.GeoTie


