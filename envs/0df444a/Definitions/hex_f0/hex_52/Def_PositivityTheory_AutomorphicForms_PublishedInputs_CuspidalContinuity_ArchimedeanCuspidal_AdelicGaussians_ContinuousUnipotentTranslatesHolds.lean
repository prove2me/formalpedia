-- Prove2me | Definitions.hex_f0.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_ContinuousUnipotentTranslatesHolds
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_ContinuousUnipotentTranslatesHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:38.301473+00:00
-- url     : https://prove2.me/theorems/f052f97d-4218-5811-a9a1-ce2a0dc29eb9
-- title:
--   Continuous Unipotent Translates Holds
-- statement:
--   Definitions and structural lemmas for Continuous Unipotent Translates Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/ContinuousUnipotentTranslatesHolds.lean

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Theorems.hex_b1.hex_f1.Thm_GroundTheory_Automorphic_AdelicGLn_isTopologicalGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
namespace Ad3.GA
instance : IsTopologicalGroup G3 := AdelicGLn.isTopologicalGroup ℚ 3
end Ad3.GA


