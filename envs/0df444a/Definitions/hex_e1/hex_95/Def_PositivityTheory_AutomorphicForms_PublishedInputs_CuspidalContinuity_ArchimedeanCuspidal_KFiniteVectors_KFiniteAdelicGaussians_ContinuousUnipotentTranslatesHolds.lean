-- Prove2me | Definitions.hex_e1.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_ContinuousUnipotentTranslatesHolds
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_ContinuousUnipotentTranslatesHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:00.086921+00:00
-- url     : https://prove2.me/theorems/e19598cc-4256-5c4d-83c7-f9a53e2f8ce4
-- title:
--   Continuous Unipotent Translates Holds
-- statement:
--   Definitions and structural lemmas for Continuous Unipotent Translates Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/ContinuousUnipotentTranslatesHolds.lean

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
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
namespace Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
instance : IsTopologicalGroup (G3K K) := AdelicGLn.isTopologicalGroup K 3
end Ad3.K.GA


