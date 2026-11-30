-- Prove2me | Definitions.hex_5a.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PShortVectorIsotropic
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PShortVectorIsotropic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T02:32:37.214817+00:00
-- url     : https://prove2.me/theorems/5a23d1b0-7a4e-5ab9-8f9f-c0dffd14bd47
-- title:
--   PShort Vector Isotropic
-- statement:
--   Definitions and structural lemmas for PShort Vector Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PShortVectorIsotropic.lean

import Mathlib
import Definitions.hex_21.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_SecondCountableTopologyArchUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


