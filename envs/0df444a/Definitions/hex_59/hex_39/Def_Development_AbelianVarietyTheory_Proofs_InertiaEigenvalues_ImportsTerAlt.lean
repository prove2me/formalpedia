-- Prove2me | Definitions.hex_59.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerAlt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTerAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:41.830132+00:00
-- url     : https://prove2.me/theorems/59391af2-0e18-5026-a38d-701760fd3e8f
-- title:
--   Imports Ter Alt
-- statement:
--   Definitions and structural lemmas for Imports Ter Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsTerAlt.lean

import Mathlib
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands
namespace GlobalTheory.DepthZeroWildInertiaEigenvalues
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end GlobalTheory.DepthZeroWildInertiaEigenvalues
end


