-- Prove2me | Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:12:56.884183+00:00
-- url     : https://prove2.me/theorems/50f032cb-4b4b-572c-a7ac-81e51f2f09e7
-- title:
--   Dz Gal Eps
-- statement:
--   Definitions and structural lemmas for Dz Gal Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalEps.lean

import Mathlib
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end DiscreteGroups.sglob.DzType
end


