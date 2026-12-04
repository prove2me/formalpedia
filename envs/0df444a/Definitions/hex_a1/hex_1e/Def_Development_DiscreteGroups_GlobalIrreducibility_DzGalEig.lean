-- Prove2me | Definitions.hex_a1.hex_1e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEig
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzGalEig
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:18.226474+00:00
-- url     : https://prove2.me/theorems/a11eb047-1152-5ce7-8d33-3fe0a976248f
-- title:
--   Dz Gal Eig
-- statement:
--   Definitions and structural lemmas for Dz Gal Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalEig.lean

import Mathlib
import Definitions.hex_c7.hex_f6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLTame
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module
set_option linter.all false
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end DiscreteGroups.sglob.DzType
end


