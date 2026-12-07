-- Prove2me | Definitions.hex_0f.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelStrongSupp_f9f0ffcdf34bd217
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelStrongSupp_f9f0ffcdf34bd217
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:41:30.203877+00:00
-- url     : https://prove2.me/theorems/0fc78188-c0e2-54a5-9b82-af86bab86228
-- title:
--   Arthur Clozel Strong Supp
-- statement:
--   Definitions and structural lemmas for Arthur Clozel Strong Supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ArthurClozelStrongSupp.lean

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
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
open NumberField IsDedekindDomain ValuativeRel
open GlobalTheory.FunExt
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.Published
def ArthurClozelStrongSupp : Prop := StrongBC lbc
end GlobalTheory.Published
end


