-- Prove2me | Definitions.hex_f0.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:31.842633+00:00
-- url     : https://prove2.me/theorems/f07739e9-3048-5304-b8d3-c1513b85990b
-- title:
--   Arthur Clozel Local SC
-- statement:
--   Definitions and structural lemmas for Arthur Clozel Local SC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ArthurClozelLocalSC.lean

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
def ArthurClozelLocalSC : Prop := LocalBC lbc
end GlobalTheory.Published
end


