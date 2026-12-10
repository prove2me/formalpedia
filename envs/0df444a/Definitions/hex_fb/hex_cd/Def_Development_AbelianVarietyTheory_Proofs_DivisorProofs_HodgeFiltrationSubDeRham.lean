-- Prove2me | Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationSubDeRham
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationSubDeRham
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:30:52.412421+00:00
-- url     : https://prove2.me/theorems/fbcdb3fa-07fe-529d-af62-9736f2a7a811
-- title:
--   Hodge Filtration Sub De Rham
-- statement:
--   Definitions and structural lemmas for Hodge Filtration Sub De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationSubDeRham.lean

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists
import Definitions.hex_39.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplementStatement
import Theorems.hex_d7.hex_fc.Thm_GlobalTheory_DeRhamSheaf_VB_bcBasis_apply
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_DeRhamSheaf_VB_exists_transition
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_DeRhamSheaf_VB_isAbelianScheme_onAff
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_DeRhamSheaf_VB_smooth_onAff
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_UU_TowerEx_exists_transition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeQuotRank
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.DeRhamSheaf.VB (exists_transition isAbelianScheme_onAff smooth_onAff bcBasis bcBasis_apply)
open GlobalTheory.Twist (resM resM_resM resM_smul)
end GlobalTheory.HodgeQuotRank


