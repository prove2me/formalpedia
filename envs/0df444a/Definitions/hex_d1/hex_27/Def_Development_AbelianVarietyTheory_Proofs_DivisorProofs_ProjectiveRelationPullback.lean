-- Prove2me | Definitions.hex_d1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:42.528558+00:00
-- url     : https://prove2.me/theorems/d12765b6-125e-56e5-98b2-bc908465de9d
-- title:
--   Projective Relation Pullback
-- statement:
--   Definitions and structural lemmas for Projective Relation Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRelationPullback.lean

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
namespace GlobalTheory.LineQuot
end GlobalTheory.LineQuot
end


