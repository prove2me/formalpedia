-- Prove2me | Definitions.hex_68.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescentFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescentFiniteExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:08.40648+00:00
-- url     : https://prove2.me/theorems/688397cd-b035-5933-8106-110df30625cc
-- title:
--   Theta Descent Finite Extension
-- statement:
--   Definitions and structural lemmas for Theta Descent Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaDescentFiniteExtension.lean

import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_80.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackComposite
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
namespace GlobalTheory.ThetaDescent
open Limits (pullback)
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic GlobalTheory.RigSymSubring
end GlobalTheory.ThetaDescent


