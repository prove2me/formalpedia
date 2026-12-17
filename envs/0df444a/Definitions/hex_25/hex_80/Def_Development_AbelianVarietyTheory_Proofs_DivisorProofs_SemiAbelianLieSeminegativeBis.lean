-- Prove2me | Definitions.hex_25.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianLieSeminegativeBis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianLieSeminegativeBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:02.144658+00:00
-- url     : https://prove2.me/theorems/258013d7-3f34-590d-9abe-51f3b3273926
-- title:
--   Semi Abelian Lie Seminegative Bis
-- statement:
--   Definitions and structural lemmas for Semi Abelian Lie Seminegative Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianLieSeminegativeBis.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_67.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InterNumDetNonposSplitTorus_5d88468f172fc0c3
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiNegativeDescendsFieldExtensionCurve
import Definitions.hex_74.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianLieSeminegativeOfNeron
import Definitions.hex_3d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSheafSemiAbelianSemiNegOfIsAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef
end GlobalTheory.Nef


