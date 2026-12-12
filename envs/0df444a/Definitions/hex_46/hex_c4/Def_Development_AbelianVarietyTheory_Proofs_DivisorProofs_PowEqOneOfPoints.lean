-- Prove2me | Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:36.904052+00:00
-- url     : https://prove2.me/theorems/46c49ad1-6e5b-593c-b638-fced5a773d86
-- title:
--   Pow Eq One Of Points
-- statement:
--   Definitions and structural lemmas for Pow Eq One Of Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowEqOneOfPoints.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AV.TorsKer
end GlobalTheory.AV.TorsKer


