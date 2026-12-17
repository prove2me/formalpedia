-- Prove2me | Definitions.hex_3d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeInclusionEquivariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:33:08.068486+00:00
-- url     : https://prove2.me/theorems/3db165c1-b3ee-5f17-b7f8-e3ab129e25cc
-- title:
--   Hodge Inclusion Equivariant
-- statement:
--   Definitions and structural lemmas for Hodge Inclusion Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeInclusionEquivariant.lean

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueRight
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackFstComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.AbDatum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AbDatum
open GlobalTheory.HodgeSub GlobalTheory.HodgeSub.Nat GlobalTheory.TanFibre MonObj
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO)
end GlobalTheory.AbDatum


