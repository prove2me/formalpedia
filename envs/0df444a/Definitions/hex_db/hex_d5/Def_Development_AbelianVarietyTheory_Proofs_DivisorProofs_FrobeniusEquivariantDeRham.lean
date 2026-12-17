-- Prove2me | Definitions.hex_db.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEquivariantDeRham
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEquivariantDeRham
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:25:58.381923+00:00
-- url     : https://prove2.me/theorems/dbd5b2a4-f47b-5010-a537-72bba1c1fce1
-- title:
--   Frobenius Equivariant De Rham
-- statement:
--   Definitions and structural lemmas for Frobenius Equivariant De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusEquivariantDeRham.lean

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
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
open GlobalTheory.ConjSeq
end GlobalTheory.AbDatum


