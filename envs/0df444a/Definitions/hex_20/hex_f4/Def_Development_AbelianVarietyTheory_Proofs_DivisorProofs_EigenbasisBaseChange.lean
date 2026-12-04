-- Prove2me | Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:00.494472+00:00
-- url     : https://prove2.me/theorems/20f43d31-9564-558e-81b8-0d78acf05926
-- title:
--   Eigenbasis Base Change
-- statement:
--   Definitions and structural lemmas for Eigenbasis Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisBaseChange.lean

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Matrix
namespace GlobalTheory.EigBasisExtend
end GlobalTheory.EigBasisExtend


