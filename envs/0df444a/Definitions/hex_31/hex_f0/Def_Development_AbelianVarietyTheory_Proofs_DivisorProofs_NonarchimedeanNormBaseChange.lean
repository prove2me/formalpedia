-- Prove2me | Definitions.hex_31.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:02:41.442851+00:00
-- url     : https://prove2.me/theorems/31f05197-1af7-5043-9c26-21f01fefb098
-- title:
--   Nonarchimedean Norm Base Change
-- statement:
--   Definitions and structural lemmas for Nonarchimedean Norm Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonarchimedeanNormBaseChange.lean

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_b2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIndexValuationCompatStatement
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
namespace GlobalTheory.LocOrdUp
end GlobalTheory.LocOrdUp


