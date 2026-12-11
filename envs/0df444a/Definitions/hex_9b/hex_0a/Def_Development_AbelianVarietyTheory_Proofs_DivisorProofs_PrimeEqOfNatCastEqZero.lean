-- Prove2me | Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:42.786652+00:00
-- url     : https://prove2.me/theorems/9b0acae6-512a-5987-ad71-1c60b5ca0e9c
-- title:
--   Prime Eq Of Nat Cast Eq Zero
-- statement:
--   Definitions and structural lemmas for Prime Eq Of Nat Cast Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeEqOfNatCastEqZero.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_a3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBirationalModelSemiAbelianAmpleFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc
end


