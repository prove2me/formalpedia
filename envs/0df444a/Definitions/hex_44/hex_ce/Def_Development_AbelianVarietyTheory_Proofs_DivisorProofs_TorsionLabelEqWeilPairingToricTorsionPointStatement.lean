-- Prove2me | Definitions.hex_44.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelEqWeilPairingToricTorsionPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelEqWeilPairingToricTorsionPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:44:09.250005+00:00
-- url     : https://prove2.me/theorems/44ce2811-6144-54ed-91de-d27dc56cbc84
-- title:
--   Torsion Label Eq Weil Pairing Toric Torsion Point Statement
-- statement:
--   Definitions and structural lemmas for Torsion Label Eq Weil Pairing Toric Torsion Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelEqWeilPairingToricTorsionPointStatement.lean

import Mathlib
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelEqWeilPairingToricTorsionPoint
import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


