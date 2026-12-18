-- Prove2me | Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugateStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:49:39.796823+00:00
-- url     : https://prove2.me/theorems/0170d536-d35b-539a-b962-3e04638a6974
-- title:
--   Unitary Labelling Transport Galois Conjugate Statement
-- statement:
--   Definitions and structural lemmas for Unitary Labelling Transport Galois Conjugate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLabellingTransportGaloisConjugateStatement.lean

import Mathlib
import Definitions.hex_fc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLabellingTransportGaloisConjugate
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLabAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


