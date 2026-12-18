-- Prove2me | Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartLeastVectorNormLeExpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartLeastVectorNormLeExpStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:36:23.489808+00:00
-- url     : https://prove2.me/theorems/fb3c925d-0148-5f8d-b6b3-a4b358c1e75b
-- title:
--   Weight Part Least Vector Norm Le Exp Statement
-- statement:
--   Definitions and structural lemmas for Weight Part Least Vector Norm Le Exp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartLeastVectorNormLeExpStatement.lean

import Mathlib
import Definitions.hex_21.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartLeastVectorNormLeExp
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory


