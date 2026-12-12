-- Prove2me | Definitions.hex_f0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackSemiAbelianOverNormalDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackSemiAbelianOverNormalDomainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:37.156418+00:00
-- url     : https://prove2.me/theorems/f03f1d28-027e-5af1-9b60-82f2feb69868
-- title:
--   Abelian Scheme Pullback Semi Abelian Over Normal Domain Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Pullback Semi Abelian Over Normal Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemePullbackSemiAbelianOverNormalDomainStatement.lean

import Mathlib
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackSemiAbelianOverNormalDomain
import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical


