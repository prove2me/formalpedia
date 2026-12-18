-- Prove2me | Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitPullbackSemiAbelianModelIdentificationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitPullbackSemiAbelianModelIdentificationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:15:40.582327+00:00
-- url     : https://prove2.me/theorems/b489ba77-2d9b-5eb4-895e-757b8e8213dd
-- title:
--   Trait Pullback Semi Abelian Model Identification Statement
-- statement:
--   Definitions and structural lemmas for Trait Pullback Semi Abelian Model Identification Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraitPullbackSemiAbelianModelIdentificationStatement.lean

import Mathlib
import Definitions.hex_cc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitPullbackSemiAbelianModelIdentification
import Mathlib
import Definitions.hex_8d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameChart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
open GlobalTheory.SiegJoin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HodgeFrameGen
open GlobalTheory.QCoh (pullbackSections)


