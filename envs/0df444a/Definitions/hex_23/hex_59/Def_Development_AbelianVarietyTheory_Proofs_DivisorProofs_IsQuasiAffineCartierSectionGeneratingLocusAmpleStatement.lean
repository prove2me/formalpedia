-- Prove2me | Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiAffineCartierSectionGeneratingLocusAmpleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiAffineCartierSectionGeneratingLocusAmpleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:40.437815+00:00
-- url     : https://prove2.me/theorems/23599eaa-2fd9-5c70-b1c3-2b1d598c7466
-- title:
--   Is Quasi Affine Cartier Section Generating Locus Ample Statement
-- statement:
--   Definitions and structural lemmas for Is Quasi Affine Cartier Section Generating Locus Ample Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiAffineCartierSectionGeneratingLocusAmpleStatement.lean

import Mathlib
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiAffineCartierSectionGeneratingLocusAmple
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc


