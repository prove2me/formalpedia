-- Prove2me | Definitions.hex_aa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:46.652375+00:00
-- url     : https://prove2.me/theorems/aa84fb17-edda-5d4a-a9b4-170312ac76f9
-- title:
--   PIntegral Regular On Cover Statement
-- statement:
--   Definitions and structural lemmas for PIntegral Regular On Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PIntegralRegularOnCoverStatement.lean

import Mathlib
import Definitions.hex_8e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCover
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical


