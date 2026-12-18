-- Prove2me | Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T22:52:52.922481+00:00
-- url     : https://prove2.me/theorems/2a3baad1-5940-5187-bde0-f66de904e9b6
-- title:
--   Omega Root Statement Statement
-- statement:
--   Definitions and structural lemmas for Omega Root Statement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaRootStatementStatement.lean

import Mathlib
import Definitions.hex_4e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT


