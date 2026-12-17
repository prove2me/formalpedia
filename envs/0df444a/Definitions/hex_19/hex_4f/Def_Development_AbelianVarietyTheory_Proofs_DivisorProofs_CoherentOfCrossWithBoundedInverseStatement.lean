-- Prove2me | Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:59:51.506399+00:00
-- url     : https://prove2.me/theorems/194fab6b-9c83-5999-9f9a-dc01cd4e5413
-- title:
--   Coherent Of Cross With Bounded Inverse Statement
-- statement:
--   Definitions and structural lemmas for Coherent Of Cross With Bounded Inverse Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoherentOfCrossWithBoundedInverseStatement.lean

import Mathlib
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverse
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


