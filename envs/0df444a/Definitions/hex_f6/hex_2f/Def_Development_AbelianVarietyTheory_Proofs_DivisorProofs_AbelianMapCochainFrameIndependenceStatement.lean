-- Prove2me | Definitions.hex_f6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependenceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:50:04.249476+00:00
-- url     : https://prove2.me/theorems/f62f63c1-1dd4-5beb-8330-85f134b8b1a3
-- title:
--   Abelian Map Cochain Frame Independence Statement
-- statement:
--   Definitions and structural lemmas for Abelian Map Cochain Frame Independence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianMapCochainFrameIndependenceStatement.lean

import Mathlib
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependence
import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory


