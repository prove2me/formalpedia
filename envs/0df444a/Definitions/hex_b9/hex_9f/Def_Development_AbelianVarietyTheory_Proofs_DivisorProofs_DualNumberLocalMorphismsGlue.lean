-- Prove2me | Definitions.hex_b9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberLocalMorphismsGlue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberLocalMorphismsGlue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:04:10.435414+00:00
-- url     : https://prove2.me/theorems/b99f96f9-5cac-5af8-bdce-c5354fd65aa2
-- title:
--   Dual Number Local Morphisms Glue
-- statement:
--   Definitions and structural lemmas for Dual Number Local Morphisms Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberLocalMorphismsGlue.lean

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_4c.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DualMapSOfIdToRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GlueTanAway
open Limits
variable {L : Type} [CommRing L]
end GlobalTheory.GlueTanAway
namespace GlobalTheory.GlueTanAway
open Limits
end GlobalTheory.GlueTanAway


