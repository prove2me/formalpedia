-- Prove2me | Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSnc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSnc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:33:08.094354+00:00
-- url     : https://prove2.me/theorems/6227332b-17be-5817-9d21-a60d6f4bf46d
-- title:
--   Exists Boundary Potential Snc
-- statement:
--   Definitions and structural lemmas for Exists Boundary Potential Snc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundaryPotentialSnc.lean

import Mathlib
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGeneratorsStatement
import Definitions.hex_15.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundaryStatement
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.DivSec
open scoped ContDiff
end GlobalTheory.DivSec


