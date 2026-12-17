-- Prove2me | Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantPerturbationBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantPerturbationBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:45:23.533489+00:00
-- url     : https://prove2.me/theorems/3eaac88f-b1cc-5d01-832d-ce10716f3f10
-- title:
--   Determinant Perturbation Bound Statement
-- statement:
--   Definitions and structural lemmas for Determinant Perturbation Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantPerturbationBoundStatement.lean

import Mathlib
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantPerturbationBound
import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory


