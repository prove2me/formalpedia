-- Prove2me | Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisUltrametricNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisUltrametricNormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:57:50.481487+00:00
-- url     : https://prove2.me/theorems/49c44fc7-4623-51f0-95c1-69f095643fbd
-- title:
--   Tangent Basis Ultrametric Norm Statement
-- statement:
--   Definitions and structural lemmas for Tangent Basis Ultrametric Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisUltrametricNormStatement.lean

import Mathlib
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisUltrametricNorm
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth


