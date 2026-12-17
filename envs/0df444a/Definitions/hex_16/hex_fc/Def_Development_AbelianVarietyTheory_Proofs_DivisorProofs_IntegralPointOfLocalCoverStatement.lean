-- Prove2me | Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:05:57.75041+00:00
-- url     : https://prove2.me/theorems/16fc2bff-d14f-5508-b95d-450b97df6f9b
-- title:
--   Integral Point Of Local Cover Statement
-- statement:
--   Definitions and structural lemmas for Integral Point Of Local Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralPointOfLocalCoverStatement.lean

import Mathlib
import Definitions.hex_da.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCover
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
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


