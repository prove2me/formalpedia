-- Prove2me | Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:35:57.645044+00:00
-- url     : https://prove2.me/theorems/50b13500-c854-59a1-ba0f-f09eeab9c776
-- title:
--   Flag Point Tangent Base Change
-- statement:
--   Definitions and structural lemmas for Flag Point Tangent Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointTangentBaseChange.lean

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_f3.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsChartIndependence
import Definitions.hex_8f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIso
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieSmooth
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.LieMet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.LieSmooth
end


