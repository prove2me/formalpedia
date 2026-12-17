-- Prove2me | Definitions.hex_41.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:12:54.141261+00:00
-- url     : https://prove2.me/theorems/410de104-3807-5a66-a84d-3d47fe67f840
-- title:
--   Graded Ideal Norm Successive Minimum
-- statement:
--   Definitions and structural lemmas for Graded Ideal Norm Successive Minimum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedIdealNormSuccessiveMinimum.lean

import Mathlib
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBot
import Definitions.hex_5f.hex_61.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_HnStepEqOfNorm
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
namespace GlobalTheory.LieSmooth
end GlobalTheory.LieSmooth


