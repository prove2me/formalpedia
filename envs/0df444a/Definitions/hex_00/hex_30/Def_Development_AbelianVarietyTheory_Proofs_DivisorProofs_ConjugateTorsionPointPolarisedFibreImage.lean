-- Prove2me | Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointPolarisedFibreImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointPolarisedFibreImage
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T03:14:31.047471+00:00
-- url     : https://prove2.me/theorems/0030644e-1c75-58c1-82f7-d5a842964a01
-- title:
--   Conjugate Torsion Point Polarised Fibre Image
-- statement:
--   Definitions and structural lemmas for Conjugate Torsion Point Polarised Fibre Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateTorsionPointPolarisedFibreImage.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackBaseChangeWithSquareStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_86.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPartFibreConjugateIsoMumfordStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Poinc.Sep.ConjFib
end GlobalTheory.Poinc.Sep.ConjFib


