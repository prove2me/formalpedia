-- Prove2me | Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
-- name    : Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:02:09.570829+00:00
-- url     : https://prove2.me/theorems/29a34f86-448c-5c21-be15-8da49c3571d7
-- title:
--   Translate Trivial Eq One Of Finite Type Points
-- statement:
--   Definitions and structural lemmas for Translate Trivial Eq One Of Finite Type Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/TranslateTrivialEqOneOfFiniteTypePoints.lean

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.GenLimit
section Limit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
end Limit
section Base
variable {S : Scheme.{0}} (A : Over S)
variable [GrpObj A] (L : LB A.left)
end Base
end GlobalTheory.GenLimit
namespace GlobalTheory
open GenLimit
end GlobalTheory


