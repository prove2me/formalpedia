-- Prove2me | solution 2 for GlobalTheory.T.generic_points_finite_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:40.407704+00:00
-- url     : https://prove2.me/submissions/db416dbf-f8de-4def-9c52-a8d3cf7bf556

import Mathlib
import Definitions.hex_f7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsFiniteNonempty
import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_df.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsFiniteNonemptyStatement
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Comps_finite_nonempty_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)), {x : Y.X | ∀ x' : Y.X, x' ⤳ x → x' = x}.Finite ∧ {x : Y.X | ∀ x' : Y.X, x' ⤳ x → x' = x}.Nonempty := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Comps.finite_nonempty_maximal | exact GlobalTheory.CompanionTheory.Ar.Comps.finite_nonempty_maximal | (intros; apply GlobalTheory.CompanionTheory.Ar.Comps.finite_nonempty_maximal <;> assumption)
end _root_.GlobalTheory.T
