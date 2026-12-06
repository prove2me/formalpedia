-- Prove2me | solution 2 for GlobalTheory.T.exists_nonconstant_rational_curve_nonproper_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:08:05.234778+00:00
-- url     : https://prove2.me/submissions/b77dec65-68f9-4727-998f-7b90b2a61bdc

import Mathlib
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroup
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_7f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonconstantRationalCurveNonproperGroupStatement
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_RatCurve_exists_rational_curve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G], GlobalTheory.SS.SmConn G → ¬ IsProper G.hom → ∃ (P : Polynomial k) (_ : P ≠ 0) (u : Sp (Localization.Away P) ⟶ G.left) (a b : Localization.Away P →ₐ[k] k), u ≫ G.hom = spMap (algebraMap k (Localization.Away P)) ∧ spMap a.toRingHom ≫ u ≠ spMap b.toRingHom ≫ u := by
  first | exact @GlobalTheory.RatCurve.exists_rational_curve | exact GlobalTheory.RatCurve.exists_rational_curve | (intros; apply GlobalTheory.RatCurve.exists_rational_curve <;> assumption)
end _root_.GlobalTheory.T
