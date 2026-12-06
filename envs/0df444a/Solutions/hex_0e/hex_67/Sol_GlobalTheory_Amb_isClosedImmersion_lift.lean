-- Prove2me | solution 1 for GlobalTheory.Amb.isClosedImmersion_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:25.11956+00:00
-- url     : https://prove2.me/submissions/666e05db-f588-4710-94ad-874fe582a906

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb
variable (k : Type) [CommRing k]
namespace GlobalTheory.Amb
theorem _root_.solution {T : Scheme.{0}} (m : ℕ) (n' : ℕ) (n : Fin (m + 1) → ℕ) (a : T ⟶ PSpace k n')
    [IsClosedImmersion a] (b : T ⟶ MP k m n) (h : a ≫ toSpecBase k n' = b ≫ mpStr k m n) :
    IsClosedImmersion (pullback.lift a b h : T ⟶ pullback (toSpecBase k n') (mpStr k m n)) := by
  haveI : IsProper (mpStr k m n) := isProper_mpStr k m n
  haveI : IsSeparated (mpStr k m n) := inferInstance
  haveI : IsSeparated (pullback.fst (toSpecBase k n') (mpStr k m n)) := inferInstance
  haveI : IsClosedImmersion (pullback.lift a b h ≫ pullback.fst (toSpecBase k n') (mpStr k m n)) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp (pullback.lift a b h) (pullback.fst (toSpecBase k n') (mpStr k m n))
end GlobalTheory.Amb
