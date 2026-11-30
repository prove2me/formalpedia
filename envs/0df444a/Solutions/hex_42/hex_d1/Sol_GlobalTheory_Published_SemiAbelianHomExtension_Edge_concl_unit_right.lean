-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.concl_unit_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:39:06.917805+00:00
-- url     : https://prove2.me/submissions/550b3da1-eb0d-40fc-bde8-ef8738566a0d

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Theorems.hex_46.hex_a8.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_concl_of_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
theorem _root_.solution {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (hS : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S) (U : S.Opens) (hU : Dense (U : Set S)) (G : Over S)
    [GrpObj G] (hG : IsSemiAbelian G) (hH : IsSemiAbelian (𝟙_ (Over S))) : Concl U G (𝟙_ (Over S)) := by
  refine concl_of_exists hS U hU G _ hG hH fun f _ => ⟨toUnit G, ?_⟩
  rw [← cancel_mono (Functor.OplaxMonoidal.η (Over.pullback U.ι))]
  exact toUnit_unique _ _
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
