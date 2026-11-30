-- Prove2me | solution 1 for GlobalTheory.SecTwist.perf_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:34:32.398108+00:00
-- url     : https://prove2.me/submissions/659435d3-9914-4c49-9a86-e21c801028c0

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_95.hex_06.Thm_GlobalTheory_SecTwist_gs_finsum
import Theorems.hex_ce.hex_db.Thm_GlobalTheory_SecTwist_gs_cst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution {f : X ⟶ Spec (CommRingCat.of R)} {M : LB X} (Q : Perf f M) (g : R →+* R') {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of R')} (h : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) :
    ∃ E : {v : Fin Q.a → R' // (Q.D₀.map g).mulVec v = 0} ≃ LB.Sec (M.pull π),
      ∀ v i (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z), π (r z) ∈ Q.W i →
        gs r z ((M.pull π).U (fun _ => Q.ch i)) ((E v).f (fun _ => Q.ch i)) =
          ∑ k, Tor.cst (r ≫ f') z (v.1 k) * gs (r ≫ π) z (Q.W i) (Q.u k i) := by
  obtain ⟨E, hE⟩ := Q.sec R' g X' π f' h
  refine ⟨E, fun v i Z r z hz => ?_⟩
  have hz' : r z ∈ π ⁻¹ᵁ Q.W i := hz
  refine (gs_res r z (le_pull M π (Q.le i)) hz' _).symm.trans ((congrArg (gs r z _) (hE v i)).trans ?_)
  rw [gs_finsum r z _ hz']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gs_mul r z _ hz', gs_cst f' _ r z hz', gs_pull r π z _ hz]
end GlobalTheory.SecTwist
