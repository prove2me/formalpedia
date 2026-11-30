-- Prove2me | solution 1 for GlobalTheory.SecTwist.cmb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:23:48.76516+00:00
-- url     : https://prove2.me/submissions/41356bb7-0110-4143-8199-0becb59ff841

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
theorem _root_.solution {p : Y ⟶ Spec (CommRingCat.of R)} {N : LB Y} {n : ℕ} (b : Fin n → LB.Sec N) (r : Fin n → R)
    (s : LB.Sec N) : Cmb p b r s ↔ ∀ j, s.f j = ∑ i, (Y.presheaf.map (homOfLE le_top).op).hom
      (p.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (r i))) * (b i).f j := by
  have e : ∀ j, ∀ y ∈ N.U j, gs (𝟙 Y) y (N.U j) (∑ i, (Y.presheaf.map (homOfLE le_top).op).hom
      (p.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (r i))) * (b i).f j) =
      ∑ i, Tor.cst p y (r i) * gs (𝟙 Y) y (N.U j) ((b i).f j) := fun j y hy => by
    rw [gs_finsum _ y _ hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gs_mul _ y _ hy]
    exact congrArg (· * _) ((gs_cst p _ (𝟙 Y) y hy (r i)).trans (by rw [Category.id_comp]))
  exact forall_congr' fun j => ⟨fun h => fn_ext fun y hy => (h y hy).trans (e j y hy).symm,
    fun h y hy => (congrArg _ h).trans (e j y hy)⟩
end GlobalTheory.SecTwist
