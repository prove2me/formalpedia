-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.phiFun_of_globalFns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:11.805598+00:00
-- url     : https://prove2.me/submissions/9af75794-1b60-4fe2-8a72-d321fb982b42

import Definitions.hex_20.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGen
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Theorems.hex_fe.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_fst
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phi_unique
import Theorems.hex_08.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_add
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {D F}
variable (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k)
  (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
include hG hw
omit hG hw
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) : PhiFunStatement := by
  intro R _ _ I D F _ _ k _ p w hw
  choose Φ hΦ using exists_phi hG p w hw D.tau_bimult
  refine ⟨⟨⟨Φ, fun s s' => phi_unique p w (hΦ _) fun α β h T ρ z J hJ => ?_⟩,
    fun ζ s => phi_unique p w (hΦ _) fun α β h T ρ z J hJ => ?_⟩, fun s t => ?_⟩
  · rw [sval_add _ _ _ _ z hJ, sval_add _ _ _ _ z hJ, hΦ s α β h T ρ z J hJ, hΦ s' α β h T ρ z J hJ, add_mul]
  · have e : (ρ ≫ DegPre.trPt D.toPre F p.g.b).left ≫ (fst (TF (R := R) F) D.toPre.P.A).left =
        ρ.left ≫ (fst (TF (R := R) F) D.toPre.P.A).left := by
      rw [← Over.comp_left, Category.assoc, tr_fst, Over.comp_left]
    refine (sval_smul ζ (Φ s) β ρ.left z hJ).trans ?_
    rw [sval_smul _ _ _ _ z hJ, hΦ s α β h T ρ z J hJ, e, _root_.mul_assoc]
  · rw [phiRel_iff hG p w hw]
    exact ⟨fun h => phi_unique p w h (hΦ s), fun h => h ▸ hΦ s⟩
end ReciprocityTheory.ChartRestriction.G.DVR
