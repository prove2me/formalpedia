-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.psiOn_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:03.005391+00:00
-- url     : https://prove2.me/submissions/e7e5020c-0f3f-4dab-89b6-46c664c3321d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_ArcSpecialise_psiOn_generic
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val
import Theorems.hex_49.hex_61.Thm_GlobalTheory_PsiEvenPull_app_injective_generic
import Theorems.hex_01.hex_91.Thm_GlobalTheory_PsiEvenPull_val_eq_of_app_injective
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R} {D' : DegPre R'}
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution {W W' : (Spec (CommRingCat.of R)).Opens} (ψ : PsiOn D W) (ψ' : PsiOn D W') (χ : D.X)
    {Z : Scheme.{0}} (r : Z ⟶ W.toScheme) (r' : Z ⟶ W'.toScheme) (h : r ≫ W.ι = r' ≫ W'.ι) {z : Z} {J}
    (hJ : Good D.P.L z J) : val (ψ.psi χ) r z J = val (ψ'.psi χ) r' z J := by
  let m := (Spec (CommRingCat.of R)).homOfLE (inf_le_left : W ⊓ W' ≤ W)
  let m' := (Spec (CommRingCat.of R)).homOfLE (inf_le_right : W ⊓ W' ≤ W')
  have f₁ : m ≫ W.ι = (W ⊓ W').ι := Scheme.homOfLE_ι _ _
  have f₂ : m' ≫ W'.ι = (W ⊓ W').ι := Scheme.homOfLE_ι _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Z ⟶ (W ⊓ W').toScheme, ρ ≫ (W ⊓ W').ι = r ≫ W.ι :=
    ⟨IsOpenImmersion.lift _ _ (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨(r y).2, (congrArg (fun q => q y ∈ W') h).mpr (r' y).2⟩), IsOpenImmersion.lift_fac _ _ _⟩
  have r₁ : ρ ≫ m = r := by rw [← cancel_mono W.ι, Category.assoc, f₁, hρ]
  have r₂ : ρ ≫ m' = r' := by rw [← cancel_mono W'.ι, Category.assoc, f₂, hρ, h]
  have key := PsiEvenPull.val_eq_of_app_injective D.P.isLB (u := LB.pullGen D.P.L _ _ (ψ.psi χ) m)
    (u' := LB.pullGen D.P.L _ _ (ψ'.psi χ) m') (fun V _ k => Finset.prod_congr rfl fun i _ => by
      show k (m' ≫ W'.ι ≫ (D.c χ).left) ^ _ = k (m ≫ W.ι ≫ (D.c χ).left) ^ _
      rw [← Category.assoc, ← Category.assoc, f₁, f₂])
    (jK R ∣_ (W ⊓ W')) (PsiEvenPull.app_injective_generic _) (pullGen_isGen _ _ _ _ (ψ.psi_gen χ) _)
    (pullGen_isGen _ _ _ _ (ψ'.psi_gen χ) _) (fun y I hI => by
      refine (val_pull hI _ _ _).trans (Eq.trans ?_ (val_pull hI _ _ _).symm)
      exact (psiOn_generic ψ χ _ (jK R ⁻¹ᵁ (W ⊓ W')).ι (by rw [Category.assoc, f₁, morphismRestrict_ι]) hI).trans
        (psiOn_generic ψ' χ _ (jK R ⁻¹ᵁ (W ⊓ W')).ι (by rw [Category.assoc, f₂, morphismRestrict_ι]) hI).symm)
    Z ρ z J hJ
  have k' := (val_pull hJ _ _ _).symm.trans (key.trans (val_pull hJ _ _ _))
  rw [r₁, r₂] at k'
  exact k'
end GlobalTheory.ArcSpecialise
