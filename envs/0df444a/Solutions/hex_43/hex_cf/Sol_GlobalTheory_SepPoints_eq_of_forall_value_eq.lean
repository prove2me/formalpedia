-- Prove2me | solution 1 for GlobalTheory.SepPoints.eq_of_forall_value_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:32:10.167288+00:00
-- url     : https://prove2.me/submissions/76901545-288e-4501-8d47-45f82de5ccb8

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5a.hex_65.Thm_GlobalTheory_SepPoints_eq_of_sameGerms
import Theorems.hex_8a.hex_ba.Thm_GlobalTheory_SepPoints_associated_of_isValueAt
import Theorems.hex_70.hex_89.Thm_GlobalTheory_SepPoints_exists_isValueAt
import Theorems.hex_a6.hex_ed.Thm_GlobalTheory_SepPoints_exists_sec_meetsFibres
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
namespace GlobalTheory.SepPoints
theorem _root_.solution : (∀ (X S : Scheme.{0}) (f : X ⟶ S), Smooth f → GeometricallyConnected f → GeometricallyIntegral f) → (∀ (S : Scheme.{0}) (P : PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → SecBaseChangeSt → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n → IsFinite (mulA P.A n).left ∧ Flat (mulA P.A n).left ∧ Surjective (mulA P.A n).left ∧ (IsUnit (n : Γ(S, ⊤)) → Etale (mulA P.A n).left)) → ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 3 ≤ n → ∀ (T : Over S) [IsLocallyNoetherian T.left] (x y : T ⟶ P.A) (τx : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => (n : ℤ)))) (τy : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => y.left) (fun _ => (n : ℤ)))), τx.IsGen → τy.IsGen → (∀ (T' : Over S) [IsAffine T'.left] (h : T' ⟶ T) (s : LB.Sec (LPow P.A P.L n T')) (vx vy : Γ(T'.left, ⊤)), IsValueAt P.A P.L n s (h ≫ x) (LB.pullGen P.L _ _ τx h.left) vx → IsValueAt P.A P.L n s (h ≫ y) (LB.pullGen P.L _ _ τy h.left) vy → vx = vy) → x = y := by
  intro hGI hC hS hM S _ P n hn T _ x y τx τy hx hy H
  have := P.isAb.comm
  have := P.isAb.smooth
  have := hGI _ _ P.A.hom P.isAb.smooth P.isAb.geomConnected
  obtain ⟨t, ht⟩ := hC S P P.L P.isLB
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := (hM S P m (by omega)).2.2.1
  have hG : SameGerms P.L (m + 2) x y := by
    intro T' _ h s z J hJ
    obtain ⟨vx, hvx⟩ := exists_isValueAt P.isLB s (h ≫ x) (LB.pullGen P.L _ _ τx h.left)
      (DVR.pullGen_isGen _ _ _ _ hx _)
    obtain ⟨vy, hvy⟩ := exists_isValueAt P.isLB s (h ≫ y) (LB.pullGen P.L _ _ τy h.left)
      (DVR.pullGen_isGen _ _ _ _ hy _)
    obtain rfl := H T' h s vx vy hvx hvy
    exact (associated_of_isValueAt s _ _ _ hvx z J hJ).trans
      (associated_of_isValueAt s _ _ _ hvy z J hJ).symm
  refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun p => ?_)
  obtain ⟨V, hV, θ, hθ⟩ := exists_sec_meetsFibres hS P (T.hom p)
  obtain ⟨U, hU, hp, hle⟩ := exists_isAffineOpen_mem_and_subset (X := T.left) (U := T.hom ⁻¹ᵁ V)
    (x := p) hV
  refine ⟨U, hp, ?_⟩
  have : IsNoetherianRing Γ(T.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let g : Over.mk (Y := Spec (CommRingCat.of Γ(T.left, U))) (hU.fromSpec ≫ T.hom) ⟶ T :=
    Over.homMk hU.fromSpec rfl
  let v : Over.mk (Y := Spec (CommRingCat.of Γ(T.left, U))) (hU.fromSpec ≫ T.hom) ⟶
      overRes (T := baseOver S) V :=
    Over.homMk (IsOpenImmersion.lift V.ι (hU.fromSpec ≫ T.hom) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hle ((Set.ext_iff.1 hU.range_fromSpec _).1 ⟨q, rfl⟩)))
      ((congrArg (_ ≫ ·) (Category.comp_id V.ι)).trans (IsOpenImmersion.lift_fac _ _ _))
  have e := congrArg (fun q => q.left)
    (eq_of_sameGerms θ P.isLB P.ktriv t ht hθ m _ _ v _ _ (hG.comp g))
  have e' : hU.fromSpec ≫ x.left = hU.fromSpec ≫ y.left := e
  rw [← hU.isoSpec_inv_ι, Category.assoc, Category.assoc, cancel_epi] at e'
  exact e'
end GlobalTheory.SepPoints
