-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.immBy_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:45.214379+00:00
-- url     : https://prove2.me/submissions/94e05253-9f12-4f6b-b664-89c7890e7154

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Theorems.hex_48.hex_75.Thm_GlobalTheory_VeryAmpleCharts_appLE_surjective
import Theorems.hex_f7.hex_66.Thm_GlobalTheory_VeryAmpleCharts_locus_move
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
private lemma appLE_presheaf_map_eq_presheaf_map_appLE {X Y : Scheme.{0}} (f : X ⟶ Y) {U U' : Y.Opens} {V V' : X.Opens} (hU : U' ≤ U)
    (hV : V' ≤ V) (e : V ≤ f ⁻¹ᵁ U) (e' : V' ≤ f ⁻¹ᵁ U') (a : Γ(Y, U)) :
    (f.appLE U' V' e').hom ((Y.presheaf.map (homOfLE hU).op).hom a) =
      (X.presheaf.map (homOfLE hV).op).hom ((f.appLE U V e).hom a) := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' V' e').hom a = (f.appLE U V e ≫ X.presheaf.map (homOfLE hV).op).hom a
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
private lemma appLE_eq_unfold {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) (a : Γ(Y, U)) : (f.appLE U V e).hom a = (g.appLE U V e').hom a := by
  subst h
  rfl
private lemma appLE_appLE_appLE_eq_appLE_comp_comp {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (U : T.Opens)
    (V : Z.Opens) (W : Y.Opens) (W' : X.Opens) (e₁ : V ≤ h ⁻¹ᵁ U) (e₂ : W ≤ g ⁻¹ᵁ V) (e₃ : W' ≤ f ⁻¹ᵁ W)
    (e : W' ≤ (f ≫ g ≫ h) ⁻¹ᵁ U) (a : Γ(T, U)) :
    (f.appLE W W' e₃).hom ((g.appLE V W e₂).hom ((h.appLE U V e₁).hom a)) = ((f ≫ g ≫ h).appLE U W' e).hom a := by
  change (h.appLE U V e₁ ≫ g.appLE V W e₂ ≫ f.appLE W W' e₃).hom a = _
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_unfold (Category.assoc _ _ _) _ _ _ _ _
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
end GlobalTheory.ZH.CrdMove
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution (hA : Out.AmpleSt) (K : Type) [Field K] (P : Out.PolAV (Sp K)) (N : ℕ) (hN : 4 ≤ N) :
    ∃ (m : ℕ) (s : Fin (m + 1) → (lbPow P.L N).Sec), ImmBy P.A.hom (lbPow P.L N) s Set.univ := by
  have h := (hA (Sp K) P N hN).2
  unfold Out.VeryAmpleAt at h
  obtain ⟨M, s, hcov, hs⟩ := h ⊤ (isAffineOpen_top _)
  have hiso : IsIso (P.A.hom ⁻¹ᵁ ⊤).ι := by
    rw [Scheme.Hom.preimage_top, ← Scheme.topIso_hom]
    infer_instance
  have hψ : inv (P.A.hom ⁻¹ᵁ ⊤).ι ≫ (P.A.hom ⁻¹ᵁ ⊤).ι = 𝟙 _ := IsIso.inv_hom_id _
  have hL : P.L.IsLB := P.isLB
  refine ⟨M, fun i => GlobalTheory.VeryAmpleCharts.move P.L N hψ (s i), ?_, fun i _ => ?_⟩
  · dsimp only
    rw [eq_top_iff]
    intro y _
    have hy : inv (P.A.hom ⁻¹ᵁ ⊤).ι y ∈ (⨆ i, Out.nonzeroLocus (s i)) := by
      rw [hcov]
      trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hy
    obtain ⟨i, hi⟩ := hy
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨i, Set.mem_univ _, (SetLike.ext_iff.1 (GlobalTheory.VeryAmpleCharts.locus_move P.L N hψ hL (s i)) y).2 hi⟩
  · obtain ⟨haff, r, hr, hsurj⟩ := hs i
    have hloc := GlobalTheory.VeryAmpleCharts.locus_move P.L N hψ hL (s i)
    refine ⟨(congrArg IsAffineOpen hloc).mpr (haff.preimage _), ?_⟩
    unfold IsRatio resG constFn
    refine ⟨fun j => ((inv (P.A.hom ⁻¹ᵁ ⊤).ι).appLE _ _ hloc.le).hom (r j), fun j l => ?_, ?_⟩
    · have le : Out.nonzeroLocus (move P.L N hψ (s i)) ⊓ (lbPow P.L N).U l ≤
          inv (P.A.hom ⁻¹ᵁ ⊤).ι ⁻¹ᵁ (Out.nonzeroLocus (s i) ⊓ (Out.powOver P.A P.L ⊤ N).U (fun _ => l PUnit.unit)) :=
        fun y hy => ⟨(SetLike.ext_iff.1 hloc y).1 hy.1, GlobalTheory.VeryAmpleCharts.chart_le P.L N hψ l hy.2⟩
      have e := congrArg ((inv (P.A.hom ⁻¹ᵁ ⊤).ι).appLE _ _ le).hom (hr j (fun _ => l PUnit.unit))
      rw [map_mul, appLE_presheaf_map_eq_presheaf_map_appLE, appLE_presheaf_map_eq_presheaf_map_appLE, appLE_presheaf_map_eq_presheaf_map_appLE] at e
      exact e
    · have hiso0 : IsIso (⊤ : (Sp K).Opens).ι := by
        rw [← Scheme.topIso_hom]
        infer_instance
      rw [eq_top_iff]
      intro f hf
      obtain ⟨g, rfl⟩ := GlobalTheory.VeryAmpleCharts.appLE_surjective (ψ := inv (P.A.hom ⁻¹ᵁ ⊤).ι)
        (Out.nonzeroLocus (s i)) _ hloc f
      obtain ⟨F, rfl⟩ := hsurj g
      clear hf
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
      induction F using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.eval₂_C, RingHom.comp_apply]
        apply Subring.subset_closure
        left
        obtain ⟨x, rfl⟩ := GlobalTheory.VeryAmpleCharts.appLE_surjective (ψ := (⊤ : (Sp K).Opens).ι) ⊤ ⊤
          (Scheme.Hom.preimage_top _).symm a
        refine ⟨(Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom x, ?_⟩
        dsimp only
        have hx : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom x) = x := by
          simp
        rw [hx]
        exact (appLE_eq_unfold (f := P.A.hom)
          (g := inv (P.A.hom ⁻¹ᵁ ⊤).ι ≫ (P.A.hom ∣_ ⊤) ≫ (⊤ : (Sp K).Opens).ι)
          (by rw [morphismRestrict_ι, ← Category.assoc, hψ, Category.id_comp]) ⊤ _ _ (fun _ _ => trivial) x).trans
          (appLE_appLE_appLE_eq_appLE_comp_comp _ _ _ ⊤ _ _ _ _ _ _ (fun _ _ => trivial) x).symm
      | add p q hp hq =>
        rw [MvPolynomial.eval₂_add]
        exact add_mem hp hq
      | mul_X p n hp =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        exact mul_mem hp (Subring.subset_closure (Or.inr ⟨n, rfl⟩))
end GlobalTheory.ZH.CrdMove
