-- Prove2me | solution 1 for GlobalTheory.veryAmple_lbPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:03:34.7556+00:00
-- url     : https://prove2.me/submissions/15ee2012-f740-4ef1-98b9-2cde2ed6925e

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Theorems.hex_2f.hex_43.Thm_GlobalTheory_VeryAmpleCharts_gs_move
import Theorems.hex_f7.hex_66.Thm_GlobalTheory_VeryAmpleCharts_locus_move
import Theorems.hex_48.hex_75.Thm_GlobalTheory_VeryAmpleCharts_appLE_surjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory
open VeryAmpleCharts
namespace GlobalTheory
theorem _root_.solution : Out.AmpleSt → (∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N : ℕ), 4 ≤ N → ∃ (m : ℕ) (s : Fin (m + 1) → (lbPow P.L N).Sec), (⨆ i, Out.nonzeroLocus (s i) = ⊤) ∧ ∀ i, IsAffineOpen (Out.nonzeroLocus (s i)) ∧ ∃ r : Fin (m + 1) → Γ(P.A.left, Out.nonzeroLocus (s i)), (∀ j k, resG _ (inf_le_right : Out.nonzeroLocus (s i) ⊓ (lbPow P.L N).U k ≤ _) ((s j).f k) = resG _ inf_le_left (r j) * resG _ inf_le_right ((s i).f k)) ∧ ∀ f : Γ(P.A.left, Out.nonzeroLocus (s i)), ∃ F : MvPolynomial (Fin (m + 1)) K, f = MvPolynomial.eval₂ (RingHom.comp (P.A.hom.appLE ⊤ _ le_top).hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) r F) := by
  intro hA K _ _ P N hN
  obtain ⟨m, s, hcov, hs⟩ := (hA (Sp K) P N hN).2 ⊤ (isAffineOpen_top _)
  have : IsIso (P.A.hom ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso (P.A.left.topIso).hom)
  let ψ := inv (P.A.hom ⁻¹ᵁ ⊤).ι
  have hψ : ψ ≫ (P.A.hom ⁻¹ᵁ ⊤).ι = 𝟙 _ := IsIso.inv_hom_id _
  have loc := fun i => locus_move P.L N hψ P.isLB (s i)
  refine ⟨m, fun i => move P.L N hψ (s i), ?_, fun i => ?_⟩
  · refine top_le_iff.1 fun y _ => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show ψ y ∈ ⨆ i, Out.nonzeroLocus (s i) by rw [hcov]; trivial)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, by rw [loc]; exact hi⟩
  obtain ⟨haff, r, hr, hsurj⟩ := hs i
  refine ⟨by rw [loc]; exact haff.preimage ψ, fun j => (ψ.appLE _ _ (loc i).le).hom (r j),
    fun j k => fn_ext fun y hy => ?_, fun f => ?_⟩
  · have hm : ψ y ∈ Out.nonzeroLocus (s i) ⊓ (Out.powOver P.A P.L ⊤ N).U (fun _ => k PUnit.unit) :=
      ⟨(loc i).le hy.1, chart_le P.L N hψ k hy.2⟩
    have e := congrArg (gs ψ y _) (hr j (fun _ => k PUnit.unit))
    rw [gs_res _ y _ hm, gs_mul _ y _ hm, gs_res _ y _ hm, gs_res _ y _ hm] at e
    refine (gs_res _ y _ hy _).trans ((gs_move P.L N hψ _ k y hy.2).trans (e.trans (Eq.symm
      ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
      ((gs_res _ y _ hy _).trans ((gs_appLE ψ _ _ _ (𝟙 _) y hy.1 _).trans (congrArg (fun q => gs q y _ _) (Category.id_comp ψ))))
      ((gs_res _ y _ hy _).trans (gs_move P.L N hψ _ k y hy.2)))))))
  · obtain ⟨d, rfl⟩ := appLE_surjective (ψ := ψ) _ _ (loc i) f
    obtain ⟨p, rfl⟩ := hsurj d
    let c : Γ((⊤ : (Sp K).Opens).toScheme, ⊤) ⟶ CommRingCat.of K :=
      (Sp K).topIso.inv.appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    have w : ψ ≫ P.A.hom ∣_ ⊤ = P.A.hom ≫ (Sp K).topIso.inv := by
      rw [← cancel_mono (⊤ : (Sp K).Opens).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hψ,
        Category.id_comp, Category.assoc]
      exact (Category.comp_id _).symm.trans (congrArg _ (Sp K).topIso.inv_hom_id.symm)
    have w' : (P.A.hom ∣_ ⊤).appLE ⊤ (Out.nonzeroLocus (s i)) le_top ≫ ψ.appLE _ _ (loc i).le =
        c ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ P.A.hom.appLE ⊤ _ le_top := by
      have aux : ∀ {a b : P.A.left ⟶ (⊤ : (Sp K).Opens).toScheme} (_ : a = b) (V : P.A.left.Opens) h h',
          a.appLE ⊤ V h = b.appLE ⊤ V h' := by
        intro a b e V h h'; subst e; rfl
      simp only [c, Category.assoc, Iso.hom_inv_id_assoc]
      exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).trans
        ((aux w _ _ _).trans (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm)
    refine ⟨MvPolynomial.map c.hom p, ?_⟩
    rw [MvPolynomial.eval₂_map]
    exact (MvPolynomial.map_eval₂Hom _ _ _ p).trans
      (congrArg (fun q => MvPolynomial.eval₂ q (fun j => (ψ.appLE _ _ (loc i).le).hom (r j)) p)
        (congrArg CommRingCat.Hom.hom w'))
end GlobalTheory
