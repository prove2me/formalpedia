-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:22:30.96515+00:00
-- url     : https://prove2.me/submissions/4c9ce992-1589-45d9-8d51-d2ce36e236e4

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
import Theorems.hex_09.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_appLE_congr
import Theorems.hex_63.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_ppx_le
import Theorems.hex_dd.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_dualMap_comp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d9.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_bcPmE_fst
import Theorems.hex_1c.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_bcPmE_snd
import Theorems.hex_0b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_gx_ext
import Theorems.hex_54.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_isComb_iff
import Theorems.hex_5e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_pre_prod
import Theorems.hex_44.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_scal_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hA : TanAddSt Xo) {S : Type} [CommRing S] [Algebra c.F S] {p : TRing c.F}
    {yp : FrPt Xo c p.R} {y y' : FrPt Xo c S} {φ : p.R →ₐ[c.F] S} (hyp : FrMap φ yp y) {t : Ix Dw → Sˣ}
    (hb : FrBor t y y') {R : Type} [CommRing R] [Algebra c.F R] {α : p.R →ₐ[c.F] R} {χ : R →ₐ[c.F] S}
    (hχα : χ.comp α = φ) {z : FrPt Xo c R} (hz : FrMap α yp z) (t₀ : Ix Dw → Rˣ)
    (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R)
    (hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩)) (hlow : ∀ τ i j, i < j → M τ i j = 0)
    (ht : ∀ i, χ (t₀ i : R) = t i) (cf : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → S)
    (hcf : ∀ τ i, IsCombAt y.x (y.u τ) (cf τ i) (y'.u τ i)) (hM : ∀ τ i j, χ (M τ i j) = cf τ i j) :
    FrMap χ (wtf_borPt hA z t₀ M hd hlow) y' := by
  obtain ⟨hx1, hu1, pma, hsa, hfa, hga⟩ := hyp
  obtain ⟨hx2, hu2, pmz, hsz, hfz, hgz⟩ := hz
  obtain ⟨hxb, -, pmb, hsb, hfb, hgb⟩ := hb
  have hφ : φ.toRingHom = χ.toRingHom.comp α.toRingHom := by rw [← hχα]; rfl
  have hxz : spMap χ.toRingHom ≫ z.x = y'.x := by
    rw [hx2, ← Category.assoc, spMap_comp_spMap, ← hφ, hxb, hx1]
  have hxy : spMap χ.toRingHom ≫ z.x = y.x := hxz.trans hxb
  refine ⟨hxz.symm, fun τ i => ?_, wtfA_bcPmE χ.toRingHom z.x y'.x hxz, wtfA_bcPmE_snd _ _ _ _,
    wtfA_bcPmE_fst _ _ _ _, fun i h => ?_⟩
  · let D : tEps y.x ⟶ tEps z.x := Over.homMk (spMap (dualMap χ.toRingHom)) (by
      show spMap (dualMap χ.toRingHom) ≫ spMap (algebraMap R (DualNumber R)) ≫ z.x =
        spMap (algebraMap S (DualNumber S)) ≫ y.x
      rw [← Category.assoc, spMap_comp_spMap, dualMap_comp_alg, ← spMap_comp_spMap, Category.assoc, hxy])
    have hM' : ∀ τ i j, χ.toRingHom (M τ i j) = cf τ i j := hM
    have hD : D ≫ wtfA_comb z.x (fun j => wtfA_lt z.x (z.u τ j) (z.tan τ j)) (M τ i) =
        wtfA_comb y.x (fun j => wtfA_lt y.x (y.u τ j) (y.tan τ j)) (cf τ i) := by
      unfold wtfA_comb
      rw [wtfA_pre_prod]
      refine Finset.prod_congr rfl fun j _ => Over.OverMorphism.ext ?_
      show spMap (dualMap χ.toRingHom) ≫ spMap (epsMul (M τ i j)) ≫ z.u τ j = spMap (epsMul (cf τ i j)) ≫ y.u τ j
      rw [hu2 τ j, hu1 τ j, ← Category.assoc, spMap_comp_spMap, dualMap_comp_epsMul, ← spMap_comp_spMap, hM',
        Category.assoc, ← Category.assoc (spMap (dualMap χ.toRingHom)), spMap_comp_spMap, wtf_dualMap_comp, ← hφ]
    rw [← (wtfA_isComb_iff y.x (y.u τ) (y.tan τ) (cf τ i) (y'.u τ i)).1 (hcf τ i), ← hD]
    rfl
  · have hpm : wtfA_bcPmE χ.toRingHom z.x y'.x hxz ≫ pmz = pmb ≫ pma := by
      apply wtfA_gx_ext
      · rw [Category.assoc, hfz, ← Category.assoc, wtfA_bcPmE_fst, Category.assoc, spMap_comp_spMap, ← hφ,
          Category.assoc, hfa, ← Category.assoc, hfb]
      · rw [Category.assoc, hsz, wtfA_bcPmE_snd, Category.assoc, hsa, hsb]
    have hfb' : pmb ≫ (fst (Over.mk y.x) Xo.univ.t.G).left =
        (fst (Over.mk y'.x) Xo.univ.t.G).left ≫ spMap (RingHom.id S) := by
      rw [wtfA_spMap_id]
      exact hfb.trans (Category.comp_id _).symm
    have hz1 := wtf_ppx_le pmz hsz i
    have hy1 := wtf_ppx_le pma hsa i
    have hb1 := wtf_ppx_le pmb hsb i
    show ((wtfA_bcPmE χ.toRingHom z.x y'.x hxz).appLE _ _ h).hom (scal z.x (t₀ none : R) i * z.s.f i) = _
    refine (map_mul _ _ _).trans ?_
    refine (congrArg₂ (· * ·) (wtfA_scal_pull χ.toRingHom _ (wtfA_bcPmE_fst _ _ _ _) _ i h) rfl).trans ?_
    rw [← hgb i hb1]
    refine Eq.trans ?_ (map_mul _ _ _).symm
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [wtfA_scal_pull (RingHom.id S) pmb hfb' _ i hb1]
      exact congrArg (fun a => scal y'.x a i) (ht none)
    · rw [← hgz i hz1, ← hga i hy1]
      have c1 := congrArg (fun F => F.hom (yp.s.f i))
        (Scheme.Hom.appLE_comp_appLE (wtfA_bcPmE χ.toRingHom z.x y'.x hxz) pmz _ _ _ hz1 h)
      have c2 := congrArg (fun F => F.hom (yp.s.f i)) (Scheme.Hom.appLE_comp_appLE pmb pma _ _ _ hy1 hb1)
      have c3 := congrArg (fun F => CommRingCat.Hom.hom F (yp.s.f i))
        (wtf_appLE_congr hpm ((PPx yp.x).U i) ((PPx y'.x).U i)
          (h.trans ((TopologicalSpace.Opens.map (wtfA_bcPmE χ.toRingHom z.x y'.x hxz).base).map
            (homOfLE hz1)).le) (hb1.trans ((TopologicalSpace.Opens.map pmb.base).map (homOfLE hy1)).le))
      exact c1.trans (c3.trans c2.symm)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
