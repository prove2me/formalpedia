-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.formPt_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:13:32.615448+00:00
-- url     : https://prove2.me/submissions/24ec43e7-fcbf-4838-8cbc-a863482cd0de

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_25.hex_5b.Thm_GlobalTheory_PlaceFormPt_one_left
import Theorems.hex_cd.hex_d2.Thm_GlobalTheory_PlaceFormPt_push_mul_left
import Theorems.hex_b1.hex_64.Thm_GlobalTheory_PlaceFormPt_push_one_left
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceFormPt_coord_one
import Theorems.hex_f4.hex_dc.Thm_GlobalTheory_PlaceFormPt_coord_ext
import Theorems.hex_9b.hex_60.Thm_GlobalTheory_PlaceFormPt_coord_unique
import Theorems.hex_a4.hex_dc.Thm_GlobalTheory_PlaceFormPt_exists_coord
import Theorems.hex_e7.hex_80.Thm_GlobalTheory_PlaceFormPt_coord_ext_of_injective
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PlaceFormPt_coord_mul
import Theorems.hex_65.hex_94.Thm_GlobalTheory_PlaceFormPt_coord_comp
import Theorems.hex_7e.hex_0b.Thm_GlobalTheory_PlaceFormPt_exists_eval
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_36.hex_95.Thm_GlobalTheory_PowGerm_UnivJets_isUnivJ_of_isChartG
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → (FormPt C 1 0) ∧ (∀ (a a' : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (al al' : Fin (chD C.ch) → T.V), FormPt C a al → FormPt C a' al' → (a = a' ↔ al = al')) ∧ (∀ (a a' : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (al al' δ : Fin (chD C.ch) → T.V), FormPt C a al → FormPt C a' al' → (cpt δ : Pt T.V 0 (chD C.ch)) = addV B.G.F (cpt al) (cpt al') → FormPt C (a * a') δ) ∧ (∀ (a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (al δ : Fin (chD C.ch) → T.V) (o : 𝓞 E), FormPt C a al → (cpt δ : Pt T.V 0 (chD C.ch)) = compV (B.A.act o) (cpt al) → FormPt C (a ≫ Xo.univ.t.act.act o) δ) ∧ ∀ al : Fin (chD C.ch) → T.V, Small al → ∃ a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G), FormPt C a al := by
  intro E _ _ _ H Dw l Xo c _ _ T io y C B hB
  have hz : GlobalTheory.PowGerm.IsUnivJ C.I.G.G (Fin 1 × Fin (chD C.ch)) C.xT :=
    GlobalTheory.PowGerm.UnivJets.isUnivJ_of_isChartG C.I.G _ C.FT C.actT C.tgT C.xT C.tgBasis.1 C.tgBasis.2 C.chartT
  have c1 := C.I.m1.cart
  have c2 := C.I.m2.cart
  have ext1 : ∀ {r r' : Sp T.Fr ⟶ C.I.t'.G.left}, r ≫ C.I.t'.G.hom = 𝟙 _ → r' ≫ C.I.t'.G.hom = 𝟙 _ →
      r ≫ C.I.m1.φ = r' ≫ C.I.m1.φ → r = r' := fun h h' e => c1.1.hom_ext e (h.trans h'.symm)
  have ext2 : ∀ {r r' : Sp T.Fr ⟶ C.I.t'.G.left}, r ≫ C.I.t'.G.hom = 𝟙 _ → r' ≫ C.I.t'.G.hom = 𝟙 _ →
      r ≫ C.I.m2.φ = r' ≫ C.I.m2.φ → r = r' := fun h h' e => c2.1.hom_ext e (h.trans h'.symm)
  refine ⟨⟨fun _ => zero_mem _, η[C.I.G.G].left, (1 : Over.mk (𝟙 _) ⟶ C.I.t'.G).left, Over.w η[C.I.G.G],
    Over.w (1 : Over.mk (𝟙 _) ⟶ C.I.t'.G), ?_, ?_, coord_one hz⟩, ?_, ?_, ?_, ?_⟩
  · exact (push_one_left c1 _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans (one_left (G := Xo.univ.t.G) (ptO Xo (xOf y))).symm)
  · exact (push_one_left c2 _).trans (congrArg (· ≫ _) (Category.id_comp _))
  · rintro a a' al al' ⟨hs, aV, r, h1, h2, h3, h4, h5⟩ ⟨hs', aV', r', h1', h2', h3', h4', h5'⟩
    constructor
    · rintro rfl
      obtain rfl := ext1 h2 h2' (h3.trans h3'.symm)
      obtain rfl := coord_ext_of_injective (z := C.xT) (α := fun p => al p.2) (α' := fun p => al' p.2)
        (fun p => hs p.2) (fun p => hs' p.2) h5 h5' _ (IsFractionRing.injective T.V T.Fr) (h4.symm.trans h4')
      have := coord_unique (α := fun p => al p.2) (α' := fun p => al' p.2) hz h5 h5'
      exact funext fun j => congrFun this (0, j)
    · rintro rfl
      obtain rfl := coord_ext (z := C.xT) (α := fun p => al p.2) (fun p => hs p.2) h5 h5'
      obtain rfl := ext2 h2 h2' (h4.trans h4'.symm)
      exact Over.OverMorphism.ext (h3.symm.trans h3')
  · rintro a a' al al' δ ⟨hs, aV, r, h1, h2, h3, h4, h5⟩ ⟨hs', aV', r', h1', h2', h3', h4', h5'⟩ hδ
    obtain ⟨χ, hX, hf, hm⟩ := exists_eval (![cpt al, cpt al'] : Fin 2 → Pt T.V 0 _) (by
      intro i j
      fin_cases i
      · exact hs j
      · exact hs' j)
    have e : ∀ j, δ j = χ (B.G.F j) := fun j => (MvPowerSeries.constantCoeff_C (δ j)).symm.trans
      ((congrArg MvPowerSeries.constantCoeff (congrFun hδ j)).trans (hf _).symm)
    have hδs : Small δ := fun j => e j ▸ hm _ (B.G.const j)
    let s : Over.mk (𝟙 (Sp T.V)) ⟶ C.I.G.G := Over.homMk aV h1
    let s' : Over.mk (𝟙 (Sp T.V)) ⟶ C.I.G.G := Over.homMk aV' h1'
    let q : Over.mk (𝟙 (Sp T.Fr)) ⟶ C.I.t'.G := Over.homMk r h2
    let q' : Over.mk (𝟙 (Sp T.Fr)) ⟶ C.I.t'.G := Over.homMk r' h2'
    refine ⟨hδs, (s * s').left, (q * q').left, Over.w (s * s'), Over.w (q * q'), ?_,
      push_mul_left c2 q q' s s' _ h4 h4', ?_⟩
    · exact (push_mul_left c1 q q' a a' (𝟙 (Sp T.Fr)) (h3.trans (Category.id_comp _).symm)
        (h3'.trans (Category.id_comp _).symm)).trans (Category.id_comp _)
    · exact coord_mul (z := C.xT) B.G.F B.G.const (hB.1 ▸ C.chartT.law) χ (fun p => hm _ (MvPowerSeries.constantCoeff_X p))
        (fun j => ((hX (0, j)).trans (MvPowerSeries.constantCoeff_C _)).symm)
        (fun j => ((hX (1, j)).trans (MvPowerSeries.constantCoeff_C _)).symm) hδs e s s' h5 h5'
  · rintro a al δ o ⟨hs, aV, r, h1, h2, h3, h4, h5⟩ hδ
    obtain ⟨χ, hX, hf, hm⟩ := exists_eval (![cpt al] : Fin 1 → Pt T.V 0 _) (by
      intro i j
      fin_cases i
      exact hs j)
    have e : ∀ j, δ j = χ (B.A.act o j) := fun j => (MvPowerSeries.constantCoeff_C (δ j)).symm.trans
      ((congrArg MvPowerSeries.constantCoeff (congrFun hδ j)).trans (hf _).symm)
    have hδs : Small δ := fun j => e j ▸ hm _ (B.A.const o j)
    refine ⟨hδs, aV ≫ (C.I.G.act.act o).left, r ≫ (C.I.t'.act.act o).left, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, Over.w, h1]
    · rw [Category.assoc, Over.w, h2]
    · rw [Category.assoc, C.I.m1.act o, ← Category.assoc]
      exact congrArg (· ≫ (Xo.univ.t.act.act o).left) h3
    · rw [Category.assoc, C.I.m2.act o, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (C.I.G.act.act o).left) h4
    · refine coord_comp (z := C.xT) _ (B.A.act o) (B.A.const o) (fun m => ?_) χ
        (fun p => hm _ (MvPowerSeries.constantCoeff_X p)) (fun p => ?_) hδs e aV h5
      · rw [hB.2.1]
        exact C.chartT.act m o
      · obtain ⟨i, j⟩ := p
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ((hX (0, j)).trans (MvPowerSeries.constantCoeff_C _)).symm
  · intro al hs
    obtain ⟨aV, h1, h5⟩ := exists_coord hz (fun p => al p.2) fun p => hs p.2
    have w : (spMap (algebraMap T.V T.Fr) ≫ aV) ≫ C.I.G.G.hom = 𝟙 _ ≫ spMap (algebraMap T.V T.Fr) := by
      rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
    have h2 := c2.1.lift_snd _ _ w
    exact ⟨Over.homMk (c2.1.lift _ _ w ≫ C.I.m1.φ) (by
      rw [Category.assoc, c1.1.w, ← Category.assoc, h2]
      exact Category.id_comp _), hs, aV, c2.1.lift _ _ w, h1, h2, rfl, c2.1.lift_fst _ _ w, h5⟩
end GlobalTheory.PlaceFormPt
