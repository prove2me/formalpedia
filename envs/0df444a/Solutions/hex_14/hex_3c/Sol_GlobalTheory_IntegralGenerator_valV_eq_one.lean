-- Prove2me | solution 1 for GlobalTheory.IntegralGenerator.valV_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:37.062311+00:00
-- url     : https://prove2.me/submissions/cf4f1cfa-ce82-463e-8056-0d60e544171d

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Theorems.hex_be.hex_1f.Thm_GlobalTheory_IntegralGenerator_isoMaps_pt
import Theorems.hex_15.hex_e4.Thm_GlobalTheory_IntegralGenerator_pullSec_pt
import Theorems.hex_62.hex_76.Thm_GlobalTheory_IntegralGenerator_exists_unit_of_iso
import Theorems.hex_e6.hex_75.Thm_GlobalTheory_IntegralGenerator_gw_eq_of_rig
import Theorems.hex_85.hex_60.Thm_GlobalTheory_IntegralGenerator_rigIso_iff
import Theorems.hex_da.hex_56.Thm_GlobalTheory_IntegralGenerator_valV_unit
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_25.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullCubical_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.IntegralGenerator
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.IntegralGenerator
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra; ∀ (y y' : FrPt Xo c T.Fr) (G G₂ : SAB H (Sp T.V)) (t t₂ : SAB H (Sp T.Fr)) (m₁ : SABMap t Xo.univ.t y.x) (m₂ : SABMap t G (spMap (algebraMap T.V T.Fr))) (n₁ : SABMap t₂ Xo.univ.t y'.x) (n₂ : SABMap t₂ G₂ (spMap (algebraMap T.V T.Fr))) (k : SABMap t t₂ (𝟙 _)) (n : SABMap G G₂ (𝟙 _)), y'.x = y.x → k.φ ≫ n₁.φ = m₁.φ → m₂.φ ≫ n.φ = k.φ ≫ n₂.φ → ∀ (θ : LB.Sec G.PP.L) (θ₂ : LB.Sec G₂.PP.L), ((∀ σ : LB.Sec G.PP.L, ∃! a : T.V, ∀ i, σ.f i = resG G.G.left (le_top : G.PP.L.U i ≤ ⊤) ((G.G.hom).appTop.hom (toΓ T.V a)) * θ.f i) ∧ ∃ (w1 : LB.Iso t.PP.L (Xo.univ.t.PP.L.pull m₁.φ)) (w2 : LB.Iso t.PP.L (G.PP.L.pull m₂.φ)) (σ : LB.Sec t.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m₁.φ)) (θ2 : LB.Sec (G.PP.L.pull m₂.φ)), RigIso m₁ w1 ∧ RigIso m₂ w2 ∧ IsoMaps w1 σ s1 ∧ IsoMaps w2 σ θ2 ∧ PullSec m₂.φ θ θ2 ∧ ∀ g : t.G.left ⟶ Gx y.x, g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = m₁.φ → g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = t.G.hom → ∀ j (h : (Xo.univ.t.PP.L.pull m₁.φ).U j ≤ g ⁻¹ᵁ (PPx y.x).U (fun _ => j PUnit.unit)), s1.f j = (g.appLE _ _ h).hom (y.s.f (fun _ => j PUnit.unit))) → ((∀ σ : LB.Sec G₂.PP.L, ∃! a : T.V, ∀ i, σ.f i = resG G₂.G.left (le_top : G₂.PP.L.U i ≤ ⊤) ((G₂.G.hom).appTop.hom (toΓ T.V a)) * θ₂.f i) ∧ ∃ (w1 : LB.Iso t₂.PP.L (Xo.univ.t.PP.L.pull n₁.φ)) (w2 : LB.Iso t₂.PP.L (G₂.PP.L.pull n₂.φ)) (σ : LB.Sec t₂.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull n₁.φ)) (θ2 : LB.Sec (G₂.PP.L.pull n₂.φ)), RigIso n₁ w1 ∧ RigIso n₂ w2 ∧ IsoMaps w1 σ s1 ∧ IsoMaps w2 σ θ2 ∧ PullSec n₂.φ θ₂ θ2 ∧ ∀ g : t₂.G.left ⟶ Gx y'.x, g ≫ (snd (Over.mk y'.x) Xo.univ.t.G).left = n₁.φ → g ≫ (fst (Over.mk y'.x) Xo.univ.t.G).left = t₂.G.hom → ∀ j (h : (Xo.univ.t.PP.L.pull n₁.φ).U j ≤ g ⁻¹ᵁ (PPx y'.x).U (fun _ => j PUnit.unit)), s1.f j = (g.appLE _ _ h).hom (y'.s.f (fun _ => j PUnit.unit))) → ∀ a : T.Frˣ, SecBC (RingHom.id T.Fr) (a : T.Fr) y.x y'.x y.s y'.s → valV T.V (a : T.Fr) = 1 := by
  intro E _ _ _ H Dw l Xo c T io
  letI := io.toAlgebra
  intro y y' G G₂ t t₂ m₁ m₂ n₁ n₂ k n hx hk hn θ θ₂ ⟨hθ, w1, w2, σ, s1, θ2, r1, r2, i1, i2, q, hg⟩
    ⟨hθ', w1', w2', σ', s1', θ2', r1', r2', i1', i2', q', hg'⟩ a hab
  obtain ⟨x, hxo, u, htan, heig, hbas, s, hgen⟩ := y
  obtain ⟨x', hxo', u', htan', heig', hbas', s', hgen'⟩ := y'
  dsimp only at hx m₁ n₁ hk hn w1 s1 r1 i1 hg w1' s1' r1' i1' hg' hab
  subst hx
  obtain ⟨g1, p1⟩ := (rigIso_iff _ _).1 r1
  obtain ⟨g2, p2⟩ := (rigIso_iff _ _).1 r2
  obtain ⟨g1', p1'⟩ := (rigIso_iff _ _).1 r1'
  obtain ⟨g2', p2'⟩ := (rigIso_iff _ _).1 r2'
  obtain ⟨wk, gk, pk, -⟩ := (isPullCubical_iff _ _ _).1 k.lin
  obtain ⟨wn, gn, pn, -⟩ := (isPullCubical_iff _ _ _).1 n.lin
  have hsurj : Function.Surjective t.G.hom.appTop.hom :=
    (GlobalTheory.laws_without_cohomology.1 _ t.G ⟨inferInstance, t.semi.smooth,
      MorphismProperty.of_isPullback (P := @IsProper) m₁.cart.1 Xo.univ.proper, t.semi.geomConnected⟩).2

  obtain ⟨wa, Ta⟩ := exists_comp t₂.PP.isLB w1' wk g1' gk Xo.univ.t.PP.isLB t.PP.isLB
  obtain ⟨wb, Tb⟩ := exists_comp t₂.PP.isLB w2' wk g2' gk G₂.PP.isLB t.PP.isLB
  obtain ⟨wc, Tc⟩ := exists_comp G.PP.isLB wn w2 gn g2 G₂.PP.isLB t.PP.isLB
  have ea := @gw_eq_of_rig _ _ _ _ _ _ _ _ hsurj Xo.univ.t.PP t.PP _ _ _ _ hk
    (by rw [k.base, n₁.base, m₁.base]; exact Category.id_comp _) wa w1 (Ta.pgen_comp t₂.PP.isLB g1' gk) g1
    (Ta.pmaps_comp t₂.PP.isLB (fun _ => k.cm.e_comm) p1' pk) p1
  have eb := @gw_eq_of_rig _ _ _ _ _ _ _ _ hsurj G₂.PP t.PP _ _ _ _ hn
    (by rw [k.base, n₂.base, m₂.base, n.base]; exact (Category.comp_id _).trans (Category.id_comp _).symm) wc wb
    (Tc.pgen_comp G.PP.isLB gn g2) (Tb.pgen_comp t₂.PP.isLB g2' gk)
    (Tc.pmaps_comp G.PP.isLB (fun _ => m₂.cm.e_comm) pn p2) (Tb.pmaps_comp t₂.PP.isLB (fun _ => k.cm.e_comm) p2' pk)
  haveI : IsIso n.φ := n.cart.1.isIso_fst_of_isIso
  obtain ⟨b, hb⟩ := exists_unit_of_iso G₂.G.hom G.G.hom (n.cart.1.w.trans (Category.comp_id _)) G₂.PP.isLB G.PP.isLB gn
    θ₂ θ hθ' hθ

  let A := Xo.univ.t.G
  have canon : ∀ (t' : SAB H (Sp T.Fr)) (m : SABMap t' Xo.univ.t x'), ∃ g : t'.G.left ⟶ Gx x',
      g ≫ (snd (Over.mk x') A).left = m.φ ∧ g ≫ (fst (Over.mk x') A).left = t'.G.hom := fun t' m =>
    let a0 : Over.mk (t'.G.hom ≫ x') ⟶ Over.mk x' := Over.homMk t'.G.hom rfl
    let b0 : Over.mk (t'.G.hom ≫ x') ⟶ A := Over.homMk m.φ m.cart.1.w
    ⟨(lift a0 b0).left, congrArg (fun q => q.left) (lift_snd a0 b0), congrArg (fun q => q.left) (lift_fst a0 b0)⟩
  obtain ⟨g, gs₁, gf₁⟩ := canon t m₁
  obtain ⟨g', gs₂, gf₂⟩ := canon t₂ n₁
  have cond : (snd (Over.mk x') A).left ≫ A.hom = (fst (Over.mk x') A).left ≫ x' :=
    (Over.w (snd (Over.mk x') A)).trans (Over.w (fst (Over.mk x') A)).symm
  obtain ⟨h, hφ, hh⟩ : ∃ h : Gx x' ⟶ t.G.left, h ≫ m₁.φ = (snd (Over.mk x') A).left ∧
      h ≫ t.G.hom = (fst (Over.mk x') A).left :=
    ⟨m₁.cart.1.lift _ _ cond, m₁.cart.1.lift_fst _ _ cond, m₁.cart.1.lift_snd _ _ cond⟩
  have ext : ∀ e : Gx x' ⟶ Gx x', e ≫ (snd (Over.mk x') A).left = (snd (Over.mk x') A).left →
      e ≫ (fst (Over.mk x') A).left = (fst (Over.mk x') A).left → e = 𝟙 _ := fun e e₁ e₂ =>
    pullback.hom_ext (e₂.trans (Category.id_comp _).symm) (e₁.trans (Category.id_comp _).symm)
  have kw : k.φ ≫ t₂.G.hom = t.G.hom := k.cart.1.w.trans (Category.comp_id _)
  have hg₁ : h ≫ g = 𝟙 _ := ext _ (by rw [Category.assoc, gs₁, hφ]) (by rw [Category.assoc, gf₁, hh])
  have hg₂ : (h ≫ k.φ) ≫ g' = 𝟙 _ := ext _ (by rw [Category.assoc, gs₂, Category.assoc, hk, hφ])
    (by rw [Category.assoc, gf₂, Category.assoc, kw, hh])
  have le : ∀ (t' : SAB H (Sp T.Fr)) (φ : t'.G.left ⟶ A.left) (g : t'.G.left ⟶ Gx x'),
      g ≫ (snd (Over.mk x') A).left = φ → ∀ j,
      (Xo.univ.t.PP.L.pull φ).U (fun _ => j) ≤ g ⁻¹ᵁ (PPx x').U (fun _ => j) := fun t' φ g e j z hz =>
    Set.mem_iInter.2 fun _ => (congrArg (fun q => q z ∈ Xo.univ.t.PP.L.U j) e).mpr (mem_pull.1 hz)
  have main : ∀ i, s'.f i = scal x' (algebraMap T.V T.Fr (b : T.V)) i * s.f i := by
    intro (i : Fin 1 → Xo.univ.t.PP.L.ι)
    obtain ⟨j, rfl⟩ : ∃ j, i = fun _ => j := ⟨i 0, funext fun k => congrArg i (Subsingleton.elim k 0)⟩
    refine fn_ext fun z hz => ?_
    have hj : m₁.φ (h z) ∈ Xo.univ.t.PP.L.U j :=
      (congrArg (fun q => q z ∈ Xo.univ.t.PP.L.U j) hφ).mpr (Set.mem_iInter.1 hz 0)
    have hj' : n₁.φ (k.φ (h z)) ∈ Xo.univ.t.PP.L.U j := (congrArg (fun q => q (h z) ∈ Xo.univ.t.PP.L.U j) hk).mpr hj
    obtain ⟨κ, hκ⟩ := exists_chart t.PP.isLB (h z)
    obtain ⟨κ', hκ'⟩ := exists_chart t₂.PP.isLB (k.φ (h z))
    obtain ⟨ν, hν⟩ := exists_chart G.PP.isLB (m₂.φ (h z))
    obtain ⟨ν', hν'⟩ := exists_chart G₂.PP.isLB (n.φ (m₂.φ (h z)))
    have hν'' : n₂.φ (k.φ (h z)) ∈ G₂.PP.L.U ν' := (congrArg (fun q => q (h z) ∈ G₂.PP.L.U ν') hn).mp hν'
    have e₁ : gs (𝟙 _) z _ (s.f (fun _ => j)) = (gw w1 h z j κ).val * gs h z _ (σ.f κ) := by
      rw [← isoMaps_pt i1 h z j κ hj hκ, hg g gs₁ gf₁ (fun _ => j) (le t _ g gs₁ j), ← hg₁]
      exact (gs_appLE g _ _ _ h z (mem_pull.2 hj) _).symm
    have e₂ : gs (𝟙 _) z _ (s'.f (fun _ => j)) = (gw w1' (h ≫ k.φ) z j κ').val * gs (h ≫ k.φ) z _ (σ'.f κ') := by
      rw [← isoMaps_pt i1' (h ≫ k.φ) z j κ' hj' hκ', hg' g' gs₂ gf₂ (fun _ => j) (le t₂ _ g' gs₂ j), ← hg₂]
      exact (gs_appLE g' _ _ _ (h ≫ k.φ) z (mem_pull.2 hj') _).symm
    have e₃ := (pullSec_pt q h z ν hν).symm.trans (isoMaps_pt i2 h z ν κ hν hκ)
    have e₄ := (pullSec_pt q' (h ≫ k.φ) z ν' hν'').symm.trans (isoMaps_pt i2' (h ≫ k.φ) z ν' κ' hν'' hκ')
    have e₅ := hb _ (h ≫ m₂.φ) z ν' ν hν' hν
    have e₆ := (Ta _ h z j κ' κ hj' hκ' hκ).symm.trans (ea h z j κ)
    have e₇ := (Tc _ h z ν' ν κ hν' hν hκ).symm.trans ((eb h z ν' κ).trans (Tb _ h z ν' κ' κ hν'' hκ' hκ))
    have c₁ : (h ≫ m₂.φ) ≫ n.φ = (h ≫ k.φ) ≫ n₂.φ := by rw [Category.assoc, hn, Category.assoc]
    have c₂ : cst ((h ≫ m₂.φ) ≫ G.G.hom) z (b : T.V) =
        gs (𝟙 _) z _ (scal x' (algebraMap T.V T.Fr (b : T.V)) (fun _ => j)) := by
      rw [Category.assoc, m₂.cart.1.w, ← Category.assoc, hh, cst_comp]
      exact ((gs_constFn (fst (Over.mk x') A).left _ (𝟙 _) z hz _).trans (by rw [Category.id_comp])).symm
    rw [c₁, e₄, e₃, c₂, mul_left_comm, ← _root_.mul_assoc (gw wn _ _ _ _).val, ← Units.val_mul, e₇,
      Units.val_mul, _root_.mul_assoc, mul_left_comm _ (gw w2' _ _ _ _).val, Units.mul_right_inj] at e₅
    rw [gs_mul _ z _ hz, e₁, e₂, e₅, ← e₆, Units.val_mul]
    ring
  obtain ⟨pm, h₁, h₂, h₃⟩ := hab
  obtain rfl : pm = 𝟙 _ := ext pm h₁ (h₂.trans ((congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)))
  have main' : ∀ i, s'.f i = scal x' (a : T.Fr) i * s.f i := fun i => fn_ext fun z hz => by
    rw [← h₃ i le_rfl]
    exact (gs_appLE (𝟙 _) _ _ _ (𝟙 _) z hz _).trans (by rw [Category.id_comp])
  rw [(hgen s').unique main' main]
  exact valV_unit T b
end GlobalTheory.IntegralGenerator
