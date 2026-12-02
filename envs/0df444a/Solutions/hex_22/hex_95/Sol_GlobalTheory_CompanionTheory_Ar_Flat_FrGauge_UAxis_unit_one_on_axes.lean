-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.unit_one_on_axes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:13:42.815572+00:00
-- url     : https://prove2.me/submissions/24374789-28a6-4227-8d48-3ad70c237d25

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_bc.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_tr_one
import Theorems.hex_fa.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_val_pull_one
import Theorems.hex_9c.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_adjoint_product_first_axis
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_adjoint_product_second_axis
import Theorems.hex_97.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_left_first_axis_lift
import Theorems.hex_01.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_left_second_axis_lift
import Theorems.hex_a6.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_lift_sq
import Theorems.hex_7d.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_lift_qq
import Theorems.hex_11.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_one_fst__184b6207184a
import Theorems.hex_b5.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_fibPt_fst
import Theorems.hex_85.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_UAxis_eq_one_of_jets
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_adjoint_relation_generator_corr
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X : Scheme.{0}) (t : SAB H X) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X) (Q : AbQuot t x) (d d' : ℕ) (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d'), ∀ (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)), w.IsGen → ∀ Qs : Fin d' → PS k 1 d, (∀ i, MvPowerSeries.constantCoeff (Qs i) = 0) → (∀ m, fibPt t x (g.x m) ≫ Q.q = homAt (𝟙 (Sp k)) (sub1 Qs m) ≫ gB.x m) → ∀ (a : 𝓞 E) (wL : AdTy t a) (wB : AdTy Q.tB a), wL.IsGen → wB.IsGen → AdRel t x d g.x g.B.A.act g.B.ad g.e a wL → AdRel Q.tB (𝟙 (Sp k)) d' gB.x gB.B.A.act gB.B.ad gB.e a wB → ∀ u : Γ((GF t x ⊗ GF t x).left, ⊤)ˣ, Tr w (adF t x a) (fun i => sqMap t x ≫ Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)]) (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]) i) (fun i => qq Q ≫ Sum.elim (cφG Q.tB ![fst Q.tB.G Q.tB.G, snd Q.tB.G Q.tB.G ≫ Q.tB.act.act (H.bar a)]) (cφG Q.tB ![fst Q.tB.G Q.tB.G ≫ Q.tB.act.act a, snd Q.tB.G Q.tB.G]) i) (Sum.elim (cε 2) fun I => -cε 2 I) (LB.pullGen t.PP.L _ _ wL (sqMap t x)) (LB.pullGen Q.tB.PP.L _ _ wB (qq Q)) u → (ax0 t x).appTop.hom u.val = 1 ∧ (ax1 t x).appTop.hom u.val = 1 := by
  intro E _ _ _ H _ hs X t k _ _ p _ _ x Q d d' g gB w hw Qs hQ0 hQ a wL wB hL hB hR hRB u hT
  haveI := Q.q_hom
  have cL := GlobalTheory.T.adjoint_relation_generator_corr E H hs X t k x d g a wL hL hR
  have cB := GlobalTheory.T.adjoint_relation_generator_corr E H hs (Sp k) Q.tB k (𝟙 (Sp k)) d' gB a wB hB hRB
  have hLB := t.PP.isLB
  have hMB := Q.tB.PP.isLB
  constructor
  · refine eq_one_of_jets H hs t p x g (fun m => (fibPt t x (g.x m)).left) (fun _ => rfl) _ fun m => ?_
    have e := tr_one hLB hMB hT (lift 1 (fibPt t x (g.x m))).left
      (fun z JL hJ => val_pull_one wL (sqMap t x) (lift 1 (g.x m)).left (cL m).1 _ (𝟙 _)
        (by rw [lift_sq t x 1 _ 1 (g.x m) (one_fst' t x) (fibPt_fst t x _), Category.id_comp]) hJ)
      (fun z JM hJ => val_pull_one wB (qq Q) (lift 1 (gB.x m)).left (cB m).1 _ (homAt (𝟙 (Sp k)) (sub1 Qs m)).left
        (by rw [lift_qq, MonObj.one_comp, hQ m, ← Over.comp_left, comp_lift, MonObj.comp_one]) hJ)
      (fun z JL JM => adjoint_product_first_axis t x _ a (fun ψ => wv w ψ z JL JM))
    rw [← left_first_axis_lift, Scheme.Hom.comp_appTop] at e
    exact e
  · refine eq_one_of_jets H hs t p x g (fun m => (fibPt t x (g.x m)).left) (fun _ => rfl) _ fun m => ?_
    have e := tr_one hLB hMB hT (lift (fibPt t x (g.x m)) 1).left
      (fun z JL hJ => val_pull_one wL (sqMap t x) (lift (g.x m) 1).left (cL m).2 _ (𝟙 _)
        (by rw [lift_sq t x _ 1 (g.x m) 1 (fibPt_fst t x _) (one_fst' t x), Category.id_comp]) hJ)
      (fun z JM hJ => val_pull_one wB (qq Q) (lift (gB.x m) 1).left (cB m).2 _ (homAt (𝟙 (Sp k)) (sub1 Qs m)).left
        (by rw [lift_qq, MonObj.one_comp, hQ m, ← Over.comp_left, comp_lift, MonObj.comp_one]) hJ)
      (fun z JL JM => adjoint_product_second_axis t x _ a (fun ψ => wv w ψ z JL JM))
    rw [← left_second_axis_lift, Scheme.Hom.comp_appTop] at e
    exact e
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
