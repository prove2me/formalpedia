-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.cEqDer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:31.731552+00:00
-- url     : https://prove2.me/submissions/0e27130f-7ac3-4413-976e-7544bf9314bd

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Theorems.hex_7f.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_dVar_eq
import Theorems.hex_af.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_upG_same
import Theorems.hex_81.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_upG_ne
import Theorems.hex_34.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_ev_pt_dF
import Theorems.hex_a7.hex_16.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_expG
import Theorems.hex_28.hex_15.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_subst_exp_eval_two
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_15.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_chart_exp_constantCoeff
import Theorems.hex_46.hex_27.Thm_Formalism_L2_FormalSeriesBounds_FBChart_raw_sg
import Theorems.hex_0b.hex_97.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_expPt_eq
import Theorems.hex_26.hex_34.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_lin_const
import Theorems.hex_48.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_const
import Theorems.hex_1f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_4f.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_germII_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
open RowTiePCEqDer
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution
    (hE : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
      (Y : FBChart C V O dd), ExDerSt Y)
    (hM : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
      (Y : FBChart C V O dd), GermIIMSt Y) : CEqDerSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p g k
  have hvI : ∀ i, V.Ge 0 ((Y.raw p).u (1 - g) k i) := fun i => p.u_int (1 - g) k i
  have hE0 : ∀ q : Fin 2 × Fin dd, MvPowerSeries.constantCoeff ((Y.raw p).expPt q.1 q.2) = 0 := fun q => by
    rw [expPt_eq]
    exact upG_const _ (constantCoeff_subst_zero (lin_const (Y.raw p) q.1) (Y.chart_exp_constantCoeff p q.2))
  have hES := MvPowerSeries.hasSubst_of_constantCoeff_zero hE0
  have hd : ∀ (g' : Fin 2) (j : Fin dd), MvPowerSeries.pderiv C (⟨1 - g, k⟩ : WV I) ((Y.raw p).expPt g' j) =
      if g' = 1 - g then MvPowerSeries.subst ((Y.raw p).expPt (1 - g)) (un1 (Y.dF ((Y.raw p).u (1 - g) k) j))
      else 0 := by
    intro g' j
    split_ifs with hg
    · rw [hg, expPt_eq, pderiv_upG_same, pderiv_expG Y p (hE C V O dd Y) (1 - g) k j,
        upG_subst (1 - g) (a := (Y.raw p).expG (1 - g))
          (fun i => constantCoeff_subst_zero (lin_const (Y.raw p) (1 - g)) (Y.chart_exp_constantCoeff p i))]
      congr 1
      funext i
      exact (expPt_eq _ _ _).symm
    · rw [expPt_eq, pderiv_upG_ne (1 - g) g' hg k]
  have hch : MvPowerSeries.pderiv C (⟨1 - g, k⟩ : WV I)
      (MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (Y.raw p).expPt q.1 q.2) Y.h) =
      ∑ j, MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (Y.raw p).expPt q.1 q.2)
          (MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) *
        MvPowerSeries.subst ((Y.raw p).expPt (1 - g)) (un1 (Y.dF ((Y.raw p).u (1 - g) k) j)) := by
    rw [Formalism.G.LogCR.pderiv_subst hE0, Fintype.sum_prod_type, Finset.sum_eq_single (1 - g)]
    · simp only [hd, if_true]
    · intro g' _ hg'
      simp only [hd, if_neg hg', mul_zero, Finset.sum_const_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  set J : PS C 2 dd := (∑ j, ev (n := 2) ![pt C dd (1 - g)] (Y.dF ((Y.raw p).u (1 - g) k) j) *
      MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) + ev (n := 2) ![pt C dd g] (Y.sgP ((Y.raw p).u (1 - g) k))
    with hJd
  have hsubD : MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (Y.raw p).expPt q.1 q.2)
      (∑ j, ev (n := 2) ![pt C dd (1 - g)] (Y.dF ((Y.raw p).u (1 - g) k) j) *
        MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) =
      ∑ j, MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (Y.raw p).expPt q.1 q.2)
          (MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) *
        MvPowerSeries.subst ((Y.raw p).expPt (1 - g)) (un1 (Y.dF ((Y.raw p).u (1 - g) k) j)) := by
    rw [← MvPowerSeries.coe_substAlgHom hES, map_sum, MvPowerSeries.coe_substAlgHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPowerSeries.subst_mul hES, subst_exp_eval_two _ hE0, mul_comm]
  have hJ : IntS V J := by
    have hg2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hg2 g with rfl | rfl
    · have h := germII_holds Y _ hvI
      convert h using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_pt_dF]
      rfl
    · have h := hM C V O dd Y _ hvI
      convert h using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_pt_dF]
      rfl
  refine ⟨J, hJ, ?_⟩
  rw [dVar_eq]
  show MvPowerSeries.pderiv C _ (((Y.k : ℕ) : C) •
    MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (Y.raw p).expPt q.1 q.2) Y.h) = _
  rw [Derivation.map_smul, hch, ← hsubD, hJd, MvPowerSeries.subst_add hES, subst_exp_eval_two _ hE0, Y.raw_sg p,
    add_sub_cancel_right]
  rfl
end Formalism.L2.FormalSeriesBounds
