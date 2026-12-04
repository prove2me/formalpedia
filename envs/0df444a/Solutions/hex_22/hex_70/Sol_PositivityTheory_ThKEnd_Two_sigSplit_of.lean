-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.sigSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:37.505527+00:00
-- url     : https://prove2.me/submissions/148748e5-d9d9-4598-aa73-bf24641b8d19

import Definitions.hex_a5.hex_de.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplit
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Theorems.hex_58.hex_c3.Thm_PositivityTheory_ThKEnd_Two_split_sub
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (hS : SplitEx) (hP : Tow.PlaneSkew) (hI : Iwa) (hC : CTBasic) (hA : IAut) (hR : SigRe) : SigSplit := by
  intro F E _ _ _ _ _ σ B a a' G X om om' t hy
  have g := t.geo
  have := g.aBig
  have := g.lt
  obtain ⟨Y, W₁, H, h1, -, h2⟩ := hP F E σ B t.base (a + a') (a + a' - 2) (by omega) (by omega) G.W _ _ (by omega) hy g.hW 0 1
    one_pos (by omega)
  have t' : IsTriple B (reG G G.V G.V' Y) X om om' :=
    ⟨t.base, ⟨g.lt, g.even, g.kappa, g.eBig, g.aBig, g.hV, g.hV', h1, ⟨g.hM.rat, g.hM.vac, g.hM.std, g.hM.haar, g.hM.dom⟩,
      ⟨g.hM'.rat, g.hM'.vac, g.hM'.std, g.hM'.haar, g.hM'.dom⟩⟩, t.chars, t.weil, t.weil'⟩
  have p := (hI F E σ B _ _ _ _ H _ _ _ _ t.base h1 h2).1
  obtain ⟨h₀, hh⟩ := hR F E σ B a a' G X om om' t _ _ _ t'
  refine ⟨_, W₁, H, ⟨p.rank, p.xx, p.yy, p.xy, p.orth, p.gram, p.nondeg⟩, fun f hf => ?_⟩
  obtain ⟨Φ, hΦ, Φ', hΦ', e⟩ := hh f hf
  obtain ⟨s1, s2⟩ := hS F E σ B a a' (reG G G.V G.V' Y) X om om' t' _ W₁ H _ _ h2
  obtain ⟨⟨fa, fb⟩, k1, -⟩ := s1 Φ hΦ
  obtain ⟨⟨fa', fb'⟩, k2, -⟩ := s2 Φ' hΦ'
  obtain ⟨a1, a2⟩ := hA F E σ B a a' (reG G G.V G.V' Y) X om om' t'
  have k3 := split_sub (W := (reG G G.V G.V' Y).W) hC t.base h1 p (a1 Φ hΦ) (a2 Φ' hΦ') k1 k2 h₀⁻¹
  have e' : f = _ := funext fun y => (congrArg f (inv_mul_cancel_right y h₀).symm).trans (congrFun e (y * h₀⁻¹))
  rw [e']
  exact k3
end PositivityTheory.ThKEnd.Two
