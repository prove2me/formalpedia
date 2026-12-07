-- Prove2me | solution 1 for PositivityTheory.ThKF.real_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:16.19713+00:00
-- url     : https://prove2.me/submissions/b7cbdf87-036c-40c9-a036-44d0759767e2

import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj
import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_f2.hex_7d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountDef
import Definitions.hex_d7.hex_8f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RealTrans
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_91.hex_1c.Thm_PositivityTheory_ThKF_Moves_down
import Theorems.hex_4e.hex_f7.Thm_PositivityTheory_ThKF_Moves_up
import Theorems.hex_bf.hex_92.Thm_PositivityTheory_ThKF_cj2
import Theorems.hex_55.hex_5d.Thm_PositivityTheory_ThKF_cj3
import Theorems.hex_2b.hex_27.Thm_PositivityTheory_ThKF_conj_line
import Theorems.hex_48.hex_32.Thm_PositivityTheory_ThKF_one_at
import Theorems.hex_56.hex_e1.Thm_PositivityTheory_ThKF_one_kinf
import Theorems.hex_5c.hex_07.Thm_PositivityTheory_ThKF_one_line
import Theorems.hex_28.hex_28.Thm_PositivityTheory_ThKF_pol_k
import Theorems.hex_15.hex_17.Thm_PositivityTheory_ThKF_pol_lie
import Theorems.hex_bc.hex_43.Thm_PositivityTheory_ThKF_quot_trans
import Theorems.hex_d4.hex_0d.Thm_PositivityTheory_ThKF_re_inv
import Theorems.hex_78.hex_d4.Thm_PositivityTheory_ThKF_transK
import Theorems.hex_58.hex_cf.Thm_PositivityTheory_ThKF_transL
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_fe.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_transL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) {R : RealMaps F a a'} {V V' W} (t : IsTriple B G X om om')
    (t₂ : IsTriple B (reG G V V' W) X om om') (r : IsRealMaps B G om om' R) {g g' h T T'} (hg : Moves B G.V V g)
    (hg' : Moves B G.V' V' g') (hh : Moves B G.W W h) (hT : IsArchOp om (g, h) T) (hT' : IsArchOp om' (g', h) T')
    (hP : ((reG G V V' W).M.Pol B.ψ B.emb).map (T : _ →ₗ[ℂ] _) = G.M.Pol B.ψ B.emb)
    (hP' : ((reG G V V' W).M'.Pol B.ψ B.emb).map (T' : _ →ₗ[ℂ] _) = G.M'.Pol B.ψ B.emb) :
    IsRealMaps B (reG G V V' W) om om' ⟨R.Pi, R.p ∘ₗ (T : _ →ₗ[ℂ] _), R.p' ∘ₗ (T' : _ →ₗ[ℂ] _)⟩ := by
  have p1 := pairV t
  have p2 := pairV' t
  have q1 := pairV t₂
  have q2 := pairV' t₂
  refine ⟨quot_trans hO hL hQ p1 q1 hg hT hP r.quot, quot_trans hO hL hQ p2 q2 hg' hT' hP' r.quot',
    fun γ hγ f hf f' hf' f₁ f₁' a1 a2 => r.lie _ (conj_line hh.1 hγ) (T f) (hP ▸ ⟨f, hf, rfl⟩) (T' f') (hP' ▸ ⟨f', hf', rfl⟩) _ _
      (transL hO hL hQ p1 q1 hT hP one_line (conj_line hh.1 hγ) one_line hγ (fun t => cj2 g h (γ t)) hf a1)
      (transL hO hL hQ p2 q2 hT' hP' one_line (conj_line hh.1 hγ) one_line hγ (fun t => cj2 g' h (γ t)) hf' a2),
    fun k hk f hf f' hf' f₁ f₁' a1 a2 => r.cpt _ (hh.up hk) (T f) (hP ▸ ⟨f, hf, rfl⟩) (T' f') (hP' ▸ ⟨f', hf', rfl⟩) _ _
      (transK hO hQ p1 hT (one_at _) (hh.up hk).1 (cj2 g h k) a1) (transK hO hQ p2 hT' (one_at _) (hh.up hk).1 (cj2 g' h k) a2),
    r.nontriv, fun N h1 h2 => r.irred N (fun γ hγ f hf y e hp => ?_) fun k hk f hf y e hp => ?_⟩
  · obtain ⟨u, hu, rfl⟩ : f ∈ ((reG G V V' W).M.Pol B.ψ B.emb).map (T : _ →ₗ[ℂ] _) := hP ▸ hf
    have l := conj_line (re_inv hh.1) hγ
    obtain ⟨z, -, hz⟩ := pol_lie hO hL hQ q1 one_line l hu
    have := transL hO hL hQ p1 q1 hT hP one_line hγ one_line l (fun t => cj3 g h (γ t)) hu ((hz z).2 rfl)
    rw [(hQ F _ _ y (T z)).2 _ e this]
    exact h1 _ l u hu z ((hz z).2 rfl) hp
  · obtain ⟨u, hu, rfl⟩ : f ∈ ((reG G V V' W).M.Pol B.ψ B.emb).map (T : _ →ₗ[ℂ] _) := hP ▸ hf
    have l := hh.down hk
    obtain ⟨z, -, hz⟩ := pol_k hO hQ q1 (one_kinf _) l hu
    have := transK hO hQ p1 hT (one_at _) hk.1 (cj3 g h k) ((hz z).2 rfl)
    rw [(hQ F _ _ y (T z)).1 _ e this]
    exact h2 _ l u hu z ((hz z).2 rfl) hp
end PositivityTheory.ThKF
