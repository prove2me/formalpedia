-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDRadIdOfSpec_of_grpId_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:59:02.482056+00:00
-- url     : https://prove2.me/submissions/28f07668-248f-4878-9bed-144c909529e8

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Theorems.hex_38.hex_53.Thm_Formalism_FourierDecayAlt_P_CutSE_ckOn_of_top
import Theorems.hex_2e.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutSE_thrW_exists
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_66.hex_9f.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_wave_identity
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_aa.hex_9a.Thm_Formalism_FourierDecayAlt_P_big_cell_domain
import Theorems.hex_25.hex_69.Thm_Formalism_FourierDecayAlt_Q_VMonicMonicShiftEvaluation_term
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hG : RDGrpIdOfSpec) (hT : Formalism.FourierDecayAlt.P.CutMP.JA.LT.ThetaJ) (hN : RDJNice)
    (hW : RDWaveJ) (hL : RDOpLocal) : RDRadIdOfSpec := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y Θ hY hi hi1 hO hS
  have hGI := hG Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y Θ hY hi hi1 hO hS
  have wvNice : ∀ s F, NiceAll D F → NiceAll D (wvG D.z D.z' s F) := fun s F ⟨ε, hε, h⟩ =>
    ⟨ε, hε, (radial_wave_identity P.k P.r Wp Wq D hr ε s F).1 h⟩
  have link_brest₂ : ∀ j F, NiceAll D F → (∀ g ∈ JF.Om P.k P.r D.z D.z',
      B.opApply (Θ j) (B.JF D F) g = B.JF D (B.opApply (Θ j) F) g) ∧
      ∀ g ∈ JF.Om P.k P.r D.z D.z', B.opAdj (Θ j) (B.JF D F) g = B.JF D (B.opAdj (Θ j) F) g := by
    intro j F hF
    have hF' := hF
    obtain ⟨ε, hε, hCk, hCC, -⟩ := hF'
    obtain ⟨hSm, hC, -, -⟩ := hO j
    obtain ⟨A, hA⟩ := thrW_exists P.k P.r (B.opOrder (Θ j))
    exact hT P.k P.r Wp Wq D (Θ j) A F (JF.Om P.k P.r D.z D.z') hA hSm hC hCk (hCC _ _) subset_rfl
      (ckOn_of_top _ (hN P.k P.r Wp Wq D F hF).2)
  intro s F hF q hq
  have hg := Formalism.FourierDecayAlt.P.big_cell_domain P.k P.r Wp Wq D q hq
  have key := hGI s (B.JF D F) (hN P.k P.r Wp Wq D F hF).1 q hq
  have term : ∀ a b : Fin 4, B.JF D (B.opAdj (Θ a) (wvG D.z D.z' s (B.opApply (Θ b) F))) (B.gq D q) =
      B.opAdj (Θ a) (wvG D.z D.z' s (B.opApply (Θ b) (B.JF D F))) (B.gq D q) := by
    intro a b
    have hF1 : NiceAll D (wvG D.z D.z' s (B.opApply (Θ b) F)) := wvNice s _ ((hO b).2.2.2 F hF).1
    rw [← (link_brest₂ a _ hF1).2 _ hg]
    refine (hL P.k P.r Wp Wq D (Θ a) _ _ (fun g' hg' => ?_) _ hg).2
    rw [hW P.k P.r Wp Wq D s _ ((hO b).2.2.2 F hF).1 g' hg']
    unfold wvG
    rw [(link_brest₂ b F hF).1 g' hg']
  rw [hW P.k P.r Wp Wq D s F hF _ hg, term 0 1, term 2 3]
  exact key
end Formalism.FourierDecayAlt.P.CutSE
