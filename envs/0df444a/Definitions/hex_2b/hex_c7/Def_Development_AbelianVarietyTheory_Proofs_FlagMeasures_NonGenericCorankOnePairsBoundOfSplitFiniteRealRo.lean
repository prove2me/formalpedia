-- Prove2me | Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRo
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericCorankOnePairsBoundOfSplitFiniteRealRo
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:25:02.827066+00:00
-- url     : https://prove2.me/theorems/2bc72ae0-7d5b-598d-b794-a396ed213aa4
-- title:
--   Non Generic Corank One Pairs Bound Of Split Finite Real Ro
-- statement:
--   Definitions and structural lemmas for Non Generic Corank One Pairs Bound Of Split Finite Real Ro, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NonGenericCorankOnePairsBoundOfSplitFiniteRealRo.lean

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_dd.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGVanish
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_StepAnalyticConstantsP
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Theorems.hex_21.hex_f1.Thm_Formalism_FourierDecayAlt_Final_pn_rowNGJoint
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_8c.hex_04.Thm_Formalism_FourierDecayAlt_P_norm_chain
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_12.hex_29.Thm_Formalism_L2_SG_RowsOther_rowNG_of_cut
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_card
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
open Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic GlobalTheory.NGRow
namespace GlobalTheory.NGRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem rowNG_of_cut2P (hc : NGCut2P) : RowNGP := by
  have hR : PN.RowNGJoint := Formalism.FourierDecayAlt.Final.pn_rowNGJoint
  have hC : PN.NGChain := Formalism.FourierDecayAlt.P.norm_chain
  intro Cg cb Cw cT CT C0 hcb hcT
  obtain ⟨C1, C0n, A, CB, CSt, Cgs, CTs, h1, h2, h3, h4, hA, C'₀, Cl₀, h⟩ := hc Cg cb Cw cT CT C0 hcb hcT
  obtain ⟨Cn, hCn, hK⟩ := Formalism.L2.SG.RowsOther.rowNG_of_cut hR hC C1 C0n A CB CSt Cgs CTs h1 h2 h3 h4 hA
  refine ⟨Cn, hCn, C'₀, Cl₀, fun C' Cl a b D large₂ X Y u u' hTi h0 hs hT ha => ?_⟩
  obtain ⟨P, iP, B, cSt, e1, Irat, Ire, νL, νB, ng, _, _, hG, hdd, hN, hF, hS, hFin, hRe⟩ :=
    h C' Cl a b D large₂ X Y u u' hTi h0 hs hT
  have hcard := Formalism.MainNotions.LatticeGluingRadicals.d_card D
  have key := hK D.host.E (TauC Y u u') _ _ _ _ (Y.tO u u') D.R.rS D.R.k (Set (TauC Y u u')) (NuC D)
    (NOf2 Y u u' νL νB ng) P B large₂.sc.b (2 * D.host.v) (X.B.g : ℝ) (((Tu D u : ℕ) : ℝ) * ((Tu D u' : ℕ) : ℝ))
    cSt e1 Irat Ire
  rw [hcard] at key
  have r := key ha hG hN hF hS hFin hRe
  rw [hdd] at r
  exact r
example : NGCut2P → RowNGP := rowNG_of_cut2P
end GlobalTheory.NGRow


