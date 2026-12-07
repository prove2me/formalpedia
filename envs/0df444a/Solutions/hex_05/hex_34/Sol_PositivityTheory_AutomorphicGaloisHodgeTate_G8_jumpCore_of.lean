-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.jumpCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:23.999292+00:00
-- url     : https://prove2.me/submissions/adcc9f31-121f-4156-b8d5-ea8a555433cc

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_6c.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpOf
import Theorems.hex_82.hex_ca.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occ_low
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_70.hex_81.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_lowData_ex
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution (hS : CrystallineSemistableComparison.HTSpecB.HTSpecGood) (h1 : LowNice) (h2 : LowHodge) (h3 : LowPiece) (h4 : MatEx) (h5 : LocalMat)
    (h6 : CoverLow) (h7 : BridgeInt) (h8 : BCTower) (h9 : LocE) (h10 : OccMove) (h11 : JumpsEx) (h12 : ConjBridge)
    (h13 : JumpOfHT2) : JumpCore := by
  intro E Ω _ _ _ _ _ l _ ι H θ hN dd ρ₀ ρ hM hG w hw P AI hT A hA O _ _ _ Bw hj hcr τ LL' τ' hτ
  obtain ⟨J, hJ⟩ := h11 E Ω l P AI hT _ O Bw dd _ hcr τ LL' τ' hτ
  refine ⟨J, hJ, fun b hb => ?_⟩
  obtain ⟨γ, O', _, _, _, Bw', hc, hτ'⟩ := h12 E Ω l _ O Bw τ LL' τ' hτ
  obtain ⟨C, hO, hGood⟩ := hw
  obtain ⟨D⟩ := lowData_ex C hGood
  have hN' := h1 _ _ H θ _ C D
  obtain ⟨τK, hτK⟩ : ∃ τK : E →+* ↥Bw'.Kw.1, ∀ x, (τK x : Qbar l) = Bw'.j (algebraMap E Ω x) :=
    ⟨(Bw'.j.comp (algebraMap E Ω)).codRestrict Bw'.Kw.1 Bw'.j_E, fun _ => rfl⟩
  obtain ⟨d₁, ρ₁, hρ₁⟩ := h4 E Ω l (low D) (fun g => θ g / D.m g) hN'
  have e : ι.toRingHom.comp τ = (ι.toRingHom.comp (algebraMap ↥Bw'.Kw.1 (Qbar l))).comp τK :=
    RingHom.ext fun x => congrArg ι ((DFunLike.congr_fun hτ' x).symm.trans (hτK x).symm)
  have hb' := h2 E _ ℂ _ ι.toRingHom H θ _ C D hN hO b hb
  rw [e] at hb'
  have hocc := occ_low hS h5 h6 h8 h9 ι D hN' (fun g => θ g / D.m g) Bw' τK hτK
    (fun x => by rw [hτK, hc.1]; exact h7 E Ω l w A hA O Bw hj γ x) b hb' ρ₁ hρ₁
  obtain ⟨M, hMi, hMρ⟩ := h3 E Ω l H θ _ C D hN hO d₁ dd ρ₁ ρ₀ hρ₁ hM
  obtain ⟨c, hcg⟩ := hG
  refine h13 E Ω l P AI hT _ O O' Bw Bw' γ hc dd _ b J ?_ (by rw [hτ']; exact hJ)
  exact (h10 l Bw'.Kw b).2 dd (fun σ => (ρ₀ (Bw'.e.symm σ : Dec (F := E) A)).val) _ c (fun σ => hcg _)
    ((h10 l Bw'.Kw b).1 d₁ dd _ _ M hMi (fun σ => hMρ _) hocc)
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
