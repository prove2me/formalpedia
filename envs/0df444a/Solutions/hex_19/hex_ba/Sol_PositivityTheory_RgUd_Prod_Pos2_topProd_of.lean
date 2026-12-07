-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.topProd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:22.410436+00:00
-- url     : https://prove2.me/submissions/00b6861b-013e-4cf9-8735-7ff9506565a3

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_47.hex_60.Thm_PositivityTheory_RgUd_Prod_Pos2_nontrivial_of_irr
import Theorems.hex_9d.hex_3d.Thm_PositivityTheory_RgUd_Prod_Pos2_le_of_subsingleton_subQuot
import Theorems.hex_e8.hex_81.Thm_PositivityTheory_RgUd_Prod_Pos2_filt_single
import Theorems.hex_07.hex_31.Thm_PositivityTheory_RgUd_Prod_Pos2_equiv_subQuot
import Theorems.hex_9d.hex_cf.Thm_PositivityTheory_RgUd_Prod_Pos2_cast_cast
import Theorems.hex_02.hex_fb.Thm_PositivityTheory_RgUd_Prod_Pos2_nontrivial_cast_iff
import Theorems.hex_53.hex_f7.Thm_PositivityTheory_RgUd_Prod_Pos2_nontrivial_prod
import Theorems.hex_80.hex_b8.Thm_PositivityTheory_RgUd_Prod_Pos2_exists_isTop
import Theorems.hex_f4.hex_6c.Thm_PositivityTheory_RgUd_Prod_Pos2_isTop_pos
import Theorems.hex_46.hex_d9.Thm_PositivityTheory_RgUd_Prod_Pos2_piece_sub
import Theorems.hex_df.hex_f9.Thm_PositivityTheory_RgUd_Prod_Pos2_deriv_prod_sub
import Theorems.hex_44.hex_5b.Thm_PositivityTheory_RgUd_Prod_Pos2_piece_iso
import Theorems.hex_34.hex_b2.Thm_PositivityTheory_RgUd_Prod_Pos2_sigma_facts
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e1.hex_db.Thm_GroundTheory_Automorphic_IsSubquotient_subsingleton
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k)
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution : DerivTop k → DerivPos k → GlobalTheory.RgGu.Leib.LeibnizOrd k → LFDeriv k → CentralSub k → EigProd k →
    EigFilt k → TopProdD k := by
  intro hT _ hL _ _ _ _ ψ hc h1 r t π₁ π₂ s₁ i₁ u₁ s₂ i₂ u₂ hrt
  haveI := nontrivial_of_irr i₁
  haveI := nontrivial_of_irr i₂
  obtain ⟨h₁, T₁⟩ := exists_isTop ψ π₁
  obtain ⟨h₂, T₂⟩ := exists_isTop ψ π₂
  have p₁ : 0 < r → 1 ≤ h₁ := isTop_pos ψ hc h1 π₁ s₁ T₁
  have p₂ : 0 < t → 1 ≤ h₂ := isTop_pos ψ hc h1 π₂ s₂ T₂
  have hm : h₁ + h₂ - h₁ = h₂ := by omega
  have T₂' : IsTop ψ π₂ (h₁ + h₂ - h₁) := by rw [hm]; exact T₂
  have p₂' : 0 < t → 1 ≤ h₁ + h₂ - h₁ := by rw [hm]; exact p₂
  have hh₁ := T₁.1
  have hh₂ := T₂'.1
  have hpos : 0 < h₁ + h₂ := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have := p₂ (by omega); omega
    · have := p₁ hr; omega
  have e : r + t = ((r - h₁) + (t - (h₁ + h₂ - h₁))) + (h₁ + h₂) := by omega
  obtain ⟨F, hF, h0, hl, hpc⟩ := hL ψ hc h1 r t (h₁ + h₂) _ e π₁ π₂ s₁ s₂
  have key : ∀ i ≤ h₁ + h₂, i ≠ h₁ → F i = F (i + 1) := by
    intro i hi hne
    have hp := hpc i hi
    by_cases hcond : i ≤ r ∧ h₁ + h₂ - i ≤ t
    · rw [dif_pos hcond] at hp
      obtain ⟨hsz, ⟨E⟩⟩ := hp
      have := piece_sub ψ π₁ π₂ T₁ T₂ (h₁ + h₂) i _ hcond hsz (by omega)
      have := E.toLinearEquiv.toEquiv.subsingleton
      exact le_antisymm le_of_subsingleton_subQuot (hF (Nat.le_succ i))
    · rw [dif_neg hcond] at hp
      exact hp
  obtain ⟨hA, hB⟩ := filt_single (by omega : h₁ ≤ h₁ + h₂) h0 hl key
  obtain ⟨E1⟩ := equiv_subQuot hA hB
  have hp := hpc h₁ (by omega)
  rw [dif_pos (⟨hh₁, hh₂⟩ : h₁ ≤ r ∧ h₁ + h₂ - h₁ ≤ t)] at hp
  obtain ⟨hsz, ⟨E2⟩⟩ := hp
  have i3 := piece_iso ψ π₁ π₂ hh₁ (h₁ + h₂ - h₁) hh₂ hsz (((h₁ + h₂ : ℕ) : ℝ)) (by rw [hm]; push_cast; ring)
  obtain ⟨E3⟩ := GlobalTheory.CompanionTheory.LeibOrd.giso_trans ⟨E1.trans E2⟩ i3
  obtain ⟨sm₁, ir₁, un₁, nt₁⟩ := sigma_facts ψ hT hc h1 π₁ s₁ i₁ u₁ T₁ p₁ hh₁
  obtain ⟨sm₂, ir₂, un₂, nt₂⟩ := sigma_facts ψ hT hc h1 π₂ s₂ i₂ u₂ T₂' p₂' hh₂
  have hQ := nontrivial_prod _ _ sm₁ sm₂
  have hQ' := (nontrivial_cast_iff hsz _).2 hQ
  refine ⟨_, h₁ + h₂, e, hpos, ⟨@Equiv.nontrivial _ _ E3.toLinearEquiv.toEquiv hQ', fun n' h' e2 hlt => ?_⟩,
    r - h₁, t - (h₁ + h₂ - h₁), hsz, _, _, _, sm₁, ir₁, un₁, sm₂, ir₂, un₂, ⟨E3⟩⟩
  rw [cast_cast]
  exact deriv_prod_sub ψ hc h1 hL π₁ π₂ s₁ s₂ T₁ T₂ h' n' (e.trans e2) hlt
end PositivityTheory.RgUd.Prod.Pos2
