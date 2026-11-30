-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.level_exponent_of_formal_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:03:16.700204+00:00
-- url     : https://prove2.me/submissions/6b421a68-c65f-4e97-9c47-dd4584bc27e2

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_d9.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_beUU_eq
import Theorems.hex_8e.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_deOf_ne
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_a5.hex_e5.Thm_Formalism_MainNotions_BridgeLemma_Vand_lam_pos
import Theorems.hex_05.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_sze_facts
import Theorems.hex_0f.hex_22.Thm_P2M_RH_Formalism_MainNotions_BridgeLemma_ka_pos_of_8f9ba49c83dc260b
import Theorems.hex_de.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_two_le_sqrt_k
import Theorems.hex_db.hex_89.Thm_Formalism_MainNotions_BridgeLemma_mem_cutI
import Theorems.hex_b5.hex_85.Thm_Formalism_FourierDecayAlt_P_a_zero_le_one_sixty
import Theorems.hex_2a.hex_00.Thm_Formalism_FourierDecayAlt_P_beta_bound_on_boundary
import Theorems.hex_e8.hex_74.Thm_Formalism_MainNotions_BridgeLemma_Tcrit_eq
import Theorems.hex_04.hex_43.Thm_Formalism_MainNotions_BridgeLemma_Vand_lam
import Theorems.hex_5e.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_Vand_u
import Theorems.hex_93.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_cfg_ok
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_BridgeLemma_cfg_small
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_8d.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_isWord_deOf
import Theorems.hex_59.hex_c5.Thm_Formalism_MainNotions_BridgeLemma_ka_eq
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_e0.hex_97.Thm_Formalism_MainNotions_BridgeLemma_rdE_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT ep0 CV C4 : ℝ} (h40 : 40 ≤ Cl)
    (hep : ep0 ≤ 1 / 2) (hC : 4 ≤ C4) (hh : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (h2g : LocalBesselAndTopKernel.MidVolumeChain D large₂ ep0 CV) :
    LocalBesselAndTopKernel.BesselBoundOneSlotDifference D C4 := by
  intro u u' τ l hl1 hl2 hne d hd1 hd2
  obtain ⟨h5, hv, hg⟩ := sze_facts hh
  have hk5 := five_le_k D
  have hok := cfg_ok hh.1 hh.2.1 τ
  have hsm := cfg_small hh.2.1 h40 τ
  have hka0 := ka_pos_of hv
  obtain ⟨ed, hY⟩ := mem_cutI D τ l hl1 hl2 d hd1 hd2
  have hFD : Sz.FormalDegreeLower (cfgOf D τ) (1 / 2) (VV D τ) := by
    unfold Sz.FormalDegreeLower
    have hp := Vand_lam_pos _ hok
    have := (h2g τ).1
    rw [← Vand_lam] at this
    nlinarith
  have key := P.beta_bound_on_boundary (cfgOf D τ) D.R.rS large₂.sc.b (deOf D u) (deOf D u') D.host.ka D.host.rdE (gg D)
    (VV D τ) (Tr D u) (Tr D u') (d - vOne D τ l) l hok (m_eq D) hsm (isWord_deOf D u) (isWord_deOf D u')
    (by rw [rdE_eq]; linarith) (ka_eq D) (by have := Real.pi_lt_four; linarith) hFD (Tr_pos D u) (Tr_pos D u') hl1
    (by show l + 2 ≤ D.R.k; omega) (deOf_ne D u u' τ (h5 τ) l hl1 hl2 hne) hY
  rw [← beUU_eq D u u' τ (h5 τ), ed] at key
  have etv : Sz.tv (cfgOf D τ) (deOf D u) (deOf D u') D.host.ka D.host.rdE (gg D) (VV D τ) (Tr D u) (Tr D u') =
      tV D u u' τ := by
    unfold Sz.tv tV
    show Real.sqrt (Sz.Tcrit D.R.k D.R.m D.host.ka D.host.rdE (gg D) (VV D τ)
        (Sz.Vand D.R.k ((cfgOf D τ).u (deOf D u))) *
      Sz.Tcrit D.R.k D.R.m D.host.ka D.host.rdE (gg D) (VV D τ)
        (Sz.Vand D.R.k ((cfgOf D τ).u (deOf D u'))) / _) = _
    rw [Vand_u D u τ (h5 τ u), Vand_u D u' τ (h5 τ u'), Tcrit_eq D u τ hka0.le, Tcrit_eq D u' τ hka0.le]
  rw [etv] at key
  obtain ⟨hA0, hA⟩ := P.a_zero_le_one_sixty (cfgOf D τ) large₂.sc.b hok hsm
  refine le_trans key ?_
  change Sz.AZero (cfgOf D τ) large₂.sc.b * tV D u u' τ * Real.sqrt (D.R.k : ℝ) * Real.sqrt (d / (D.s.Del : ℝ)) ≤ _
  have htv : 0 ≤ tV D u u' τ := Real.sqrt_nonneg _
  have hsd := Real.sqrt_nonneg (d / (D.s.Del : ℝ))
  have hk1 : (1 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hk0 : (0 : ℝ) < D.R.k := by linarith
  have hs2 := two_le_sqrt_k D
  have hss : Real.sqrt (D.R.k : ℝ) * Real.sqrt (D.R.k : ℝ) = D.R.k := Real.mul_self_sqrt hk0.le
  have hk5' : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
  have hpow : (D.R.k : ℝ) ^ 4 ≤ (D.R.k : ℝ) ^ C4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
  have hsk : 160 * Real.sqrt (D.R.k : ℝ) ≤ (D.R.k : ℝ) ^ 4 := by
    have e : (D.R.k : ℝ) ^ 4 = (D.R.k : ℝ) * D.R.k * D.R.k * (Real.sqrt (D.R.k : ℝ) * Real.sqrt (D.R.k : ℝ)) := by
      rw [hss]; ring
    rw [e]
    have h125 : 125 ≤ (D.R.k : ℝ) * D.R.k * D.R.k := by nlinarith [mul_self_nonneg ((D.R.k : ℝ) - 5)]
    have : 2 * Real.sqrt (D.R.k : ℝ) ≤ Real.sqrt (D.R.k : ℝ) * Real.sqrt (D.R.k : ℝ) := by nlinarith
    nlinarith
  calc Sz.AZero (cfgOf D τ) large₂.sc.b * tV D u u' τ * Real.sqrt (D.R.k : ℝ) * Real.sqrt (d / (D.s.Del : ℝ))
      = (Sz.AZero (cfgOf D τ) large₂.sc.b * Real.sqrt (D.R.k : ℝ)) * (tV D u u' τ * Real.sqrt (d / (D.s.Del : ℝ))) := by
        ring
    _ ≤ (D.R.k : ℝ) ^ C4 * (tV D u u' τ * Real.sqrt (d / (D.s.Del : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg htv hsd)
        calc Sz.AZero (cfgOf D τ) large₂.sc.b * Real.sqrt (D.R.k : ℝ) ≤ 160 * Real.sqrt (D.R.k : ℝ) :=
              mul_le_mul_of_nonneg_right hA (by linarith)
          _ ≤ _ := hsk.trans hpow
    _ = _ := by ring
end Formalism.MainNotions.BridgeLemma
