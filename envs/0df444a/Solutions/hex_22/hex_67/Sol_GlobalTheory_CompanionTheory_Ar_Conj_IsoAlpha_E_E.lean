-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.E_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:36.780134+00:00
-- url     : https://prove2.me/submissions/85efb7f0-001d-46f7-aa89-43b75e3387cb

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_hb2
import Theorems.hex_a4.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_comp1
import Theorems.hex_6b.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_pt
import Theorems.hex_7f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_ev_ev
import Theorems.hex_ff.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_ev_pt
import Theorems.hex_a0.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_ev_comp1
import Theorems.hex_40.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_composition_assoc_no_constant
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_GaugeAdjoint_ev_ev
import Theorems.hex_e7.hex_76.Thm_GlobalTheory_GaugeAdjoint_ev_pt
import Theorems.hex_a1.hex_e5.Thm_PositivityTheory_HtPt_Ca_ev_ev
import Theorems.hex_1f.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_ChartChgPfTP_ev_ev
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
theorem _root_.solution {A B C D : Pt R 1 d} (hA : ∀ i, constantCoeff (A i) = 0) (hB : ∀ i, constantCoeff (B i) = 0)
    (hC : ∀ i, constantCoeff (C i) = 0) (hD : ∀ i, constantCoeff (D i) = 0) (f : PS R 2 d) :
    E A B (E C D f) = E (comp1 C A) (comp1 D B) f := by
  have h0 : ∀ i, constantCoeff ((pt R d 0 : Pt R 2 d) i) = 0 := cc_pt 0
  have h1 : ∀ i, constantCoeff ((pt R d 1 : Pt R 2 d) i) = 0 := cc_pt 1
  have hb := hb2 (cc_comp1 hA h0) (cc_comp1 hB h1)
  unfold E
  rw [ev_ev _ hb _ (hb2 (cc_comp1 hC h0) (cc_comp1 hD h1))]
  congr 1
  funext j l
  fin_cases j
  · change ev _ (comp1 C (pt R d 0) l) = comp1 (comp1 C A) (pt R d 0) l
    rw [ev_comp1 _ hb _ _ h0, composition_assoc_no_constant C A _ hA h0]
    congr 2
    funext m
    exact ev_pt _ hb 0 m
  · change ev _ (comp1 D (pt R d 1) l) = comp1 (comp1 D B) (pt R d 1) l
    rw [ev_comp1 _ hb _ _ h1, composition_assoc_no_constant D B _ hB h1]
    congr 2
    funext m
    exact ev_pt _ hb 1 m
end GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
