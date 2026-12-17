-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.perPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:19.631516+00:00
-- url     : https://prove2.me/submissions/b39fdc02-ef92-4e67-9eda-3ada5a463099

import Definitions.hex_55.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HolValueAtFinsum
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_f5.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PhiSVal
import Theorems.hex_13.hex_58.Thm_PositivityTheory_Rg_Sw_Glob_phiS_val
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_93.hex_25.Thm_GlobalTheory_LFun_IsEigenSys_split
import Theorems.hex_54.hex_74.Thm_GlobalTheory_StdUnn_SiegelSection_fock_mem_degenerate
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hA : AbsThm) (hTM : TensMem) (hLo : LocOpEx) (hLi : LocInst) (hLS : LinSec) (hGS : GSplit)
    (hIa : GIauto) (hIk : GIk) (hIi : GIinv) (hId : GIdil) (hEis : EisStrong) (hLB : GLamBd) (hLsg : GLsing)
    (hCo : PositivityTheory.PfSWUS.CoefND) (hLZ : LNZ)
    {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
    {μ : Measure (Mx D V.rank n)} {ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)} {H : G D n → ℝ≥0}
    {l : D.what₂.Tau → ℝ} {s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {ν : Measure (GA D V)}
    {τ : D.what₂.Tau} {ε : Fin V.rank → Bool} {fr : Matrix (Fin V.rank) (Fin V.rank) ℂ} {ι : GR n →* G D n}
    (hcx : Cx D n V ψ χ θ μ ω H l s ν τ ε fr ι) {Ψ : Mx D V.rank n → ℂ} (hΨ : Ψ ∈ awayA θ V n l s τ)
    (Q : PX V.rank n) (g : G D n) :
    HolValueAt (PositivityTheory.PfSWUS.eis ω H (phiS θ τ fr (cLoc l τ) Ψ Q) g) (s0 V n)
      (thetaInt ω ν (phiS θ τ fr (cLoc l τ) Ψ Q) g) := by
  have hl0 := hLZ D ψ θ l hcx.hψ hcx.hθ hcx.hl
  have hmem := hTM D n V θ l s τ ε fr hcx.hθ hl0 hcx.hs hcx.hfr Ψ hΨ
  obtain ⟨L, hL⟩ := hLo D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx
  obtain ⟨sL, ρ, p, q, e, hgood, hLD, hsL, hρ⟩ := hLi D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx L hL
  obtain ⟨sec, I, hsec, hI⟩ := hLS D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx Ψ hΨ
  have hstd1 : PositivityTheory.PfSWUS.Std D n V ψ χ θ μ ω H l s ν (phiS θ τ fr (cLoc l τ) Ψ 1) :=
    ⟨hcx.hψ, hcx.hχ, hcx.hη, hcx.hθ, hcx.hμ, hcx.hω, hcx.hH, hcx.hl, hcx.hs, hcx.hν,
      by rw [phiS_val (hmem 1).1]; exact (hmem 1).2⟩
  have hsecSec : IsSection χ (s0 V n) (fun x => sec 1 x) := by
    obtain ⟨𝓕, h𝓕⟩ := hcx.hμ
    have := GlobalTheory.StdUnn.SiegelSection.fock_mem_degenerate D n V ψ hcx.hψ χ hcx.hχ hcx.hη θ hcx.hθ μ 𝓕 h𝓕 ω hcx.hω
      l hcx.hl s hcx.hs _ hstd1.hΦ
    rw [hsec 1]
    exact this
  have hn0 : 0 < n := hcx.hn
  have hGD : GlobData ε (cLoc l τ) sL ρ (G D n) (P D n) (GF D n) ι (s0 V n) H sec I (lamSet ψ) := {
    ιcont := hcx.hι.1
    split := by
      intro g
      obtain ⟨x, y, S, r, hr, hg, hx⟩ := hGS D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx L hL Ψ hΨ g
      refine ⟨x, y, S, r, hr, hg, fun y' => ⟨(hx y').1, fun Q' => ?_⟩⟩
      rw [hsec Q', hsL Q' y']
      exact (hx y').2 Q'
    Icont := by
      rw [hI 1]
      exact (hIa D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx Ψ hΨ).1
    Ileft := by
      rw [hI 1]
      exact (hIa D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx Ψ hΨ).2
    Ik := by
      intro Q' g k hk
      rw [hI Q', hI (ρ k Q')]
      exact hIk D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx L hL ρ hρ Ψ hΨ Q' g k hk
    Iinv := by
      intro g a b Q'
      rw [hI]
      exact hIi D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx Ψ hΨ g a b Q'
    Idil := by
      intro g X a ha
      obtain ⟨U, F, hU, hU', hFc, hF⟩ := hId D n V ψ χ θ μ ω H l s ν τ ε fr ι hcx Ψ hΨ g X a ha
      refine ⟨U, F, hU, hU', hFc, fun y => ⟨(hF y).1, fun t => ?_, fun r => ?_⟩⟩
      · rw [hI]
        exact (hF y).2.1 t
      · rw [hI]
        exact (hF y).2.2 r
    eis := hEis D n hn0 χ V.rank hcx.hχ hcx.hη H hcx.hH (s0 V n) _ hsecSec (s0 V n)
    Λadd := fun L' hL' => (hLB D n ψ hcx.hψ L' hL').1
    Λbd := fun L' hL' => (hLB D n ψ hcx.hψ L' hL').2
    Λsing := fun F hF hinv hz => hLsg D n ψ θ τ ι hcx.hψ hcx.hθ hcx.hι F hF hinv hz
    Λval := by
      rintro L' ⟨nb, lam, 𝓖, β, g', hcd, hβ, rfl⟩
      have := hCo D n V ψ χ θ μ ω H l s ν _ hstd1 hcx.hr nb lam 𝓖 hcd β hβ g'
      rw [hI 1, hsec 1]
      exact this }
  have := hA V.rank n ε (cLoc l τ) (tLoc l τ) p q e sL ρ hLD hgood (G D n) (P D n) (GF D n) ι (s0 V n) H sec I
    (lamSet ψ) hGD Q g
  rw [hsec Q, hI Q] at this
  exact this
end PositivityTheory.Rg.Sw.Glob
