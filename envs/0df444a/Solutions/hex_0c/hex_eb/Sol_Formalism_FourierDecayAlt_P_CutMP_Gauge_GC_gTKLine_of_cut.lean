-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTKLine_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:43.639959+00:00
-- url     : https://prove2.me/submissions/0ff9031f-5d58-4293-bfb6-5c11e1ece7f5

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Theorems.hex_ce.hex_a2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fib_iff_fibAt
import Theorems.hex_e7.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fibAt_smul
import Theorems.hex_43.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_capEig_smul
import Theorems.hex_4d.hex_03.Thm_P2M_RH_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_smul_089fc7c11e1bb0c7
import Theorems.hex_57.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_hsVec_ne_zero
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
import Theorems.hex_c7.hex_73.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_uwb_glev
import Theorems.hex_20.hex_68.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_zeta_muZ
import Theorems.hex_16.hex_8f.Thm_Formalism_FourierDecayAlt_P_Qx8_geom_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTKLineOfCut := by
  intro hEig hAt hEx Wp Wq _ _ _ _ _ _ P Bs X d hH Qρ hK ζ hζ ρ
  obtain ⟨hpl, hk, hcs, -, -, -, -⟩ := id hH
  obtain ⟨hOK, hz, hz', hTz, hTz', -, -⟩ := id hpl
  have hT : 0 < Tz P.k P.r Bs.z := by rw [hTz]; exact hOK.T_pos
  have hT' : 0 < Tz P.k P.r Bs.z' := by rw [hTz']; exact hOK.T'_pos
  have hζ' : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ := by
    rw [hTz, hTz']; exact hζ
  set g := NF.muZ P.k P.r Bs.μsec ζ with hgdef
  have hg : g ∈ Q.Glev P.k P.r (Fin.last P.r) :=
    Formalism.FourierDecayAlt.P.NFRadRedA.uwb_glev (Formalism.FourierDecayAlt.P.NFRadRedA.muZ_uwb hcs.1 hζ')
  have hGG : Q.GGl P.k P.r Bs.z Bs.z' g ≠ 0 := by
    unfold Q.GGl
    rw [Formalism.FourierDecayAlt.P.NFRadRedA.zeta_muZ hz hz' hcs.1 hζ']
    linarith
  obtain ⟨-, -, Fr, -, -, -, hFr, -⟩ := Formalism.FourierDecayAlt.P.Qx8.geom_at hOK.k_pos hz hz' hT hT' hg hGG
  obtain ⟨E0, hE0f, hE0e, hE0n⟩ := hEx Wp Wq P Bs.z Bs.z' Bs.π Bs.π' hpl hk g hg hGG Fr hFr ρ
  set s : ℝ := ‖B.hsVec E0‖ with hs
  have hs0 : s ≠ 0 := by
    rw [hs]; exact norm_ne_zero_iff.mpr (hsVec_ne_zero hE0n)
  set E : Wq →L[ℂ] Wp := ((s : ℂ)⁻¹) • E0 with hEdef
  have hEf : E ∈ NF.Fib P.k P.r Bs.z Bs.z' Bs.μsec Bs.π Bs.π' ζ := fib_iff_fibAt.mpr (fibAt_smul hE0f _)
  have hEe : CapEig P Bs.π' Fr ρ E := capEig_smul hE0e _
  have hEn : E ≠ 0 := by
    rw [hEdef]
    exact smul_ne_zero (inv_ne_zero (by exact_mod_cast hs0)) hE0n
  have hunit : inner ℂ (B.hsVec E) (B.hsVec E) = (1 : ℂ) := by
    rw [hEdef, hsVec_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← hs]
    simp only [map_inv₀, Complex.conj_ofReal]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
    field_simp
    rfl
  refine ⟨E, hEf, (hEig Wp Wq P Bs X d hH Qρ hK ζ hζ Fr hFr ρ E hEf).mpr hEe, hunit, fun Z hZf hZq => ?_⟩
  have hZe : CapEig P Bs.π' Fr ρ Z := (hEig Wp Wq P Bs X d hH Qρ hK ζ hζ Fr hFr ρ Z hZf).mp hZq
  obtain ⟨c, hc⟩ := hAt Wp Wq P Bs.z Bs.z' Bs.π Bs.π' hpl hk g hg hGG Fr hFr ρ E Z
    (fib_iff_fibAt.mp hEf) (fib_iff_fibAt.mp hZf) hEe hZe hEn
  have hi : inner ℂ (B.hsVec E) (B.hsVec Z) = c := by
    rw [hc, hsVec_smul c E, inner_smul_right, hunit, mul_one]
  rw [hi]
  exact hc
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
