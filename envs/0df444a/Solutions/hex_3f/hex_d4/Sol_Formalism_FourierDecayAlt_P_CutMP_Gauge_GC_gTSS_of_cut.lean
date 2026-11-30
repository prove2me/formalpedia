-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSS_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:30:55.237609+00:00
-- url     : https://prove2.me/submissions/1a08b66c-569f-41d1-97a9-b3a5f2b45736

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_21.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSCut
import Theorems.hex_36.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_fnZ_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTSSOfCut := by
  intro hL hA hC hP
  intro Wp Wq _ _ _ _ _ _ P Bs X d hH e he hk hn
  obtain ⟨s, t, hst, hSL⟩ := hL Wp Wq P Bs X d hH e he hk
  have hc := hC Wp Wq P Bs X d hH e he hk hn s t hst hSL
  choose! C D hCD using hc
  have hζ0 : (((|P.TT| + 1 : ℝ)) : ℂ) ∈ Ann P := by
    show P.TT < Complex.normSq (((|P.TT| + 1 : ℝ)) : ℂ)
    rw [Complex.normSq_ofReal]
    nlinarith [abs_nonneg P.TT, le_abs_self P.TT]
  apply hP Wp Wq P Bs X d hH e he hk hn C D
  · intro l hl Φ ρ'
    obtain ⟨h1, h2⟩ := hSL l hl Φ ρ'
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [fnZ_congr P (f := s l ρ' ρ) (g := fun _ => C l ρ' ρ) (fun ζ hζ => (hCD l hl ρ' ρ ζ hζ).1)]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [fnZ_congr P (f := t l ρ' ρ) (g := fun _ => D l ρ' ρ) (fun ζ hζ => (hCD l hl ρ' ρ ζ hζ).2)]
  · intro l hl ρ ρ'
    have h := hA Wp Wq P Bs X d hH e he hk s t hst hSL l hl ρ ρ' _ hζ0
    rw [(hCD l hl ρ ρ' _ hζ0).2, (hCD l hl ρ' ρ _ hζ0).1] at h
    exact h
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
