-- Prove2me | solution 1 for GlobalTheory.LatJet.An.Chain.iterD_ofFn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:40.61349+00:00
-- url     : https://prove2.me/submissions/8ea41c3d-d2d8-460e-9934-2372fe785151

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivCompCongr
import Theorems.hex_d0.hex_a9.Thm_GlobalTheory_LatJet_An_Chain_iterD_ofFn
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single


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
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical Topology ContDiff
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Chain
variable {I : Type} [Fintype I]
namespace GlobalTheory.LatJet.An.Chain
theorem _root_.solution {f : (I → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) (s : Fin k → I) :
    iterD (List.ofFn s) f 0 = iteratedFDeriv ℂ k f 0 (fun a => Pi.single (s a) 1) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  exact iterD_ofFn Metric.isOpen_ball (hfr.contDiffOn Metric.isOpen_ball.uniqueDiffOn) k s 0
    (Metric.mem_ball_self hr)
end GlobalTheory.LatJet.An.Chain
