-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.gam_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:20.233697+00:00
-- url     : https://prove2.me/submissions/639c5b3d-360d-49b6-b066-2e2bb4a613c9

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_53.hex_b5.Thm_GlobalTheory_PsiLemmaCompare_binom_ne
import Theorems.hex_41.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrobeniusBinomialReduction_binomPow_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution : (1 + PowerSeries.X : k⟦X⟧) ^ (1 + l) - 1 ≠ 0 := by
  rw [← FrobeniusBinomialReduction.binomPow_natCast k l]
  refine binom_ne _ ?_
  rw [map_natCast]
  simp
end GlobalTheory.PsiLemmaCompare
