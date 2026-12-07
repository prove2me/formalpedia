-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.integrableOn_Kr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:41.161925+00:00
-- url     : https://prove2.me/submissions/d246db0d-7fb3-41f8-bcd1-5ac9b7f6499e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_5d.hex_5b.Thm_GlobalTheory_CompanionTheory_RankinKernel_exists_box
import Theorems.hex_6b.hex_d9.Thm_GlobalTheory_CompanionTheory_RankinKernel_integrable_Kr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution (ψ : AddChar F Circle) {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c)
    {s : ℂ} (hs : Strip s) {B : Set (Fin 2 → F)} (hB : IsCompact B) :
    IntegrableOn (fun p : (Fin 2 → F) × (Fin 2 → F) => Kr ν c s p.1 ![0, 1] p.2)
      (B ×ˢ B) ((m2 ψ).prod (m2 ψ)) := by
  obtain ⟨n, hn⟩ := exists_box hB
  refine IntegrableOn.mono_set ?_ (Set.prod_mono hn hn)
  have h := integrable_Kr ψ hν hc hs n
  rw [← Measure.restrict_pi_pi, Measure.prod_restrict] at h
  exact h
end GlobalTheory.CompanionTheory.RankinKernel
