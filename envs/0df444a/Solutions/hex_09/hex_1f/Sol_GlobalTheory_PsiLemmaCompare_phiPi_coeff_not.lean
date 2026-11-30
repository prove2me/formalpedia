-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.phiPi_coeff_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:12:11.2563+00:00
-- url     : https://prove2.me/submissions/6e9e4af5-796c-4e76-9b08-ac8afbba6539

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff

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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (x : k⸨X⸩) (n : ℤ) (h : ¬ (l : ℤ) ∣ n) : (OnePlusPowerCharacters.phiPi k l x).coeff n = 0 := by
  unfold OnePlusPowerCharacters.phiPi
  erw [HahnSeries.embDomainRingHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨q, rfl⟩
  exact h ⟨q, rfl⟩
end GlobalTheory.PsiLemmaCompare
