-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.range_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:19.382291+00:00
-- url     : https://prove2.me/submissions/869740d0-1d51-4493-86c6-a617f35a671e

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_86.hex_17.Thm_GlobalTheory_PsiLemmaCompare_isCyclotomic_iff
import Theorems.hex_8a.hex_49.Thm_GlobalTheory_PsiShiftProof_delPi_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution (y : k⸨X⸩) : (∃ x, ι x = y) ↔ ∀ t : ℤ_[l]ˣ, t ^ (l - 1) = 1 → delPi k t y = y := by
  have h := ((isCyclotomic_iff R ι).1 hι).1
  have : y ∈ Set.range ι ↔ FrobeniusBinomialReduction.DeltaInv k l y := by rw [h]; rfl
  simpa only [FrobeniusBinomialReduction.DeltaInv, delPi_eq, Set.mem_range] using this
end GlobalTheory.PsiShiftProof
