-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.assembleX_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:23.486564+00:00
-- url     : https://prove2.me/submissions/e3674c36-a1f0-4000-ad3a-6b194fb391b4

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_PsiLemmaCompare_single_eq
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_mul
import Theorems.hex_09.hex_1f.Thm_GlobalTheory_PsiLemmaCompare_phiPi_coeff_not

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
theorem _root_.solution (y : Fin l → k⸨X⸩) (q : ℤ) (j : Fin l) :
    (assembleX k l y).coeff (l * q + (j : ℕ)) = (y j).coeff q := by
  have hv : ∀ (i : ℕ) (z : k⸨X⸩) (n : ℤ), (vv k ^ i * z).coeff n = z.coeff (n - i) := by
    intro i z n
    rw [← zpow_natCast, ← single_eq]
    conv_lhs => rw [← sub_add_cancel n i]
    rw [HahnSeries.coeff_single_mul_add, one_mul]
  rw [assembleX, HahnSeries.coeff_sum, Finset.sum_eq_single j]
  · rw [hv, add_sub_cancel_right, phiPi_coeff_mul]
  · intro i _ hij
    rw [hv, phiPi_coeff_not]
    intro hd
    rw [add_sub_assoc] at hd
    have h2 : (l : ℤ) ∣ ((j : ℕ) : ℤ) - (i : ℕ) := (dvd_add_right (dvd_mul_right _ _)).1 hd
    have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by
      have := i.2; have := j.2
      rw [abs_lt]; constructor <;> omega)
    exact hij (Fin.ext (by omega))
  · simp
end GlobalTheory.PsiLemmaCompare
