-- Prove2me | solution 1 for GlobalTheory.CycRoots.lvl_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:37:59.065808+00:00
-- url     : https://prove2.me/submissions/e1901037-f108-408f-98e6-5d93f69f1761

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
import Theorems.hex_1a.hex_c4.Thm_GlobalTheory_CycFr_mul_lvl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] (ζ : O)
    (hζ : IsPrimitiveRoot ζ l) :
    lvl l O 0 = ∏ b ∈ (Finset.univ : Finset (ZMod l)).erase 0, (X - C (ζ ^ b.val - 1)) := by
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have h1 := congrArg (Polynomial.aeval (1 + X : O⟦X⟧))
    (X_pow_sub_C_eq_prod hζ hl (one_pow l))
  simp only [map_sub, map_pow, map_prod, Polynomial.aeval_X, Polynomial.aeval_C, map_one,
    mul_one] at h1
  have h2 : ∏ i ∈ Finset.range l, (1 + X - (algebraMap O O⟦X⟧ ζ) ^ i) =
      ∏ b : ZMod l, (X - C (ζ ^ b.val - 1)) := by
    symm
    refine Finset.prod_bij (fun b _ => b.val) (fun b _ => Finset.mem_range.2 (ZMod.val_lt b))
      (fun a _ b _ h => ZMod.val_injective l h)
      (fun i hi => ⟨(i : ZMod l), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)⟩)
      (fun b _ => ?_)
    simp only [map_sub, map_pow, map_one, show algebraMap O O⟦X⟧ = C from rfl]; ring
  have h3 := mul_lvl (l := l) (O := O) 0
  rw [h2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod l))] at h1
  simp only [pow_zero, pow_one, zero_add, add_sub_cancel_left] at h3
  rw [h1] at h3
  simp only [ZMod.val_zero, pow_zero, sub_self, map_zero, sub_zero] at h3
  exact mul_left_cancel₀ X_ne_zero h3
end GlobalTheory.CycRoots
