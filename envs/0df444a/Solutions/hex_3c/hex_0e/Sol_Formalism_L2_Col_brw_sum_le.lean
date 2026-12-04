-- Prove2me | solution 1 for Formalism.L2.Col.brw_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:11.633926+00:00
-- url     : https://prove2.me/submissions/eabd96af-c5dd-4c53-bcfc-7cbba63f33dc

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_15.hex_2c.Thm_Formalism_L2_Col_brw_last_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hκ : 1 ≤ κ) (f : Fin (κ + 1) → ℝ) (c : ℝ) (h : ∀ i, i ≠ 0 → i ≠ Fin.last κ → f i ≤ c) :
    ∑ i, f i ≤ f 0 + f (Fin.last κ) + ((κ : ℝ) - 1) * c := by
  classical
  have h0 := brw_last_ne_zero hκ
  have e1 : ∑ i, f i = f 0 + ∑ i ∈ Finset.univ.erase (0 : Fin (κ + 1)), f i :=
    (Finset.add_sum_erase _ f (Finset.mem_univ 0)).symm
  have e2 : ∑ i ∈ Finset.univ.erase (0 : Fin (κ + 1)), f i =
      f (Fin.last κ) + ∑ i ∈ (Finset.univ.erase (0 : Fin (κ + 1))).erase (Fin.last κ), f i :=
    (Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩)).symm
  have e3 : ∑ i ∈ (Finset.univ.erase (0 : Fin (κ + 1))).erase (Fin.last κ), f i ≤
      ((Finset.univ.erase (0 : Fin (κ + 1))).erase (Fin.last κ)).card • c :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      h i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have e4 : ((Finset.univ.erase (0 : Fin (κ + 1))).erase (Fin.last κ)).card = κ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [e4, nsmul_eq_mul, Nat.cast_sub hκ] at e3
  push_cast at e3
  rw [e1, e2]
  linarith
end Formalism.L2.Col
