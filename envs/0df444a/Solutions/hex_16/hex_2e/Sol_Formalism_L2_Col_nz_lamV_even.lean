-- Prove2me | solution 1 for Formalism.L2.Col.nz_lamV_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:25.623184+00:00
-- url     : https://prove2.me/submissions/f43a080f-9355-4b8c-922f-cd09763a9594

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_0e.hex_e2.Thm_Formalism_L2_Col_nz_sV_int
import Theorems.hex_54.hex_5b.Thm_Formalism_L2_Col_nz_lamV_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R} {j : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hW : W.Ok) (hf : Even X.f) (he : ∀ j : Fin R.m, ∃ z : ℤ, ∑ τ, (W.row τ).e j = 2 * (z : ℚ))
    (h1 : 1 ≤ j) (h2 : j ≤ R.m) (a : Fin R.nV) (ha : R.r ≤ a.1) : Even (∑ τ, (W.lamV j τ).w (posV R j a)) := by
  have hB : j - 1 < R.m := by omega
  obtain ⟨z, hz⟩ := he ⟨j - 1, hB⟩
  obtain ⟨y, hy⟩ := nz_sV_int R j
  obtain ⟨c, hc⟩ := hf
  have h3 : ((∑ τ, (W.lamV j τ).w (posV R j a) : ℤ) : ℚ) = ((2 * (-z + (c : ℤ) * y) : ℤ) : ℚ) := by
    push_cast
    rw [Finset.sum_congr rfl fun τ _ => nz_lamV_val hW h1 h2 τ a ha, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ]
    have h4 : ∑ τ, (W.row τ).eAt (j - 1) = 2 * (z : ℚ) := by
      rw [← hz]
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold RowPar.eAt
      rw [dif_pos hB]
    have h5 : Fintype.card X.Tau = c + c := hc
    rw [h4, h5, hy, nsmul_eq_mul]
    push_cast
    ring
  have h6 : ∑ τ, (W.lamV j τ).w (posV R j a) = 2 * (-z + (c : ℤ) * y) := by exact_mod_cast h3
  rw [h6]
  exact even_two_mul _
end Formalism.L2.Col
