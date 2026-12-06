-- Prove2me | solution 2 for GlobalTheory.FunObj.isHC_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:23.858175+00:00
-- url     : https://prove2.me/submissions/ef16c4b7-7758-4f23-bb25-d3c08bdce0c0

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_8d.hex_72.Thm_GlobalTheory_FunObj_entries_shift
import Theorems.hex_60.hex_15.Thm_GlobalTheory_FunObj_isRegular_shift
import Theorems.hex_74.hex_7f.Thm_GlobalTheory_FunObj_card_shift
import Theorems.hex_ad.hex_b7.Thm_GlobalTheory_FunObj_card_parD
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_FunObj_isRegular_parD
import Theorems.hex_8c.hex_84.Thm_GlobalTheory_FunObj_entries_parD_int
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_ChiGrid_even_rankV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution {i n : ℕ} (hi : i ≤ D.R.m) (hn : n = rankV D i D.R.m) : IsHC n (Node.par D C (.grid i D.R.m) τ) := by
  refine ⟨isRegular_shift (isRegular_parD D C τ hi), ?_, ?_⟩
  · exact (card_shift _ _).trans ((card_parD D C τ hi).trans hn.symm)
  · intro x hx
    have hx' : x ∈ entries (shift (if Odd (i + D.R.m) then -(1 / 2) else 0) ((Γ).parD i (Γ).m)) := hx
    rw [entries_shift] at hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    obtain ⟨z, rfl⟩ := entries_parD_int D C τ hy
    by_cases ho : Odd (i + D.R.m)
    · obtain ⟨u, hu⟩ := (even_rankV D i D.R.m).2 ho
      refine ⟨z + 1 - (u : ℤ) - 1 + 1 - 1, ?_⟩
      rw [if_pos ho, hn, hu]
      push_cast
      ring
    · have ho' : Odd (rankV D i D.R.m) := Nat.not_even_iff_odd.1 fun h => ho ((even_rankV D i D.R.m).1 h)
      obtain ⟨u, hu⟩ := ho'
      refine ⟨z - u, ?_⟩
      rw [if_neg ho, hn, hu]
      push_cast
      ring
end GlobalTheory.FunObj
