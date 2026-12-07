-- Prove2me | solution 1 for GroundTheory.Global.ne_one_of_charInner_sum_indFun_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:36.088324+00:00
-- url     : https://prove2.me/submissions/1f5082d2-0c51-4407-aed7-e574ebb301ee

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Theorems.hex_bd.hex_c6.Thm_GroundTheory_Global_charInner_indFun_char_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
variable {G : Type*} [Group G] [Fintype G]
namespace GroundTheory.Global
theorem _root_.solution {ι : Type*} [Fintype ι] {H : ι → Subgroup G}
    [∀ i, Fintype (H i)] (n : ι → ℕ) (l : ∀ i, H i →* ℂˣ)
    (h : charInner G (∑ i, n i • indFun (H i).subtype (fun k ↦ (l i k : ℂ))) 1 = 0) (i : ι)
    (hi : n i ≠ 0) : l i ≠ 1 := by
  classical
  have hsum : charInner G (∑ i, n i • indFun (H i).subtype (fun k ↦ (l i k : ℂ))) 1 =
      ((∑ i, n i * if l i = 1 then 1 else 0 : ℕ) : ℂ) := by
    rw [map_sum, LinearMap.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, LinearMap.smul_apply, charInner_indFun_char_one, nsmul_eq_mul]
  rw [hsum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h
  intro hl
  have := h i (Finset.mem_univ i)
  rw [if_pos hl, mul_one] at this
  exact hi this
end GroundTheory.Global
