-- Prove2me | solution 1 for Formalism.L2.Col.twAn_sumA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:22.815707+00:00
-- url     : https://prove2.me/submissions/d3f8fa23-d1a7-4be7-86e9-9e585dc66c9e

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Col
theorem _root_.solution {q A B : ℕ} (hq : (q : E) ≠ 0) (G : (ι → E) → K)
    (hvan : ∀ k : ι → ℕ, (∃ f, ¬ q ∣ k f) → G (fun f => twAnPhi q (A + 1) (k f)) = 0) :
    ∑ k : ι → Fin (q ^ (A + 1 + B)), G (fun f => twAnPhi q (A + 1) (k f)) =
      ∑ k : ι → Fin (q ^ (A + B)), G (fun f => twAnPhi q A (k f)) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h => hq (by rw [h, Nat.cast_zero]))
  have hlt : ∀ i : Fin (q ^ (A + B)), q * i.1 < q ^ (A + 1 + B) := fun i => by
    have : q ^ (A + 1 + B) = q * q ^ (A + B) := by rw [show A + 1 + B = (A + B) + 1 by omega, pow_succ']
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left i.2 hq0
  symm
  apply Fintype.sum_of_injective (fun k f => (⟨q * (k f).1, hlt (k f)⟩ : Fin (q ^ (A + 1 + B))))
  · intro k k' h
    funext f
    have := congrArg Fin.val (congrFun h f)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq0 this)
  · intro k hk
    apply hvan
    by_contra hall
    push Not at hall
    apply hk
    refine ⟨fun f => ⟨(k f).1 / q, ?_⟩, ?_⟩
    · have e : q ^ (A + 1 + B) = q * q ^ (A + B) := by rw [show A + 1 + B = (A + B) + 1 by omega, pow_succ']
      have h1 : (k f).1 < q * q ^ (A + B) := lt_of_lt_of_eq (k f).2 e
      exact (Nat.div_lt_iff_lt_mul hq0).2 (by rw [mul_comm]; exact h1)
    · funext f
      exact Fin.ext (Nat.mul_div_cancel' (hall f))
  · intro k
    congr 1
    funext f
    unfold twAnPhi
    push_cast
    rw [pow_succ]
    field_simp
end Formalism.L2.Col
