-- Prove2me | solution 1 for Formalism.L2.G.Pend.linS_LkB
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:47:32.686083+00:00
-- url     : https://prove2.me/submissions/b1bb8e4a-9057-41e0-b35f-f2f8143b3fe2

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.L2.G.Pend Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
theorem _root_.solution (z : X.ZA j) : linS (LkB X Kc j B) z = actS X Kc j B z  := by
  classical
  unfold Formalism.L2.G.Pend.linS Formalism.L2.G.Pend.actS
  obtain ⟨v, s, a, b⟩ := z
  have e : ∀ y, (MvPowerSeries.C (Formalism.L2.G.Pend.LkB X Kc j B ⟨v, (s, a, b)⟩ y) : MvPowerSeries (X.ZA j) Kc) * MvPowerSeries.X y
      = ∑ a', if y = (⟨v, (s, a', b)⟩ : X.ZA j) then MvPowerSeries.C (Formalism.L2.G.Pend.cf X Kc j B v s a a') * MvPowerSeries.X (⟨v, (s, a', b)⟩ : X.ZA j) else 0 := by
    intro y
    unfold Formalism.L2.G.Pend.LkB
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    split_ifs with h
    · rw [h]
    · rw [map_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  congr 2
  unfold Formalism.L2.G.Pend.cf
  split_ifs <;> rfl

