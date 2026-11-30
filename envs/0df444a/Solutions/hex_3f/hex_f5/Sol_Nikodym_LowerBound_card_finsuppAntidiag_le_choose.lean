-- Prove2me | solution 1 for Nikodym.LowerBound.card_finsuppAntidiag_le_choose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:45:12.411343+00:00
-- url     : https://prove2.me/submissions/1ceaf528-b0f1-4548-a154-d89e972a3603

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {s m v t : ℕ} (hs : s ≤ m + 1) (hv : v ≤ t) :
    ((Finset.univ : Finset (Fin s)).finsuppAntidiag v).card ≤ (t + m).choose m := by
  rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    Nat.multichoose_eq]
  have hpos : 1 ≤ (t + m).choose m := Nat.choose_pos (by omega)
  rcases s with _ | s
  · rcases v with _ | v
    · simpa using hpos
    · rw [Nat.zero_add, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self v)]
      exact Nat.zero_le _
  · have h1 : s + 1 + v - 1 = v + s := by omega
    rw [h1]
    calc (v + s).choose v ≤ (v + m).choose v := Nat.choose_le_choose v (by omega)
      _ = (v + m).choose m := Nat.choose_symm_add
      _ ≤ (t + m).choose m := Nat.choose_le_choose m (by omega)
end Nikodym.LowerBound
