-- Prove2me | Definitions.hex_b8.hex_fc.Def_COAICombinatoricsContingencyTablesTransportBalancedEnumeration
-- name    : COAICombinatoricsContingencyTablesTransportBalancedEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T03:34:08.572921+00:00
-- url     : https://prove2.me/theorems/b8fcd3a1-6b22-5f0f-b336-edcfada6cc7d
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportBalancedEnumeration
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_92.hex_7d.Def_COAICombinatoricsContingencyTablesTransportBalancedFamily

namespace OAI

/-!
# Balanced elimination as a finite assignment sum

The recursive integer marginal equals the finite sum over the choices in
all eliminated large-cell pairs. This identifies the signature marginal
with the completion count.
-/

namespace ContingencyTables.BalancedEnumeration

open scoped BigOperators Classical
open BalancedFamily IntegerMarginal BalancedBox

@[reducible] def Assignments : List ℕ → Type
  | [] => PUnit
  | M::Ms => Assignments Ms × Fin (M+1)

@[reducible] instance assignmentsFintype (Ms : List ℕ) : Fintype (Assignments Ms) := by
  induction Ms with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | cons M Ms ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Assignments Ms × Fin (M+1)))

def embedding {I : Type*} : (Ms : List ℕ) → (I → ℕ) → Assignments Ms → Coordinates I Ms → ℕ
  | [],z,_ => z
  | M::Ms,z,a => profile (embedding Ms z a.1) a.2.val (M-a.2.val)

theorem eliminate_eq_sum {I : Type*} (Ms : List ℕ)
    (F : (Coordinates I Ms → ℕ) → ℝ) (z : I → ℕ) :
    eliminate Ms F z=∑ a : Assignments Ms, F (embedding Ms z a) := by
  induction Ms with
  | nil => simp only [eliminate,Assignments,embedding,Fintype.sum_unique]
  | cons M Ms ih =>
    change eliminate Ms (marginal F M) z=
      ∑ a : Assignments Ms × Fin (M+1), F (profile (embedding Ms z a.1) a.2.val (M-a.2.val))
    rw [ih,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    unfold marginal
    exact (Fin.sum_univ_eq_sum_range (fun j => F (profile (embedding Ms z a) j (M-j))) (M+1)).symm

lemma embedding_inBox {I : Type*} (Ms : List ℕ) (m : I → ℕ) (z : I → ℕ)
    (hz : InBox m z) (a : Assignments Ms) : InBox (bounds m Ms) (embedding Ms z a) := by
  induction Ms with
  | nil => exact hz
  | cons M Ms ih =>
    apply profile_inBox (bounds m Ms) (embedding Ms z a.1) M a.2.val (M-a.2.val)
    · exact ih a.1
    · have ha := a.2.isLt; omega
    · exact Nat.sub_le _ _

lemma embedding_total {I : Type*} [Fintype I] (Ms : List ℕ) (z : I → ℕ)
    (a : Assignments Ms) :
    (∑ i, embedding Ms z a i)=(∑ i, z i)+Ms.sum := by
  induction Ms with
  | nil => simp only [embedding,List.sum_nil,add_zero]
  | cons M Ms ih =>
    change (∑ i, profile (embedding Ms z a.1) a.2.val (M-a.2.val) i)=_
    rw [profile_total,ih]
    have ha := a.2.isLt
    simp only [List.sum_cons]
    omega

end ContingencyTables.BalancedEnumeration

end OAI


