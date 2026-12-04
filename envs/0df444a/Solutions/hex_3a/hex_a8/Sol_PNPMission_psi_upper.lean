-- Prove2me | solution 1 for PNPMission.psi_upper
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T11:53:28.069821+00:00
-- url     : https://prove2.me/submissions/3be2d591-e19f-4f4f-aa7d-35a5b4320188

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
import Theorems.hex_66.hex_5e.Thm_PNPMission_sat_gadget_value
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

private theorem xor_neg_aux : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b) := by decide

private theorem psiBlockVal_eq {V : Type*} {m : ℕ} (Φ : Fin m → Clause V) (sg : Fin m → Fin 3 → Bool)
    (τ : Target V m → Bool) (i : Fin m) :
    psiBlockVal Φ sg τ i =
      (litVal (restrict τ) (Φ i).1 ||
          ((!litVal (restrict τ) (Φ i).2.1) ^^ (τ (Sum.inr (i, 0)) ^^ sg i 0))).toNat +
        (litVal (restrict τ) (Φ i).2.1 ||
          ((τ (Sum.inr (i, 0)) ^^ sg i 0) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat +
        (litVal (restrict τ) (Φ i).2.2 ||
          ((!litVal (restrict τ) (Φ i).2.1) ^^ (τ (Sum.inr (i, 1)) ^^ sg i 1))).toNat := by
  unfold psiBlockVal psiBlock satGadgetClauses
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xorOrClause, litVal,
    liftLit, freshLit, negLit, restrict, xor_neg_aux, Nat.add_zero, Nat.add_assoc]

theorem solution {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    psiVal Φ sg τ ≤ 2 * m + satVal Φ (restrict τ) := by
  have h : ∀ i, psiBlockVal Φ sg τ i ≤ 2 + orClause (restrict τ) (Φ i) := by
    intro i
    have hg := (PNPMission.sat_gadget_value (litVal (restrict τ) (Φ i).1)
      (litVal (restrict τ) (Φ i).2.1) (litVal (restrict τ) (Φ i).2.2)
      (sg i 0) (sg i 1)).1 (τ (Sum.inr (i, 0))) (τ (Sum.inr (i, 1)))
    rw [psiBlockVal_eq]
    unfold orClause
    split_ifs at hg with hc
    · rw [hc]
      simp only [Bool.toNat_true]
      omega
    · rw [Bool.not_eq_true] at hc
      rw [hc]
      simp only [Bool.toNat_false]
      omega
  calc psiVal Φ sg τ = ∑ i : Fin m, psiBlockVal Φ sg τ i := rfl
    _ ≤ ∑ i : Fin m, (2 + orClause (restrict τ) (Φ i)) :=
        Finset.sum_le_sum (fun i _ => h i)
    _ = 2 * m + satVal Φ (restrict τ) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, satVal]
        ring
