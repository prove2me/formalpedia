-- Prove2me | Definitions.hex_99.hex_ab.Def_SscStreamWeight
-- name    : SscStreamWeight
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:40.230448+00:00
-- url     : https://prove2.me/theorems/99aba2a9-2819-5606-bc0d-6109f24fa483
-- title:
--   Weight of an emitted exponent tuple
-- statement:
--   Relate the tape counter of weighted exponents to the coefficient weight in the abstract expansion.

import Definitions.hex_69.hex_ec.Def_SscGlobalModeTape

namespace Ssc.D1.StreamWeight

open WordCode WordFunction

theorem small {js xs : List ℕ} (len : xs.length=js.length) (x : ℕ) (mem : x∈xs) : x≤exponentCost js xs := by
  induction js generalizing xs with
  | nil => simp_all
  | cons j js ih =>
    cases xs with
    | nil => simp at mem
    | cons v xs =>
      have lengths : xs.length=js.length := Nat.succ.inj len
      change x≤(j+1)*v+exponentCost js xs
      rcases List.mem_cons.mp mem with rfl|tail
      · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
      · exact (ih lengths tail).trans (Nat.le_add_left _ _)

theorem weighted {r n p : ℕ} {m : Fin r→Fin r→ℕ} (tier : ∀t s,Fin (m t s)→ℕ)
    (order : Fin n≃Σt,Incoming m t) (xs : List ℕ) (len : xs.length=n) (sm : ∀x∈xs,x<p+1) :
    let tiers := fun i : Fin n=>tier (order i).1 (order i).2.1 (order i).2.2
    exponentCost (List.ofFn tiers) xs=codeWeight (fun t s q=>tier t s q+1) (readModeWord p order xs) := by
  let tiers := fun i : Fin n=>tier (order i).1 (order i).2.1 (order i).2.2
  let get := fun i : Fin n=>xs[i.val]'(i.isLt.trans_le len.ge)
  have source : List.ofFn get=xs := by
    apply List.ext_getElem
    · simp [len]
    · intro j _ _; simp [get]
  have total : exponentCost (List.ofFn tiers) (List.ofFn get)=Finset.univ.sum (fun i=>(tiers i+1)*get i) := by
    unfold exponentCost; rw [←Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem <;> simp [List.getElem_zipWith]
  let read := readModeWord p order xs
  have digit (i : Fin n) : (read (order i).1 (order i).2).val=get i := by
    have hi : i.val<xs.length := i.isLt.trans_le len.ge
    have low := sm _ (List.getElem_mem hi)
    simp [read,readModeWord,List.getElem?_eq_getElem hi,Nat.mod_eq_of_lt low,get]
  let field := fun z : Σt,Incoming m t=>(tier z.1 z.2.1 z.2.2+1)*(read z.1 z.2).val
  calc
    exponentCost (List.ofFn tiers) xs = _ := (congrArg (exponentCost (List.ofFn tiers)) source).symm.trans total
    _=Finset.univ.sum field := by
      apply Fintype.sum_equiv order; intro i
      change (tiers i+1)*get i=(tiers i+1)*(read (order i).1 (order i).2).val
      rw [digit]
    _=_ := by
      dsimp only [field]
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma]
      exact Finset.sum_comm

variable {H n a p : ℕ} (L : TileLayout (Fin H×Labels a 64) n a 64)

theorem weight (xs : List ℕ) (len : xs.length=(GlobalModeTape.labels (p':=p) L).size) (sm : ∀x∈xs,x<p+1) :
    GlobalModeTape.sumCost (ModeCursorTape.nums xs) xs.length p=
    codeWeight (fun g h z=>L.tier g h z+1) (ModeCoordinates.code L (GlobalModeTape.digits (p':=p) L xs)) := by
  rw [GlobalModeTape.costs _ _ _ rfl,len,GlobalModeTape.tiersCorrect L,←GlobalModeTape.modeWord L xs]
  exact weighted (fun g h z=>L.tier g h z) (GlobalModeTape.order L) xs len sm

end Ssc.D1.StreamWeight


