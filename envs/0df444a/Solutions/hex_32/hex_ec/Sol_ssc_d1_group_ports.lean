-- Prove2me | solution 1 for ssc_d1_group_ports
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.542252+00:00
-- url     : https://prove2.me/submissions/2a7650a5-dc65-485b-b713-b655aa594118

import Definitions.hex_a3.hex_c3.Def_SscSlots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
private def readSymbol {r : ℕ} (side : Bool) (p : Fin r × Fin r) : Fin r :=
  if side then p.2 else p.1

private def writeSymbol {r : ℕ} (side : Bool) (p : Fin r × Fin r) (v : Fin r) : Fin r × Fin r :=
  if side then (p.1,v) else (v,p.2)

private theorem keyCount {a r : ℕ} (i : Fin a) (s : Fin r) (side : Bool) :
    (Finset.univ.filter (fun f : Ssc.D1.Labels a r => readSymbol side (f i) = s)).card*r = (r*r)^a := by
  let fix := fun (f : Ssc.D1.Labels a r) (v : Fin r) =>
    Function.update f i (writeSymbol side (f i) v)
  have read (f : Ssc.D1.Labels a r) (v : Fin r) : readSymbol side (fix f v i) = v := by
    cases side <;> simp [fix, readSymbol, writeSymbol]
  have replace (f : Ssc.D1.Labels a r) (v v' : Fin r) : fix (fix f v) v' = fix f v' := by
    funext j
    by_cases h : j=i
    · subst j; cases side <;> simp [fix,writeSymbol]
    · simp [fix,Function.update_of_ne h]
  have restore (f : Ssc.D1.Labels a r) : fix f (readSymbol side (f i)) = f := by
    funext j
    by_cases h : j=i
    · subst j; cases side <;> simp [fix,readSymbol,writeSymbol]
    · simp [fix,Function.update_of_ne h]
  let E : Ssc.D1.Labels a r ≃ ({f : Ssc.D1.Labels a r // readSymbol side (f i)=s} × Fin r) :=
    { toFun := fun f => (⟨fix f s, read f s⟩, readSymbol side (f i))
      invFun := fun v => fix v.1.val v.2
      left_inv := fun f => (replace ..).trans (restore f)
      right_inv := by
        rintro ⟨⟨f,hf⟩,v⟩
        apply Prod.ext
        · apply Subtype.ext
          change fix (fix f v) s = f
          rw [replace, ← hf, restore]
        · exact read f v }
  simpa [Fintype.card_subtype, Ssc.D1.Labels] using (Fintype.card_congr E).symm

theorem solution {a r M : ℕ} (colors : Fin M → Ssc.D1.Labels a r) (B : ℕ)
    (loadBound : ∀ label, (Finset.univ.filter (fun e => colors e = label)).card ≤ B)
    (padded : B*(r*r)^a ≤ 3*M) (i : Fin a) (symbol : Fin r) :
    let rows := (Finset.univ.filter (fun e => ((colors e) i).1 = symbol)).card
    let cols := (Finset.univ.filter (fun e => ((colors e) i).2 = symbol)).card
    rows*r ≤ 3*M ∧ cols*r ≤ 3*M ∧ (rows+cols)*r ≤ 6*M := by
  classical
  have each (side : Bool) :
      (Finset.univ.filter (fun e => readSymbol side (colors e i)=symbol)).card*r ≤ 3*M := by
    let keys := Finset.univ.filter (fun f : Ssc.D1.Labels a r => readSymbol side (f i) = symbol)
    have fiber := Finset.sum_card_fiberwise_eq_card_filter Finset.univ keys colors
    have count : (Finset.univ.filter (fun e => readSymbol side (colors e i)=symbol)).card ≤ keys.card*B := by
      calc
        _ = keys.sum (fun t => (Finset.univ.filter (fun e => colors e=t)).card) := by
          simpa [keys] using fiber.symm
        _ ≤ keys.sum (fun _ => B) := Finset.sum_le_sum (fun t _ => loadBound t)
        _ = _ := by simp [nsmul_eq_mul]
    refine (Nat.mul_le_mul_right r count).trans ?_
    calc
      (keys.card*B)*r = B*(keys.card*r) := by ring
      _ = B*(r*r)^a := by rw [show keys.card*r = (r*r)^a from keyCount i symbol side]
      _ ≤ _ := padded
  have left := each false
  have right := each true
  simp only [readSymbol, Bool.false_eq_true, if_false, if_true] at left right
  exact ⟨left, right, by rw [Nat.add_mul]; omega⟩
