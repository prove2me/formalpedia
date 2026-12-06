-- Prove2me | Definitions.hex_57.hex_52.Def_SscModeCursorSpace
-- name    : SscModeCursorSpace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.919736+00:00
-- url     : https://prove2.me/theorems/5752240d-93ac-5263-b785-d031176a047d
-- title:
--   Polynomial size of the streaming frontier
-- statement:
--   A global bound on remaining budget, the ordering of pending depths, and the number of siblings per depth bound the number and size of all live records.

import Definitions.hex_bc.hex_af.Def_SscModeCursor
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace Ssc.D1.ModeCursor

/-- Dimension and unary tape data bounds for one pending prefix. -/
def Fits (m tierSum budget : ℕ) (t : Task) :=
  t.chosen.length+t.tiers.length=m ∧ t.tiers.sum≤tierSum ∧ t.chosen.sum+t.budget≤budget

def atDepth (ts : List Task) (i : ℕ) := (ts.filter (fun t=>decide (t.tiers.length=i))).length

structure Valid (m tierSum budget : ℕ) (ts : List Task) : Prop where
  fits : ∀t∈ts,Fits m tierSum budget t
  order : ts.Pairwise (fun t u=>t.tiers.length≤u.tiers.length)
  width : ∀i,atDepth ts i≤budget+1

theorem rootValid (js : List ℕ) (b : ℕ) : Valid js.length js.sum b [initial js b] := by
  constructor
  · intro t ht; simpa [List.mem_singleton] using (show ∀t, t=initial js b→Fits js.length js.sum b t by intro t ht; subst t; simp [initial,Fits]) t (List.mem_singleton.mp ht)
  · simp
  · intro i; by_cases h : js.length=i <;> simp [atDepth,initial,h]

theorem fitsChild {m d b j : ℕ} {js : List ℕ} {v : ℕ} {xs : List ℕ}
    (h : Fits m d b ⟨j::js,v,xs⟩) {x : ℕ} (cost : x≤v/(j+1)) :
    Fits m d b (child j js v xs x) := by
  have hx : x*(j+1)≤v := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp cost
  have pos := Nat.le_mul_of_pos_right x (Nat.succ_pos j)
  rw [Nat.mul_comm] at hx pos
  change x≤(j+1)*x at pos
  have sub : v-(j+1)*x+(j+1)*x=v := Nat.sub_add_cancel hx
  simp only [Fits,List.length_cons,List.sum_cons] at h
  simp only [Fits,child,List.length_append,List.length_cons,List.length_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

theorem depthAppend (ts us : List Task) (i : ℕ) : atDepth (ts++us) i=atDepth ts i+atDepth us i := by
  simp [atDepth,List.filter_append]

theorem depthCons (t : Task) (ts : List Task) (i : ℕ) :
    atDepth (t::ts) i=(if t.tiers.length=i then 1 else 0)+atDepth ts i := by
  by_cases h : t.tiers.length=i <;> simp [atDepth,h,Nat.add_comm]

theorem depthEmpty (ts : List Task) (i : ℕ) (h : ∀t∈ts,t.tiers.length≠i) : atDepth ts i=0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [depthCons,if_neg (h t List.mem_cons_self),ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))]

theorem advanceValid {m d b : ℕ} (ts : List Task) (ok : Valid m d b ts) : Valid m d b (step ts).2 := by
  cases ts with
  | nil => exact ok
  | cons t ts =>
    obtain ⟨future,ordered⟩ := List.pairwise_cons.mp ok.order
    have tail : Valid m d b ts := ⟨fun u h=>ok.fits u (List.mem_cons_of_mem _ h),ordered,fun i=>by
      have bound := ok.width i; rw [depthCons] at bound; omega⟩
    obtain ⟨tiers,budget,xs⟩ := t
    cases tiers with
    | nil => exact tail
    | cons j js =>
      let cs := children j js budget xs
      have whole := ok.fits _ List.mem_cons_self
      have pool : budget≤b := by have bound : xs.sum+budget≤b := whole.2.2; omega
      have each (t : Task) (ht : t∈cs) : Fits m d b t ∧ t.tiers=js := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact ⟨fitsChild whole (Nat.le_of_lt_succ (List.mem_range.mp hx)),rfl⟩
      change Valid m d b (cs++ts)
      constructor
      · intro t ht
        rcases List.mem_append.mp ht with h|h
        · exact (each t h).1
        · exact tail.fits t h
      · apply List.pairwise_append.mpr
        refine ⟨?_,ordered,?_⟩
        · exact List.pairwise_of_forall_mem_list (fun t ht u hu=>by rw [(each t ht).2,(each u hu).2])
        · intro t ht u hu
          have h := future u hu
          rw [(each t ht).2]; exact (Nat.le_succ _).trans h
      · intro i; rw [depthAppend]
        by_cases hi : i=js.length
        · subst i
          have none := depthEmpty ts js.length (fun t ht=>by have := future t ht; simp only [List.length_cons] at this; omega)
          have bal : atDepth cs js.length≤cs.length := List.length_filter_le ..
          have count : cs.length=budget/(j+1)+1 := by simp [cs,children]
          have := Nat.div_le_self budget (j+1); omega
        · have none := depthEmpty cs i (fun t ht=>by rw [(each t ht).2]; exact Ne.symm hi)
          rw [none,Nat.zero_add]; exact tail.width i

private theorem singleSum (i n : ℕ) :
    ((List.range n).map (fun j=>if i=j then 1 else 0)).sum=(if i<n then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    by_cases eq : i=n <;> by_cases lt : i<n <;> by_cases inside : i<n+1 <;> simp [eq,lt,inside] <;> omega

theorem totalDepth (ts : List Task) (m : ℕ) (h : ∀t∈ts,t.tiers.length≤m) :
    ((List.range (m+1)).map (atDepth ts)).sum=ts.length := by
  induction ts with
  | nil =>
    change ((List.range (m+1)).map (fun _=>0)).sum=0
    simp
  | cons t ts ih =>
    let a := fun i=>if t.tiers.length=i then 1 else 0
    have point : atDepth (t::ts)=fun i=>a i+atDepth ts i := funext (depthCons t ts)
    have single : ((List.range (m+1)).map a).sum=1 := by
      exact (singleSum t.tiers.length (m+1)).trans (if_pos (Nat.lt_succ_of_le (h t List.mem_cons_self)))
    rw [point,List.sum_map_add,single,ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)),List.length_cons,Nat.add_comm]

theorem stackCount {m d b : ℕ} (ts : List Task) (ok : Valid m d b ts) : ts.length≤(m+1)*(b+1) := by
  have eq := totalDepth ts m (fun t ht=>by have h := (ok.fits t ht).1; omega)
  rw [←eq]
  calc
    _ ≤ ((List.range (m+1)).map (fun _=>b+1)).sum := List.sum_le_sum (fun i _=>ok.width i)
    _ = _ := by simp [Nat.mul_comm]

end Ssc.D1.ModeCursor


