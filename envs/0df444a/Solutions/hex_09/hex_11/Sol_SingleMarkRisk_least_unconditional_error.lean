-- Prove2me | solution 1 for SingleMarkRisk.least_unconditional_error
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:37:26.249632+00:00
-- url     : https://prove2.me/submissions/0fe13863-8fde-4d4c-9362-cb52613a7b85

import Definitions.hex_c5.hex_56.Def_B66S0202
open SingleMarkRisk

private theorem unchanged {n : Nat} (t : Tree n) (i : Fin n) (hi : i ∉ trace0 t) : action t (some i)=action t none := by
  induction t with
  | leaf r => rfl
  | query j a b ia ib => simp only [trace0,List.mem_cons,not_or] at hi; simpa [action,hi.1] using ia hi.2

private theorem length0 {n : Nat} (t : Tree n) : (trace0 t).length=steps t none := by
  induction t <;> simp_all [trace0,steps]

private theorem errNonneg {n : Nat} (t : Tree n) (s : Option (Fin n)) : 0 ≤ error t s := by
  unfold error; split_ifs <;> norm_num

private theorem perTree {n : Nat} (t : Tree n) : (n:ℝ) ≤ n*(error t none + reject t none) + (∑ i : Fin n, error t (some i)) + steps t none := by
  classical
  have posS : 0 ≤ ∑ i : Fin n, error t (some i) := Finset.sum_nonneg (fun i _ => errNonneg _ _)
  cases ha : action t none with
  | yes | abstain => simp [error,reject,ha] at posS ⊢ <;> linarith [Nat.cast_nonneg (α:=ℝ) (steps t none)]
  | no =>
    let seen := (trace0 t).toFinset
    have pt (i : Fin n) : (1:ℝ) ≤ error t (some i) + (if i ∈ seen then 1 else 0) := by
      by_cases h : i ∈ seen
      · simp [h,error]; split <;> norm_num
      · have nh : i ∉ trace0 t := by simpa [seen] using h
        simp [h,error,unchanged t i nh,ha]
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pt i)
    have cseen : (seen.card:ℝ) ≤ steps t none := by exact_mod_cast (trace0 t).toFinset_card_le.trans_eq (length0 t)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at bound
    have count : (∑ i : Fin n, if i ∈ seen then (1:ℝ) else 0) = seen.card := by simp
    rw [count] at bound
    rw [show error t none = 0 by simp [error,ha],show reject t none = 0 by simp [reject,ha]]
    linarith

private def scan {n : Nat} : List (Fin n) → Tree n
  | [] => .leaf .no | i::xs => .query i (scan xs) (.leaf .yes)

private theorem scan0 {n : Nat} (xs : List (Fin n)) : action (scan xs) none=.no := by induction xs <;> simp_all [action,scan]
private theorem scan1 {n : Nat} (xs : List (Fin n)) (i : Fin n) : action (scan xs) (some i) = (if i ∈ xs then .yes else .no) := by
  induction xs with
  | nil => simp [scan,action]
  | cons j xs ih => by_cases eq : i=j <;> simp [scan,action,eq,ih]
private theorem scanBudget {n : Nat} (xs : List (Fin n)) (s : Option (Fin n)) : steps (scan xs) s ≤ xs.length := by
  induction xs with
  | nil => simp [scan,steps]
  | cons j xs ih => simp only [scan,steps,List.length_cons]; split <;> simp_all

private theorem lower {n : Nat} (hn : 0<n) {q δ e : ℝ} (H : feasible n q δ e) : max 0 (1-q/n-δ)/2 ≤ e := by
  obtain ⟨m,w,t,hw,ws,all⟩ := H
  have h0 := all none
  have ep : 0 ≤ e := (Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (errNonneg _ _))).trans h0.2.2
  have pn : (0:ℝ)<n := by exact_mod_cast hn
  have pol (j : Fin m) : w j * n ≤ n*(w j * error (t j) none + w j * reject (t j) none) + (∑ i : Fin n, w j * error (t j) (some i)) + w j * steps (t j) none := by
    have h := mul_le_mul_of_nonneg_left (perTree (t j)) (hw j); rw [← Finset.mul_sum]; linarith only [h]
  have combined := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pol j)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,ws,one_mul] at combined
  simp_rw [Finset.mul_sum (s:=Finset.univ) (f:=fun i : Fin n => error _ (some i))] at combined
  rw [Finset.sum_comm (f:=fun j (i : Fin n) => w j * error (t j) (some i))] at combined
  have pe := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ => (all (some i)).2.2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at pe
  have b1 := mul_le_mul_of_nonneg_left (add_le_add h0.2.2 h0.2.1) pn.le
  have low : 1-δ-2*e ≤ q/n := (le_div_iff₀ pn).mpr (by linarith only [combined,pe,b1,h0.1])
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr; exact max_le (by linarith) (by linarith)

theorem solution (n : Nat) (hn : 0<n) (q δ : ℝ) (hq : 0≤q) (hd : 0≤δ) :
    IsLeast {e : ℝ | SingleMarkRisk.feasible n q δ e} (max 0 (1-q/n-δ)/2) := by
  classical
  refine ⟨?_,fun _ h => lower hn h⟩
  have pn : (0:ℝ)<n := by exact_mod_cast hn
  let h := min 1 (q/n); let r := min δ (1-h); let f := (1-h-r)/2
  have h0 : 0 ≤ h := le_min (by norm_num) (div_nonneg hq pn.le)
  have h1 : h ≤ 1 := min_le_left ..
  have hq' : h*(n:ℝ) ≤ q := (le_div_iff₀ pn).mp (min_le_right ..)
  have r0 : 0 ≤ r := le_min hd (by linarith)
  have rd : r ≤ δ := min_le_left ..
  have r1 : r ≤ 1-h := min_le_right ..
  have f0 : 0 ≤ f := by dsimp [f]; linarith
  have fe : f = max 0 (1-q/n-δ)/2 := by
    dsimp [f,r,h]; rcases le_total 1 (q/(n:ℝ)) with l|l
    · rw [min_eq_left l,max_eq_left (by linarith : 1-q/(n:ℝ)-δ≤0)]
      simp [hd]
    · rw [min_eq_right l]; rcases le_total δ (1-q/(n:ℝ)) with j|j
      · rw [min_eq_left j,max_eq_right (by linarith)]
      · rw [min_eq_right j,max_eq_left (by linarith)]; ring
  let w : Fin 4 → ℝ := ![h,r,f,f]
  let t : Fin 4 → Tree n := ![scan (List.finRange n),.leaf .abstain,.leaf .no,.leaf .yes]
  refine ⟨4,w,t,?_,?_,?_⟩
  · intro j; exact Fin.cases h0 (Fin.cases r0 (Fin.cases f0 (Fin.cases f0 (fun i => Fin.elim0 i)))) j
  · simp [w,Fin.sum_univ_succ,f]
  · intro s
    have cost := scanBudget (List.finRange n) s
    simp only [List.length_finRange] at cost
    have paid : h*(steps (scan (List.finRange n)) s:ℝ) ≤ q := (mul_le_mul_of_nonneg_left (by exact_mod_cast cost) h0).trans hq'
    refine ⟨by simpa [t,w,steps,Fin.sum_univ_succ] using paid,?_,?_⟩
    · cases s <;> simp [t,w,reject,action,scan0,scan1,Fin.sum_univ_succ,rd]
    · cases s <;> simp [t,w,error,action,scan0,scan1,Fin.sum_univ_succ,fe]
