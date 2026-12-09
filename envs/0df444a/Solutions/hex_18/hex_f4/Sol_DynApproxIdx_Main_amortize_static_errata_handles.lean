-- Prove2me | solution 1 for DynApproxIdx.Main.amortize_static_errata_handles
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:46:44.67612+00:00
-- url     : https://prove2.me/submissions/7701a1b3-ed78-4618-be87-d04bd4e75a69

import Definitions.hex_80.hex_ab.Def_DynApproxIdx_Main_StaticHandleCharge
open DynApproxIdx.Main WeightedGroups GroupRouting StaticCatalogs ErrataRankCharge StaticHandleCharge
private theorem mass_cons (x : Item) (xs : List Item) : mass (x::xs) = x.2+mass xs := by simp [mass]
private theorem mass_cat (xs ys : List Item) : mass (xs++ys)=mass xs+mass ys := by simp [mass]

private theorem split_ok (xs : List Item) (q : ℕ) (hq : q < mass xs) :
    ∃ a t b, split xs q=(a,some t,b) ∧ xs=a++t::b ∧ mass a ≤ q ∧ q < mass a+t.2 := by
  induction xs generalizing q with
  | nil => simp [mass] at hq
  | cons x xs ih =>
    rw [mass_cons] at hq
    by_cases h : q<x.2
    · exact ⟨[],x,xs,by simp [split,h],rfl,by simp [mass],by simpa [mass] using h⟩
    · obtain ⟨a,t,b,e,parts,le,lt⟩ := ih (q-x.2) (by omega)
      exact ⟨x::a,t,b,by simp [split,h,e],by rw [parts];rfl,by rw [mass_cons];omega,by rw [mass_cons];omega⟩

private def balanced : Tree → Prop
  | .empty => True
  | .node a t b =>
    let w := mass (contents a)+t.2+mass (contents b)
    2*mass (contents a) ≤ w ∧ 2*mass (contents b) ≤ w ∧ balanced a ∧ balanced b

private theorem construct (f : ℕ) (xs : List Item) (pos : ∀ x∈xs, 0<x.2) (cap : mass xs < 2^f) :
    contents (build f xs)=xs ∧ balanced (build f xs) := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,trivial⟩
    | cons x xs => have p := pos x (.head _);rw [mass_cons,pow_zero] at cap;omega
  | succ f ih =>
    by_cases h : xs=[]
    · subst xs;exact ⟨rfl,trivial⟩
    · have hp : 0 < mass xs := by
        cases xs with
        | nil => contradiction
        | cons x xs => have p := pos x (.head _);rw [mass_cons];omega
      obtain ⟨a,t,b,e,parts,le,lt⟩ := split_ok xs (mass xs/2) (by omega)
      have mw : mass xs = mass a+t.2+mass b := by conv_lhs => rw [parts,mass_cat,mass_cons,←Nat.add_assoc]
      have al : 2*mass a ≤ mass xs := by omega
      have bl : 2*mass b ≤ mass xs := by omega
      rw [pow_succ] at cap
      obtain ⟨ae,ag⟩ := ih a (fun x mem => pos x (parts ▸ List.mem_append_left _ mem)) (by omega)
      obtain ⟨be,bg⟩ := ih b (fun x mem => pos x (parts ▸ List.mem_append_right _ (.tail _ mem))) (by omega)
      simp only [build,e,contents,balanced,ae,be,←mw]
      exact ⟨by simpa using parts.symm,al,bl,ag,bg⟩

private theorem monotone_reserve (F : ℕ → ℕ) : Monotone (reserve F) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by simp)

private theorem triple (n : ℕ) : rank (3*n)≤rank n+2 := by
  by_cases z : n=0
  · simp [z,rank]
  calc
    _ ≤ rank ((n*2)*2) := Nat.log_mono_right (by omega)
    _ = _ := by simp [rank,Nat.log_mul_base (by decide : 1<2),z]

private theorem budget (tr : Tree) (C : Item → ℕ) (F : ℕ → ℕ) (mon : Monotone F)
    (pos : ∀ a∈contents tr,0<a.2) (bal : balanced tr) :
    let G := fun j => F (j+2)
    ((handles tr).map (handleCost C F)).sum + 2*credits C G (contents tr) ≤
      2*owned C (contents tr) * reserve G (rank (mass (contents tr))+1) := by
  let G := fun j => F (j+2)
  induction tr with
  | empty => simp [handles,handleCost,owned,credits,members,contents]
  | node l a r il ir =>
    obtain ⟨hl,hr,bl,br⟩ := bal
    let wl := mass (contents l)
    let wr := mass (contents r)
    let W := wl+a.2+wr
    let R := rank W
    let L := owned C (contents l)
    let H := owned C (contents r)
    let pl := ((handles l).map (handleCost C F)).sum
    let pr := ((handles r).map (handleCost C F)).sum
    let ql := credits C G (contents l)
    let qr := credits C G (contents r)
    have leftPos : ∀ a∈contents l,0<a.2 := by intro i hi;exact pos i (by simp [contents,hi])
    have rightPos : ∀ a∈contents r,0<a.2 := by intro i hi;exact pos i (by simp [contents,hi])
    have pivotPos : 0<a.2 := pos a (by simp [contents])
    have low := il leftPos bl
    have high := ir rightPos br
    change pl+2*ql ≤ 2*L*reserve G (rank wl+1) at low
    change pr+2*qr ≤ 2*H*reserve G (rank wr+1) at high
    have clamp (t : Tree) (good : ∀ i∈contents t,0 < i.2) (half : 2*mass (contents t)≤W) :
        2*owned C (contents t)*reserve G (rank (mass (contents t))+1) ≤ 2*owned C (contents t)*reserve G R := by
      by_cases ze : mass (contents t)=0
      · have nil : contents t=[] := by
          cases eq : contents t with
          | nil => rfl
          | cons z zs =>
            have p := good z (by simp [eq])
            rw [eq,mass_cons] at ze;omega
        simp [nil,owned]
      · apply Nat.mul_le_mul_left
        apply monotone_reserve
        have m := Nat.log_mono_right (show mass (contents t)*2≤W by omega) (b:=2)
        rw [Nat.log_mul_base (by decide : 1<2) ze] at m
        exact m
    have lc : pl+2*ql ≤ 2*L*reserve G R := low.trans (clamp l leftPos hl)
    have rc : pr+2*qr ≤ 2*H*reserve G R := high.trans (clamp r rightPos hr)
    have piv : rank a.2 ≤ R := Nat.log_mono_right (show a.2 ≤ W by dsimp [W];omega)
    have pc := Nat.mul_le_mul_left (C a) (monotone_reserve G piv)
    have tc : F (rank (3*a.2)) ≤ G R := mon ((triple _).trans (Nat.add_le_add_right piv 2))
    have tcw := Nat.mul_le_mul_left (C a) tc
    have allc : F (rank (3*W)) ≤ G R := mon (triple _)
    have acw := Nat.mul_le_mul_left (L+C a+H) allc
    have step : reserve G (R+1)=reserve G R+G R := Finset.sum_range_succ ..
    have wm : mass (contents (.node l a r))=W := by simp [mass,contents,W,wl,wr,Nat.add_assoc]
    have own : owned C (contents (.node l a r))=L+C a+H := by simp [contents,owned,L,H,Nat.add_assoc]
    have cr : credits C G (contents (.node l a r))=ql+C a*reserve G (rank a.2)+qr := by
      simp [contents,credits,ql,qr,Nat.add_assoc]
    change ((handles (.node l a r)).map (handleCost C F)).sum + 2*credits C G (contents (.node l a r)) ≤ 2*owned C (contents (.node l a r))*reserve G (rank (mass (contents (.node l a r)))+1)
    rw [wm,own,cr]
    change _ ≤ 2*(L+C a+H)*reserve G (R+1)
    rw [step]
    simp only [handles,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
    have hcRoot : handleCost C F (.sub (.node l a r))=(L+C a+H)*F (rank (3*W)) := by unfold handleCost;rw [members,wm,own]
    have hcMid : handleCost C F (.one a)=C a*F (rank (3*a.2)) := by simp [handleCost,members,owned,mass]
    rw [hcRoot,hcMid]
    change ((L+C a+H)*F (rank (3*W))+C a*F (rank (3*a.2))+pl+pr)+_ ≤ _
    have rest : C a*G R ≤ (L+C a+H)*G R := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [acw,tcw,lc,rc,pc,rest]

theorem solution (xs : List Item) (pos : ∀ a∈xs,0<a.2) (C : Item → ℕ) (F : ℕ → ℕ) (mon : Monotone F) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    let G := fun j => F (j+2)
    ((handles tr).map (handleCost C F)).sum + 2*credits C G xs ≤
      2*owned C xs * reserve G (rank (mass xs)+1) := by
  have ⟨eq,bal⟩ := construct _ xs pos (Nat.lt_pow_succ_log_self (by decide) _)
  have pf := budget _ C F mon (by simpa only [eq] using pos) bal
  simpa only [eq] using pf
