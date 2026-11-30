-- Prove2me | solution 1 for ThreeSumFuture.ternary_matrix_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T09:01:23.852471+00:00
-- url     : https://prove2.me/submissions/87961a06-238b-451c-8390-a96db92b4b3a

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace ThreeSumFuture.TernaryMatrixBlocks
open scoped BigOperators

abbrev Digit := {p : Fin 3 × Fin 3 // p.1.val+p.2.val<3}
abbrev Roles (L : ℕ) := Fin L → Fin 3
abbrev Word (L : ℕ) := Fin L → Fin 3
abbrev Lane {L : ℕ} (σ : Roles L) (t : Fin 3) := {i : Fin L // σ i=t} → Bool

def pairOf (z : Fin 3 × Bool) : Digit :=
  if z.1=0 then (if z.2 then ⟨(2,0),by decide⟩ else ⟨(1,0),by decide⟩)
  else if z.1=1 then (if z.2 then ⟨(1,1),by decide⟩ else ⟨(0,2),by decide⟩)
  else (if z.2 then ⟨(0,1),by decide⟩ else ⟨(0,0),by decide⟩)

def roleBit (p : Digit) : Fin 3 × Bool :=
  if p.val.2=0 ∧ p.val.1≠0 then (0,decide (p.val.1=2))
  else if p.val.1.val+p.val.2.val=2 then (1,decide (p.val.1=1))
  else (2,decide (p.val.2=1))

def digitEquiv : (Fin 3 × Bool) ≃ Digit where
  toFun := pairOf
  invFun := roleBit
  left_inv := by
    change ∀ a : Fin 3 × Bool, roleBit (pairOf a)=a
    decide
  right_inv := by
    change ∀ a : Digit, pairOf (roleBit a)=a
    decide

def combined (p : Digit) : Fin 3 := ⟨p.val.1.val+p.val.2.val,p.property⟩

private theorem lastRole (u : Fin 3) (h0 : u≠0) (h1 : u≠1) : u=2 := by
  fin_cases u <;> simp_all

def join {L : ℕ} (σ : Roles L) (r : Lane σ 0) (s : Lane σ 1) (t : Lane σ 2) (i : Fin L) : Bool :=
  if h0 : σ i=0 then r ⟨i,h0⟩
  else if h1 : σ i=1 then s ⟨i,h1⟩ else t ⟨i,lastRole _ h0 h1⟩

def laneEquiv {L : ℕ} (σ : Roles L) :
    (Lane σ 0 × (Lane σ 1 × Lane σ 2)) ≃ (Fin L → Bool) where
  toFun := fun p => join σ p.1 p.2.1 p.2.2
  invFun := fun a => (fun i => a i.val,fun i => a i.val,fun i => a i.val)
  left_inv := by
    rintro ⟨r,s,t⟩
    apply Prod.ext
    · funext ⟨i,h⟩; simp [join,h]
    · apply Prod.ext
      · funext ⟨i,h⟩; simp [join,h]
      · funext ⟨i,h⟩; simp [join,h]
  right_inv := by
    intro a
    funext i
    simp only [join]
    split <;> (try split) <;> rfl

def wordEquiv (L : ℕ) : (Roles L × (Fin L → Bool)) ≃ (Fin L → Digit) where
  toFun := fun a i => digitEquiv (a.1 i,a.2 i)
  invFun := fun w => (fun i => (digitEquiv.symm (w i)).1,fun i => (digitEquiv.symm (w i)).2)
  left_inv := by
    rintro ⟨σ,b⟩
    apply Prod.ext <;> funext i <;> simp
  right_inv := by intro w; funext i; simp

def left {L : ℕ} (σ : Roles L) (r : Lane σ 0) (s : Lane σ 1) : Word L :=
  fun i => (digitEquiv (σ i,join σ r s (fun _ => false) i)).val.1

def right {L : ℕ} (σ : Roles L) (s : Lane σ 1) (t : Lane σ 2) : Word L :=
  fun i => (digitEquiv (σ i,join σ (fun _ => false) s t i)).val.2

def output {L : ℕ} (σ : Roles L) (r : Lane σ 0) (t : Lane σ 2) : Word L :=
  fun i => combined (digitEquiv (σ i,join σ r (fun _ => false) t i))

private theorem zeroColumn (b c : Bool) :
    (digitEquiv (2,b)).val.1=(digitEquiv (2,c)).val.1 := by cases b <;> cases c <;> decide
private theorem zeroRow (b c : Bool) :
    (digitEquiv (0,b)).val.2=(digitEquiv (0,c)).val.2 := by cases b <;> cases c <;> decide
private theorem fixedMiddle (b c : Bool) :
    combined (digitEquiv (1,b))=combined (digitEquiv (1,c)) := by cases b <;> cases c <;> decide

theorem localFactors {L : ℕ} (σ : Roles L) (r : Lane σ 0) (s : Lane σ 1) (t : Lane σ 2) :
    let e := wordEquiv L (σ,join σ r s t)
    (fun i => (e i).val.1)=left σ r s ∧ (fun i => (e i).val.2)=right σ s t ∧
      (fun i => combined (e i))=output σ r t := by
  dsimp only [wordEquiv,Equiv.coe_fn_mk,left,right,output]
  refine ⟨?_,?_,?_⟩ <;> funext i <;> dsimp only [left,right,output]
  · by_cases h0 : σ i=0
    · simp [join,h0]
    by_cases h1 : σ i=1
    · simp [join,h1]
    have hl := lastRole _ h0 h1
    simp only [hl]
    apply zeroColumn
  · by_cases h0 : σ i=0
    · simp only [h0]; apply zeroRow
    by_cases h1 : σ i=1 <;> simp [join,h0,h1]
  · by_cases h0 : σ i=0
    · simp [join,h0]
    by_cases h1 : σ i=1
    · simp only [h1]; apply fixedMiddle
    simp [join,h0,h1]

theorem split_convolution (L : ℕ) (X Y H : Word L → ℤ) :
    (∑ w : Fin L → Digit, X (fun i => (w i).val.1)*Y (fun i => (w i).val.2)*
      H (fun i => combined (w i))) =
    ∑ σ : Roles L, ∑ r : Lane σ 0, ∑ t : Lane σ 2,
      (∑ s : Lane σ 1, X (left σ r s)*Y (right σ s t))*H (output σ r t) := by
  classical
  let F (w : Fin L → Digit) := X (fun i => (w i).val.1)*Y (fun i => (w i).val.2)*
    H (fun i => combined (w i))
  change (∑ w, F w)=_
  rw [← (wordEquiv L).sum_comp F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← (laneEquiv σ).sum_comp (fun b => F (wordEquiv L (σ,b))),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨hx,hy,hz⟩ := localFactors σ r s t
  dsimp only [laneEquiv,Equiv.coe_fn_mk,F]
  rw [hx,hy,hz]

end ThreeSumFuture.TernaryMatrixBlocks

open scoped BigOperators

theorem solution (L : ℕ) :
    let W := Fin L → Fin 3
    let lane (σ : W) (d : Fin 3) := {i : Fin L // σ i=d} → Bool
    let D := {p : Fin 3 × Fin 3 // p.1.val+p.2.val<3}
    ∃ (a : (σ : W) → lane σ 0 → lane σ 1 → W)
      (b : (σ : W) → lane σ 1 → lane σ 2 → W)
      (q : (σ : W) → lane σ 0 → lane σ 2 → W),
      ∀ X Y H : W → ℤ,
      (∑ w : Fin L → D, X (fun i => (w i).val.1)*Y (fun i => (w i).val.2)*
        H (fun i => ⟨(w i).val.1.val+(w i).val.2.val,(w i).property⟩)) =
      ∑ σ : W, ∑ r : lane σ 0, ∑ t : lane σ 2,
        (∑ s : lane σ 1, X (a σ r s)*Y (b σ s t))*H (q σ r t) := by
  dsimp only
  exact ⟨ThreeSumFuture.TernaryMatrixBlocks.left,ThreeSumFuture.TernaryMatrixBlocks.right,ThreeSumFuture.TernaryMatrixBlocks.output,ThreeSumFuture.TernaryMatrixBlocks.split_convolution L⟩
