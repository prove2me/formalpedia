-- Prove2me | solution 1 for ThreeSumFuture.one_lattice_operand_target_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T10:20:13.381903+00:00
-- url     : https://prove2.me/submissions/13a91fef-6d30-49c1-8f2a-b1f05ba1ee21

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ThreeSumFuture.LatticeBuckets
open Finset

def key (d W v : ℤ) : ℤ × ℤ := (v%d, (v/d)/W)
def digit (d W v : ℤ) : ℤ := (v/d)%W
def up (g : ℤ × ℤ) : ℤ × ℤ := (g.1,g.2+1)
def down (g : ℤ × ℤ) : ℤ × ℤ := (g.1,g.2-1)

theorem recover (d W v : ℤ) : v = (key d W v).1+d*(digit d W v+W*(key d W v).2) := by
  simp only [key,digit,Int.emod_add_mul_ediv]

private theorem quotient_step (W q t : ℤ) (hw : 0 < W) (ht : 0 ≤ t) (htw : t<W) :
    (((q+t)/W=q/W ∧ (q+t)%W=q%W+t) ∨
     ((q+t)/W=q/W+1 ∧ (q+t)%W=q%W+t-W)) := by
  have h₀ := Int.emod_nonneg q hw.ne'
  have h₁ := Int.emod_lt_of_pos q hw
  have splitQ := Int.emod_add_mul_ediv q W
  by_cases small : q%W+t < W
  · left
    have eqn : q+t=(q%W+t)+(q/W)*W := by linarith [mul_comm W (q/W)]
    rw [eqn,Int.add_mul_ediv_right _ _ hw.ne',Int.add_mul_emod_self_right,
       Int.ediv_eq_zero_of_lt (by omega) small,Int.emod_eq_of_lt (by omega) small]
    simp
  · right
    have lo : 0≤q%W+t-W := by omega
    have hi : q%W+t-W<W := by omega
    have eqn : q+t=(q%W+t-W)+(q/W+1)*W := by nlinarith only [splitQ]
    rw [eqn,Int.add_mul_ediv_right _ _ hw.ne',Int.add_mul_emod_self_right,
       Int.ediv_eq_zero_of_lt lo hi,Int.emod_eq_of_lt lo hi]
    simp

theorem alternatives (d W t y z : ℤ) (hd : 0<d) (hw : 0<W) (ht : 0≤t) (htw : t<W) :
    d*t+y=z ↔
      (key d W z=key d W y ∧ digit d W z=digit d W y+t) ∨
      (key d W z=up (key d W y) ∧ digit d W z=digit d W y+t-W) := by
  constructor
  · intro h
    have eqn : z=y+t*d := by nlinarith only [h]
    rw [eqn]
    simp only [key,digit,up,Int.add_mul_ediv_right _ _ hd.ne',Int.add_mul_emod_self_right]
    obtain ⟨hq,hr⟩|⟨hq,hr⟩ := quotient_step W (y/d) t hw ht htw
    · exact Or.inl ⟨by rw [hq], hr⟩
    · exact Or.inr ⟨by rw [hq], hr⟩
  · intro h
    calc
      d*t+y = d*t+((key d W y).1+d*(digit d W y+W*(key d W y).2)) :=
        congrArg (d*t+·) (recover d W y)
      _ = (key d W z).1+d*(digit d W z+W*(key d W z).2) := by
        rcases h with ⟨hk,hl⟩|⟨hk,hl⟩
        · rw [hk,hl]; ring
        · rw [hk,hl]; unfold up; simp only; ring
      _ = z := (recover d W z).symm

private theorem one_edge {a b s : ℝ} (hs : 0≤s) (ha : 0≤a) (hb : 0≤b) :
    min (a*b) (s^2) ≤ (s/2)*(a+b) := by
  by_cases small : a+b≤2*s
  · apply le_trans (min_le_left _ _)
    nlinarith only [sq_nonneg (a-b),mul_le_mul_of_nonneg_right small (add_nonneg ha hb)]
  · apply le_trans (min_le_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge small) hs]

noncomputable def load {n : ℕ} (f : Fin n → ℤ × ℤ) (g : ℤ × ℤ) : ℝ :=
  (univ.filter (fun i => f i=g)).card

private theorem load_le {n : ℕ} (F : Finset (ℤ × ℤ)) (f : Fin n → ℤ × ℤ) :
    ∑ g ∈ F, load f g ≤ n := by
  have hn := card_le_card (filter_subset (fun i : Fin n => f i ∈ F) univ)
  rw [← sum_card_fiberwise_eq_card_filter] at hn
  simpa only [load, card_univ, Fintype.card_fin, Nat.cast_sum] using
    (show (↑(∑ g ∈ F, (univ.filter fun i => f i=g).card) : ℝ) ≤ ↑(Fintype.card (Fin n)) by
      exact_mod_cast hn)

theorem ledger {ny nz : ℕ} (f : Fin ny → ℤ × ℤ) (g : Fin nz → ℤ × ℤ)
    (F : Finset (ℤ × ℤ)) (s : ℝ) (hs : 0≤s) :
    ∑ b ∈ F, (min (load f b*load g b) (s^2) +
              min (load f b*load (fun j => down (g j)) b) (s^2)) ≤ s*(ny+nz) := by
  have lane (g' : Fin nz → ℤ × ℤ) :
      ∑ b ∈ F, min (load f b*load g' b) (s^2) ≤ (s/2)*(ny+nz) := by
    calc
      _ ≤ ∑ b ∈ F, (s/2)*(load f b + load g' b) := by
        apply sum_le_sum
        intro b _
        exact one_edge hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (s/2)*((∑ b ∈ F, load f b) + ∑ b ∈ F, load g' b) := by
        rw [← mul_sum,sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (load_le F f) (load_le F g')) (by positivity)
  rw [sum_add_distrib]
  linarith only [lane g,lane (fun j => down (g j))]

end ThreeSumFuture.LatticeBuckets

open scoped BigOperators
open ThreeSumFuture.LatticeBuckets

theorem solution {nx ny nz : ℕ} (a d W : ℤ) (hd : 0<d) (hw : 0<W)
    (x : Fin nx → ℤ) (y : Fin ny → ℤ) (z : Fin nz → ℤ)
    (hx : ∀ i, 0≤x i ∧ x i<W) :
    let key := fun v : ℤ => (v%d, (v/d)/W)
    let lo := fun v : ℤ => (v/d)%W
    let down := fun b : ℤ × ℤ => (b.1,b.2-1)
    let fy := fun j => key (y j)
    let fz := fun k => key (z k-a)
    let byCount := fun b => ((Finset.univ.filter (fun j => fy j=b)).card : ℝ)
    let bzCount := fun b => ((Finset.univ.filter (fun k => fz k=b)).card : ℝ)
    let prevCount := fun b => ((Finset.univ.filter (fun k => down (fz k)=b)).card : ℝ)
    (∀ i j k, a+d*x i+y j=z k ↔
      (fz k=fy j ∧ lo (z k-a)=lo (y j)+x i) ∨
      (down (fz k)=fy j ∧ lo (z k-a)=lo (y j)+x i-W)) ∧
    ∀ (s : ℝ), 0≤s →
      ∑ b ∈ Finset.univ.image fy, (min (byCount b*bzCount b) (s^2) +
        min (byCount b*prevCount b) (s^2)) ≤ s*(ny+nz) := by
  dsimp only
  have du (g : ℤ × ℤ) : down (up g)=g := by cases g; simp [up,down]
  have ud (g : ℤ × ℤ) : up (down g)=g := by cases g; simp [up,down]
  constructor
  · intro i j k
    let Y := key d W (y j)
    let Z := key d W (z k-a)
    change a+d*x i+y j=z k ↔
      (Z=Y ∧ digit d W (z k-a)=digit d W (y j)+x i) ∨
      (down Z=Y ∧ digit d W (z k-a)=digit d W (y j)+x i-W)
    have equivalence := alternatives d W (x i) (y j) (z k-a) hd hw (hx i).1 (hx i).2
    constructor
    · intro actual
      rcases equivalence.mp (by linarith only [actual]) with ⟨hk,hv⟩|⟨hk,hv⟩
      · exact Or.inl ⟨hk,hv⟩
      · exact Or.inr ⟨(congrArg down hk).trans (du Y),hv⟩
    · intro h
      have arithmetic : d*x i+y j=z k-a := by
        apply equivalence.mpr
        rcases h with ⟨hk,hv⟩|⟨hk,hv⟩
        · exact Or.inl ⟨hk,hv⟩
        · exact Or.inr ⟨(ud Z).symm.trans (congrArg up hk),hv⟩
      linarith only [arithmetic]
  · intro s hs
    exact ledger (fun j => key d W (y j)) (fun k => key d W (z k-a)) _ s hs
