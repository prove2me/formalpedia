-- Prove2me | solution 1 for Gratzer2026.main_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:56:20.527977+00:00
-- url     : https://prove2.me/submissions/b6847d6d-f934-407c-8c2b-98a5f350e950

import Theorems.hex_08.hex_cc.Thm_Gratzer2026_lemma41_eq_iff
import Theorems.hex_0b.hex_35.Thm_Gratzer2026_main_le
import Theorems.hex_16.hex_57.Thm_Gratzer2026_part1_bound
import Theorems.hex_f7.hex_9f.Thm_Gratzer2026_lemma51
import Theorems.hex_8f.hex_c4.Thm_Gratzer2026_between_isSublattice
import Theorems.hex_cc.hex_c4.Thm_Gratzer2026_joinReducible_of_sublattice
import Theorems.hex_95.hex_9f.Thm_Gratzer2026_meetReducible_of_sublattice
import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

open Gratzer2026

open Classical
noncomputable section
namespace Insert
variable {A : Type*} [Lattice A]

lemma extC {c d : LatticeCon A} (h : ∀ x y, c.r x y ↔ d.r x y) : c = d := by
  have e : c.r = d.r := funext fun a => funext fun b => propext (h a b)
  cases c; cases d; congr; exact Setoid.ext fun a b => by rw [e]

instance finiteC [Finite A] : Finite (LatticeCon A) :=
  Finite.of_injective (fun c : LatticeCon A => c.r) fun _ _ h => extC fun x y => Iff.of_eq (congrFun (congrFun h x) y)

def allC (A : Type*) [Lattice A] : LatticeCon A where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  sup := fun _ _ => trivial
  inf := fun _ _ => trivial

variable {B : Type*} [Lattice B]

def pull (e : A ≃o B) (p : LatticeCon B) : LatticeCon A where
  r x y := p.r (e x) (e y)
  iseqv := ⟨fun _ => p.refl _,fun h => p.symm h,fun h k => p.trans h k⟩
  sup := by intro _ _ _ _ h k; rw [map_sup,map_sup]; exact p.sup h k
  inf := by intro _ _ _ _ h k; rw [map_inf,map_inf]; exact p.inf h k

lemma iso (e : A ≃o B) : cd A = cd B := by
  let f : LatticeCon A ≃ LatticeCon B := ⟨pull e.symm,pull e,
    fun p => extC fun x y => by change p.r (e.symm (e x)) (e.symm (e y)) ↔ _; simp,
    fun p => extC fun x y => by change p.r (e (e.symm x)) (e (e.symm y)) ↔ _; simp⟩
  unfold cd numCon
  rw [Nat.card_congr f,Nat.card_congr e.toEquiv]

lemma nested {S T : Sublattice A} (h : S ≤ T) : cd (S.comap T.subtype) = cd S := by
  apply iso
  exact { toFun := fun x => ⟨x.val.val,x.property⟩
          invFun := fun x => ⟨⟨x.val,h x.property⟩,x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }

lemma pos (A : Type*) [Lattice A] [Finite A] : 0 < cd A := by
  let _ : Nonempty (LatticeCon A) := ⟨allC A⟩
  have h : 0 < numCon A := Nat.card_pos
  unfold cd; positivity

lemma missing [Finite A] {S : Sublattice A} (P : A → Prop) (Q : S → Prop)
    (pres : ∀ x : S, Q x → P x.val) (le : Nat.card {x // P x} ≤ Nat.card {x // Q x})
    (x : A) (hx : x ∉ S) : ¬ P x := by
  intro px
  let f : {x // Q x} → {x // P x} := fun u => ⟨u.val.val,pres _ u.property⟩
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  apply le.not_gt
  apply Fintype.card_lt_of_injective_of_notMem f _ (b := ⟨x,px⟩)
  · rintro ⟨u,e⟩
    have he : u.val.val = x := congrArg (fun v : {x // P x} => v.val) e
    exact hx (he ▸ u.val.property)
  · exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun v : {x // P x} => v.val) e))

universe u
lemma sufficient (n : ℕ) (A : Type u) [Lattice A] [Fintype A] (size : Nat.card A ≤ n)
    (S : Sublattice A) (hS : (S : Set A).Nonempty)
    (comp : ∀ x, x ∉ S → ∀ y : A, x ≤ y ∨ y ≤ x) : cd A = cd S := by
  induction n generalizing A with
  | zero =>
    let _ : Nonempty A := ⟨hS.choose⟩
    exact (Nat.card_pos (α := A)).not_ge size |>.elim
  | succ n ih =>
    by_cases full : ∀ x : A, x ∈ S
    · apply iso
      exact { toFun := fun x => ⟨x,full x⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
    push Not at full
    obtain ⟨c,hc⟩ := full
    have sub : (S : Set A) ⊆ {c}ᶜ := fun x hx e => hc ((show x = c from e) ▸ hx)
    obtain ⟨T,ht⟩ := between_isSublattice S comp _ sub
    have st : S ≤ T := by change (S : Set A) ⊆ (T : Set A); rwa [ht]
    have ne : (T : Set A).Nonempty := ⟨hS.choose,st hS.choose_spec⟩
    have lt : Nat.card T < Nat.card A := by
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_injective_of_notMem (fun u : T => u.val) Subtype.val_injective (b := c)
      rintro ⟨x,e⟩
      have hx : x.val ∈ (T : Set A) := x.property
      rw [ht] at hx
      exact hx e
    have inner : ((S.comap T.subtype : Sublattice T) : Set T).Nonempty :=
      ⟨⟨hS.choose,st hS.choose_spec⟩,hS.choose_spec⟩
    exact ((lemma41_eq_iff T c ht ne).mpr (comp c hc)).trans
      ((ih T (by omega) _ inner (fun x hx y => comp x.val hx y.val)).trans (nested st))
end Insert
open Insert

theorem solution {L : Type*} [Lattice L] [Fintype L] (S : Sublattice L) (hS : (S : Set L).Nonempty) :
    cd L = cd S ↔ ∀ x, x ∉ S → ∀ y : L, x ≤ y ∨ y ≤ x := by
  refine ⟨?_,sufficient (Nat.card L) L le_rfl S hS⟩
  intro e x hx
  have bound := part1_bound S hS
  rw [← e] at bound
  have aux (n : ℕ) (h : cd L * 2 ^ n ≤ cd L) : n = 0 := by
    by_contra hn
    have g : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn
    exact h.not_gt (lt_mul_of_one_lt_right (pos L) g)
  have zero := aux _ bound
  have no : ¬ JoinReducible x ∧ ¬ MeetReducible x :=
    ⟨missing (S := S) JoinReducible JoinReducible (fun _ => joinReducible_of_sublattice) (by omega) x hx,
     missing (S := S) MeetReducible MeetReducible (fun _ => meetReducible_of_sublattice) (by omega) x hx⟩
  obtain ⟨T,ht⟩ := (lemma51 x).mpr no
  have st : S ≤ T := by
    change (S : Set L) ⊆ (T : Set L)
    rw [ht]; exact fun y hy k => hx ((show y = x from k) ▸ hy)
  have ne : (T : Set L).Nonempty := ⟨hS.choose,st hS.choose_spec⟩
  have inner : ((S.comap T.subtype : Sublattice T) : Set T).Nonempty :=
    ⟨⟨hS.choose,st hS.choose_spec⟩,hS.choose_spec⟩
  have mid := main_le _ inner
  rw [nested st,← e] at mid
  exact (lemma41_eq_iff T x ht ne).mp (le_antisymm (main_le T ne) mid)
