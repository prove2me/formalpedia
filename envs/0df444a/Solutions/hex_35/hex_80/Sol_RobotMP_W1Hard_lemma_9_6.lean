-- Prove2me | solution 1 for RobotMP.W1Hard.lemma_9_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:50:06.108144+00:00
-- url     : https://prove2.me/submissions/7b17f268-2ae5-45c3-832b-9a5bb2616aa5

import Mathlib
import Definitions.hex_07.hex_56.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false
open RobotMP.W1Hard

lemma sc_symm {D C : Type} (a b : GConfig D C) (h : SingleChange a b) : SingleChange b a := by
  rcases h with ⟨⟨d, hd⟩, hc⟩ | ⟨hd, ⟨c, hc⟩⟩
  · exact Or.inl ⟨⟨d, fun d' h => (hd d' h).symm⟩, hc.symm⟩
  · exact Or.inr ⟨hd.symm, ⟨c, fun c' h => (hc c' h).symm⟩⟩

lemma greach_symm {D C : Type} (ok : GConfig D C → Prop) (a b : GConfig D C)
    (h : GReach ok a b) : GReach ok b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, sc_symm _ _ hst.2.2⟩ ih

def mkS (y1 y2 y3 z1 z2 z3 : ℤ) (c q r1 r2 r3 : Bool) : GConfig SyncData SyncCtrl :=
  (fun d => match d with
    | .y1 => y1 | .y2 => y2 | .y3 => y3 | .z1 => z1 | .z2 => z2 | .z3 => z3,
   fun x => match x with
    | .c => c | .q => q | .r1 => r1 | .r2 => r2 | .r3 => r3)

abbrev P0 (n : ℕ) (s : GConfig SyncData SyncCtrl) : Prop :=
  SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = false

abbrev P1 (n : ℕ) (s : GConfig SyncData SyncCtrl) : Prop :=
  SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = true

lemma up0 (n : ℕ) (k m : ℤ) (hk : 0 ≤ k) (hm : 0 ≤ m) (hk' : k + 1 ≤ n) (hm' : m + 1 ≤ (n : ℤ) ^ 2 - 1) :
    GReach (P0 n) (mkS k k k m m m false false true false false)
      (mkS (k+1) (k+1) (k+1) (m+1) (m+1) (m+1) false false true false false) := by
  have s1 : GStep (P0 n) (mkS k k k m m m false false true false false)
      (mkS k k k (m+1) m m false false true false false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s2 : GStep (P0 n) (mkS k k k (m+1) m m false false true false false)
      (mkS k k k (m+1) m m false false true true false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s3 : GStep (P0 n) (mkS k k k (m+1) m m false false true true false)
      (mkS (k+1) k k (m+1) m m false false true true false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s4 : GStep (P0 n) (mkS (k+1) k k (m+1) m m false false true true false)
      (mkS (k+1) k k (m+1) m m false false false true false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s5 : GStep (P0 n) (mkS (k+1) k k (m+1) m m false false false true false)
      (mkS (k+1) k k (m+1) (m+1) m false false false true false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s6 : GStep (P0 n) (mkS (k+1) k k (m+1) (m+1) m false false false true false)
      (mkS (k+1) k k (m+1) (m+1) m false false false true true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s7 : GStep (P0 n) (mkS (k+1) k k (m+1) (m+1) m false false false true true)
      (mkS (k+1) (k+1) k (m+1) (m+1) m false false false true true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s8 : GStep (P0 n) (mkS (k+1) (k+1) k (m+1) (m+1) m false false false true true)
      (mkS (k+1) (k+1) k (m+1) (m+1) m false false false false true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s9 : GStep (P0 n) (mkS (k+1) (k+1) k (m+1) (m+1) m false false false false true)
      (mkS (k+1) (k+1) k (m+1) (m+1) (m+1) false false false false true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s10 : GStep (P0 n) (mkS (k+1) (k+1) k (m+1) (m+1) (m+1) false false false false true)
      (mkS (k+1) (k+1) k (m+1) (m+1) (m+1) false false true false true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s11 : GStep (P0 n) (mkS (k+1) (k+1) k (m+1) (m+1) (m+1) false false true false true)
      (mkS (k+1) (k+1) (k+1) (m+1) (m+1) (m+1) false false true false true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s12 : GStep (P0 n) (mkS (k+1) (k+1) (k+1) (m+1) (m+1) (m+1) false false true false true)
      (mkS (k+1) (k+1) (k+1) (m+1) (m+1) (m+1) false false true false false) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  exact (((((((((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail
    s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12

lemma up1 (n : ℕ) (k m : ℤ) (hk : 0 ≤ k) (hm : 0 ≤ m) (hk' : k + 1 ≤ n) (hm' : m ≤ (n : ℤ) ^ 2 - 1) :
    GReach (P1 n) (mkS k k k m m m false true true true true)
      (mkS (k+1) (k+1) (k+1) m m m false true true true true) := by
  have s1 : GStep (P1 n) (mkS k k k m m m false true true true true)
      (mkS (k+1) k k m m m false true true true true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s2 : GStep (P1 n) (mkS (k+1) k k m m m false true true true true)
      (mkS (k+1) (k+1) k m m m false true true true true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  have s3 : GStep (P1 n) (mkS (k+1) (k+1) k m m m false true true true true)
      (mkS (k+1) (k+1) (k+1) m m m false true true true true) := by ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))
  exact ((Relation.ReflTransGen.single s1).tail s2).tail s3

lemma diag0 (n : ℕ) (k : ℕ) : ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j → i + k ≤ n → j + k ≤ (n : ℤ) ^ 2 - 1 →
    GReach (P0 n) (mkS i i i j j j false false true false false)
      (mkS (i+k) (i+k) (i+k) (j+k) (j+k) (j+k) false false true false false) := by
  induction k with
  | zero => intro i j _ _ _ _; simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro i j hi hj hi' hj'
    push_cast at hi' hj' ⊢
    have h1 := ih i j hi hj (by omega) (by omega)
    have h2 := up0 n (i + k) (j + k) (by omega) (by omega) (by omega) (by omega)
    rw [show i + (k + 1 : ℤ) = i + k + 1 by ring, show j + (k + 1 : ℤ) = j + k + 1 by ring]
    exact h1.trans h2

lemma diag1 (n : ℕ) (k : ℕ) : ∀ (i j : ℤ), 0 ≤ i → 0 ≤ j → i + k ≤ n → j ≤ (n : ℤ) ^ 2 - 1 →
    GReach (P1 n) (mkS i i i j j j false true true true true)
      (mkS (i+k) (i+k) (i+k) j j j false true true true true) := by
  induction k with
  | zero => intro i j _ _ _ _; simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro i j hi hj hi' hj'
    push_cast at hi' hj' ⊢
    have h1 := ih i j hi hj (by omega) (by omega)
    have h2 := up1 n (i + k) j (by omega) (by omega) (by omega) (by omega)
    rw [show i + (k + 1 : ℤ) = i + k + 1 by ring]
    exact h1.trans h2

lemma mkS_eta (a : GConfig SyncData SyncCtrl) : a = mkS (a.1 .y1) (a.1 .y2) (a.1 .y3) (a.1 .z1)
    (a.1 .z2) (a.1 .z3) (a.2 .c) (a.2 .q) (a.2 .r1) (a.2 .r2) (a.2 .r3) := by
  obtain ⟨f, g⟩ := a
  refine Prod.ext (funext fun d => ?_) (funext fun x => ?_)
  · cases d <;> rfl
  · cases x <;> rfl

lemma sync_range (n : ℕ) (s : GConfig SyncData SyncCtrl) (h : SyncSystem n s) :
    0 ≤ s.1 .y1 ∧ s.1 .y1 ≤ n ∧ 0 ≤ s.1 .z1 ∧ s.1 .z1 ≤ (n : ℤ) ^ 2 - 1 := by
  unfold SyncSystem syncConstraints at h
  simp only [Set.mem_Icc] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2.1.1.1, h.2.1.1.2⟩

lemma sync_r1 (n : ℕ) (s : GConfig SyncData SyncCtrl) (h : SyncSystem n s)
    (e : s.1 .y1 = s.1 .y3) : s.2 .r1 = true := by
  unfold SyncSystem syncConstraints at h
  cases hr : s.2 .r1
  · have := h.2.2.2.2.2.2.1.1 hr; omega
  · rfl

lemma sync_r2 (n : ℕ) (s : GConfig SyncData SyncCtrl) (h : SyncSystem n s) (hq : s.2 .q = false)
    (e : s.1 .z1 = s.1 .z3) : s.2 .r2 = false := by
  unfold SyncSystem syncConstraints at h
  cases hr : s.2 .r2
  · rfl
  · have := h.2.2.2.2.2.2.2.2.1 ⟨hr, hq⟩; omega

lemma norm0 (n : ℕ) (a : GConfig SyncData SyncCtrl) (i j : ℤ) (ha : SyncSystem n a)
    (hc : a.2 .c = false) (hq : a.2 .q = false)
    (h1 : a.1 .y1 = i) (h2 : a.1 .y2 = i) (h3 : a.1 .y3 = i) (h4 : a.1 .z1 = j) (h5 : a.1 .z2 = j)
    (h6 : a.1 .z3 = j) :
    GReach (P0 n) a (mkS i i i j j j false false true false false) := by
  have r1 := sync_r1 n a ha (by rw [h1, h3])
  have r2 := sync_r2 n a ha hq (by rw [h4, h6])
  have rg := sync_range n a ha
  rw [h1, h4] at rg
  have e := mkS_eta a
  rw [h1, h2, h3, h4, h5, h6, hc, hq, r1, r2] at e
  rw [e]
  apply Relation.ReflTransGen.single
  cases a.2 .r3 <;> ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega)))))

lemma norm1 (n : ℕ) (a : GConfig SyncData SyncCtrl) (i j : ℤ) (ha : SyncSystem n a)
    (hc : a.2 .c = false) (hq : a.2 .q = true)
    (h1 : a.1 .y1 = i) (h2 : a.1 .y2 = i) (h3 : a.1 .y3 = i) (h4 : a.1 .z1 = j) (h5 : a.1 .z2 = j)
    (h6 : a.1 .z3 = j) :
    GReach (P1 n) a (mkS i i i j j j false true true true true) := by
  have r1 := sync_r1 n a ha (by rw [h1, h3])
  have rg := sync_range n a ha
  rw [h1, h4] at rg
  have e := mkS_eta a
  rw [h1, h2, h3, h4, h5, h6, hc, hq, r1] at e
  rw [e]
  cases a.2 .r2 <;> cases a.2 .r3
  all_goals
    first
    | exact Relation.ReflTransGen.refl
    | (apply Relation.ReflTransGen.single; ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega))))))
    | (refine (Relation.ReflTransGen.single (b := mkS i i i j j j false true true true false)
        ?_).tail ?_ <;> ((refine ⟨?_, ?_, ?_⟩ <;> first | ((unfold SingleChange; first | (right; refine ⟨rfl, .c, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .q, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r1, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r2, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (right; refine ⟨rfl, .r3, ?_⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.y3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z1, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z2, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h) | (left; refine ⟨⟨.z3, ?_⟩, rfl⟩; intro x h; cases x <;> first | rfl | exact absurd rfl h))) | ((simp only [P0, P1, SyncSystem, syncConstraints, mkS, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; and_intros <;> first | rfl | omega | simp | (simp; omega))))))

theorem solution (n : ℕ) :
    (∀ (a b : GConfig SyncData SyncCtrl) (i j i' j' : ℤ),
      SyncSystem n a → a.2 .c = false → a.2 .q = false →
      a.1 .y1 = i → a.1 .y2 = i → a.1 .y3 = i → a.1 .z1 = j → a.1 .z2 = j → a.1 .z3 = j →
      SyncSystem n b → b.2 .c = false → b.2 .q = false →
      b.1 .y1 = i' → b.1 .y2 = i' → b.1 .y3 = i' → b.1 .z1 = j' → b.1 .z2 = j' →
      b.1 .z3 = j' → j' - i' = j - i →
      GReach (fun s => SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = false) a b) ∧
    (∀ (a b : GConfig SyncData SyncCtrl) (i j i' : ℤ),
      SyncSystem n a → a.2 .c = false → a.2 .q = true →
      a.1 .y1 = i → a.1 .y2 = i → a.1 .y3 = i → a.1 .z1 = j → a.1 .z2 = j → a.1 .z3 = j →
      SyncSystem n b → b.2 .c = false → b.2 .q = true →
      b.1 .y1 = i' → b.1 .y2 = i' → b.1 .y3 = i' → b.1 .z1 = j → b.1 .z2 = j →
      b.1 .z3 = j →
      GReach (fun s => SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = true) a b) := by
  constructor
  · intro a b i j i' j' ha hac haq h1 h2 h3 h4 h5 h6 hb hbc hbq g1 g2 g3 g4 g5 g6 hd
    have A := norm0 n a i j ha hac haq h1 h2 h3 h4 h5 h6
    have B := greach_symm _ _ _ (norm0 n b i' j' hb hbc hbq g1 g2 g3 g4 g5 g6)
    have ra := sync_range n a ha
    have rb := sync_range n b hb
    rw [h1, h4] at ra
    rw [g1, g4] at rb
    refine A.trans (Relation.ReflTransGen.trans ?_ B)
    rcases le_total i i' with hii | hii
    · have := diag0 n (i' - i).toNat i j (by omega) (by omega) (by omega) (by omega)
      rwa [show i + ((i' - i).toNat : ℤ) = i' by omega,
        show j + ((i' - i).toNat : ℤ) = j' by omega] at this
    · have := diag0 n (i - i').toNat i' j' (by omega) (by omega) (by omega) (by omega)
      rw [show i' + ((i - i').toNat : ℤ) = i by omega,
        show j' + ((i - i').toNat : ℤ) = j by omega] at this
      exact greach_symm _ _ _ this
  · intro a b i j i' ha hac haq h1 h2 h3 h4 h5 h6 hb hbc hbq g1 g2 g3 g4 g5 g6
    have A := norm1 n a i j ha hac haq h1 h2 h3 h4 h5 h6
    have B := greach_symm _ _ _ (norm1 n b i' j hb hbc hbq g1 g2 g3 g4 g5 g6)
    have ra := sync_range n a ha
    have rb := sync_range n b hb
    rw [h1, h4] at ra
    rw [g1] at rb
    refine A.trans (Relation.ReflTransGen.trans ?_ B)
    rcases le_total i i' with hii | hii
    · have := diag1 n (i' - i).toNat i j (by omega) (by omega) (by omega) (by omega)
      rwa [show i + ((i' - i).toNat : ℤ) = i' by omega] at this
    · have := diag1 n (i - i').toNat i' j (by omega) (by omega) (by omega) (by omega)
      rw [show i' + ((i - i').toNat : ℤ) = i by omega] at this
      exact greach_symm _ _ _ this
