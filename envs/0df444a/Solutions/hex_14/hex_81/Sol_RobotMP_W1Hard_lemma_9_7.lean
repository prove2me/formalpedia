-- Prove2me | solution 1 for RobotMP.W1Hard.lemma_9_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:37:57.743178+00:00
-- url     : https://prove2.me/submissions/48dca0f8-4fce-4a2f-b26b-5386a4d24109

import Mathlib
import Definitions.hex_07.hex_56.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false
open RobotMP.W1Hard

def fS (s : GConfig SyncData SyncCtrl) : ℤ :=
  s.1 .z1 + s.1 .z2 + s.1 .z3 - (s.1 .y1 + s.1 .y2 + s.1 .y3)

lemma sync_mod (n : ℕ) (s : GConfig SyncData SyncCtrl) (h : SyncSystem n s)
    (hq : s.2 .q = false) : fS s % 3 = 0 ∨ fS s % 3 = 1 := by
  unfold SyncSystem syncConstraints at h
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff, hq] at h
  unfold fS
  cases h1 : s.2 .r1 <;> cases h2 : s.2 .r2 <;> cases h3 : s.2 .r3 <;> simp [h1, h2, h3] at h <;> omega

lemma sync_step (n : ℕ) (P : GConfig SyncData SyncCtrl → Prop) (hP : ∀ s, P s → SyncSystem n s)
    (a b : GConfig SyncData SyncCtrl) (h : GStep P a b) : |fS b - fS a| ≤ 1 := by
  obtain ⟨ha, hb, hs⟩ := h
  have ha := hP _ ha
  have hb := hP _ hb
  rcases hs with ⟨⟨d, hd⟩, -⟩ | ⟨hd, -⟩
  · unfold SyncSystem syncConstraints at ha hb
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    obtain ⟨⟨ha1, ha2, ha3⟩, -, ⟨ha4, ha5, ha6⟩, ⟨ha7, ha8, ha9⟩, -⟩ := ha
    obtain ⟨⟨hb1, hb2, hb3⟩, -, ⟨hb4, hb5, hb6⟩, ⟨hb7, hb8, hb9⟩, -⟩ := hb
    have e1 := hd .y1
    have e2 := hd .y2
    have e3 := hd .y3
    have e4 := hd .z1
    have e5 := hd .z2
    have e6 := hd .z3
    unfold fS
    rw [abs_le]
    cases d <;> simp at e1 e2 e3 e4 e5 e6 <;> constructor <;> omega
  · unfold fS; rw [hd]; simp

theorem solution (n : ℕ) (a b : GConfig SyncData SyncCtrl) (i j i' j' : ℤ)
    (hreach : GReach (fun s => SyncSystem n s ∧ s.2 .q = false) a b)
    (ha : a.1 .y1 = i ∧ a.1 .y2 = i ∧ a.1 .y3 = i ∧ a.1 .z1 = j ∧ a.1 .z2 = j ∧ a.1 .z3 = j)
    (hb : b.1 .y1 = i' ∧ b.1 .y2 = i' ∧ b.1 .y3 = i' ∧ b.1 .z1 = j' ∧ b.1 .z2 = j' ∧
      b.1 .z3 = j') :
    i - j = i' - j' := by
  have key : ∀ c, GReach (fun s => SyncSystem n s ∧ s.2 .q = false) a c →
      fS c - 3 * (j - i) = 0 ∨ fS c - 3 * (j - i) = 1 := by
    intro c hc
    induction hc with
    | refl => left; unfold fS; omega
    | tail _ hst ih =>
      have h1 := sync_step n _ (fun s hs => hs.1) _ _ hst
      have h2 := sync_mod n _ hst.2.1.1 hst.2.1.2
      rw [abs_le] at h1
      omega
  have := key b hreach
  unfold fS at this
  omega
