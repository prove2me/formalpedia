-- Prove2me | solution 1 for LegalAssign.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:30:30.611308+00:00
-- url     : https://prove2.me/submissions/b0b705ab-5d4b-489e-b306-582923911ca2

import Mathlib
import Definitions.hex_2c.hex_1c.Def_LegalAssign_Instance

open LegalAssign
open scoped BigOperators symmDiff
namespace MarriageCounting

variable {V : Type*} [DecidableEq V]

private def better (r : V → V → Prop) (s t : Finset V) : Prop :=
  ∃ x ∈ s, ∀ y ∈ t, r x y

private noncomputable def vote (r : V → V → Prop) (s t : Finset V) : ℤ := by
  classical exact if s = t then 0 else if better r s t then 1 else -1

omit [DecidableEq V] in
private lemma small {s : Finset V} (h : s.card ≤ 1) : s = ∅ ∨ ∃ x, s = {x} := by
  rcases s.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · exact Or.inl h0
  · exact Or.inr ⟨x, Finset.ext fun y => by
      simp only [Finset.mem_singleton]
      exact ⟨fun hy => Finset.card_le_one.mp h _ hy _ hx, fun hy => hy ▸ hx⟩⟩

private lemma vote_swap (r : V → V → Prop) [IsStrictTotalOrder V r]
    {s t : Finset V} (hs : s.card ≤ 1) (ht : t.card ≤ 1) :
    vote r t s = - vote r s t := by
  classical
  rcases small hs with rfl | ⟨x,rfl⟩ <;> rcases small ht with rfl | ⟨y,rfl⟩
  · simp [vote]
  · simp [vote, better]
  · simp [vote, better]
  · rcases trichotomous_of r x y with h | rfl | h
    · have hn := asymm_of r h
      have hxy : x ≠ y := fun eq => irrefl_of r y (eq ▸ h)
      simp [vote, better, h, hn, hxy, Ne.symm hxy]
    · simp [vote]
    · have hn := asymm_of r h
      have hyx : y ≠ x := fun eq => irrefl_of r x (eq ▸ h)
      simp [vote, better, h, hn, hyx, Ne.symm hyx]

private lemma vote_one {r : V → V → Prop} [IsStrictTotalOrder V r] {s t : Finset V}
    (h : better r s t) : vote r s t = 1 := by
  classical
  obtain ⟨x,hx,hxt⟩ := h
  have hst : s ≠ t := fun eq => irrefl_of r x (hxt _ (eq ▸ hx))
  simp [vote, hst, show better r s t from ⟨x,hx,hxt⟩]

private lemma vertex_balance {r : V → V → Prop} {s t : Finset V} (hs : s.card ≤ 1)
    (ht : t.card ≤ 1) :
    0 ≤ ((s.card : ℤ) - t.card) * vote r s t ∧
    (((s.card : ℤ) - t.card) * vote r s t = 0 → (s.Nonempty ↔ t.Nonempty)) := by
  classical
  rcases small hs with rfl | ⟨x,rfl⟩ <;> rcases small ht with rfl | ⟨y,rfl⟩ <;>
    simp [vote, better]

private lemma diff_degree {s t : Finset V} (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (h : s.Nonempty ↔ t.Nonempty) : (symmDiff s t).card = 0 ∨ (symmDiff s t).card = 2 := by
  classical
  rcases small hs with rfl | ⟨x,rfl⟩ <;> rcases small ht with rfl | ⟨y,rfl⟩
  · simp
  · simp at h
  · simp at h
  · by_cases hxy : x = y
    · simp [hxy]
    · have pair : symmDiff ({x} : Finset V) {y} = {x,y} := by
        ext z
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        grind
      simp [pair, hxy]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private lemma regroup (S : Finset (A × B)) (u : A → ℤ) (v : B → ℤ) :
    ∑ e ∈ S, (u e.1 + v e.2) =
    (∑ a, (studentPartners S a).card * u a) + ∑ b, (schoolPartners S b).card * v b := by
  classical
  have sm (f : A × B → ℤ) :
      ∑ e ∈ S, f e = ∑ e : A × B, if e ∈ S then f e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp
  rw [Finset.sum_add_distrib, sm (fun e => u e.1), sm (fun e => v e.2)]
  simp only [Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_filter]
    simp [studentPartners]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter]
    simp [schoolPartners]


private lemma equal_of_common {s t : Finset V} (hs : s.card ≤ 1) (ht : t.card ≤ 1) {x : V}
    (hx : x ∈ s) (hx' : x ∈ t) : s = t := by
  ext y
  exact ⟨fun hy => (Finset.card_le_one.mp hs _ hy _ hx) ▸ hx',
    fun hy => (Finset.card_le_one.mp ht _ hy _ hx') ▸ hx⟩

private lemma nonblock_vote (G : Instance A B) (hq : ∀ b, G.q b = 1)
    {S T : Finset (A × B)} (hS : G.IsAssignment S) (hT : G.IsAssignment T)
    (h : ¬ G.Blocks S T) {a : A} {b : B} (he : (a,b) ∈ S) :
    vote (G.prefA a) (studentPartners S a) (studentPartners T a) +
    vote (G.prefB b) (schoolPartners S b) (schoolPartners T b) ≤ 0 := by
  classical
  have sB := hS.school_le b
  have tB := hT.school_le b
  rw [hq] at sB tB
  have ha : b ∈ studentPartners S a := by simpa [studentPartners] using he
  have hb : a ∈ schoolPartners S b := by simpa [schoolPartners] using he
  by_cases ht : (a,b) ∈ T
  · have ea := equal_of_common (hS.student_le a) (hT.student_le a) ha (by simpa [studentPartners] using ht)
    have eb := equal_of_common sB tB hb (by simpa [schoolPartners] using ht)
    simp [vote, ea, eb]
  · have ea : studentPartners S a ≠ studentPartners T a := by
      intro eq
      rw [eq] at ha
      exact ht (by simpa [studentPartners] using ha)
    have eb : schoolPartners S b ≠ schoolPartners T b := by
      intro eq
      rw [eq] at hb
      exact ht (by simpa [schoolPartners] using hb)
    have hn : ¬ (better (G.prefA a) (studentPartners S a) (studentPartners T a) ∧
        better (G.prefB b) (schoolPartners S b) (schoolPartners T b)) := by
      rintro ⟨⟨x,hx,hr⟩,⟨y,hy,hs⟩⟩
      obtain rfl : x = b := Finset.card_le_one.mp (hS.student_le a) _ hx _ ha
      obtain rfl : y = a := Finset.card_le_one.mp sB _ hy _ hb
      apply h
      refine ⟨(y,x),he,hS.subset he,hr,?_⟩
      rcases (schoolPartners T x).eq_empty_or_nonempty with emp | ⟨w,hw⟩
      · right
        simp [emp, hq]
      · exact Or.inl ⟨w,hw,hs _ hw⟩
    simp only [vote, if_neg ea, if_neg eb]
    split_ifs <;> simp_all

end MarriageCounting
open MarriageCounting

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) (hq : ∀ b, G.q b = 1)
    (M M' : Finset (A × B)) (hM : M ∈ G.assignments) (hM' : M' ∈ G.assignments)
    (h : ¬ G.Blocks M M') (h' : ¬ G.Blocks M' M) :
    (∀ a b, (a, b) ∈ M ∪ M' →
      ¬ ((G.StudentStrictlyPrefers M M' a ∧ G.SchoolStrictlyPrefers M M' b) ∨
        (G.StudentStrictlyPrefers M' M a ∧ G.SchoolStrictlyPrefers M' M b))) ∧
    ((∀ a, (studentPartners (symmDiff M M') a).card = 0 ∨
        (studentPartners (symmDiff M M') a).card = 2) ∧
      (∀ b, (schoolPartners (symmDiff M M') b).card = 0 ∨
        (schoolPartners (symmDiff M M') b).card = 2)) ∧
    ((∀ a, (studentPartners M a).Nonempty ↔ (studentPartners M' a).Nonempty) ∧
      (∀ b, (schoolPartners M b).Nonempty ↔ (schoolPartners M' b).Nonempty)) := by
  classical
  change G.IsAssignment M at hM
  change G.IsAssignment M' at hM'
  let u := fun a => vote (G.prefA a) (studentPartners M a) (studentPartners M' a)
  let v := fun b => vote (G.prefB b) (schoolPartners M b) (schoolPartners M' b)
  let w := fun e : A × B => u e.1 + v e.2
  let U := fun a => (((studentPartners M a).card : ℤ) - (studentPartners M' a).card) * u a
  let V := fun b => (((schoolPartners M b).card : ℤ) - (schoolPartners M' b).card) * v b
  have hB (b : B) := hM.school_le b
  have hB' (b : B) := hM'.school_le b
  simp_rw [hq] at hB hB'
  have au (a : A) : vote (G.prefA a) (studentPartners M' a) (studentPartners M a) = -u a := by
    let _ := G.prefA_strict a
    exact vote_swap _ (hM.student_le a) (hM'.student_le a)
  have bv (b : B) : vote (G.prefB b) (schoolPartners M' b) (schoolPartners M b) = -v b := by
    let _ := G.prefB_strict b
    exact vote_swap _ (hB b) (hB' b)
  have neg (e) (he : e ∈ M) : w e ≤ 0 := nonblock_vote G hq hM hM' h he
  have pos (e) (he : e ∈ M') : 0 ≤ w e := by
    have h' := nonblock_vote G hq hM' hM h' (a := e.1) (b := e.2) he
    rw [au, bv] at h'
    dsimp only [w]
    omega
  have UA (a) : 0 ≤ U a ∧ (U a = 0 → ((studentPartners M a).Nonempty ↔ (studentPartners M' a).Nonempty)) :=
    vertex_balance (hM.student_le a) (hM'.student_le a)
  have VB (b) : 0 ≤ V b ∧ (V b = 0 → ((schoolPartners M b).Nonempty ↔ (schoolPartners M' b).Nonempty)) :=
    vertex_balance (hB b) (hB' b)
  have balance : (∑ e ∈ M, w e) - (∑ e ∈ M', w e) = (∑ a, U a) + ∑ b, V b := by
    dsimp only [w, U, V]
    rw [regroup, regroup]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have sn := Finset.sum_nonpos neg
  have sp := Finset.sum_nonneg pos
  have su := Finset.sum_nonneg (s := Finset.univ) (fun a _ => (UA a).1)
  have sv := Finset.sum_nonneg (s := Finset.univ) (fun b _ => (VB b).1)
  have n0 := (Finset.sum_eq_zero_iff_of_nonpos neg).mp (by omega)
  have p0 := (Finset.sum_eq_zero_iff_of_nonneg pos).mp (by omega)
  have u0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun a _ => (UA a).1)).mp (by omega)
  have v0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun b _ => (VB b).1)).mp (by omega)
  have matchA (a) := (UA a).2 (u0 _ (Finset.mem_univ a))
  have matchB (b) := (VB b).2 (v0 _ (Finset.mem_univ b))
  refine ⟨?_, ⟨?_, ?_⟩, matchA, matchB⟩
  · intro a b he
    have hz : u a + v b = 0 := (Finset.mem_union.mp he).elim (n0 (a,b)) (p0 (a,b))
    let _ := G.prefA_strict a
    let _ := G.prefB_strict b
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have hu : u a = 1 := vote_one (r := G.prefA a) ha
      have hv : v b = 1 := vote_one (r := G.prefB b) hb
      omega
    · have hu := vote_one (r := G.prefA a) (s := studentPartners M' a) (t := studentPartners M a) ha
      have hv := vote_one (r := G.prefB b) (s := schoolPartners M' b) (t := schoolPartners M b) hb
      rw [au] at hu
      rw [bv] at hv
      omega
  · intro a
    have eq : studentPartners (symmDiff M M') a = symmDiff (studentPartners M a) (studentPartners M' a) := by
      ext b
      simp [studentPartners, Finset.mem_symmDiff]
    rw [eq]
    exact diff_degree (hM.student_le a) (hM'.student_le a) (matchA a)
  · intro b
    have eq : schoolPartners (symmDiff M M') b = symmDiff (schoolPartners M b) (schoolPartners M' b) := by
      ext a
      simp [schoolPartners, Finset.mem_symmDiff]
    rw [eq]
    exact diff_degree (hB b) (hB' b) (matchB b)
