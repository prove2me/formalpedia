-- Prove2me | solution 1 for KIIDEdgeMatch.calc_eopt_hard_instance
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:11:25.448657+00:00
-- url     : https://prove2.me/submissions/cdcb4b3a-ea33-4c0d-a1dd-31614a5fc8e0

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
import Definitions.hex_8c.hex_46.Def_KIIDEdgeMatch_Hard_K4

open KIIDEdgeMatch Finset

private abbrev Edges := Finset K4Edge
private abbrev Sample := Fin 6 → K4Edge
private abbrev starSet (S : Edges) := ∃ u : Fin 4, ∀ e ∈ S, u ∈ K4.ends e
private abbrev triangleSet (S : Edges) := ∃ T : Finset (Fin 4), T.card = 3 ∧
  S = univ.filter fun e : K4Edge => ∀ v ∈ K4.ends e, v ∈ T
private def stars (T : Edges) : ℤ :=
  if T.card = 1 then -1 else if T.card = 3 ∧ starSet T then 1 else 0
private def triangles (T : Edges) : ℤ :=
  if T.card = 1 then 2 else if T.card = 2 ∧ starSet T then -1 else if triangleSet T then 1 else 0

private def best (S : Edges) :=
  (S.powerset.filter fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    ∀ v : Fin 4, v ∈ K4.ends e → v ∉ K4.ends f).sup card

private instance starDec (T : Edges) : Decidable (starSet T) := by unfold starSet; infer_instance
private instance triDec (T : Edges) : Decidable (triangleSet T) := by unfold triangleSet; infer_instance

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private lemma shapes : ∀ S : Edges, S.Nonempty →
    ((best S = 1 ↔ starSet S ∨ triangleSet S) ∧ ¬(starSet S ∧ triangleSet S) ∧
      (best S = 1 ∨ best S = 2)) ∧
    (if starSet S then (1:ℤ) else 0) = (∑ T : Edges, if S ⊆ T then stars T else 0) ∧
    (if triangleSet S then (1:ℤ) else 0) = ∑ T : Edges, if S ⊆ T then triangles T else 0 := by
  decide +kernel

private lemma counts : (∑ T : Edges, stars T * (T.card : ℤ)^6) = 2910 ∧
    (∑ T : Edges, triangles T * (T.card : ℤ)^6) = 2160 := by decide +kernel

private lemma inTable (T : Edges) :
    (∑ w : Sample, if univ.image w ⊆ T then (1:ℝ) else 0) = (T.card : ℝ)^6 := by
  let e : {w : Sample // univ.image w ⊆ T} ≃ (Fin 6 → ↥T) := {
    toFun := fun w i => ⟨w.val i,w.property (mem_image_of_mem _ (mem_univ i))⟩
    invFun := fun w => ⟨fun i => (w i).val, by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (w i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]

private lemma nonemptyImage (w : Sample) : (univ.image w).Nonempty :=
  ⟨w 0, mem_image_of_mem _ (mem_univ _)⟩

open Classical in
private lemma countEvent (P : Sample → Prop) (a : Edges → ℤ) (c : ℤ)
    (identity : ∀ w, (if P w then (1:ℤ) else 0) = ∑ T : Edges, if univ.image w ⊆ T then a T else 0)
    (total : (∑ T : Edges, a T * (T.card : ℤ)^6) = c) : prob 6 P = c / (6:ℝ)^6 := by
  unfold prob KIIDEdgeMatch.expect
  rw [show Fintype.card K4Edge = 6 by decide +kernel]
  push_cast
  apply congrArg (fun v : ℝ => v / (6:ℝ)^6)
  calc
    _ = ∑ w : Sample, ∑ T : Edges, (a T : ℝ) * (if univ.image w ⊆ T then 1 else 0) := by
      apply sum_congr rfl
      intro w _
      have h := congrArg (fun i : ℤ => (i : ℝ)) (identity w)
      simpa [apply_ite Int.cast,mul_ite] using h
    _ = (c : ℝ) := by
      rw [sum_comm]
      simp_rw [← mul_sum,inTable]
      exact_mod_cast total

open Classical in
private lemma average {E : Type} [Fintype E] (hc : Fintype.card E = 6)
    (A B : (Fin 6 → E) → Prop) (o : (Fin 6 → E) → ℕ)
    (rule : ∀ w, (o w = 1 ↔ A w ∨ B w) ∧ ¬(A w ∧ B w) ∧ (o w = 1 ∨ o w = 2))
    (p : prob 6 A = 485/7776) (q : prob 6 B = 5/108) :
    prob 6 (fun w => o w = 1) = 845/7776 ∧
    prob 6 (fun w => o w = 2) = 1-845/7776 ∧
    KIIDEdgeMatch.expect 6 (fun w => (o w : ℝ)) = 845/7776 + 2*(1-845/7776) := by
  have pp : prob 6 (fun w => o w = 1) = 845/7776 := by
    have e : prob 6 (fun w => o w = 1) = prob 6 A + prob 6 B := by
      unfold prob KIIDEdgeMatch.expect
      rw [← add_div, ← sum_add_distrib]
      apply congrArg (fun v : ℝ => v / (Fintype.card E : ℝ)^6)
      apply sum_congr rfl
      intro w _
      by_cases ha : A w
      · have hb : ¬ B w := fun b => (rule w).2.1 ⟨ha,b⟩
        simp [(rule w).1, ha, hb]
      · simp [(rule w).1, ha]
    rw [e,p,q];norm_num
  have total : (∑ _w : Fin 6 → E, (1:ℝ)) = (Fintype.card E : ℝ)^6 := by simp
  have p' : prob 6 (fun w => o w = 2) = 1 - 845/7776 := by
    rw [← pp, eq_sub_iff_add_eq]
    unfold prob KIIDEdgeMatch.expect
    have pos : (0 : ℝ) < Fintype.card E := by rw [hc];norm_num
    rw [← add_div, ← sum_add_distrib, div_eq_iff (by positivity), one_mul, ← total]
    apply sum_congr rfl
    intro w _
    rcases (rule w).2.2 with h|h <;> simp [h]
  refine ⟨pp,p',?_⟩
  rw [← p',← pp]
  unfold prob KIIDEdgeMatch.expect
  rw [← mul_div_assoc,← add_div, mul_sum,← sum_add_distrib]
  apply congrArg (fun v : ℝ => v / (Fintype.card E : ℝ)^6)
  apply sum_congr rfl
  intro w _
  rcases (rule w).2.2 with h|h <;> norm_num [h]

open Classical in
theorem solution :
    let A₁ : (Fin 6 → K4Edge) → Prop := fun ω => ∃ u : Fin 4, ∀ i, u ∈ K4.ends (ω i)
    let A₂ : (Fin 6 → K4Edge) → Prop := fun ω => ∃ S : Finset (Fin 4), S.card = 3 ∧
      Finset.univ.image ω = Finset.univ.filter fun e : K4Edge => ∀ v ∈ K4.ends e, v ∈ S
    (∀ ω, K4.opt ω = 1 ↔ A₁ ω ∨ A₂ ω) ∧
      prob 6 A₁ = 485 / 7776 ∧ prob 6 A₂ = 5 / 108 ∧ (∀ ω, ¬ (A₁ ω ∧ A₂ ω)) ∧
      prob 6 (fun ω => K4.opt ω = 1) = 845 / 7776 ∧
      prob 6 (fun ω => K4.opt ω = 2) = 1 - 845 / 7776 ∧
      K4.expOpt = 845 / 7776 + 2 * (1 - 845 / 7776) ∧ (1.891332 : ℝ) < K4.expOpt := by
  intro A₁ A₂
  have h1 (w : Sample) : A₁ w ↔ starSet (univ.image w) := by simp [A₁,starSet]
  have h2 (w : Sample) : A₂ w ↔ triangleSet (univ.image w) := by
    unfold A₂ triangleSet
    congr! 5
  have opt (w : Sample) : K4.opt w = best (univ.image w) := by
    unfold TypeGraph.opt best EdmondsMatching65.Polyhedron.IsMatching
    congr! 5
  have rule (w : Sample) : (K4.opt w = 1 ↔ A₁ w ∨ A₂ w) ∧ ¬(A₁ w ∧ A₂ w) ∧
      (K4.opt w = 1 ∨ K4.opt w = 2) := by
    rw [opt, h1, h2]
    exact (shapes _ (nonemptyImage w)).1
  have p1 : prob 6 A₁ = 485 / 7776 := by
    rw [countEvent A₁ stars 2910 _ counts.1]
    · norm_num
    · intro w; simp only [h1]; exact (shapes _ (nonemptyImage w)).2.1
  have p2 : prob 6 A₂ = 5 / 108 := by
    rw [countEvent A₂ triangles 2160 _ counts.2]
    · norm_num
    · intro w; simp only [h2]; exact (shapes _ (nonemptyImage w)).2.2
  have card : Fintype.card K4Edge = 6 := by decide +kernel
  obtain ⟨pp,p',he⟩ := average card A₁ A₂ K4.opt rule p1 p2
  have ex : K4.expOpt = 845/7776 + 2*(1-845/7776) := by
    unfold TypeGraph.expOpt TypeGraph.m
    rw [card]
    exact he
  exact ⟨fun w => (rule w).1,p1,p2,fun w => (rule w).2.1,pp,p',ex,by rw [ex];norm_num⟩
