-- Prove2me | solution 1 for CSPIdealMem.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-03T03:40:26.005466+00:00
-- url     : https://prove2.me/submissions/8d738511-474e-4010-ae80-0300be83b469

import Mathlib
import Definitions.hex_ed.hex_4e.Def_CSPIdealMem_Polymorphism
open CSPIdealMem
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (Γ : ConstraintLanguage α) (B : Finset α) :
    ∃ A : Finset α, A.Nonempty ∧ B ⊆ A ∧
      ∃ r : α → α, IsEndomorphism (Γ.withPins B) r ∧ (∀ a, r a ∈ A) ∧
        (∀ a ∈ A, r a = a) ∧ IsCore ((Γ.withPins B).restrict A) := by
  classical
  let Λ := Γ.withPins B
  have hid : IsEndomorphism Λ id := by
    intro i x hx
    simpa using hx
  have hcomp : ∀ u v, IsEndomorphism Λ u → IsEndomorphism Λ v → IsEndomorphism Λ (u ∘ v) := by
    intro u v hu hv i x hx
    exact hu i (v ∘ x) (hv i x hx)
  let M := Finset.univ.filter (fun e : α → α => IsEndomorphism Λ e)
  have hM : M.Nonempty := ⟨id,by simp [M,hid]⟩
  obtain ⟨e,heM,hmin⟩ := Finset.exists_min_image M (fun e => (leftIdeal Λ e).ncard) hM
  have he : IsEndomorphism Λ e := (Finset.mem_filter.mp heM).2
  have undo (h : α → α) (hh : IsEndomorphism Λ h) :
      ∃ k, IsEndomorphism Λ k ∧ ∀ b ∈ Set.range e, k (h b) = b := by
    have hsub : leftIdeal Λ (h ∘ e) ⊆ leftIdeal Λ e := by
      rintro f ⟨u,hu,rfl⟩
      exact ⟨u ∘ h,hcomp u h hu hh,rfl⟩
    have hm := hmin (h ∘ e) (by simp [M,hcomp h e hh he])
    have heq := Set.eq_of_subset_of_ncard_le hsub hm
    have hmem : e ∈ leftIdeal Λ e := ⟨id,hid,rfl⟩
    rw [← heq] at hmem
    obtain ⟨k,hk,hke⟩ := hmem
    refine ⟨k,hk,?_⟩
    rintro b ⟨x,rfl⟩
    exact (congrFun hke x).symm
  obtain ⟨k,hk,hke⟩ := undo e he
  let r := k ∘ e
  let A := Finset.univ.image e
  have hAmem (a : α) : a ∈ A ↔ a ∈ Set.range e := by simp [A]
  have hfix : ∀ a ∈ A, r a = a := fun a ha => hke a ((hAmem a).mp ha)
  have hsub : A ⊆ A.image k := by
    intro a ha
    obtain ⟨x,hx⟩ := (hAmem a).mp ha
    exact Finset.mem_image.mpr ⟨e a, (hAmem _).mpr ⟨a,rfl⟩,hfix a ha⟩
  have heq : A = A.image k := Finset.eq_of_subset_of_card_le hsub Finset.card_image_le
  have hrA (a : α) : r a ∈ A := by
    rw [heq]
    exact Finset.mem_image.mpr ⟨e a,(hAmem _).mpr ⟨a,rfl⟩,rfl⟩
  have hr := hcomp k e hk he
  have hB : B ⊆ A := by
    intro b hb
    have hh := he (Sum.inr (⟨b,hb⟩ : B)) (fun _ => b) (by change (fun _ : Fin 1 => b) = (fun _ : Fin 1 => b); rfl)
    have hh' : (fun _ : Fin 1 => e b) = (fun _ : Fin 1 => b) := by
      exact hh
    exact (hAmem b).mpr ⟨b,congrFun hh' 0⟩
  refine ⟨A, ⟨e (Classical.choice ‹Nonempty α›),(hAmem _).mpr ⟨_,rfl⟩⟩,hB,r,hr,hrA,hfix,?_⟩
  intro g hg
  let lift : α → α := fun a => (g ⟨r a,hrA a⟩ : A)
  have hlift : IsEndomorphism Λ lift := by
    intro i x hx
    let y : Fin (Λ.arity i) → A := fun j => ⟨r (x j),hrA (x j)⟩
    have hy : y ∈ (Λ.restrict A).rel i := by
      exact hr i x hx
    have hy' := hg i y hy
    exact hy'
  obtain ⟨l,hl,hundo⟩ := undo lift hlift
  intro a b hab
  have ha := hundo a.val ((hAmem _).mp a.property)
  have hb := hundo b.val ((hAmem _).mp b.property)
  have hla : lift a.val = (g a : α) := by
    change (g ⟨r a.val,hrA a.val⟩ : α) = _
    congr 2
    exact Subtype.ext (hfix _ a.property)
  have hlb : lift b.val = (g b : α) := by
    change (g ⟨r b.val,hrA b.val⟩ : α) = _
    congr 2
    exact Subtype.ext (hfix _ b.property)
  rw [hla,hab,← hlb,hb] at ha
  exact Subtype.ext ha.symm
