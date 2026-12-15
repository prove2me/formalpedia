-- Prove2me | solution 1 for P06ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:07:55.152827+00:00
-- url     : https://prove2.me/submissions/c67e67a1-e023-4f2f-a2ff-b65a1e7b3231

import Definitions.hex_de.hex_71.Def_P06AResult
import Mathlib.Data.Fintype.BigOperators
namespace SelectorBackdoor
open Finset
variable {k : ℕ}

private theorem width (p : Pat k) : (scope p).card = k + 3 := by
  have inj : Function.Injective (fun i : Fin 3 => (p, i)) := fun _ _ h => (Prod.mk.inj h).2
  simp [scope, card_image_of_injective _ inj]

private theorem bad (x : Var k → Bool) : ∃ p b, Violates x p b := by
  let p : Pat k := fun i => x (.inl i)
  refine ⟨p, fun j => x (.inr (p,j)), ?_⟩
  rintro (i|⟨q,j⟩) h
  · rfl
  · simp [scope] at h
    subst q; rfl

private def ask (k : ℕ) : Strategy k (k+1) := fun t prev =>
  if h : t.val < k then .inl ⟨t.val,h⟩ else
    .inr ((fun i => prev ⟨i.val, by omega⟩), 0)

private theorem staysSmall {p : Pat k} {B : Finset (Var k)}
    (hs : ∀ i, Sum.inl i ∈ B) (hx : Sum.inr (p,0) ∈ B) : (scope p \ B).card ≤ 2 := by
  have sub : scope p \ B ⊆ ({.inr (p,1), .inr (p,2)} : Finset (Var k)) := by
    rintro (i|⟨q,j⟩) h
    · exact (h |> mem_sdiff.mp |>.2 <| hs i).elim
    · obtain ⟨u,v⟩ := mem_sdiff.mp h
      simp [scope] at u
      subst q
      have nz : j ≠ 0 := by rintro rfl; exact v hx
      rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> simp
  exact (card_le_card sub).trans (by simp)

private theorem adaptiveSharp (k : ℕ) : IsLeast {d | Adaptive k d} (k+1) := by
  constructor
  · refine ⟨ask k, fun x => ?_⟩
    let p : Pat k := fun i => x (.inl i)
    let a : Fin (k+1) → Bool := fun t => if h : t.val < k then p ⟨t.val,h⟩ else x (.inr (p,0))
    have step (t : Fin (k+1)) (h : t.val < k) : visit (ask k) a t = .inl ⟨t.val,h⟩ := by
      simp [visit, ask, h]
    have last (t : Fin (k+1)) (h : ¬t.val < k) : visit (ask k) a t = .inr (p,0) := by
      simp [visit, ask, h, a]
    have queried (i : Fin k) : Sum.inl i ∈ univ.image (visit (ask k) a) :=
      mem_image.mpr ⟨i.castSucc,mem_univ _,step _ i.isLt⟩
    refine ⟨a, ?_, ?_⟩
    · intro t
      by_cases h : t.val < k
      · rw [step t h]; simp [a,p,h]
      · rw [last t h]; simp [a,h]
    · intro q b h
      have e : p = q := funext fun i => h (.inl i) (by simp [scope]) (queried i)
      subst q
      exact staysSmall queried (mem_image.mpr ⟨Fin.last k, mem_univ _,last _ (by simp)⟩)
  · intro d hd
    obtain ⟨P,hP⟩ := hd
    obtain ⟨a,_,ha⟩ := hP (fun _ => false)
    obtain ⟨p,b,h⟩ := bad (k := k) (fun _ => false)
    have u := ha p b (fun v hv _ => h v hv)
    have e := card_sdiff_add_card_inter (scope p) (univ.image (visit P a))
    have w := (card_le_card (show scope p ∩ univ.image (visit P a) ⊆ univ.image (visit P a) from inter_subset_right)).trans card_image_le
    rw [width] at e
    simp only [card_univ,Fintype.card_fin] at w
    omega

private theorem sizePatterns (k : ℕ) : Fintype.card (Pat k) = 2^k := by
  simp [Pat, Fintype.card_fun]

private theorem fixedSharp (k : ℕ) :
    IsLeast {s | ∃ B : Finset (Var k), Strong B ∧ B.card = s} (k+2^k) := by
  constructor
  · let g := fun p : Pat k => (p, (0 : Fin 3))
    have inj : Function.Injective g := fun _ _ h => (Prod.mk.inj h).1
    refine ⟨univ.disjSum (univ.image g), ?_, ?_⟩
    · exact fun _ p _ _ => staysSmall (by simp) (by simp [g])
    · simp [card_image_of_injective _ inj, sizePatterns]
  · rintro _ ⟨B,hB,rfl⟩
    have need (p : Pat k) : k + 1 ≤ (scope p ∩ B).card := by
      have u := hB (forbidden p (fun _ => false)) p (fun _ => false) (by simp)
      have e := card_sdiff_add_card_inter (scope p) B
      rw [width] at e; omega
    have hit (p : Pat k) : ∃ i, Sum.inr (p,i) ∈ B := by
      by_contra! h
      have ss : scope p ∩ B ⊆ univ.image (@Sum.inl (Fin k) (Pat k × Fin 3)) := by
        rintro (i|⟨q,j⟩) hb
        · simp
        · obtain ⟨hs,hm⟩ := mem_inter.mp hb
          simp [scope] at hs
          subst q; exact (h j hm).elim
      have q := (need p).trans ((card_le_card ss).trans card_image_le)
      simp at q
      omega
    choose i hi using hit
    let p : Pat k := fun _ => false
    let g : Pat k → Var k := fun q => .inr (q,i q)
    let R := univ.erase p
    have inj : Function.Injective g := fun _ _ hg => (Prod.mk.inj (Sum.inr.inj hg)).1
    have free : R.image g ⊆ B \ (scope p ∩ B) := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact mem_sdiff.mpr ⟨hi q,fun h => (mem_erase.mp hq).1 (by
        have t := (mem_inter.mp h).1
        simpa [scope,g,eq_comm] using t)⟩
    have e := card_sdiff_add_card_eq_card (show scope p ∩ B ⊆ B from inter_subset_right)
    have b := card_le_card free
    rw [card_image_of_injective _ inj] at b
    have d : R.card + 1 = 2^k := by
      rw [← sizePatterns k, ← card_univ]
      exact card_erase_add_one (mem_univ p)
    have q := need p
    omega
end SelectorBackdoor

theorem solution : ∀ k : ℕ, SelectorBackdoor.Sharp k := by
  intro k
  exact ⟨SelectorBackdoor.width, SelectorBackdoor.bad,
    SelectorBackdoor.adaptiveSharp k, SelectorBackdoor.fixedSharp k⟩
