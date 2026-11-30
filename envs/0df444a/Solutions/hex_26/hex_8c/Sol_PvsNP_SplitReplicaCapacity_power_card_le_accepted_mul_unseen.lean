-- Prove2me | solution 1 for PvsNP.SplitReplicaCapacity.power_card_le_accepted_mul_unseen
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T09:26:00.975141+00:00
-- url     : https://prove2.me/submissions/710cf8ea-c0dc-4060-8f48-ba2e41bda0d1

import Mathlib

set_option autoImplicit false

namespace ReplicaOwnersProof

/-- Matching prescribed Boolean coordinates leaves exactly one independent
Boolean choice at each other coordinate. -/
theorem boolean_projection_fiber_card {Coordinate : Type} [Fintype Coordinate]
    [DecidableEq Coordinate] (fixed : Finset Coordinate) (reference : Coordinate → Bool) :
    Fintype.card {a : Coordinate → Bool // ∀ i ∈ fixed, a i = reference i} =
      2 ^ (Fintype.card Coordinate - fixed.card) := by
  let free : Finset Coordinate := Finset.univ \ fixed
  have memFree (i : Coordinate) : i ∈ free ↔ i ∉ fixed := by simp [free]
  let e : {a : Coordinate → Bool // ∀ i ∈ fixed, a i = reference i} ≃ (free → Bool) := {
    toFun := fun a i => a.val i
    invFun := fun b => ⟨fun i => if h : i ∈ free then b ⟨i, h⟩ else reference i, by
      intro i inside
      exact dif_neg (fun hf => (memFree i).mp hf inside)⟩
    left_inv := by
      intro a
      apply Subtype.ext
      funext i
      by_cases outside : i ∈ free
      · simp [outside]
      · have inside : i ∈ fixed := by
          by_contra! no
          exact outside ((memFree i).mpr no)
        simpa [outside] using (a.prop i inside).symm
    right_inv := by
      intro b
      funext i
      simp [i.prop] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  simp [free]

variable {Label : Type} [Fintype Label] [DecidableEq Label]

/-- Read a payload on the labels that a given side owns. -/
def project (sites : Finset Label) (payload : Label → Bool) : ↥sites → Bool :=
  fun i => payload i.val

private theorem card_le_projection (payloads : Finset (Label → Bool)) (sites : Finset Label) :
    payloads.card ≤
      (2 : ℕ) ^ (Fintype.card Label - sites.card) * (payloads.image (project sites)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro key appears
  obtain ⟨reference, _, hkey⟩ := Finset.mem_image.mp appears
  let matching := payloads.filter fun x => project sites x = key
  let lift (x : ↥matching) : {a : Label → Bool // ∀ i ∈ sites, a i = reference i} :=
    ⟨x.val, fun i inside => by
      have hx := (Finset.mem_filter.mp x.property).2
      exact congrFun (hx.trans hkey.symm) ⟨i, inside⟩⟩
  have unique : Function.Injective lift := by
    intro x y same
    apply Subtype.ext
    exact congrArg (fun z : {a : Label → Bool // ∀ i ∈ sites, a i = reference i} => z.val) same
  have cap := Fintype.card_le_of_injective lift unique
  rw [Fintype.card_coe, boolean_projection_fiber_card] at cap
  exact cap

theorem power_card_le_accepted_mul_unseen {Part Mix : Type} [Fintype Part]
    (payloads : Finset (Label → Bool)) (sites : Part → Finset Label) (accepted : Finset Mix)
    (splice : (Part → Label → Bool) → Mix)
    (read : Mix → (i : Part) → (↥(sites i) → Bool))
    (accepts : ∀ donors, (∀ i, donors i ∈ payloads) → splice donors ∈ accepted)
    (decodes : ∀ donors, (∀ i, donors i ∈ payloads) →
      ∀ i, read (splice donors) i = (fun j : ↥(sites i) => donors i j.val)) :
    payloads.card ^ Fintype.card Part ≤ accepted.card *
      (2 : ℕ) ^ ∑ i : Part, (Fintype.card Label - (sites i).card) := by
  classical
  let choices (i : Part) := payloads.image (project (sites i))
  let select (p : (i : Part) → ↥(choices i)) (i : Part) :=
    (Finset.mem_image.mp (p i).property).choose
  have choice (p : (i : Part) → ↥(choices i)) (i : Part) :
      select p i ∈ payloads ∧ project (sites i) (select p i) = (p i).val :=
    (Finset.mem_image.mp (p i).property).choose_spec
  let put (p : (i : Part) → ↥(choices i)) : ↥accepted :=
    ⟨splice (select p), accepts (select p) (fun i => (choice p i).1)⟩
  have readAt (p : (i : Part) → ↥(choices i)) (i : Part) :
      read (put p).val i = (p i).val :=
    (decodes (select p) (fun j => (choice p j).1) i).trans (choice p i).2
  have unique : Function.Injective put := by
    intro p q same
    funext i
    apply Subtype.ext
    rw [← readAt p i, ← readAt q i, same]
  have distinct := Fintype.card_le_of_injective put unique
  simp only [Fintype.card_pi, Fintype.card_coe] at distinct
  calc
    payloads.card ^ Fintype.card Part = ∏ _i : Part, payloads.card := by
      simp
    _ ≤ ∏ i : Part, (2 : ℕ) ^ (Fintype.card Label - (sites i).card) * (choices i).card := by
      exact Finset.prod_le_prod' (fun i _ => card_le_projection payloads (sites i))
    _ = (∏ i : Part, (choices i).card) *
          (2 : ℕ) ^ ∑ i : Part, (Fintype.card Label - (sites i).card) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]
    _ ≤ accepted.card *
          (2 : ℕ) ^ ∑ i : Part, (Fintype.card Label - (sites i).card) :=
      Nat.mul_le_mul_right _ distinct

end ReplicaOwnersProof

theorem solution {Label Part Mix : Type} [Fintype Label] [DecidableEq Label] [Fintype Part]
    (payloads : Finset (Label → Bool)) (sites : Part → Finset Label) (accepted : Finset Mix)
    (splice : (Part → Label → Bool) → Mix)
    (read : Mix → (i : Part) → (↥(sites i) → Bool))
    (accepts : ∀ donors, (∀ i, donors i ∈ payloads) → splice donors ∈ accepted)
    (decodes : ∀ donors, (∀ i, donors i ∈ payloads) →
      ∀ i, read (splice donors) i = (fun j : ↥(sites i) => donors i j.val)) :
    payloads.card ^ Fintype.card Part ≤ accepted.card *
      (2 : ℕ) ^ ∑ i : Part, (Fintype.card Label - (sites i).card) := by
  exact ReplicaOwnersProof.power_card_le_accepted_mul_unseen payloads sites accepted splice read accepts decodes
