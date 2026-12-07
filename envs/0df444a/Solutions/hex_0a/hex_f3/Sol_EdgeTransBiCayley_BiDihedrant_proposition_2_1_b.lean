-- Prove2me | solution 1 for EdgeTransBiCayley.BiDihedrant.proposition_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:25:00.806134+00:00
-- url     : https://prove2.me/submissions/b69b80de-5b88-4566-ac12-31d2568e372b

import Mathlib
import Definitions.hex_89.hex_c1.Def_EdgeTransBiCayley_BiDihedrant_Setting

set_option autoImplicit false

open Pointwise

namespace EdgeTransBiCayley.BiDihedrant

lemma bd_mem_conj {H : Type*} [Group H] [DecidableEq H] (A : Finset H) (t z : H) :
    z ∈ A.image (MulAut.conj t) ↔ t⁻¹ * z * t ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using ha
  · intro h
    exact ⟨t⁻¹ * z * t, h, by simp [MulAut.conj_apply, mul_assoc]⟩

lemma bd_mem_lmul {H : Type*} [Group H] [DecidableEq H] (A : Finset H) (t z : H) :
    z ∈ A.image (fun a => t * a) ↔ t⁻¹ * z ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨t⁻¹ * z, h, by simp⟩

/-- A walk from the first copy to the second crosses an `S`-edge. -/
lemma bd_S_nonempty {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    ∀ {u v : H ⊕ H} (p : D.graph.Walk u v), (∃ a, u = .inl a) → (∃ b, v = .inr b) →
      D.S.Nonempty := by
  intro u v p
  induction p with
  | nil =>
    rintro ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd hb Sum.inl_ne_inr
  | @cons x y z h r ih =>
    rintro ⟨a, rfl⟩ hz
    cases y with
    | inl c => exact ih ⟨c, rfl⟩ hz
    | inr c => exact ⟨c * a⁻¹, h⟩

end EdgeTransBiCayley.BiDihedrant

open Pointwise in
open EdgeTransBiCayley.BiDihedrant in
theorem solution {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (D : BiCayData H) (hconn : D.graph.Connected) :
    ∃ D' : BiCayData H, (1 : H) ∈ D'.S ∧ D'.R = D.R ∧ D'.S.card = D.S.card ∧
      Nonempty (D.graph ≃g D'.graph) := by
  obtain ⟨p⟩ := hconn.preconnected (.inl 1) (.inr 1)
  obtain ⟨s, hs⟩ := bd_S_nonempty D p ⟨1, rfl⟩ ⟨1, rfl⟩
  set t := s⁻¹ with ht
  have hLmem : ∀ z, z ∈ D.L ↔ z⁻¹ ∈ D.L := by
    intro z
    constructor
    · intro hz; rw [← D.inv_L] at hz; simpa using hz
    · intro hz; rw [← D.inv_L]; simpa using hz
  let D' : BiCayData H :=
    { R := D.R
      L := D.L.image (MulAut.conj t)
      S := D.S.image (fun a => t * a)
      inv_R := D.inv_R
      inv_L := by
        ext z
        rw [Finset.mem_inv', bd_mem_conj, bd_mem_conj, hLmem]
        simp [mul_assoc]
      one_notMem_R := D.one_notMem_R
      one_notMem_L := by
        rw [bd_mem_conj]
        simpa using D.one_notMem_L
      card_R_eq_card_L := by
        rw [Finset.card_image_of_injective _ (MulAut.conj t).injective]
        exact D.card_R_eq_card_L }
  refine ⟨D', ?_, rfl, ?_, ?_⟩
  · show (1 : H) ∈ D.S.image (fun a => t * a)
    rw [bd_mem_lmul]
    simpa [ht] using hs
  · exact Finset.card_image_of_injective _ (mul_right_injective t)
  · refine ⟨⟨Equiv.sumCongr (Equiv.refl H) (Equiv.mulLeft t), ?_⟩⟩
    intro a b
    cases a with
    | inl h =>
      cases b with
      | inl h' => exact Iff.rfl
      | inr h' =>
        show (t * h') * h⁻¹ ∈ D.S.image (fun a => t * a) ↔ h' * h⁻¹ ∈ D.S
        rw [bd_mem_lmul, mul_assoc, inv_mul_cancel_left]
    | inr h =>
      cases b with
      | inl h' =>
        show (t * h) * h'⁻¹ ∈ D.S.image (fun a => t * a) ↔ h * h'⁻¹ ∈ D.S
        rw [bd_mem_lmul, mul_assoc, inv_mul_cancel_left]
      | inr h' =>
        show (t * h') * (t * h)⁻¹ ∈ D.L.image (MulAut.conj t) ↔ h' * h⁻¹ ∈ D.L
        rw [bd_mem_conj]
        simp [mul_assoc]

#print axioms solution
