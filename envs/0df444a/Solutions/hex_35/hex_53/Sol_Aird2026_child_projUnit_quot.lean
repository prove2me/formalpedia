-- Prove2me | solution 1 for Aird2026.child_projUnit_quot
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T21:24:32.17377+00:00
-- url     : https://prove2.me/submissions/2a5634f9-c628-45c7-a492-4591090dc5bf

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups
open Aird2026
theorem _root_.solution (n m q : ℕ) (hm : 2 ≤ m) (hq : q.Prime) (hqn : q ∣ n) (Q : Type) [CommGroup Q] (e : ((ZMod m)ˣ ⧸ powSubgroup n m) ≃* Q) :
    grank (Q ⧸ (powMonoidHom q : Q →* Q).range) = grank ((ZMod m)ˣ ⧸ powSubgroup q m) := by
  classical
  let G := (ZMod m)ˣ
  let Hn := powSubgroup n m
  let Hq := powSubgroup q m
  let Qq : Subgroup Q := (powMonoidHom q : Q →* Q).range
  let φ : G →* (Q ⧸ Qq) :=
    (QuotientGroup.mk' Qq).comp (e.toMonoidHom.comp (QuotientGroup.mk' Hn))
  have hsurj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective Qq).comp (e.surjective.comp (QuotientGroup.mk'_surjective Hn))
  have hker : φ.ker = Hq := by
    ext x
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Hn z
      simp only [QuotientGroup.mk'_apply, powMonoidHom_apply] at hy
      have h1 : e ((u ^ q : G) : G ⧸ Hn) = e (x : G ⧸ Hn) := by
        rw [QuotientGroup.mk_pow, map_pow]; exact hy
      have h2 : ((u ^ q : G) : G ⧸ Hn) = (x : G ⧸ Hn) := e.injective h1
      rw [QuotientGroup.eq] at h2
      rcases h2 with ⟨v, hv⟩
      simp only [powMonoidHom_apply] at hv
      rcases hqn with ⟨k, rfl⟩
      refine ⟨u * v ^ k, ?_⟩
      simp only [powMonoidHom_apply]
      have hv' : (v ^ k) ^ q = (u ^ q)⁻¹ * x := by
        rw [← pow_mul, mul_comm k q]; exact hv
      calc (u * v ^ k) ^ q = u ^ q * (v ^ k) ^ q := mul_pow u (v ^ k) q
        _ = u ^ q * ((u ^ q)⁻¹ * x) := by rw [hv']
        _ = x := by group
    · rintro ⟨u, hu⟩
      simp only [powMonoidHom_apply] at hu
      refine ⟨e (u : G ⧸ Hn), ?_⟩
      simp only [powMonoidHom_apply]
      rw [← map_pow, ← QuotientGroup.mk_pow, hu]; rfl
  have hiso : (G ⧸ Hq) ≃* (Q ⧸ Qq) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have hgrank_eq : ∀ {A B : Type} [Group A] [Group B], (A ≃* B) → grank A = grank B := by
    intro A B _ _ iso
    simp only [grank]
    congr 1
    ext k
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨S, hcard, hcl⟩
      refine ⟨S.image iso, by rw [Finset.card_image_of_injective _ iso.injective, hcard], ?_⟩
      rw [Finset.coe_image]
      have hmap : Subgroup.closure (iso '' (S : Set A)) = Subgroup.map iso.toMonoidHom (Subgroup.closure (S : Set A)) := by
        rw [MonoidHom.map_closure]; rfl
      rw [hmap, hcl, Subgroup.eq_top_iff']
      intro y; obtain ⟨x, rfl⟩ := iso.surjective y; exact ⟨x, Subgroup.mem_top x, rfl⟩
    · rintro ⟨S, hcard, hcl⟩
      refine ⟨S.image iso.symm, by rw [Finset.card_image_of_injective _ iso.symm.injective, hcard], ?_⟩
      rw [Finset.coe_image]
      have hmap : Subgroup.closure (iso.symm '' (S : Set B)) = Subgroup.map iso.symm.toMonoidHom (Subgroup.closure (S : Set B)) := by
        rw [MonoidHom.map_closure]; rfl
      rw [hmap, hcl, Subgroup.eq_top_iff']
      intro y; obtain ⟨x, rfl⟩ := iso.symm.surjective y; exact ⟨x, Subgroup.mem_top x, rfl⟩
  exact (hgrank_eq hiso).symm
