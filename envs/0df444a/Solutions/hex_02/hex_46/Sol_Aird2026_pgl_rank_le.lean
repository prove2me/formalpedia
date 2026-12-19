-- Prove2me | solution 1 for Aird2026.pgl_rank_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:48:50.120261+00:00
-- url     : https://prove2.me/submissions/221cffc1-ae9c-4ef0-b2fe-f94bde9b14b5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_87.hex_ee.Thm_Aird2026_pgl_rank_le_unit_gens_ge3
import Theorems.hex_32.hex_1b.Thm_Aird2026_pgl_rank_le_unit_gens_two

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PGLnm n m) ≤ max 2 (Aird2026.projUnitRank n m + Aird2026.delta n m) := by
  have exS : ∀ (n m : ℕ), 2 ≤ m → ∃ S : Finset (ZMod m)ˣ, S.card = Aird2026.projUnitRank n m ∧
    Subgroup.closure (S : Set (ZMod m)ˣ) ⊔ Aird2026.powSubgroup n m = ⊤ := by
    intro n m hm
    haveI : NeZero m := ⟨by omega⟩
    classical
    set N := Aird2026.powSubgroup n m
    have hne : {k : ℕ | ∃ T : Finset ((ZMod m)ˣ ⧸ N), T.card = k ∧
        Subgroup.closure (T : Set ((ZMod m)ˣ ⧸ N)) = ⊤}.Nonempty :=
      ⟨_, Finset.univ, rfl, by
        rw [eq_top_iff]; intro x _; exact Subgroup.subset_closure (by simp)⟩
    obtain ⟨T, hT, hc⟩ := Nat.sInf_mem hne
    refine ⟨T.image Quotient.out, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Quotient.out_injective]; exact hT
    · rw [eq_top_iff]
      intro x _
      have hx : (QuotientGroup.mk x : (ZMod m)ˣ ⧸ N) ∈
          (Subgroup.closure ((T.image Quotient.out : Finset (ZMod m)ˣ) : Set (ZMod m)ˣ)).map
            (QuotientGroup.mk' N) := by
        rw [MonoidHom.map_closure]
        have : (QuotientGroup.mk' N) '' (((T.image Quotient.out : Finset (ZMod m)ˣ)) : Set (ZMod m)ˣ) = (T : Set _) := by
          ext y; simp only [Finset.coe_image, Set.image_image, Set.mem_image, Finset.mem_coe]
          constructor
          · rintro ⟨a, ha, rfl⟩; simpa using ha
          · intro hy; exact ⟨y, hy, QuotientGroup.out_eq' y⟩
        rw [this, hc]; trivial
      obtain ⟨y, hy, hyx⟩ := hx
      have : y⁻¹ * x ∈ N := by
        rw [← QuotientGroup.eq]; exact hyx
      have hxe : x = y * (y⁻¹ * x) := by group
      rw [hxe]
      exact Subgroup.mul_mem_sup hy this
  have exT : ∀ (n m k : ℕ) (T : Finset (Aird2026.PGLnm n m)), T.card ≤ k →
      Subgroup.closure (T : Set (Aird2026.PGLnm n m)) = ⊤ → Aird2026.grank (Aird2026.PGLnm n m) ≤ k := by
    intro n m k T hT hc
    exact le_trans (Nat.sInf_le ⟨T, rfl, hc⟩) hT
  obtain ⟨S, hS1, hS2⟩ := exS n m hm
  by_cases h3 : 3 ≤ n
  · obtain ⟨T, h1, h2⟩ := Aird2026.pgl_rank_le_unit_gens_ge3 n m h3 hm S hS2
    refine exT n m _ T (h1.trans ?_) h2
    rw [hS1]; exact max_le_max le_rfl (Nat.le_add_right _ _)
  · have : n = 2 := by omega
    subst this
    obtain ⟨T, h1, h2⟩ := Aird2026.pgl_rank_le_unit_gens_two m hm S hS2
    rw [hS1] at h1
    exact exT 2 m _ T h1 h2
