-- Prove2me | solution 1 for NUS.exists_easy_configuration_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:12:46.306759+00:00
-- url     : https://prove2.me/submissions/e44b6e32-7e15-4fc5-88bb-847dd11f2359

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_62.hex_e7.Thm_NUS_exists_derangement
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (E : Finset V) (hi : i ∉ E) (hE : 2 ≤ E.card) :
    ∃ F : Finset (Configuration V),
      F.card = E.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j ∈ T, j ∈ E := by
  classical
  have hcard : 2 ≤ Fintype.card (↥E) := by simpa using hE
  obtain ⟨π, hπ⟩ := exists_derangement (↥E) hcard
  let cf : ↥E → Configuration V := fun j =>
    { j := j.1
      τ := s(i, (π j).1)
      not_mem := by
        rw [Sym2.mem_iff]
        push Not
        constructor
        · intro hji
          apply hi
          simpa [hji] using j.2
        · intro hjπ
          apply hπ j
          exact Subtype.ext hjπ.symm }
  have hcf : Function.Injective cf := by
    intro j k hjk
    apply Subtype.ext
    exact congrArg Configuration.j hjk
  let F : Finset (Configuration V) := Finset.univ.map ⟨cf, hcf⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · simp [F]
  · intro c hc d hd hcd
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hd
    apply congrArg cf
    apply Subtype.ext
    exact hcd
  · intro c hc d hd hcd
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hd
    have ht : s(i, (π j).1) = s(i, (π k).1) := hcd
    rcases Sym2.eq_iff.mp ht with h | h
    · apply congrArg cf
      exact π.injective (Subtype.ext h.2)
    · exact absurd h.1 (by
        intro hik
        apply hi
        rw [hik]
        exact (π k).2)
  · intro T c hc hhit
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    exact ⟨j.1, hhit.1, j.2⟩
end NUS
