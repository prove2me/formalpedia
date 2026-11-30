-- Prove2me | solution 1 for NUS.exists_proper_configuration_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:45:53.412409+00:00
-- url     : https://prove2.me/submissions/6d7bd169-8c29-4365-b58b-8d3d7ce1155d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_1d.hex_16.Thm_NUS_properConfiguration_multiset
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    (J : Finset V) (ν : V → Multiset V)
    (hproper : ∀ j ∈ J, j ∉ ν j ∧ (ν j).card = 2)
    (hinj : Set.InjOn ν (J : Set V)) :
    ∃ F : Finset (Configuration V),
      F.card = J.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      (∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j ∈ J, j ∈ T ∧ ∃ u ∈ T, u ∈ ν j) := by
  classical
  let cf : ↥J → Configuration V := fun j =>
    properConfiguration j.1 (ν j.1) (hproper j.1 j.2).1 (hproper j.1 j.2).2
  have hcf : Function.Injective cf := by
    intro j k hjk
    apply Subtype.ext
    exact congrArg Configuration.j hjk
  let F : Finset (Configuration V) := Finset.univ.map ⟨cf, hcf⟩
  refine ⟨F, by simp [F], ?_, ?_, ?_⟩
  · intro c hc d hd hcd
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hd
    apply congrArg cf
    exact Subtype.ext hcd
  · intro c hc d hd hcd
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hd
    apply congrArg cf
    apply Subtype.ext
    apply hinj j.2 k.2
    have he := congrArg (Sym2.equivMultiset V) hcd
    have hj := properConfiguration_multiset j.1 (ν j.1)
      (hproper j.1 j.2).1 (hproper j.1 j.2).2
    have hk := properConfiguration_multiset k.1 (ν k.1)
      (hproper k.1 k.2).1 (hproper k.1 k.2).2
    exact congrArg Subtype.val (hj.symm.trans (he.trans hk))
  · intro T c hc hhit
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hc
    refine ⟨j.1, j.2, hhit.1, ?_⟩
    obtain ⟨u, huT, huτ⟩ := hhit.2
    refine ⟨u, huT, ?_⟩
    have hm := properConfiguration_multiset j.1 (ν j.1)
      (hproper j.1 j.2).1 (hproper j.1 j.2).2
    have hu' : u ∈ ((Sym2.equivMultiset V)
        (properConfiguration j.1 (ν j.1) (hproper j.1 j.2).1
          (hproper j.1 j.2).2).τ : Multiset V) :=
      (mem_equivMultiset_iff u _).mpr huτ
    rwa [congrArg Subtype.val hm] at hu'
end NUS
