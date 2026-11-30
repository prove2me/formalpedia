-- Prove2me | Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
-- name    : Scott1980_Neighborhood_Exercise719
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:41:32.472263+00:00
-- url     : https://prove2.me/theorems/8e2f1f31-aa5a-5594-a300-a64d6c5661d7
-- title:
--   Exercise719
-- statement:
--   Definitions and structural lemmas for Exercise719, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9b.hex_70.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_master
import Theorems.hex_89.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_PDunion

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
namespace NeighborhoodSystem
variable (V : NeighborhoodSystem α)
theorem PDmem_down {A : Set (Set α)} (hA : V.PDmem A) {Z X : Set α}
    (hZ : Z ∈ A) (hXZ : X ⊆ Z) (hX : V.mem X) : X ∈ A := by
  obtain ⟨L, hL, rfl⟩ := hA
  obtain ⟨X', hX', _, hZsub⟩ := (V.mem_PDunion).mp hZ
  exact (V.mem_PDunion).mpr ⟨X', hX', hX, hXZ.trans hZsub⟩
end NeighborhoodSystem
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}
def PFmap (f : ApproximableMap V W) : ApproximableMap V.PowerDomain W.PowerDomain where
  rel A B := V.PDmem A ∧ W.PDmem B ∧ ∀ X ∈ A, ∃ Y ∈ B, f.rel X Y
  rel_dom h := h.1
  rel_cod h := h.2.1
  master_rel := by
    refine ⟨V.PDmem_master, W.PDmem_master, ?_⟩
    rintro X ⟨hXmem, hXsub⟩
    exact ⟨W.master, ⟨W.master_mem, subset_rfl⟩,
      f.mono f.master_rel hXsub subset_rfl hXmem W.master_mem⟩
  inter_right := by
    rintro A B B' ⟨hA, hB, hbody⟩ ⟨-, hB', hbody'⟩
    refine ⟨hA, W.PDmem_inter hB hB', ?_⟩
    intro X hX
    obtain ⟨Y, hYB, hrel⟩ := hbody X hX
    obtain ⟨Y', hY'B', hrel'⟩ := hbody' X hX
    have hinmem : W.mem (Y ∩ Y') := f.rel_cod (f.inter_right hrel hrel')
    exact ⟨Y ∩ Y', Set.mem_inter
      (W.PDmem_down hB hYB Set.inter_subset_left hinmem)
      (W.PDmem_down hB' hY'B' Set.inter_subset_right hinmem),
      f.inter_right hrel hrel'⟩
  mono := by
    rintro A A' B B' ⟨_, _, hbody⟩ hA'A hBB' hA' hB'
    refine ⟨hA', hB', ?_⟩
    intro X hX
    obtain ⟨Y, hYB, hrel⟩ := hbody X (hA'A hX)
    exact ⟨Y, hBB' hYB, hrel⟩
def PFmapComb (V : NeighborhoodSystem α) (W : NeighborhoodSystem β) :
    ApproximableMap (funSpace V W) (funSpace V.PowerDomain W.PowerDomain) where
  rel Φ Ψ := (funSpace V W).mem Φ ∧ (funSpace V.PowerDomain W.PowerDomain).mem Ψ ∧
    ∀ f ∈ Φ, PFmap f ∈ Ψ
  rel_dom h := h.1
  rel_cod h := h.2.1
  master_rel :=
    ⟨(funSpace V W).master_mem, (funSpace V.PowerDomain W.PowerDomain).master_mem,
      fun _ _ => Set.mem_univ _⟩
  inter_right := by
    rintro Φ Ψ Ψ' ⟨hΦ, hΨ, hbody⟩ ⟨-, hΨ', hbody'⟩
    obtain ⟨f₀, hf₀⟩ := hΦ.2
    obtain ⟨⟨L₂, hL₂, rfl⟩, -⟩ := hΨ
    obtain ⟨⟨L₂', hL₂', rfl⟩, -⟩ := hΨ'
    refine ⟨hΦ, ⟨⟨L₂ ++ L₂', ?_, (stepFun_append _ _).symm⟩,
        ⟨PFmap f₀, Set.mem_inter (hbody f₀ hf₀) (hbody' f₀ hf₀)⟩⟩,
      fun f hf => Set.mem_inter (hbody f hf) (hbody' f hf)⟩
    intro q hq
    rcases List.mem_append.mp hq with hq' | hq'
    · exact hL₂ q hq'
    · exact hL₂' q hq'
  mono := by
    rintro Φ Φ' Ψ Ψ' ⟨_, _, hbody⟩ hΦ'Φ hΨΨ' hΦ' hΨ'
    exact ⟨hΦ', hΨ', fun f hf => hΨΨ' (hbody f (hΦ'Φ hf))⟩
end Scott1980.Neighborhood


