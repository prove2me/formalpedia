-- Prove2me | solution 1 for Subgroup.PrimeNormalChain.map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:12:38.013716+00:00
-- url     : https://prove2.me/submissions/972da4d4-42f5-4272-bfa1-5d701cafe4e4

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain

set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain
namespace Subgroup.PrimeNormalChain
theorem _root_.solution {G : Type u} {G' : Type v} [Group G] [Group G']
    {H : Subgroup G} (c : PrimeNormalChain H) (f : G →* G')
    (hf : Function.Injective f) : PrimeNormalChain (H.map f) := by
  induction c with
  | bot => simpa using (PrimeNormalChain.bot : PrimeNormalChain (⊥ : Subgroup G'))
  | @step H K hKH hn hp tail ih =>
      refine PrimeNormalChain.step (map_mono hKH) ?_ ?_ ih
      · constructor
        intro x hx y
        obtain ⟨x0, hxK, hx⟩ := hx
        obtain ⟨y0, hyH, hy⟩ := y.property
        change (y : G') * (x : G') * (y : G')⁻¹ ∈ Subgroup.map f K
        refine ⟨y0 * x0 * y0⁻¹,
          hn.conj_mem ⟨x0, hKH hxK⟩ hxK ⟨y0, hyH⟩, ?_⟩
        rw [map_mul, map_mul, map_inv, hx, hy]
        rfl
      · simpa [Subgroup.relIndex_map_map_of_injective K H hf] using hp
end Subgroup.PrimeNormalChain
