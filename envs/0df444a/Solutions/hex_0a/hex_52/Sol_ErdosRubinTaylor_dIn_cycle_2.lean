-- Prove2me | solution 2 for ErdosRubinTaylor.dIn_cycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:12:55.14075+00:00
-- url     : https://prove2.me/submissions/d621fe7c-3d3b-4c9c-b0a7-e97205e0c808

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Theorems.hex_8d.hex_a0.Thm_ErdosRubinTaylor_ncard_eq_of_iso
public import Theorems.hex_18.hex_4b.Thm_ErdosRubinTaylor_degree_induce


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {T : Set V} {n : ℕ} (e : G.induce T ≃g cycleGraph n) (hn : Odd n)
    (h2 : 2 ≤ T.ncard) {u : V} (hu : u ∈ T) : dIn G T u = 2 := by
  classical
  have hcard := ncard_eq_of_iso e
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := by obtain ⟨j, hj⟩ := hn; exact ⟨n - 3, by omega⟩
  rw [← degree_induce G T ⟨u, hu⟩, ← e.degree_eq ⟨u, hu⟩]
  convert (cycleGraph_degree_three_le (n := m) (v := e ⟨u, hu⟩))
end ErdosRubinTaylor
