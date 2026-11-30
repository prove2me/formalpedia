-- Prove2me | solution 1 for ErdosRubinTaylor.choosable_of_not_gallai
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:58:14.944195+00:00
-- url     : https://prove2.me/submissions/f0b20fa6-843a-465e-a901-8291970ee990

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Theorems.hex_89.hex_d3.Thm_ErdosRubinTaylor_core_dc
public import Theorems.hex_3e.hex_0d.Thm_ErdosRubinTaylor_dIn_univ
public import Theorems.hex_d4.hex_11.Thm_ErdosRubinTaylor_extend_from_set


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {C : Type*} [Nonempty C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (S : Set V) (h3 : 3 ≤ S.ncard)
    (h2 : ∀ x ∈ S, (G.induce (S \ {x})).Connected)
    (hK : ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hC : ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n))
    (L : V → Finset C) (hL : ∀ v, G.degree v ≤ (L v).card) :
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨f, hf1, hf2⟩ := extend_from_set G hconn S hne (core_dc G S h3 h2 hK hC) L
    (fun v => by rw [dIn_univ]; exact hL v)
  exact ⟨f, fun v => hf1 v trivial, fun u v h => hf2 u trivial v trivial h⟩
end ErdosRubinTaylor
