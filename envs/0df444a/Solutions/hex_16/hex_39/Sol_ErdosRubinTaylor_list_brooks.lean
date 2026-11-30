-- Prove2me | solution 1 for ErdosRubinTaylor.list_brooks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:06:31.01146+00:00
-- url     : https://prove2.me/submissions/97bdb207-0e29-4a6a-8845-b6a47811c7dd

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Theorems.hex_cb.hex_6b.Thm_ErdosRubinTaylor_gallai_univ_of_not
public import Theorems.hex_7c.hex_11.Thm_BrooksTheorem_Aux_mem_nb
public import Theorems.hex_6b.hex_f3.Thm_BrooksTheorem_Aux_restr_adj
public import Theorems.hex_53.hex_fc.Thm_BrooksTheorem_Aux_top_of_low
public import Theorems.hex_05.hex_7e.Thm_ErdosRubinTaylor_choosable_of_not_gallai
public import Theorems.hex_3e.hex_0d.Thm_ErdosRubinTaylor_dIn_univ
public import Theorems.hex_88.hex_2b.Thm_ErdosRubinTaylor_regular_gallai_block
public import Theorems.hex_87.hex_0c.Thm_ErdosRubinTaylor_sconn_univ
public import Theorems.hex_e5.hex_f0.Thm_ErdosRubinTaylor_slack_colour
attribute [local simp] BrooksTheorem.Aux.mem_nb
attribute [local simp] BrooksTheorem.Aux.restr_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {Color : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n))
    (L : V → Finset Color) (hL : ∀ v, G.maxDegree ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨v0⟩ := hconn.nonempty
  have hdeg : ∀ v, G.degree v ≤ (L v).card := fun v => (G.degree_le_maxDegree v).trans (hL v)
  have hCne : Nonempty Color := by
    by_contra hCe
    rw [not_nonempty_iff] at hCe
    have h0 : ∀ v, (BrooksTheorem.Aux.nb G v).card ≤ 0 := by
      intro v
      have hLv : (L v).card = 0 := by simp [Finset.eq_empty_of_isEmpty (L v)]
      have hnb : BrooksTheorem.Aux.nb G v = G.neighborFinset v := by
        ext u; simp [BrooksTheorem.Aux.nb]
      rw [hnb, card_neighborFinset_eq_degree]
      have := hdeg v
      omega
    exact hK (BrooksTheorem.Aux.top_of_low G hconn zero_le_one h0 v0 (Nat.le_zero.1 (h0 v0)))
  by_cases hdef : ∃ w, G.degree w < G.maxDegree
  · obtain ⟨w, hw⟩ := hdef
    obtain ⟨f, hf1, hf2⟩ := slack_colour G Set.univ (sconn_univ hconn) (Set.mem_univ w) L
      (fun v _ => by rw [dIn_univ]; exact hdeg v)
      (by rw [dIn_univ]; exact lt_of_lt_of_le hw (hL w))
    exact ⟨f, fun v => hf1 v trivial, fun u v h => hf2 u trivial v trivial h⟩
  · push Not at hdef
    have hreg : ∀ v, G.degree v = G.maxDegree :=
      fun v => le_antisymm (G.degree_le_maxDegree v) (hdef v)
    have hNG : ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by
      by_contra hno
      rcases regular_gallai_block G G.maxDegree _ Set.univ v0 rfl (sconn_univ hconn)
          (gallai_univ_of_not G hno) (fun v _ => by rw [dIn_univ, hreg])
          (fun v _ _ => by rw [dIn_univ, hreg]) with hcl | ⟨m, hm, ⟨e⟩⟩
      · apply hK
        ext u w
        simp only [top_adj]
        exact ⟨G.ne_of_adj, fun h => hcl u trivial w trivial h⟩
      · exact (hC m hm).false ((G.induceUnivIso).symm.trans e)
    obtain ⟨S, h3, h2, hK', hC'⟩ := hNG
    exact choosable_of_not_gallai G hconn S h3 h2 hK' hC' L hdeg
end ErdosRubinTaylor
