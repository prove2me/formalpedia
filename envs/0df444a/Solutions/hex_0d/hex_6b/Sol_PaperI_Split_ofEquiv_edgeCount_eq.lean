-- Prove2me | solution 1 for PaperI.Split.ofEquiv.edgeCount_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:21.865594+00:00
-- url     : https://prove2.me/submissions/82cb62f4-3367-47d8-a4db-ed4d929f0efc

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_c0.hex_21.Thm_PaperI_Split_ofEquiv_edgeMap_mem
public import Theorems.hex_86.hex_bd.Thm_PaperI_Split_ofEquiv_edgeMap_injective
public import Theorems.hex_ce.hex_d0.Thm_PaperI_Split_ofEquiv_edgeMap_surj
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_b0.hex_0f.Thm_PaperI_Split_card_cliqueEdges_in
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
omit [DecidableEq V]
include hcl hind
namespace PaperI.Split.ofEquiv
theorem _root_.solution : (Split.ofEquiv G E).edgeCount = G.edgeFinset.card := by
  classical
  have himg : G.edgeFinset = univ.image (edgeMap G E) := by
    ext e
    constructor
    · intro he
      obtain ⟨e₀, rfl⟩ := edgeMap_surj hind he
      exact mem_image_of_mem _ (mem_univ _)
    · intro he
      obtain ⟨e₀, -, rfl⟩ := mem_image.mp he
      exact edgeMap_mem hcl e₀
  rw [himg, card_image_of_injective _ edgeMap_injective, card_univ, Fintype.card_sum]
  have h1 : Fintype.card {e : Fin p × Fin p // e.1 < e.2} = p.choose 2 := by
    have := card_cliqueEdges_in (Split.ofEquiv G E) univ
    simp only [mem_univ, and_self, filter_true, card_univ, Fintype.card_fin] at this
    exact this
  have h2 : Fintype.card {e : Fin m × Fin p // e.2 ∈ (Split.ofEquiv G E).N e.1} =
      ∑ v, ((Split.ofEquiv G E).N v).card := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun v x => x ∈ (Split.ofEquiv G E).N v), Fintype.card_sigma]
    simp [Fintype.card_subtype]
  rw [Split.edgeCount, h1, h2]
end PaperI.Split.ofEquiv
