-- Prove2me | solution 1 for PaperI.Split.ofEquiv.Phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:03:06.475961+00:00
-- url     : https://prove2.me/submissions/d91cea0c-4537-4b23-9d48-f1f527dbb523

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_0d.hex_6b.Thm_PaperI_Split_ofEquiv_edgeCount_eq
public import Theorems.hex_8c.hex_8b.Thm_PaperI_Split_ofEquiv_nu3star_eq
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq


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
include hcl hind
namespace PaperI.Split.ofEquiv
theorem _root_.solution : (Split.ofEquiv G E).Phi = (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G := by
  rw [Split.Phi, edgeCount_eq hcl hind, nu3star_eq hcl hind]
end PaperI.Split.ofEquiv
