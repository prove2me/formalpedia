-- Prove2me | solution 1 for PaperI.Split.ofEquiv.triMap_surj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:56.79204+00:00
-- url     : https://prove2.me/submissions/139eb608-fc2e-4121-87a7-a9edbc01a876

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_51.hex_8a.Thm_PaperI_Split_ofEquiv_exists_triMap_clique
public import Theorems.hex_3a.hex_51.Thm_PaperI_Split_ofEquiv_exists_triMap_mixed
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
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
include hind
namespace PaperI.Split.ofEquiv
theorem _root_.solution {t : Finset V} (ht : t ∈ G.cliqueFinset 3) : ∃ T, triMap G E T = t := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht
  obtain ⟨sa, rfl⟩ := E.surjective a
  obtain ⟨sb, rfl⟩ := E.surjective b
  obtain ⟨sc, rfl⟩ := E.surjective c
  have ne : ∀ {u w : Fin p}, G.Adj (E (Sum.inl u)) (E (Sum.inl w)) → u ≠ w :=
    fun h huw => h.ne (by rw [huw])
  rcases sa with i | u <;> rcases sb with j | v <;> rcases sc with k | w
  · exact exists_triMap_clique (ne hab) (ne hac) (ne hbc)
  · obtain ⟨T, hT⟩ := exists_triMap_mixed (ne hab) hac.symm hbc.symm
    exact ⟨T, hT.trans (by ext; simp only [mem_insert, mem_singleton]; tauto)⟩
  · obtain ⟨T, hT⟩ := exists_triMap_mixed (ne hac) hab.symm hbc
    exact ⟨T, hT.trans (by ext; simp only [mem_insert, mem_singleton]; tauto)⟩
  · exact absurd hbc (hind v w)
  · obtain ⟨T, hT⟩ := exists_triMap_mixed (ne hbc) hab hac
    exact ⟨T, hT⟩
  · exact absurd hac (hind u w)
  · exact absurd hab (hind u v)
  · exact absurd hab (hind u v)
end PaperI.Split.ofEquiv
