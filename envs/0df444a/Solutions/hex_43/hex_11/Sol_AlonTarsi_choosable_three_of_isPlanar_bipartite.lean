-- Prove2me | solution 1 for AlonTarsi.choosable_three_of_isPlanar_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:43:54.254741+00:00
-- url     : https://prove2.me/submissions/d48c7444-5455-4934-8a61-b2d0bb3f0570

module
public import Mathlib
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Definitions.hex_b2.hex_ef.Def_AlonTarsiLib_GraphPolynomial
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Definitions.hex_0c.hex_4a.Def_AlonTarsiLib_AlonTarsi
public import Theorems.hex_76.hex_bc.Thm_AlonTarsi_alon_tarsi
public import Theorems.hex_38.hex_34.Thm_AlonTarsi_exists_orientation_card_le_two
public import Theorems.hex_2d.hex_b0.Thm_AlonTarsi_eulerianCount_one_eq_zero
public import Theorems.hex_34.hex_f9.Thm_AlonTarsi_card_le_two_mul_card_verts
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open AlonTarsi
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V]
namespace AlonTarsi
theorem _root_.solution [Finite V] {Color : Type*} (G : SimpleGraph V)
    (hP : LeanPool.K5MinorFreeChoosability.IsPlanar G) (hB : G.Colorable 2)
    (L : V → Finset Color) (hL : ∀ v, 3 ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c⟩ := hB
  let side : V → Bool := fun v => decide (c v = 0)
  have hside : ∀ u v, G.Adj u v → side u ≠ side v := by
    intro u v huv
    have hne := c.valid huv
    simp only [side]
    revert hne
    generalize c u = a
    generalize c v = b
    revert a b
    decide
  obtain ⟨D, hD, hout⟩ := exists_orientation_card_le_two G
    (card_le_two_mul_card_verts hP side hside)
  have hEO : eulerianCount D 0 ≠ eulerianCount D 1 := by
    rw [eulerianCount_one_eq_zero G D hD side hside]
    unfold eulerianCount
    refine Finset.card_ne_zero.2 ⟨∅, ?_⟩
    simp
  exact alon_tarsi G D hD hEO L fun v => by
    have h1 := hout v
    have h2 := hL v
    omega
end AlonTarsi
