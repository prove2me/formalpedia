-- Prove2me | solution 1 for Erdos274.cardinalMk_subgroup_eq_of_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:46.10171+00:00
-- url     : https://prove2.me/submissions/689ea584-12b8-41f7-9738-651f63409adf

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G]
namespace Erdos274
theorem _root_.solution [Infinite G] (H : Subgroup G)
    (hH : H.FiniteIndex) : #H = #G := by
  let : H.FiniteIndex := hH
  have hH_not_finite : ¬Finite H := by
    intro hfinite
    let : Finite H := hfinite
    have : Finite G :=
      (H.finite_iff_finite_and_finiteIndex).mpr ⟨inferInstance, inferInstance⟩
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite G) inferInstance
  let : Infinite H := not_finite_iff_infinite.mp hH_not_finite
  let : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hquot_le : #(G ⧸ H) ≤ #H :=
    (Cardinal.lt_aleph0_of_finite (G ⧸ H)).le.trans (Cardinal.aleph0_le_mk H)
  have hmul : #(G ⧸ H) * #H = #H :=
    Cardinal.mul_eq_right (Cardinal.aleph0_le_mk H) hquot_le
      (Cardinal.mk_ne_zero (G ⧸ H))
  calc
    #H = #(G ⧸ H) * #H := hmul.symm
    _ = #((G ⧸ H) × H) := by simp
    _ = #G := Subgroup.groupEquivQuotientProdSubgroup.cardinal_eq.symm
end Erdos274
