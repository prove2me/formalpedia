-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.ord_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:51.917488+00:00
-- url     : https://prove2.me/submissions/62c2ccef-5bf9-4b75-b64a-e620cc6483a3

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_Discrepancy_DivOver_ord_inv
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_FieldPair_Place_ord_inv
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_FieldPair_Place_ord_nonneg_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Place
variable {k K : Type} [Field k] [Field K] {c : k →+* K}
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution (E : Place c) {f : K} (hf : f ≠ 0) :
    E.ord f = 0 ↔ f ∈ E.ring ∧ f⁻¹ ∈ E.ring := by
  rw [← E.ord_nonneg_iff hf, ← E.ord_nonneg_iff (inv_ne_zero hf), E.ord_inv]
  omega
end GlobalTheory.FieldPair.Place
