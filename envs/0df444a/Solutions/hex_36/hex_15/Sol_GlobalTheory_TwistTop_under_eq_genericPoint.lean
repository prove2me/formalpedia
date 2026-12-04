-- Prove2me | solution 1 for GlobalTheory.TwistTop.under_eq_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:18.654042+00:00
-- url     : https://prove2.me/submissions/116a0d4d-919e-4ded-8084-ae0e965e2194

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c9.hex_06.Thm_GlobalTheory_IsArithVar_finite_residueField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
variable [IsIntegral X] {r : L.B.ι → X.functionFieldˣ}
namespace GlobalTheory.TwistTop
theorem _root_.solution (hX : IsArithVar p 0) {σ : k →+* ℂ} (y : CxPts p σ) : under y = genericPoint X := by
  by_contra hne
  have hd : Order.krullDim (IrreducibleCloseds X) ≤ 1 := hX.dim_eq.le
  have hcl : IsClosed {under y} := by
    rcases Order.krullDim_le_one_iff.1 hd ⟨closure {under y}, isIrreducible_singleton.closure, isClosed_closure⟩
      with h | h
    · rw [← closure_subset_iff_isClosed]
      intro w hw
      have := @h ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
        (closure_minimal (singleton_subset_iff.2 hw) isClosed_closure)
      exact ((specializes_iff_mem_closure.2 (this (subset_closure rfl))).antisymm
        (specializes_iff_mem_closure.2 hw)).eq
    · exact absurd (IsGenericPoint.eq (eq_univ_of_univ_subset (@h
        ⟨univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ (subset_univ _))) (genericPoint_spec X)) hne
  have := hX.finite_residueField hcl
  have := (Scheme.descResidueField (Scheme.stalkClosedPointTo y.1)).hom.charZero
  exact not_finite (X.residueField (under y))
end GlobalTheory.TwistTop
