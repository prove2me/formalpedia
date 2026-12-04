-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.exists_place_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:49:43.600019+00:00
-- url     : https://prove2.me/submissions/d8ebc559-92c7-4874-acee-1257b5084fd9

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_27.hex_cc.Thm_GlobalTheory_Discrepancy_DivOver_exists_isAt_of_coheight_eq_one
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_cd.hex_e4.Thm_GlobalTheory_FieldPair_isLocModel_locRing_and_exists_trBasis
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution :
    Nonempty (Place (Cartier.constFn (spMap (algebraMap k (Polynomial (Polynomial k)))))) ∧
    ∃ x : Fin 2 → (Sp (Polynomial (Polynomial k))).functionField,
      TrBasis (Cartier.constFn (spMap (algebraMap k (Polynomial (Polynomial k))))) x := by
  let z : Sp (Polynomial (Polynomial k)) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  have hz : Order.coheight z = 1 := by
    rw [← idealHeight_eq_coheight]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (R := Polynomial (Polynomial k))
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) Polynomial.prime_X.not_unit
  haveI : Algebra.FiniteType k (Polynomial (Polynomial k)) :=
    .trans (S := Polynomial k) inferInstance inferInstance
  haveI : LocallyOfFiniteType (spMap (algebraMap k (Polynomial (Polynomial k)))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hn : topologicalKrullDim (Sp (Polynomial (Polynomial k))) = (2 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (Polynomial (Polynomial k))) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    norm_num
  obtain ⟨E, -⟩ := DivOver.exists_isAt_of_coheight_eq_one
    (p := spMap (algebraMap k (Polynomial (Polynomial k)))) hz
  exact ⟨⟨placeEquiv _ E⟩, (isLocModel_locRing_and_exists_trBasis _ _ 2 z hn).2⟩
end GlobalTheory.FieldPair.Model
