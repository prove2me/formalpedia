-- Prove2me | Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:51:25.110494+00:00
-- url     : https://prove2.me/theorems/c5b838a1-969a-511b-8d22-6cc8bae6c77a
-- title:
--   Small Section Height Lower Bound
-- statement:
--   Definitions and structural lemmas for Small Section Height Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionHeightLowerBound.lean

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_c9.hex_06.Thm_GlobalTheory_IsArithVar_finite_residueField
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier
namespace GlobalTheory.SmallSecHeight
variable {k : Type} [CommRing k] {Z : Scheme.{0}} [IsIntegral Z] {q : Z ⟶ Sp k}
theorem isClosed_of_ne (hd : topologicalKrullDim Z = 1) {z : Z} (hz : z ≠ genericPoint Z) :
    IsClosed ({z} : Set Z) := by
  let C (w : Z) : IrreducibleCloseds Z := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  rcases Order.krullDim_le_one_iff.1 (show Order.krullDim (IrreducibleCloseds Z) ≤ 1 from hd.le) (C z) with h | h
  · rw [← closure_subset_iff_isClosed]
    intro w hw
    have h1 : C w ≤ C z := closure_minimal (singleton_subset_iff.2 hw) isClosed_closure
    have h2 : z ∈ closure ({w} : Set Z) := h h1 (subset_closure rfl)
    exact ((specializes_iff_mem_closure.2 h2).antisymm (specializes_iff_mem_closure.2 hw)).eq
  · exact absurd (IsGenericPoint.eq (eq_univ_of_univ_subset (@h
      ⟨univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩ (subset_univ _))) (genericPoint_spec Z)) hz
theorem eq_genericPoint (hZ : IsArithVar q 0) {z : Z} (h : CharZero (Z.residueField z)) :
    z = genericPoint Z := by
  by_contra hz
  have := hZ.finite_residueField (isClosed_of_ne hZ.dim_eq hz)
  exact not_finite (Z.residueField z)
def ptsEquiv (hZ : IsArithVar q 0) :
    (Σ σ : k →+* ℂ, CxPts q σ) ≃ (Z.residueField (genericPoint Z) →+* ℂ) := by
  refine (Equiv.ofBijective (fun y : Σ σ : k →+* ℂ, CxPts q σ => y.2.1) ⟨?_, fun y => ?_⟩).trans
    (Equiv.ofBijective (fun f : Z.residueField (genericPoint Z) →+* ℂ =>
      (Scheme.SpecToEquivOfField ℂ Z).symm ⟨_, CommRingCat.ofHom f⟩) ⟨fun f g h => ?_, fun y => ?_⟩).symm
  · rintro ⟨σ, y, hy⟩ ⟨σ', y', hy'⟩ (rfl : y = y')
    obtain rfl : σ = σ' := congrArg CommRingCat.Hom.hom (Spec.map_injective (hy.symm.trans hy'))
    rfl
  · exact ⟨⟨(Spec.preimage (y ≫ q)).hom, y, (Spec.map_preimage _).symm⟩, rfl⟩
  · exact congrArg CommRingCat.Hom.hom (eq_of_heq (Sigma.mk.inj ((Equiv.injective _) h)).2)
  · obtain ⟨⟨z, f⟩, rfl⟩ := (Scheme.SpecToEquivOfField ℂ Z).symm.surjective y
    obtain rfl := eq_genericPoint hZ f.hom.charZero
    exact ⟨f.hom, rfl⟩
end GlobalTheory.SmallSecHeight


