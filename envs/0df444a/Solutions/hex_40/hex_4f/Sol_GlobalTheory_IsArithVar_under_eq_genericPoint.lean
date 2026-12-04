-- Prove2me | solution 1 for GlobalTheory.IsArithVar.under_eq_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:14:16.444745+00:00
-- url     : https://prove2.me/submissions/95b4c5a4-f3c8-4a75-812c-865990d0033f

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_42.hex_36.Thm_GlobalTheory_CxPts_mem_ptsIn_basicOpen
import Theorems.hex_ae.hex_12.Thm_GlobalTheory_exists_isClosedImmersion_genericPoint
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory
namespace IsArithVar
theorem _root_.solution [IsIntegral X] (hX : IsArithVar p 0) (y : CxPts p σ) :
    under y = genericPoint X := by
  obtain ⟨Z, i, _, _, hi⟩ := exists_isClosedImmersion_genericPoint (under y)
  have hc : CharZero Γ(Z, ⊤) := charZero_of_inj_zero fun n hn => by_contra fun h0 => by
    have h₁ : ev p σ ⊤ (n : Γ(X, ⊤)) y ≠ 0 := by
      rw [ev_eq mem_ptsIn_top, map_natCast]
      exact Nat.cast_ne_zero.2 h0
    have h₂ : genericPoint Z ∈ i ⁻¹ᵁ X.basicOpen (n : Γ(X, ⊤)) := by
      have := mem_ptsIn.1 ((mem_ptsIn_basicOpen mem_ptsIn_top _).2 h₁)
      change i (genericPoint Z) ∈ X.basicOpen _
      rw [hi]
      exact this
    rw [Scheme.preimage_basicOpen_top, map_natCast, hn, Scheme.basicOpen_zero] at h₂
    exact h₂
  have hr : closure {under y} = Set.range i := by
    have h₁ := (genericPoint_spec Z).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq, hi] at h₁
    exact h₁
  rcases Order.krullDim_le_one_iff.1 (show Order.krullDim (IrreducibleCloseds X) ≤ 1 from hX.dim_eq.le)
    ⟨closure {under y}, isIrreducible_singleton.closure, isClosed_closure⟩ with h | h
  · obtain ⟨d, hd⟩ := hX.exists_dim_eq i
    have h0 : topologicalKrullDim Z ≤ 0 := Order.krullDim_nonpos_iff_forall_isMax.2 fun T T' _ z _ => by
      have := @h ⟨i '' T, T.isIrreducible.image i i.continuous.continuousOn,
        i.isClosedEmbedding.isClosedMap _ T.isClosed⟩ ((Set.image_subset_range _ _).trans hr.ge)
        (i z) (hr.ge ⟨z, rfl⟩)
      exact (i.isClosedEmbedding.injective.mem_set_image).1 this
    refine absurd (le_antisymm h0 ?_) (hX.dim_ne_zero i hc)
    rw [hd]
    exact Nat.cast_nonneg d
  · exact IsGenericPoint.eq (Set.eq_univ_of_univ_subset (@h
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ (Set.subset_univ _))) (genericPoint_spec X)
end IsArithVar
end GlobalTheory
