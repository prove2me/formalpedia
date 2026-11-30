-- Prove2me | solution 1 for P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:12.948175+00:00
-- url     : https://prove2.me/submissions/dd35bfde-128b-45e2-bbe0-fd4f958d0b83

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂
namespace LateralTheory.E.EmbedNonDeg₂
theorem _root_.solution {A K : Type} [CommRing A] [Field K] [Algebra A K] {Z : Scheme.{0}} {U W : Z.Opens}
    (hU : IsAffineOpen U) (s : Γ(Z, U)) (hW : Z.basicOpen s = W) (hle : W ≤ U)
    (φU : Γ(Z, U) →+* K) (φW : Γ(Z, W) →+* K)
    (hres : ∀ x, φW (Z.presheaf.map (homOfLE hle).op x) = φU x) (B : Subalgebra A K)
    (hB : ∀ k, k ∈ B ↔ ∃ x, φU x = k) (hs : φU s ≠ 0) (hinv : (φU s)⁻¹ ∈ φW.range) :
    φW.range = (AdjoinInv B (φU s)).toSubring := by
  subst hW
  have := hU.isLocalization_basicOpen s
  ext k; constructor
  · intro hk0
    obtain ⟨z, rfl⟩ := hk0
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, e1⟩ := IsLocalization.surj (Submonoid.powers s) z
    have e2 := congrArg φW e1
    rw [map_mul] at e2
    change φW z * φW (Z.presheaf.map (homOfLE hle).op (s ^ n)) = φW (Z.presheaf.map (homOfLE hle).op x) at e2
    rw [hres, hres, map_pow] at e2
    have e3 : φW z = φU x * ((φU s)⁻¹) ^ n := by
      rw [← e2, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
    change φW z ∈ AdjoinInv B (φU s)
    rw [e3]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.subset_adjoin (Or.inl ((hB _).mpr ⟨x, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr rfl)
  · intro hk
    have hBW : ∀ k ∈ B, k ∈ φW.rangeS := by
      intro k hk; obtain ⟨x, rfl⟩ := (hB k).mp hk
      exact ⟨_, hres x⟩
    let R : Subalgebra A K :=
      { toSubsemiring := φW.rangeS, algebraMap_mem' := fun a => hBW _ (B.algebraMap_mem a) }
    have hle' : AdjoinInv B (φU s) ≤ R := by
      rw [AdjoinInv, Algebra.adjoin_le_iff]
      rintro k (hk | hk)
      · exact hBW k hk
      · rw [Set.mem_singleton_iff.mp hk]; obtain ⟨y, hy⟩ := hinv; exact ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hle' hk
    exact ⟨y, hy⟩
end LateralTheory.E.EmbedNonDeg₂
