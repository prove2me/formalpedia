-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_eq_of_isMaximal_int_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:08:57.949482+00:00
-- url     : https://prove2.me/submissions/02e9d578-9073-4442-ac61-324261a60505

import Definitions.hex_78.hex_5b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAC
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_ac.hex_1c.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_IsCMOfIsRegularLocalRing
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Theorems.hex_6e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_of_intCast_eq_zero
import Theorems.hex_79.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_ringKrullDim_of_forall
import Theorems.hex_73.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_finiteRingKrullDim_mvPolynomialInt_quot
import Theorems.hex_ea.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_finiteRingKrullDim_quot
import Theorems.hex_b6.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_specialFibre_dim_ge
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_add_height_map_le
import Theorems.hex_87.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_gt_of_comap_int_eq_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution {σ : Type*} [Finite σ]
    (P : Ideal (MvPolynomial σ ℤ)) [P.IsPrime] (hP : P.comap MvPolynomial.C = ⊥)
    (M : Ideal (MvPolynomial σ ℤ ⧸ P)) (hM : M.IsMaximal) :
    (M.height : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ ℤ ⧸ P) := by
  set A := MvPolynomial σ ℤ ⧸ P
  have := finiteRingKrullDim_mvPolynomialInt_quot P
  have hAft : Algebra.FiniteType ℤ A := (inferInstance : Algebra.FiniteType ℤ (MvPolynomial σ ℤ)).of_surjective
    (Ideal.Quotient.mkₐ ℤ P) (Ideal.Quotient.mkₐ_surjective ℤ P)
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top) ?_

  have hcast : ∀ n : ℤ, ((n : ℤ) : A) = Ideal.Quotient.mk P (MvPolynomial.C n) := fun n => by
    rw [← map_intCast (Ideal.Quotient.mk P), ← map_intCast (MvPolynomial.C : ℤ →+* _), Int.cast_id]
  set Mz := M.comap (Int.castRingHom A)
  have hMz : Mz ≠ ⊥ := by
    intro h0
    have hb : M.comap ((Ideal.Quotient.mk P).comp MvPolynomial.C) = ⊥ := by
      rw [← h0]
      congr 1
    obtain ⟨q', hq', hlt⟩ := exists_gt_of_comap_int_eq_bot (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective M hM.isPrime hb
    exact hlt.ne (hM.eq_of_le hq'.ne_top hlt.le)
  obtain ⟨ℓ, hℓMz, hℓ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (Ideal.comap_isPrime _ _) hMz
  have hℓM : ((ℓ : ℤ) : A) ∈ M := hℓMz
  obtain ⟨q, hq, hqM⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {((ℓ : ℤ) : A)}) (J := M)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓM))
  have hqp : q.IsPrime := hq.1.1
  have hℓq : ((ℓ : ℤ) : A) ∈ q := hq.1.2 (Ideal.subset_span rfl)
  have hℓ0 : ((ℓ : ℤ) : A) ≠ 0 := by
    intro h
    rw [hcast, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hP, Ideal.mem_bot] at h
    exact hℓ.ne_zero h
  have hq0 : q ≠ ⊥ := fun h => hℓ0 (by rw [h, Ideal.mem_bot] at hℓq; exact hℓq)
  have hqh : 1 ≤ q.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]; exact hq0
  have := finiteRingKrullDim_quot q
  have : @Algebra.FiniteType ℤ (A ⧸ q) _ _ (Ring.toIntAlgebra _) := by
    convert hAft.of_surjective (Ideal.Quotient.mkₐ ℤ q) (Ideal.Quotient.mkₐ_surjective ℤ q)
    exact Subsingleton.elim _ _
  have hEq : ∀ M N : Ideal (A ⧸ q), M.IsMaximal → N.IsMaximal → M.height = N.height :=
    height_eq_of_isMaximal_of_intCast_eq_zero (B := A ⧸ q) ℓ hℓ.ne_zero (by
      rw [← map_intCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem]; exact hℓq)
  have hMb : (M.map (Ideal.Quotient.mk q)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hqM)
  have h1 := height_add_height_map_le (q := q) (M := M) hqM
  have h2 := height_eq_ringKrullDim_of_forall hEq _ hMb
  have h3 := specialFibre_dim_ge P hP ℓ hℓ q hq
  calc ringKrullDim A ≤ ringKrullDim (A ⧸ q) + 1 := h3
    _ = ((M.map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) + ((1 : ℕ∞) : WithBot ℕ∞) := by
        rw [h2]; rfl
    _ ≤ ((M.map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) + (q.height : WithBot ℕ∞) :=
        add_le_add le_rfl (WithBot.coe_le_coe.mpr hqh)
    _ = ((q.height + (M.map (Ideal.Quotient.mk q)).height : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add, add_comm]
    _ ≤ M.height := WithBot.coe_le_coe.mpr h1
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
