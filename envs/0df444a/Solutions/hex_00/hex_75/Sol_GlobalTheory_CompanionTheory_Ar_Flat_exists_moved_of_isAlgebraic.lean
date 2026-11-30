-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_moved_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:02.481585+00:00
-- url     : https://prove2.me/submissions/f087a305-90c3-439e-9819-920cf82a929e

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
import Theorems.hex_e6.hex_54.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_B3_iop_extEmb_8be2a7dde6db4d72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (F : IntermediateField ℚ ℂ)
    (hF : Cardinal.mk F ≤ Cardinal.aleph0) (c : ℂ) (hc : IsAlgebraic F c) (hcF : c ∉ F) :
    ∃ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) ∧ g c ≠ c := by
  have hi : IsIntegral F c := hc.isIntegral
  have hsep : (minpoly F c).Separable := (minpoly.irreducible hi).separable
  have hsplit : ((minpoly F c).map (algebraMap F ℂ)).Splits := IsAlgClosed.splits _
  have hdeg : (minpoly F c).natDegree ≠ 1 := by
    intro h1
    have : (minpoly F c).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hi), h1]; rfl
    obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one F c this
    exact hcF a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep hsplit
  have hmem : c ∈ (minpoly F c).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F c⟩
  obtain ⟨⟨c', hc'⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [hcard]; omega) (⟨c, hmem⟩ : (minpoly F c).rootSet ℂ)
  have hne' : c' ≠ c := fun h => hne (Subtype.ext h)
  have hroot : c' ∈ (minpoly F c).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    exact (Polynomial.mem_rootSet.1 hc')
  let g0 : F⟮c⟯ →ₐ[F] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv F hi).symm ⟨c', hroot⟩
  have hg0 : g0 (IntermediateField.AdjoinSimple.gen F c) = c' :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hi ⟨c', hroot⟩
  have hfin : FiniteDimensional F F⟮c⟯ := IntermediateField.adjoin.finiteDimensional hi
  have hE : Cardinal.mk F⟮c⟯ ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max F F⟮c⟯).trans (max_le hF le_rfl)
  obtain ⟨σ, hσ⟩ := ReciprocityTheory.ChartRestriction.B3.iop_extEmb (algebraMap F⟮c⟯ ℂ) g0.toRingHom hE
    (by simp [Cardinal.mk_complex, Cardinal.aleph0_lt_continuum]) rfl
  refine ⟨σ, fun a ha => ?_, fun h => ?_⟩
  · have := hσ (algebraMap F F⟮c⟯ ⟨a, ha⟩)
    have h2 : g0.toRingHom (algebraMap F F⟮c⟯ ⟨a, ha⟩) = a := by
      simpa using g0.commutes ⟨a, ha⟩
    rw [h2] at this
    simpa using this
  · have := hσ (IntermediateField.AdjoinSimple.gen F c)
    have h2 : algebraMap F⟮c⟯ ℂ (IntermediateField.AdjoinSimple.gen F c) = c := rfl
    rw [h2, h] at this
    exact hne' (hg0.symm.trans this.symm)
end GlobalTheory.CompanionTheory.Ar.Flat
