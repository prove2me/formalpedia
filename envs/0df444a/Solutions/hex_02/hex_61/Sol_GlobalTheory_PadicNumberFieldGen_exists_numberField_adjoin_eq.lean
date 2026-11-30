-- Prove2me | solution 1 for GlobalTheory.PadicNumberFieldGen.exists_numberField_adjoin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:10:34.493007+00:00
-- url     : https://prove2.me/submissions/caabf118-3087-4dc5-9b3e-f866be9a7d61

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_86.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumberFieldAdjoinEq
import Theorems.hex_3b.hex_93.Thm_GlobalTheory_PadicNumberFieldGen_exists_rat_root_mem_adjoin
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicNumberFieldGen
open Polynomial IntermediateField
namespace GlobalTheory.PadicNumberFieldGen
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] K → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (c : F →+* PadicAlgCl l), IntermediateField.adjoin ℚ_[l] (Set.range c) = K := by
  intro l _ K hK
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[l] K
  have hKα : K = ℚ_[l]⟮(α : PadicAlgCl l)⟯ := by
    rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  obtain ⟨β, g, gmon, gdeg, hgβ, hαβ⟩ := exists_rat_root_mem_adjoin l (α : PadicAlgCl l)
  have hβQ : IsIntegral ℚ β := ⟨g, gmon, hgβ⟩
  haveI : FiniteDimensional ℚ ℚ⟮β⟯ := IntermediateField.adjoin.finiteDimensional hβQ
  haveI : NumberField ℚ⟮β⟯ := ⟨⟩
  refine ⟨ℚ⟮β⟯, inferInstance, inferInstance, (ℚ⟮β⟯).val.toRingHom, ?_⟩
  have hrange : Set.range (ℚ⟮β⟯).val.toRingHom = (ℚ⟮β⟯ : Set (PadicAlgCl l)) := by
    ext x; simp
  rw [hrange]
  have hint : ∀ z : PadicAlgCl l, IsIntegral ℚ_[l] z := fun z =>
    (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have h1 : IntermediateField.adjoin ℚ_[l] (ℚ⟮β⟯ : Set (PadicAlgCl l)) = ℚ_[l]⟮β⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hle : ℚ⟮β⟯ ≤ (ℚ_[l]⟮β⟯).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.mem_adjoin_simple_self ℚ_[l] β
      exact hle hx
    · apply IntermediateField.adjoin.mono
      rw [Set.singleton_subset_iff]
      exact IntermediateField.mem_adjoin_simple_self ℚ β
  rw [h1, hKα]
  symm
  haveI : FiniteDimensional ℚ_[l] ℚ_[l]⟮β⟯ := IntermediateField.adjoin.finiteDimensional (hint β)
  refine IntermediateField.eq_of_le_of_finrank_le
    (IntermediateField.adjoin_simple_le_iff.2 hαβ) ?_
  rw [IntermediateField.adjoin.finrank (hint β), IntermediateField.adjoin.finrank (hint _), ← gdeg]
  have hg0 : g.map (algebraMap ℚ ℚ_[l]) ≠ 0 := (gmon.map _).ne_zero
  have hdvd : minpoly ℚ_[l] β ∣ g.map (algebraMap ℚ ℚ_[l]) :=
    minpoly.dvd _ _ (by rw [Polynomial.aeval_map_algebraMap]; exact hgβ)
  calc (minpoly ℚ_[l] β).natDegree ≤ (g.map (algebraMap ℚ ℚ_[l])).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hg0
    _ = g.natDegree := g.natDegree_map _
end GlobalTheory.PadicNumberFieldGen
