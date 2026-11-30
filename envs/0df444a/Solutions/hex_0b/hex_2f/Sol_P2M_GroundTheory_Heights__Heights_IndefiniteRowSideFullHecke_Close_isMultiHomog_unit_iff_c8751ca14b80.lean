-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isMultiHomog_unit_iff_c8751ca14b80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:28.479262+00:00
-- url     : https://prove2.me/submissions/56f8c3fe-bdb1-44bc-b5ce-5c3599a15b89

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {R : Type*} [CommRing R] {ι : Unit → Type*} [∀ k, Fintype (ι k)]
    (f : MvPolynomial (Σ k, ι k) R) (N : ℕ) :
    IsMultiHomog (R := R) (ι := ι) f (fun _ ↦ N) ↔ f.IsHomogeneous N := by
  have hdeg : ∀ m : (Σ k, ι k) →₀ ℕ, ∑ i, m ⟨(), i⟩ = Finsupp.weight 1 m := by
    intro m
    have h1 : m.degree = Finsupp.weight 1 m := by
      rw [Finsupp.degree_eq_weight_one]
      rfl
    rw [← h1, Finsupp.degree_eq_sum, Fintype.sum_sigma]
    exact (Fintype.sum_unique (fun u : Unit ↦ ∑ y : ι u, m ⟨u, y⟩)).symm
  simp only [IsMultiHomog, IsHomogeneous, IsWeightedHomogeneous, mem_support_iff]
  constructor
  · intro h d hd
    rw [← hdeg]
    exact h d hd ()
  · intro h m hm k
    cases k
    rw [hdeg]
    exact h hm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
