-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_character_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:15.570371+00:00
-- url     : https://prove2.me/submissions/cd911b9a-d9b8-4099-9176-d25decc2ce52

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_95.hex_3d.Thm_GroundTheory_Automorphic_SchurOrthogonality_mem_smoothVectors_dual_of_finiteDimensional
import Theorems.hex_07.hex_e6.Thm_GroundTheory_Automorphic_SchurOrthogonality_finiteDimensional_of_compactSpace
import Theorems.hex_d9.hex_d4.Thm_GroundTheory_Automorphic_SchurOrthogonality_isAdmissible_of_finiteDimensional
import Theorems.hex_8a.hex_34.Thm_GroundTheory_Automorphic_SchurOrthogonality_isSquareIntegrable_of_compactSpace
import Theorems.hex_69.hex_0a.Thm_GroundTheory_Automorphic_SchurOrthogonality_character_eq_sum
import Theorems.hex_7d.hex_9c.Thm_GroundTheory_Automorphic_SchurOrthogonality_character_eq_of_equiv
import Theorems.hex_8f.hex_72.Thm_GroundTheory_Automorphic_SchurOrthogonality_formalDegree_eq
import Theorems.hex_d3.hex_bc.Thm_GroundTheory_Automorphic_SchurOrthogonality_integrable_coeffProd
import Theorems.hex_5a.hex_91.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_eq_formalDegree
import Theorems.hex_a5.hex_1f.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_eq_zero_of_isEmpty_equiv
import Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_ea.hex_6f.Thm_GroundTheory_Automorphic_SchurOrthogonality_sameCentralCharacter_self
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] [CompactSpace (G ⧸ Z)]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
open Classical
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπs : IsSmooth π) (hσs : IsSmooth σ) [π.IsIrreducible]
    [σ.IsIrreducible] (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v)
    (hc : SameCentralCharacter Z π σ) :
    ∫ q : G ⧸ Z, character π q.out * character σ q.out⁻¹ ∂ν =
      if Nonempty (π.Equiv σ) then (ν.real univ : ℂ) else 0 := by
  have := isInvInvariant_of_isMulRightInvariant Z ν
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have h1σ : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w, σ z w = c • w := by
    intro z hz
    obtain ⟨c, hcπ, hcσ⟩ := hc z hz
    obtain ⟨c', hc'1, hc'⟩ := h1 z hz
    have : c = c' := by
      have h := (hcπ v₀).symm.trans (hc' v₀)
      have h2 : (c - c') • v₀ = 0 := by rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 hv₀
    exact ⟨c, this ▸ hc'1, hcσ⟩
  have : FiniteDimensional ℂ V := finiteDimensional_of_compactSpace hπs fun z hz => by
    obtain ⟨c, -, hc⟩ := h1 z hz
    exact ⟨c, hc⟩
  have : FiniteDimensional ℂ W := finiteDimensional_of_compactSpace hσs fun z hz => by
    obtain ⟨c, -, hc⟩ := h1σ z hz
    exact ⟨c, hc⟩
  have hπ : IsAdmissible π := isAdmissible_of_finiteDimensional hπs
  have hσ : IsAdmissible σ := isAdmissible_of_finiteDimensional hσs
  have hπ2 : IsSquareIntegrable Z ν π := isSquareIntegrable_of_compactSpace hπs h1
  have hσ2 : IsSquareIntegrable Z ν σ := isSquareIntegrable_of_compactSpace hσs h1σ
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  let c : Fin (Module.finrank ℂ V) → smoothVectors (Representation.dual π) := fun j =>
    ⟨b.coord j, mem_smoothVectors_dual_of_finiteDimensional hπs _⟩
  let c' : Fin (Module.finrank ℂ W) → smoothVectors (Representation.dual σ) := fun j =>
    ⟨b'.coord j, mem_smoothVectors_dual_of_finiteDimensional hσs _⟩
  split_ifs with hiso
  · obtain ⟨E⟩ := hiso
    have hself : ∫ q : G ⧸ Z, character π q.out * character π q.out⁻¹ ∂ν = ν.real univ := by
      have hexp : ∀ q : G ⧸ Z, character π q.out * character π q.out⁻¹ =
          ∑ i, ∑ j, coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out := by
        intro q
        rw [character_eq_sum π b, character_eq_sum π b, Finset.sum_mul_sum]
        rfl
      have hI : ∀ i j, Integrable
          (fun q : G ⧸ Z => coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out) ν :=
        fun i j => integrable_coeffProd hπ2 hπ2 (sameCentralCharacter_self hπ2) hπs hπs (b i) (c i)
          (b j) (c j)
      have hsplit : ∀ i, ∫ q : G ⧸ Z, ∑ j, coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out ∂ν
          = ∑ j, ∫ q : G ⧸ Z, coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out ∂ν :=
        fun i => integral_finsetSum _ fun j _ => hI i j
      simp only [hexp]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
      have hij : ∀ i j, ∫ q : G ⧸ Z, coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out ∂ν =
          (formalDegree ν π : ℂ)⁻¹ * (if i = j then 1 else 0) := by
        intro i j
        have := integral_eq_formalDegree hπ hπ2 (b i) (c i) (b j) (c j)
        simp only [c, Basis.coord_apply, Basis.repr_self] at this
        rw [show (∫ q : G ⧸ Z, coeffProd π π (b i) (b.coord i) (b j) (b.coord j) q.out ∂ν) =
          ∫ q : G ⧸ Z, (b.coord i) (π q.out (b i)) * (b.coord j) (π q.out⁻¹ (b j)) ∂ν from rfl]
        simp only [Basis.coord_apply]
        rw [this]
        congr 1
        by_cases h : i = j
        · subst h
          simp
        · simp [h, Ne.symm h]
      simp only [hsplit, hij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [formalDegree_eq (ν := ν) hπs h1]
      have hvol : 0 < ν.real univ := by
        exact ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne'
          (measure_ne_top ν univ)
      have hn : (Module.finrank ℂ V : ℂ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos_iff_exists_ne_zero.2 ⟨v₀, hv₀⟩).ne'
      push_cast
      field_simp
    simpa only [character_eq_of_equiv E] using hself
  · have hne : IsEmpty (π.Equiv σ) := not_nonempty_iff.1 hiso
    have hexp : ∀ q : G ⧸ Z, character π q.out * character σ q.out⁻¹ =
        ∑ i, ∑ j, coeffProd π σ (b i) (b.coord i) (b' j) (b'.coord j) q.out := by
      intro q
      rw [character_eq_sum π b, character_eq_sum σ b', Finset.sum_mul_sum]
      rfl
    have hI : ∀ i j, Integrable
        (fun q : G ⧸ Z => coeffProd π σ (b i) (b.coord i) (b' j) (b'.coord j) q.out) ν :=
      fun i j => integrable_coeffProd hπ2 hσ2 hc hπs hσs (b i) (c i) (b' j) (c' j)
    simp only [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hI i j]
    exact Finset.sum_eq_zero fun j _ =>
      integral_eq_zero_of_isEmpty_equiv hπ hσ hπ2 hσ2 hc hne (b i) (c i) (b' j) (c' j)
end GroundTheory.Automorphic.SchurOrthogonality
