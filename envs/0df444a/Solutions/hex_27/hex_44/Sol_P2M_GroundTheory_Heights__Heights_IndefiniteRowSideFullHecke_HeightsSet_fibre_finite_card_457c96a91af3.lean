-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_fibre_finite_card_457c96a91af3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:34.338278+00:00
-- url     : https://prove2.me/submissions/427efc5c-69c0-442c-9fac-6a639618ca4f

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
import Theorems.hex_77.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_segre_eq_smul_of_eqvGen_394b66583480

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {e : ℕ}
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
theorem _root_.solution (P : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (y : Fin e → ℂ) (hP : 0 < degC P) :
    (fibre P Ψ y).Finite ∧ Nat.card (fibre P Ψ y) ≤ degC P := by
  classical
  set r := fun z z' : mcPts P ↦ ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧
    (z' : (Σ k, ι k) → ℂ) = fun p ↦ c p.1 * (z : (Σ k, ι k) → ℂ) p with hr
  have hQ : Finite (Quot r) := (Nat.card_pos_iff.mp hP).2
  let F : fibre P Ψ y → Quot r := fun w ↦ Quot.mk r ⟨w.2.choose, w.2.choose_spec.1⟩
  have hF : Function.Injective F := by
    intro w w' hww
    obtain ⟨t, ht, hseg⟩ := segre_eq_smul_of_eqvGen (Quot.eqvGen_exact hww)
    have h1 := w.2.choose_spec.2
    have h2 := w'.2.choose_spec.2
    simp only at hseg
    rw [h1.1, h2.1] at hseg
    have hΨ : Ψ (w' : ((k : K) → ι k) → ℂ) = t • Ψ (w : ((k : K) → ι k) → ℂ) := by
      rw [hseg, map_smul]
    rw [h1.2, h2.2] at hΨ
    have h0 := congrFun hΨ 0
    simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    rw [← h0, one_smul] at hseg
    exact Subtype.ext hseg.symm
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective F hF),
    Nat.card_le_card_of_injective F hF⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
