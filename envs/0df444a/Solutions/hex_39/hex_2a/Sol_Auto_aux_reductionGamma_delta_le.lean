-- Prove2me | solution 1 for Auto.aux_reductionGamma_delta_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:59.106447+00:00
-- url     : https://prove2.me/submissions/8a8b3074-be3e-4ea4-81aa-0c4053c39eb8

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_66.hex_87.Thm_Auto_aux_reductionSequenceDistance_self_eq_zero
public import Theorems.hex_d7.hex_be.Thm_Auto_aux_reductionGamma_scales_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    geometricDelta (aux_reductionGamma hn D h w b hb m) ≤ 1 + 2 * (1 + h) + m 0 + m 1 := by
  let γ := aux_reductionGamma hn D h w b hb m
  have hlast : sequencePairDistance (γ.scales (Fin.last 1)) = 0 := by
    change SequenceDistance (fun r => (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r))
      (fun r => (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) = 0
    exact aux_reductionSequenceDistance_self_eq_zero _
  have hfirst : sequencePairDistance (γ.scales (0 : Fin 2)) ≤
      ((2 * (1 + h) + m 0 + m 1 : ℕ) : WithTop ℕ) := by
    simpa [γ, aux_reductionGamma_scales_zero] using w.pair_distance b hb m
  have hfirstfinite : sequencePairDistance (γ.scales (0 : Fin 2)) < ⊤ :=
    lt_of_le_of_lt hfirst (WithTop.coe_lt_top _)
  have hfirstuntop :
      (sequencePairDistance (γ.scales (0 : Fin 2))).untop
        (ne_of_lt hfirstfinite) ≤ 2 * (1 + h) + m 0 + m 1 := by
    rw [← WithTop.coe_le_coe]
    simpa using hfirst
  have hlast' : sequencePairDistance (γ.scales (1 : Fin 2)) = 0 := by
    change sequencePairDistance (γ.scales (Fin.last 1)) = 0
    exact hlast
  have hfirstuntop' :
      (sequencePairDistance (γ.scales (0 : Fin 2))).untop
        (ne_of_lt (γ.finite_distance (0 : Fin 2))) ≤ 2 * (1 + h) + m 0 + m 1 := by
    simpa only using hfirstuntop
  have hzero :
      (sequencePairDistance (γ.scales (1 : Fin 2))).untop
        (ne_of_lt (γ.finite_distance (1 : Fin 2))) = 0 := by
    simp [hlast']
  change geometricDelta γ ≤ _
  unfold geometricDelta
  change 1 + ∑ i : Fin 2,
      (sequencePairDistance (γ.scales i)).untop (ne_of_lt (γ.finite_distance i)) ≤ _
  rw [Fin.sum_univ_two, hzero]
  omega
end Auto
