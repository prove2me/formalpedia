-- Prove2me | solution 1 for CompanionTheory.LimBd.SchurHpk.schur_inequiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:14:05.603127+00:00
-- url     : https://prove2.me/submissions/e5b57d3d-0100-4187-820d-8b47db20cc49

import Definitions.hex_ea.hex_5e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurOrthogonality
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Theorems.hex_93.hex_c4.Thm_CompanionTheory_LimBd_SchurHpk_exists_iota_eq
import Theorems.hex_f6.hex_f4.Thm_CompanionTheory_LimBd_SchurHpk_iota_measEmb
import Theorems.hex_19.hex_e5.Thm_CompanionTheory_LimBd_SchurHpk_exists_map_iota
import Theorems.hex_f4.hex_71.Thm_CompanionTheory_LimBd_SchurHpk_toURep_irred
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_d4.hex_ea.Thm_CompanionTheory_LimBd_SchurHpk_isIrredOn_of_ds
import Theorems.hex_1f.hex_a2.Thm_CompanionTheory_LimBd_SchurHpk_memLp_of_ds
import Theorems.hex_9f.hex_4f.Thm_CompanionTheory_LimBd_URep_pairing_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.SchurHpk
open MeasureTheory Matrix Topology PI.UpqRep CompanionTheory.LimBd.URep
open scoped InnerProductSpace ENNReal
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace CompanionTheory.LimBd.SchurHpk
theorem _root_.solution {k r : ℕ} {ε ε' : Fin (2 * r + k + 1) → Bool} {lam lam' : Fin (2 * r + k + 1) → ℝ}
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
    {σ' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H' →L[ℂ] H')}
    (hds : IsDSHpk k r ε lam σ) (hds' : IsDSHpk k r ε' lam' σ')
    (hne : ¬ ∃ U : H ≃ₗᵢ[ℂ] H', ∀ g ∈ UH (Hpk k r), ∀ v, U (σ g v) = σ' g (U v))
    {μG : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hμ : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) μG) (v w : H) (v' w' : H') :
    Integrable (fun x : Formalism.QuantumDeterminants.Mt k r => ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ' (Matrix.of x) v'⟫_ℂ) μG ∧
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ' (Matrix.of x) v'⟫_ℂ ∂μG = 0 := by
  have hU := isURepOn_of_ds hds
  have hI := isIrredOn_of_ds hds
  have hL := memLp_of_ds hds hμ
  have hU' := isURepOn_of_ds hds'
  have hI' := isIrredOn_of_ds hds'
  have hL' := memLp_of_ds hds' hμ
  obtain ⟨-, -, -, hnt', -⟩ := hds'
  obtain ⟨P, ⟨hP, -⟩, -, hnt, -⟩ := hds
  obtain ⟨c, hc0, hcT, e⟩ := exists_map_iota hP hμ
  have : (c • muG ε).IsHaarMeasure := Measure.IsHaarMeasure.smul _ hc0 hcT
  have hsq : SqInt (c • muG ε) (toURep hP σ hU) := fun v w => by
    have := hL v w
    rw [e, (iota_measEmb hP).memLp_map_measure_iff] at this
    exact this
  have hsq' : SqInt (c • muG ε) (toURep hP σ' hU') := fun v w => by
    have := hL' v w
    rw [e, (iota_measEmb hP).memLp_map_measure_iff] at this
    exact this
  refine ⟨(hL v w).integrable_mul (hL' v' w').star, ?_⟩
  rw [e, (iota_measEmb hP).integral_map]
  refine pairing_eq_zero (toURep_irred hP σ hU hI) (toURep_irred hP σ' hU' hI') hsq hsq' ?_ v w v' w'
  rintro ⟨E⟩
  refine hne ⟨E.toLinearIsometryEquiv, fun x hx u => ?_⟩
  obtain ⟨g, rfl⟩ := exists_iota_eq hP hx
  exact E.map_apply' g u
end CompanionTheory.LimBd.SchurHpk
