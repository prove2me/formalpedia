-- Prove2me | Definitions.hex_cd.hex_0d.Def_MarkovScatteringJoint_NativeSupport_20
-- name    : MarkovScatteringJoint_NativeSupport_20
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T05:18:05.95683+00:00
-- url     : https://prove2.me/theorems/cd0d103b-7f77-537a-8ffc-79b503baa862
-- title:
--   Native electron–photon support from ParticlePhotonPole
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticlePhotonPole.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticlePhotonPole.lean

import Definitions.hex_81.hex_13.Def_MarkovScatteringJoint_NativeSupport_17
import Definitions.hex_97.hex_0f.Def_MarkovScatteringJoint_NativeSupport_14
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Slope

section

/-! A positive representation of the free transverse Maxwell two-point function. -/

open Filter
open scoped Topology

namespace MarkovScattering.ParticlePhoton

noncomputable section

/-- The decaying temporal Maxwell mode with spatial lattice frequency `ν`. -/
def maxwellRho (δ ν : ℝ) : ℝ := Real.exp (-2 * Real.arsinh (δ*ν/2))

theorem maxwellRho_pos (δ ν : ℝ) : 0 < maxwellRho δ ν :=
  Real.exp_pos _

theorem maxwellRho_lt_one {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) :
    maxwellRho δ ν < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have hp : 0 < Real.arsinh (δ*ν/2) := Real.arsinh_pos_iff.mpr (by positivity)
  linarith

theorem maxwellRho_recurrence (δ ν : ℝ) :
    maxwellRho δ ν + (maxwellRho δ ν)⁻¹ = 2 + δ^2 * ν^2 := by
  let x := δ*ν/2
  have hn : -2 * Real.arsinh x = -(2 * Real.arsinh x) := by ring
  change Real.exp (-2 * Real.arsinh x) + (Real.exp (-2 * Real.arsinh x))⁻¹ = _
  rw [hn, Real.exp_neg, inv_inv]
  rw [show (Real.exp (2 * Real.arsinh x))⁻¹ + Real.exp (2 * Real.arsinh x) =
      2 * Real.cosh (2 * Real.arsinh x) by rw [Real.cosh_eq, Real.exp_neg]; ring]
  rw [Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh, Real.sq_sqrt (by positivity)]
  dsimp [x]
  ring

/-- At nonzero spatial frequency, both positive transverse coordinates
carry precisely the decaying Maxwell pole, with no off-diagonal correlation. -/
theorem maxwell_two_point (δ ν : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (n : ℕ) (i j : Fin 2) :
    let ρ := maxwellRho δ ν
    (∀ s t, 0 < transverseKernel ρ s t) ∧
    (∀ s, ∑ t, transverseKernel ρ s t = 1) ∧
    ((1/4 : ℝ) * (∑ s, transverseCoordinate i s *
      transverseEvolution ρ n (transverseCoordinate j) s) =
        if i=j then ρ^n else 0) := by
  exact ⟨(transverseKernel_stochastic _ (maxwellRho_pos δ ν).le
    (maxwellRho_lt_one hδ hν)).1, (transverseKernel_stochastic _
    (maxwellRho_pos δ ν).le (maxwellRho_lt_one hδ hν)).2,
    transverse_correlation _ n i j⟩

/-- The gap of the normalized two-point sequence, in physical time units. -/
def maxwellEnergy (δ ν : ℝ) : ℝ := -Real.log (maxwellRho δ ν) / δ

theorem maxwellEnergy_eq (δ ν : ℝ) :
    maxwellEnergy δ ν = (2 * Real.arsinh (δ*ν/2)) / δ := by
  unfold maxwellEnergy maxwellRho
  rw [Real.log_exp, ← neg_mul]
  norm_num

theorem maxwellEnergy_tendsto (ν : ℝ) :
    Tendsto (fun δ => maxwellEnergy δ ν) (𝓝[≠] 0) (𝓝 ν) := by
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (ν/2)).arsinh).const_mul 2
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at hd
  change Tendsto _ _ (𝓝 (2 * ((√(1 + (id (0 : ℝ) * (ν/2))^2))⁻¹ • (1 * (ν/2))))) at hd
  rw [show 2 * ((√(1 + (id (0 : ℝ) * (ν/2))^2))⁻¹ • (1 * (ν/2))) = ν by
    simp [smul_eq_mul]
    ring] at hd
  simpa [maxwellEnergy_eq, div_eq_mul_inv, mul_assoc] using hd

/-- The centered discrete gradient gives this spatial frequency to each free transverse mode. -/
def maxwellSpatial (a : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, freeSlope (a/2) (k j)^2)

theorem maxwellSpatial_tendsto (k : Fin 3 → ℝ) :
    Tendsto (fun a => maxwellSpatial a k) (𝓝 0)
      (𝓝 (Real.sqrt (∑ j, k j ^ 2))) := by
  have hc : Continuous (fun a => maxwellSpatial a k) := by
    unfold maxwellSpatial freeSlope
    apply Real.continuous_sqrt.comp
    apply continuous_finset_sum
    intro j _
    fun_prop
  simpa [maxwellSpatial, freeSlope, Real.sinc_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto

theorem maxwellSpatial_massless (k : Fin 3 → ℝ) :
    maxwellSpatial 0 k ^ 2 = ∑ j, k j ^ 2 := by
  simp [maxwellSpatial, freeSlope, Real.sq_sqrt (show 0 ≤ ∑ j, k j ^ 2 by positivity)]

end
end MarkovScattering.ParticlePhoton

end


