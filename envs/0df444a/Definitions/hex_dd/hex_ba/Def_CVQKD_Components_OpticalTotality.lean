-- Prove2me | Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
-- name    : CVQKD_Components_OpticalTotality
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:38.960741+00:00
-- url     : https://prove2.me/theorems/ddbaa2e7-4832-525c-ba7e-a684d77a2df9
-- title:
--   CVQKD definitions for Components / OpticalTotality
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OpticalTotality` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The full ordinary optical coherent family determines vectors and bounded operators. Off-diagonal kernels suffice without any Gaussian classification. Specifically, it provides `eq_of_optical_inner_eq`, `eq_zero_of_optical_inner_eq_zero`, `operator_eq_of_opticalKernel_eq` (3 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OpticalTotality` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OpticalTotality.lean#L10-L40

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution

/-! The full ordinary optical coherent family determines vectors and bounded
operators. Off-diagonal kernels suffice without any Gaussian classification. -/
noncomputable section
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne MeasureTheory
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem eq_zero_of_optical_inner_eq_zero (v : Space M)
    (h : ∀ α : Amplitudes M, inner ℂ (opticalCoherent α) v = 0) : v = 0 := by
  have hi := integral_opticalAmplitude_norm_sq v
  simp only [opticalAmplitude, h, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0),
    integral_zero] at hi
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

theorem eq_of_optical_inner_eq (v w : Space M)
    (h : ∀ α : Amplitudes M,
      inner ℂ (opticalCoherent α) v = inner ℂ (opticalCoherent α) w) : v = w := by
  apply sub_eq_zero.mp
  apply eq_zero_of_optical_inner_eq_zero
  intro α
  simp only [inner_sub_right, h, sub_self]

/-- Totality on both sides turns equality of full coherent kernels into the
actual bounded-operator identity, with no finite occupation cutoff. -/
theorem operator_eq_of_opticalKernel_eq (A B : Space M →L[ℂ] Space M)
    (h : ∀ α β : Amplitudes M,
      inner ℂ (opticalCoherent α) (A (opticalCoherent β)) =
        inner ℂ (opticalCoherent α) (B (opticalCoherent β))) : A = B := by
  have hc (β : Amplitudes M) : A (opticalCoherent β) = B (opticalCoherent β) :=
    eq_of_optical_inner_eq _ _ (fun α => h α β)
  have ha (v : Space M) : A.adjoint v = B.adjoint v := by
    apply eq_of_optical_inner_eq
    intro β
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hc β]
  have hab : A.adjoint = B.adjoint := ContinuousLinearMap.ext ha
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint hab

end CVQKD.Components


