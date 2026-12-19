-- Prove2me | Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
-- name    : CVQKD_Heterodyne_RecordedMeasure
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:39.403679+00:00
-- url     : https://prove2.me/theorems/59f97fd3-4d60-5d22-9322-0f27dce12d67
-- title:
--   CVQKD definitions for Heterodyne / RecordedMeasure
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.RecordedMeasure` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. # Ordinary volume for the two honest optical records The displayed records are `(x,y)`, while the optical amplitude is `(x,conj y)`. This change of variables is an actual real Hilbert isometry after replacing the product norm by its `L²` norm. Its Jacobian is therefore exactly one. Specifically, it provides `integrable_recorded_opticalAmplitude_norm_sq`, `recordAmplitudeIsometry`, `recordAmplitudeMeasurableEquiv`, `recordAmplitudeMeasurableEquiv_apply`, `recordAmplitude_measurePreserving`, `recordAmplitudeLinearEquiv` (6 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.RecordedMeasure` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/RecordedMeasure.lean#L21-L68

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Ordinary volume for the two honest optical records

The displayed records are `(x,y)`, while the optical amplitude is `(x,conj y)`.
This change of variables is an actual real Hilbert isometry after replacing
the product norm by its `L²` norm. Its Jacobian is therefore exactly one.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry

 def recordAmplitudeLinearEquiv (n : ℕ) :
    (Outcome n × Outcome n) ≃ₗ[ℝ] Amplitudes (ABModes n) where
  toFun z := recordAmplitude n z.1 z.2
  invFun α := (WithLp.toLp 2 (fun r => α (r, 0)),
    WithLp.toLp 2 (fun r => conj (α (r, 1))))
  left_inv z := by
    apply Prod.ext <;> ext r <;> simp [recordAmplitude]
  right_inv α := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude]
  map_add' z w := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude]
  map_smul' c z := by
    ext ⟨r, i⟩
    fin_cases i <;> simp [recordAmplitude, Complex.real_smul]

/-- Real Hilbert isometry implementing the literal `(x,conj y)` record convention. -/
def recordAmplitudeIsometry (n : ℕ) :
    WithLp 2 (Outcome n × Outcome n) ≃ₗᵢ[ℝ] Amplitudes (ABModes n) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Outcome n × Outcome n)).trans
    (recordAmplitudeLinearEquiv n)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (recordAmplitude_norm_sq n z.fst z.snd).trans
      (WithLp.prod_norm_sq_eq_of_L2 z).symm

/-- The actual reversible measurable map between displayed records and amplitudes. -/
def recordAmplitudeMeasurableEquiv (n : ℕ) :
    (Outcome n × Outcome n) ≃ᵐ Amplitudes (ABModes n) :=
  (MeasurableEquiv.toLp 2 (Outcome n × Outcome n)).trans
    (recordAmplitudeIsometry n).toHomeomorph.toMeasurableEquiv

@[simp] theorem recordAmplitudeMeasurableEquiv_apply (n : ℕ) (z : Outcome n × Outcome n) :
    recordAmplitudeMeasurableEquiv n z = recordAmplitude n z.1 z.2 := rfl

/-- Literal record change of variables preserves ordinary complex Lebesgue volume. -/
theorem recordAmplitude_measurePreserving (n : ℕ) :
    MeasurePreserving (fun z : Outcome n × Outcome n => recordAmplitude n z.1 z.2)
      (volume.prod volume) volume := by
  exact (recordAmplitudeIsometry n).measurePreserving.comp
    (WithLp.volume_preserving_toLp (Outcome n) (Outcome n))

theorem integrable_recorded_opticalAmplitude_norm_sq (n : ℕ) (v : Space (ABModes n)) :
    Integrable (fun z : Outcome n × Outcome n =>
      ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2) (volume.prod volume) :=
  (recordAmplitude_measurePreserving n).integrable_comp_of_integrable
    (integrable_opticalAmplitude_norm_sq_volume v)

end CVQKD.Heterodyne


