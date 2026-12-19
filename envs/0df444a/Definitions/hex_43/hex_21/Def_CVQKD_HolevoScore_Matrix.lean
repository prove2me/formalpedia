-- Prove2me | Definitions.hex_43.hex_21.Def_CVQKD_HolevoScore_Matrix
-- name    : CVQKD_HolevoScore_Matrix
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:05.408152+00:00
-- url     : https://prove2.me/theorems/432143c2-bd6c-5037-ac04-aa3cf7fce248
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Matrix
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Matrix` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual coefficients of the constructed affine Holevo witness, in bits. The positive quadratic-form proof establishes the scalar Hermitian PSD criterion; it does not infer matrix domination from entrywise rounding. Specifically, it provides `continuousOn_referenceCoefficient`, `global_affine_majorant`, `integrableOn_referenceCoefficient`, `integral_referenceDirection`, `natsReferenceScore`, `natsReferenceScore_bob_pos`, `referenceCoefficient`, `referenceDirection_expansion`, `referenceIntercept`, `referenceScore`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Matrix` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Matrix.lean#L12-L99

import Definitions.hex_2a.hex_33.Def_CVQKD_HolevoScore_EntropyIntegral
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore

/-! Actual coefficients of the constructed affine Holevo witness, in bits.
The positive quadratic-form proof establishes the scalar Hermitian PSD criterion;
it does not infer matrix domination from entrywise rounding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def referenceCoefficient (s : Fin 4 → ℝ) (j : Fin 4) (θ : ℝ) : ℝ :=
  ![referenceWeight s θ * corrSq s / (s 0-θ)^2,
    referenceWeight s θ,
    -2*referenceWeight s θ*s 2/(s 0-θ),
    -2*referenceWeight s θ*s 3/(s 0-θ)] j

def natsReferenceScore (s : Fin 4 → ℝ) : Score where
  mA := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 0 θ
  mB := 1/s 1 + ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ
  qR := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 2 θ
  qI := ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 3 θ

def referenceScore (s : Fin 4 → ℝ) : Score where
  mA := (natsReferenceScore s).mA / Real.log 2
  mB := (natsReferenceScore s).mB / Real.log 2
  qR := (natsReferenceScore s).qR / Real.log 2
  qI := (natsReferenceScore s).qI / Real.log 2

def referenceIntercept (s : Fin 4 → ℝ) : ℝ := scalarHolevo s - (referenceScore s).value s

theorem continuousOn_referenceCoefficient {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (j : Fin 4) : ContinuousOn (referenceCoefficient s j) (Icc 0 1) := by
  have hc := continuousOn_referenceWeight hs
  have hw : ∀ θ ∈ Icc (0 : ℝ) 1, s 0-θ ≠ 0 := fun θ hθ => by linarith [hs.1,hθ.2]
  fin_cases j
  · exact (hc.mul continuousOn_const).div (by fun_prop) (fun θ hθ => pow_ne_zero 2 (hw θ hθ))
  · exact hc
  · exact ((continuousOn_const.mul hc).mul continuousOn_const).div (by fun_prop) hw
  · exact ((continuousOn_const.mul hc).mul continuousOn_const).div (by fun_prop) hw

theorem integrableOn_referenceCoefficient {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (j : Fin 4) : IntegrableOn (referenceCoefficient s j) (Ioo 0 1) :=
  (continuousOn_referenceCoefficient hs j).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem referenceDirection_expansion (s g : Fin 4 → ℝ) (θ : ℝ) :
    referenceWeight s θ * referenceDirection s g θ =
      referenceCoefficient s 0 θ*(g 0-s 0)+referenceCoefficient s 1 θ*(g 1-s 1)+
      referenceCoefficient s 2 θ*(g 2-s 2)+referenceCoefficient s 3 θ*(g 3-s 3) := by
  dsimp [referenceDirection,referenceCoefficient]
  ring

theorem integral_referenceDirection {s : Fin 4 → ℝ} (hs : StrictPhysical s) (g : Fin 4 → ℝ) :
    ((g 1-s 1)/s 1 + ∫ θ in Ioo (0 : ℝ) 1, referenceWeight s θ * referenceDirection s g θ) =
      (natsReferenceScore s).value g - (natsReferenceScore s).value s := by
  have hf (j : Fin 4) := (integrableOn_referenceCoefficient hs j).mul_const (g j-s j)
  have he : (∫ θ in Ioo (0 : ℝ) 1, referenceWeight s θ * referenceDirection s g θ) =
      ∫ θ in Ioo (0 : ℝ) 1,
        referenceCoefficient s 0 θ*(g 0-s 0)+referenceCoefficient s 1 θ*(g 1-s 1)+
        referenceCoefficient s 2 θ*(g 2-s 2)+referenceCoefficient s 3 θ*(g 3-s 3) :=
    integral_congr_ae (Filter.Eventually.of_forall (referenceDirection_expansion s g))
  have h3 := integral_add (((hf 0).add (hf 1)).add (hf 2)) (hf 3)
  have h2 := integral_add ((hf 0).add (hf 1)) (hf 2)
  have h1 := integral_add (hf 0) (hf 1)
  simp only [Pi.add_apply] at h3 h2 h1
  rw [he,h3,h2,h1]
  simp only [integral_mul_const]
  dsimp [natsReferenceScore,Score.value]
  ring

theorem referenceScore_value (s g : Fin 4 → ℝ) :
    (referenceScore s).value g = (natsReferenceScore s).value g / Real.log 2 := by
  dsimp [referenceScore,Score.value]
  ring

/-- A proved global affine certificate, constructed from a strictly interior
reference and covering the entire unchanged physical comparison family. -/
theorem global_affine_majorant {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ referenceIntercept s + (referenceScore s).value g := by
  have h := scalarHolevo_le_integrated_reference hs hg
  rw [integral_referenceDirection hs g,sub_div] at h
  dsimp [referenceIntercept]
  rw [referenceScore_value,referenceScore_value]
  linarith

theorem natsReferenceScore_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (natsReferenceScore s).mB := by
  have hi : 0 ≤ ∫ θ in Ioo (0 : ℝ) 1, referenceCoefficient s 1 θ := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    exact referenceWeight_nonneg hs ⟨hθ.1.le,hθ.2.le⟩
  have hy : 0 < s 1 := by linarith [hs.2.1]
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hy) hi

end CVQKD.HolevoScore


