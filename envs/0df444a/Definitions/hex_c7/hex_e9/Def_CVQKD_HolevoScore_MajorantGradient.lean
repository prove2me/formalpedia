-- Prove2me | Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
-- name    : CVQKD_HolevoScore_MajorantGradient
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:12.408122+00:00
-- url     : https://prove2.me/theorems/c7e9f12e-c334-5ec6-8c0a-fcab32c06de7
-- title:
--   CVQKD Gaussian definitions for HolevoScore / MajorantGradient
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.MajorantGradient` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Identification of the integral witness with the explicit unsorted thermal gradient. Equality follows from a proved global support and ordinary directional derivatives; no differentiation under an integral is assumed. Specifically, it provides `value_covarianceLine`, `discriminant_pos`, `line_eventually`, `occupations_pos`, `conditionalDirection`, `corrDirection`, `corrSq_line_deriv`, `covarianceLine`, `covarianceLine_continuous`, `covarianceLine_deriv`, and 18 further auxiliary declarations (28 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.MajorantGradient` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/MajorantGradient.lean#L15-L233

import Definitions.hex_2a.hex_33.Def_CVQKD_HolevoScore_EntropyIntegral
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_43.hex_21.Def_CVQKD_HolevoScore_Matrix
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_89.hex_6e.Def_CVQKD_Holevo_Pilot_Entropy
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Identification of the integral witness with the explicit unsorted thermal
gradient. Equality follows from a proved global support and ordinary directional
derivatives; no differentiation under an integral is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def entropySlope (N : ℝ) : ℝ := Real.log (N+1)-Real.log N

def explicitNatsGradient (s : Fin 4 → ℝ) : Score where
  mA := entropySlope (occupationFirst s)*((s 0+s 1-1)/discriminant s+1)/2 +
    entropySlope (occupationSecond s)*((s 0+s 1-1)/discriminant s-1)/2 -
    entropySlope (occupationConditional s)
  mB := entropySlope (occupationFirst s)*((s 0+s 1-1)/discriminant s-1)/2 +
    entropySlope (occupationSecond s)*((s 0+s 1-1)/discriminant s+1)/2 -
    entropySlope (occupationConditional s)*corrSq s/(s 1)^2
  qR := -2*s 2*(entropySlope (occupationFirst s)+entropySlope (occupationSecond s))/discriminant s+
    2*s 2*entropySlope (occupationConditional s)/s 1
  qI := -2*s 3*(entropySlope (occupationFirst s)+entropySlope (occupationSecond s))/discriminant s+
    2*s 3*entropySlope (occupationConditional s)/s 1

def explicitGradient (s : Fin 4 → ℝ) : Score where
  mA := (explicitNatsGradient s).mA/Real.log 2
  mB := (explicitNatsGradient s).mB/Real.log 2
  qR := (explicitNatsGradient s).qR/Real.log 2
  qI := (explicitNatsGradient s).qI/Real.log 2

def explicitIntercept (s : Fin 4 → ℝ) : ℝ := scalarHolevo s-(explicitGradient s).value s

def covarianceLine (s v : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ := fun j => s j+t*v j

@[simp] theorem covarianceLine_zero (s v : Fin 4 → ℝ) : covarianceLine s v 0=s := by
  ext j
  simp [covarianceLine]

theorem covarianceLine_continuous (s v : Fin 4 → ℝ) : Continuous (covarianceLine s v) := by
  unfold covarianceLine
  fun_prop

theorem isOpen_strictPhysical : IsOpen {g : Fin 4 → ℝ | StrictPhysical g} := by
  have hc : Continuous determinant := by unfold determinant corrSq; fun_prop
  have h0 : Continuous (fun g : Fin 4 → ℝ => g 0) := by fun_prop
  have h1 : Continuous (fun g : Fin 4 → ℝ => g 1) := by fun_prop
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter
      ((isOpen_lt h0 hc).inter (isOpen_lt h1 hc)))

theorem StrictPhysical.line_eventually {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), StrictPhysical (covarianceLine s v t) := by
  have h := (covarianceLine_continuous s v).continuousAt.preimage_mem_nhds
    (isOpen_strictPhysical.mem_nhds (show StrictPhysical (covarianceLine s v 0) by simpa using hs))
  exact h

theorem StrictPhysical.occupations_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < occupationFirst s ∧ 0 < occupationSecond s ∧ 0 < occupationConditional s := by
  have hn := occupations_nonneg hs.physical
  have h0 := hs.detA_pos (θ := 0) ⟨le_rfl,by norm_num⟩
  have h1 := hs.detA_pos (θ := 1) ⟨by norm_num,le_rfl⟩
  rw [detA_factor hs.physical] at h0 h1
  simp only [sub_zero,add_zero,add_sub_cancel_right] at h0 h1
  have hn1 : 0 < occupationFirst s :=
    (mul_pos_iff_of_pos_right (by linarith [hn.2.1] : 0 < occupationSecond s+1)).mp h1
  have hn2 : 0 < occupationSecond s :=
    (mul_pos_iff_of_pos_left (by linarith [hn.1] : 0 < occupationFirst s+1)).mp h0
  refine ⟨hn1,hn2,?_⟩
  dsimp [occupationConditional]
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by linarith [hs.2.1] : 0 < s 1)).mpr
  simpa using hs.2.2.2

theorem StrictPhysical.discriminant_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < discriminant s := by
  have h := hs.occupations_pos
  dsimp [occupationFirst,occupationSecond] at h
  linarith [h.1,h.2.1]

theorem covarianceLine_deriv (s v : Fin 4 → ℝ) (j : Fin 4) :
    HasDerivAt (fun t => covarianceLine s v t j) (v j) 0 := by
  simpa [covarianceLine] using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (s j)

def corrDirection (s v : Fin 4 → ℝ) : ℝ := 2*(s 2*v 2+s 3*v 3)
def discriminantDirection (s v : Fin 4 → ℝ) : ℝ :=
  ((s 0+s 1-1)*(v 0+v 1)-4*(s 2*v 2+s 3*v 3))/discriminant s
def conditionalDirection (s v : Fin 4 → ℝ) : ℝ :=
  v 0-corrDirection s v/s 1+corrSq s*v 1/(s 1)^2

theorem corrSq_line_deriv (s v : Fin 4 → ℝ) :
    HasDerivAt (fun t => corrSq (covarianceLine s v t)) (corrDirection s v) 0 := by
  have h := ((covarianceLine_deriv s v 2).pow 2).add ((covarianceLine_deriv s v 3).pow 2)
  convert h using 1 <;> first | rfl | skip
  all_goals dsimp [corrSq,corrDirection,covarianceLine]
  all_goals ring

theorem discriminant_line_deriv {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => discriminant (covarianceLine s v t)) (discriminantDirection s v) 0 := by
  have hsum := ((covarianceLine_deriv s v 0).add (covarianceLine_deriv s v 1)).sub_const 1
  have hrad := (hsum.pow 2).sub ((corrSq_line_deriv s v).const_mul 4)
  have hne : (covarianceLine s v 0 0+covarianceLine s v 0 1-1)^2-
      4*corrSq (covarianceLine s v 0) ≠ 0 := by
    simp only [covarianceLine_zero]
    rw [← discriminant_sq hs.physical]
    exact pow_ne_zero 2 hs.discriminant_pos.ne'
  have h := hrad.sqrt hne
  convert h using 1 <;> first | rfl | skip
  all_goals dsimp [discriminant,discriminantDirection,corrDirection,covarianceLine,corrSq]
  all_goals ring

theorem occupationFirst_line_deriv {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => occupationFirst (covarianceLine s v t))
      ((discriminantDirection s v+v 0-v 1)/2) 0 := by
  exact ((((discriminant_line_deriv hs v).add (covarianceLine_deriv s v 0)).sub
    (covarianceLine_deriv s v 1)).sub_const 1).div_const 2

theorem occupationSecond_line_deriv {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => occupationSecond (covarianceLine s v t))
      ((discriminantDirection s v-v 0+v 1)/2) 0 := by
  exact ((((discriminant_line_deriv hs v).sub (covarianceLine_deriv s v 0)).add
    (covarianceLine_deriv s v 1)).sub_const 1).div_const 2

theorem occupationConditional_line_deriv {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => occupationConditional (covarianceLine s v t)) (conditionalDirection s v) 0 := by
  have hy : s 1 ≠ 0 := by linarith [hs.2.1]
  have hdet := ((covarianceLine_deriv s v 0).mul (covarianceLine_deriv s v 1)).sub (corrSq_line_deriv s v)
  have h := (hdet.div (covarianceLine_deriv s v 1) (by simpa using hy)).sub_const 1
  convert h using 1 <;> first | rfl | skip
  all_goals dsimp [occupationConditional,determinant,conditionalDirection,covarianceLine,corrSq]
  all_goals simp only [zero_mul,add_zero]
  all_goals field_simp [hy]
  all_goals ring

theorem explicitNatsGradient_direction (s v : Fin 4 → ℝ) :
    (explicitNatsGradient s).value v =
      entropySlope (occupationFirst s)*((discriminantDirection s v+v 0-v 1)/2)+
      entropySlope (occupationSecond s)*((discriminantDirection s v-v 0+v 1)/2)-
      entropySlope (occupationConditional s)*conditionalDirection s v := by
  dsimp [explicitNatsGradient,Score.value,discriminantDirection,conditionalDirection,corrDirection]
  ring

theorem explicitGradient_value (s v : Fin 4 → ℝ) :
    (explicitGradient s).value v = (explicitNatsGradient s).value v/Real.log 2 := by
  dsimp [explicitGradient,Score.value]
  ring

/-- The coefficients used by the numerical certificate are actual directional
derivatives of the unchanged scalar Holevo function, including x=y references. -/
theorem scalarHolevo_line_deriv {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => scalarHolevo (covarianceLine s v t)) ((explicitGradient s).value v) 0 := by
  have hn := hs.occupations_pos
  have h1 := (bosonicEntropy_derivative hn.1).comp_of_eq 0 (occupationFirst_line_deriv hs v) (by simp)
  have h2 := (bosonicEntropy_derivative hn.2.1).comp_of_eq 0 (occupationSecond_line_deriv hs v) (by simp)
  have hc := (bosonicEntropy_derivative hn.2.2).comp_of_eq 0 (occupationConditional_line_deriv hs v) (by simp)
  have h := ((h1.add h2).sub hc).div_const (Real.log 2)
  rw [explicitGradient_value,explicitNatsGradient_direction]
  apply h.congr_of_eventuallyEq
  filter_upwards [hs.line_eventually v] with t ht
  exact scalarHolevo_eq_occupations ht.physical

theorem Score.value_covarianceLine (M : Score) (s v : Fin 4 → ℝ) (t : ℝ) :
    M.value (covarianceLine s v t) = M.value s+t*M.value v := by
  dsimp [Score.value,covarianceLine]
  ring

theorem referenceScore_value_eq_explicit {s : Fin 4 → ℝ} (hs : StrictPhysical s) (v : Fin 4 → ℝ) :
    (referenceScore s).value v = (explicitGradient s).value v := by
  let f : ℝ → ℝ := fun t => referenceIntercept s +
    (referenceScore s).value (covarianceLine s v t)-scalarHolevo (covarianceLine s v t)
  have hf0 : f 0 = 0 := by simp [f,referenceIntercept]
  have hmin : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t
    filter_upwards [hs.line_eventually v] with t ht
    rw [hf0]
    exact sub_nonneg.mpr (global_affine_majorant hs ht.physical)
  have href : HasDerivAt
      (fun t => referenceIntercept s+(referenceScore s).value (covarianceLine s v t))
      ((referenceScore s).value v) 0 := by
    simp_rw [Score.value_covarianceLine]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((referenceScore s).value v)).const_add
      ((referenceScore s).value s)).const_add (referenceIntercept s)
  have he := hmin.hasDerivAt_eq_zero (href.sub (scalarHolevo_line_deriv hs v))
  exact sub_eq_zero.mp he

theorem referenceScore_eq_explicitGradient {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    referenceScore s = explicitGradient s := by
  have h0 := referenceScore_value_eq_explicit hs ![1,0,0,0]
  have h1 := referenceScore_value_eq_explicit hs ![0,1,0,0]
  have h2 := referenceScore_value_eq_explicit hs ![0,0,1,0]
  have h3 := referenceScore_value_eq_explicit hs ![0,0,0,1]
  simp only [Score.value,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    mul_one,mul_zero,add_zero,zero_add] at h0 h1 h2 h3
  cases hR : referenceScore s
  cases hE : explicitGradient s
  simp_all

theorem referenceIntercept_eq_explicit {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    referenceIntercept s = explicitIntercept s := by
  dsimp [referenceIntercept,explicitIntercept]
  rw [referenceScore_eq_explicitGradient hs]

/-- The explicit unsorted gradient may be rounded by any PSD matrix enlargement
and any upward intercept bound. Both inequalities remain exact Lean premises. -/
theorem rounded_explicit_global_affine_majorant {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (M : Score) (c : ℝ) (hc : explicitIntercept s ≤ c)
    (hM : (M.difference (explicitGradient s)).psd)
    {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) : scalarHolevo g ≤ c+M.value g := by
  apply rounded_global_affine_majorant hs M c _ _ hg
  · rwa [referenceIntercept_eq_explicit hs]
  · rwa [referenceScore_eq_explicitGradient hs]

end CVQKD.HolevoScore


