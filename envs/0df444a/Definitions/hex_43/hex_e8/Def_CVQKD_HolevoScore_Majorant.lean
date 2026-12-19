-- Prove2me | Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
-- name    : CVQKD_HolevoScore_Majorant
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:23.249755+00:00
-- url     : https://prove2.me/theorems/43e8dd21-7f96-5b6b-851d-27dc19394936
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Majorant
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Majorant` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A constructed global affine witness for the unchanged scalar Holevo function. The reference is strictly physical; the input ranges over the full original physical domain. No Holevo inequality is assumed as certificate data. Specifically, it provides `StrictPhysical`, `detA_pos`, `physical`, `schur_gt`, `continuousOn_referenceDirection`, `continuousOn_referenceSchur`, `continuousOn_referenceWeight`, `detA_eq_schur`, `detB_eq_schur`, `holevoIntegrand_eq_logRatio`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Majorant` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Majorant.lean#L12-L194

import Definitions.hex_2a.hex_33.Def_CVQKD_HolevoScore_EntropyIntegral
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_d7.hex_c0.Def_CVQKD_HolevoScore_Schur
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore

/-! A constructed global affine witness for the unchanged scalar Holevo function.
The reference is strictly physical; the input ranges over the full original
physical domain. No Holevo inequality is assumed as certificate data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def StrictPhysical (g : Fin 4 → ℝ) : Prop :=
  1 < g 0 ∧ 1 < g 1 ∧ g 0 < determinant g ∧ g 1 < determinant g

theorem StrictPhysical.physical {g : Fin 4 → ℝ} (h : StrictPhysical g) :
    g ∈ physicalParameters := by
  apply (physical_iff_two_determinants g).mpr
  rcases h with ⟨hx,hy,hQx,hQy⟩
  dsimp [determinant,corrSq] at hQx hQy
  exact ⟨hx.le,hy.le,by nlinarith,by nlinarith⟩

theorem StrictPhysical.detA_pos {g : Fin 4 → ℝ} (h : StrictPhysical g)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) : 0 < detA g θ := by
  have hβ : 0 ≤ 1 - θ := by linarith [hθ.2]
  have hp : 0 ≤ θ * (1-θ) := mul_nonneg hθ.1 hβ
  by_cases hz : θ = 0
  · subst θ
    dsimp [detA]
    have := h.2.2.1
    dsimp [determinant] at this
    nlinarith
  · have hθp : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hz)
    have hc : 0 < (1-θ)*(determinant g-g 0)+θ*(determinant g-g 1) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg hβ (sub_pos.mpr h.2.2.1).le)
        (mul_pos hθp (sub_pos.mpr h.2.2.2))
    dsimp [detA,determinant] at *
    nlinarith

theorem detA_eq_schur (g : Fin 4 → ℝ) (θ : ℝ) (hw : g 0 - θ ≠ 0) :
    detA g θ = (g 0-θ)*(schur (g 0) (g 1) (g 2) (g 3) θ-(1-θ)) := by
  dsimp [detA,schur,corrSq]
  field_simp
  ring

theorem detB_eq_schur (g : Fin 4 → ℝ) (θ : ℝ) (hw : g 0 - θ ≠ 0) :
    detB g θ = (g 0-θ)*schur (g 0) (g 1) (g 2) (g 3) θ := by
  dsimp [detB,schur,corrSq]
  field_simp

theorem physical_schur_gt {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    1-θ < schur (g 0) (g 1) (g 2) (g 3) θ := by
  have hw : 0 < g 0-θ := by linarith [hg.1,hθ.2]
  have hA := detA_pos hg hθ
  rw [detA_eq_schur g θ hw.ne'] at hA
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hw).mp hA)

theorem StrictPhysical.schur_gt {g : Fin 4 → ℝ} (h : StrictPhysical g)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    1-θ < schur (g 0) (g 1) (g 2) (g 3) θ := by
  have hw : 0 < g 0-θ := by linarith [h.1,hθ.2]
  have hA := h.detA_pos hθ
  rw [detA_eq_schur g θ hw.ne'] at hA
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hw).mp hA)

def logRatio (β t : ℝ) : ℝ := Real.log (t-β)-Real.log t

/-- Elementary supporting line for an increasing concave logarithmic ratio.
The remainder reduces to a nonnegative rational multiple of (t-s)^2. -/
theorem logRatio_le_tangent {β s t : ℝ} (hβ : 0 ≤ β) (hs : β < s) (ht : β < t) :
    logRatio β t ≤ logRatio β s + β/(s*(s-β))*(t-s) := by
  have hs0 : 0 < s := hβ.trans_lt hs
  have ht0 : 0 < t := hβ.trans_lt ht
  have hsd : 0 < s-β := sub_pos.mpr hs
  have htd : 0 < t-β := sub_pos.mpr ht
  have hp : 0 < (t-β)*s/(t*(s-β)) := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (mul_pos htd hs0).ne' (mul_pos ht0 hsd).ne',
    Real.log_mul htd.ne' hs0.ne', Real.log_mul ht0.ne' hsd.ne'] at hl
  have hrem : β/(s*(s-β))*(t-s) - ((t-β)*s/(t*(s-β))-1) =
      β*(t-s)^2/(s*t*(s-β)) := by
    field_simp
    ring
  have hn : 0 ≤ β*(t-s)^2/(s*t*(s-β)) := by positivity
  dsimp [logRatio]
  linarith

theorem holevoIntegrand_eq_logRatio {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    holevoIntegrand g θ = logRatio (1-θ) (schur (g 0) (g 1) (g 2) (g 3) θ) := by
  have hw : 0 < g 0-θ := by linarith [hg.1,hθ.2]
  have ht := physical_schur_gt hg hθ
  have ht0 : 0 < schur (g 0) (g 1) (g 2) (g 3) θ := by linarith [hθ.2]
  unfold holevoIntegrand logRatio
  rw [detA_eq_schur g θ hw.ne',detB_eq_schur g θ hw.ne',
    Real.log_mul hw.ne' (sub_pos.mpr ht).ne',Real.log_mul hw.ne' ht0.ne']
  ring

def referenceWeight (g : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (1-θ)/(schur (g 0) (g 1) (g 2) (g 3) θ *
    (schur (g 0) (g 1) (g 2) (g 3) θ-(1-θ)))

def referenceDirection (s g : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (g 1-s 1)+corrSq s*(g 0-s 0)/(s 0-θ)^2 -
    2*(s 2*(g 2-s 2)+s 3*(g 3-s 3))/(s 0-θ)

theorem referenceWeight_nonneg {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) : 0 ≤ referenceWeight s θ := by
  have ht := hs.schur_gt hθ
  have ht0 : 0 < schur (s 0) (s 1) (s 2) (s 3) θ := by linarith [hθ.2]
  exact div_nonneg (by linarith [hθ.2]) (mul_pos ht0 (sub_pos.mpr ht)).le

theorem holevoIntegrand_le_reference {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    holevoIntegrand g θ ≤ holevoIntegrand s θ + referenceWeight s θ * referenceDirection s g θ := by
  have hβ : 0 ≤ 1-θ := by linarith [hθ.2]
  have ht := physical_schur_gt hg hθ
  have hst := hs.schur_gt ⟨hθ.1.le,hθ.2.le⟩
  have hlog := logRatio_le_tangent hβ hst ht
  have hschur := schur_le_tangent (s 0) (s 1) (s 2) (s 3)
    (g 0) (g 1) (g 2) (g 3) θ (by linarith [hg.1,hθ.2]) (by linarith [hs.1,hθ.2])
  have hd : schur (g 0) (g 1) (g 2) (g 3) θ -
      schur (s 0) (s 1) (s 2) (s 3) θ ≤ referenceDirection s g θ := by
    dsimp [schurTangent,referenceDirection,corrSq] at *
    linarith
  have hm := mul_le_mul_of_nonneg_left hd (referenceWeight_nonneg hs ⟨hθ.1.le,hθ.2.le⟩)
  rw [holevoIntegrand_eq_logRatio hg hθ,holevoIntegrand_eq_logRatio hs.physical hθ]
  change _ ≤ _ + referenceWeight s θ * _ at hlog
  linarith

theorem continuousOn_referenceSchur {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    ContinuousOn (fun θ => schur (s 0) (s 1) (s 2) (s 3) θ) (Icc 0 1) := by
  unfold schur
  apply continuousOn_const.sub
  apply continuousOn_const.div (by fun_prop)
  intro θ hθ
  linarith [hs.1,hθ.2]

theorem continuousOn_referenceWeight {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    ContinuousOn (referenceWeight s) (Icc 0 1) := by
  have hc := continuousOn_referenceSchur hs
  unfold referenceWeight
  apply (show ContinuousOn (fun θ : ℝ => 1-θ) (Icc 0 1) by fun_prop).div
    (hc.mul (hc.sub (by fun_prop)))
  intro θ hθ
  have ht := hs.schur_gt hθ
  have ht0 : 0 < schur (s 0) (s 1) (s 2) (s 3) θ := by linarith [hθ.2]
  exact (mul_pos ht0 (sub_pos.mpr ht)).ne'

theorem continuousOn_referenceDirection {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (g : Fin 4 → ℝ) : ContinuousOn (referenceDirection s g) (Icc 0 1) := by
  unfold referenceDirection
  apply (continuousOn_const.add (continuousOn_const.div (by fun_prop) ?_)).sub
    (continuousOn_const.div (by fun_prop) ?_)
  · intro θ hθ
    exact pow_ne_zero 2 (by linarith [hs.1,hθ.2] : s 0-θ ≠ 0)
  · intro θ hθ
    linarith [hs.1,hθ.2]

theorem integrableOn_referenceProduct {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (g : Fin 4 → ℝ) :
    IntegrableOn (fun θ => referenceWeight s θ * referenceDirection s g θ) (Ioo 0 1) :=
  ((continuousOn_referenceWeight hs).mul (continuousOn_referenceDirection hs g)).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- Constructed affine supporting expression. It is proved for every original
physical input, including the boundary, and does not assume a witness premise. -/
theorem scalarHolevo_le_integrated_reference {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (hg : g ∈ physicalParameters) :
    scalarHolevo g ≤ scalarHolevo s +
      ((g 1-s 1)/s 1 + ∫ θ in Ioo (0 : ℝ) 1,
        referenceWeight s θ * referenceDirection s g θ) / Real.log 2 := by
  have hy : 0 < g 1 := by linarith [hg.2.1]
  have hsy : 0 < s 1 := by linarith [hs.2.1]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hsy)
  rw [Real.log_div hy.ne' hsy.ne'] at hlog
  have hlog' : Real.log (g 1) ≤ Real.log (s 1)+(g 1-s 1)/s 1 := by
    have he : g 1/s 1-1=(g 1-s 1)/s 1 := by field_simp
    linarith
  have hmono := setIntegral_mono_on (integrableOn_holevoIntegrand hg)
    ((integrableOn_holevoIntegrand hs.physical).add (integrableOn_referenceProduct hs g))
    measurableSet_Ioo (fun θ hθ => holevoIntegrand_le_reference hs hg hθ)
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrableOn_holevoIntegrand hs.physical) (integrableOn_referenceProduct hs g)] at hmono
  rw [scalarHolevo_integral hg,scalarHolevo_integral hs.physical]
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

end CVQKD.HolevoScore


