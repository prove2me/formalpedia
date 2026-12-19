-- Prove2me | Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
-- name    : CVQKD_HolevoScore_MajorantRounding
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:31.018339+00:00
-- url     : https://prove2.me/theorems/92dddc37-6e3c-5f81-8837-ce36f0b28c0d
-- title:
--   CVQKD Gaussian definitions for HolevoScore / MajorantRounding
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.MajorantRounding` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. PSD rounding transfer on the full physical domain. Matrix domination is represented by the exact Hermitian two-by-two diagonal/determinant criterion. Specifically, it provides `difference`, `difference_value`, `quadratic_nonneg`, `value_nonneg_physical`, `rounded_global_affine_majorant` (5 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.MajorantRounding` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/MajorantRounding.lean#L10-L62

import Definitions.hex_2a.hex_33.Def_CVQKD_HolevoScore_EntropyIntegral
import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_43.hex_21.Def_CVQKD_HolevoScore_Matrix
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore

/-! PSD rounding transfer on the full physical domain. Matrix domination is
represented by the exact Hermitian two-by-two diagonal/determinant criterion. -/
noncomputable section
open Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def Score.difference (M N : Score) : Score where
  mA := M.mA-N.mA
  mB := M.mB-N.mB
  qR := M.qR-N.qR
  qI := M.qI-N.qI

theorem Score.difference_value (M N : Score) (g : Fin 4 → ℝ) :
    (M.difference N).value g = M.value g-N.value g := by
  dsimp [Score.difference,Score.value]
  ring

theorem Score.quadratic_nonneg (M : Score) (hM : M.psd) (a b c : ℝ) :
    0 ≤ M.mA*a^2+M.mB*(b^2+c^2)+M.qR*a*b+M.qI*a*c := by
  by_cases hz : M.mB = 0
  · have hq := hM.2.2
    rw [hz] at hq
    have hR : M.qR=0 := by nlinarith [hq,sq_nonneg M.qI]
    have hI : M.qI=0 := by nlinarith [hq,sq_nonneg M.qR]
    simpa [hz,hR,hI] using mul_nonneg hM.1 (sq_nonneg a)
  · have hB : 0 < M.mB := lt_of_le_of_ne hM.2.1 (Ne.symm hz)
    have hres : 0 ≤ M.mA-(M.qR^2+M.qI^2)/(4*M.mB) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < 4*M.mB)).mpr
      nlinarith [hM.2.2]
    have he : M.mA*a^2+M.mB*(b^2+c^2)+M.qR*a*b+M.qI*a*c =
        M.mB*((b+M.qR*a/(2*M.mB))^2+(c+M.qI*a/(2*M.mB))^2)+
        (M.mA-(M.qR^2+M.qI^2)/(4*M.mB))*a^2 := by
      field_simp
      ring
    rw [he]
    positivity

theorem Score.value_nonneg_physical (M : Score) (hM : M.psd)
    {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) : 0 ≤ M.value g := by
  have hx : 0 < g 0 := by linarith [hg.1]
  have hQ : 0 ≤ determinant g := by linarith [(physical_determinant_bounds hg).1]
  have hquad := M.quadratic_nonneg hM (g 0) (g 2) (g 3)
  have hprod := mul_nonneg hM.2.1 hQ
  have hm : 0 ≤ g 0*M.value g := by
    dsimp [Score.value,determinant,corrSq] at *
    nlinarith only [hquad,hprod]
  exact nonneg_of_mul_nonneg_right hm hx

/-- Upward intercept and PSD matrix difference preserve the proved witness.
No entrywise rounding rule or external numerical assertion is assumed. -/
theorem rounded_global_affine_majorant {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (M : Score) (c : ℝ) (hc : referenceIntercept s ≤ c)
    (hM : (M.difference (referenceScore s)).psd)
    {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) : scalarHolevo g ≤ c+M.value g := by
  have h := global_affine_majorant hs hg
  have hd := (M.difference (referenceScore s)).value_nonneg_physical hM hg
  rw [Score.difference_value] at hd
  linarith

end CVQKD.HolevoScore


