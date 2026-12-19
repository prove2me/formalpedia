-- Prove2me | Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
-- name    : CVQKD_HolevoScore_Normalized
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:08.236798+00:00
-- url     : https://prove2.me/theorems/6be68bc6-83df-54fd-9085-26606751c40e
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Normalized
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Normalized` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact v0.35 change of scale. The positive Holevo multiplier is retained; normalisation does not round any quotient or change any passing event. Specifically, it provides `normalized`, `rescale`, `rescale_scale`, `scale`, `scale_value`, `explicitGradient_bob_pos`, `rounded_bob_pos`, `scaled_region_holevo_bound` (8 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Normalized` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Normalized.lean#L15-L283

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_43.hex_e8.Def_CVQKD_HolevoScore_Majorant
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_43.hex_21.Def_CVQKD_HolevoScore_Matrix
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_d3.hex_c9.Def_CVQKD_HolevoScore_QuadraticForm
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore

/-! Exact v0.35 change of scale. The positive Holevo multiplier is retained;
normalisation does not round any quotient or change any passing event. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry JointHolevoPilot

/-- Division of every coefficient by the same scale. -/
def Score.rescale (M : Score) (k : ℝ) : Score where
  mA := M.mA / k
  mB := M.mB / k
  qR := M.qR / k
  qI := M.qI / k

/-- The Bob coefficient is the retained positive Holevo multiplier. -/
def Score.normalized (M : Score) : Score := M.rescale M.mB

/-- Strictly positive Bob tangent coefficient, derived from the integral witness. -/
theorem explicitGradient_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s) :
    0 < (explicitGradient s).mB := by
  rw [← referenceScore_eq_explicitGradient hs]
  exact div_pos (natsReferenceScore_bob_pos hs) (Real.log_pos (by norm_num))

theorem rounded_bob_pos {s : Fin 4 → ℝ} (hs : StrictPhysical s)
    (M : Score) (hround : (M.difference (explicitGradient s)).psd) : 0 < M.mB := by
  have hb := hround.2.1
  dsimp [Score.difference] at hb
  linarith [explicitGradient_bob_pos hs]

/-- Multiplication by the retained Holevo multiplier, for normalized protocols. -/
def Score.scale (M : Score) (k : ℝ) : Score where
  mA := k*M.mA
  mB := k*M.mB
  qR := k*M.qR
  qI := k*M.qI

theorem Score.scale_value (M : Score) (k : ℝ) (g : Fin 4 → ℝ) :
    (M.scale k).value g = k*M.value g := by
  dsimp [Score.scale,Score.value]
  ring

theorem Score.rescale_scale (M : Score) {k : ℝ} (hk : k ≠ 0) :
    (M.rescale k).scale k = M := by
  cases M
  simp [Score.scale,Score.rescale,← mul_div_assoc,hk]

/-- The weighted rounding certificate gives the cap for an arbitrary normalized test. -/
theorem scaled_region_holevo_bound {s g : Fin 4 → ℝ}
    (hs : StrictPhysical s) (M : Score) (k : ℝ) (hk : 0 < k)
    (c : ℝ) (hc : explicitIntercept s ≤ c)
    (hround : ((M.scale k).difference (explicitGradient s)).psd)
    (n : ℕ) (u tau chiBar : ℝ)
    (hcap : c+k*tau/kappaMinus n u ≤ chiBar)
    (hg : g ∈ M.region n u tau) : scalarHolevo g ≤ chiBar := by
  have h := rounded_explicit_global_affine_majorant hs (M.scale k) c hc hround hg.1
  rw [M.scale_value] at h
  have hb := mul_le_mul_of_nonneg_left hg.2 hk.le
  apply h.trans
  apply le_trans (add_le_add_right hb c)
  simpa only [mul_div_assoc] using hcap

end CVQKD.HolevoScore


