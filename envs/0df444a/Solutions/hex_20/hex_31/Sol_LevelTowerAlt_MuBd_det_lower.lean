-- Prove2me | solution 1 for LevelTowerAlt.MuBd.det_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:10.227211+00:00
-- url     : https://prove2.me/submissions/bbed3d0e-4b03-4cbe-9c1e-0cfdae70a3cc

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Theorems.hex_50.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_proof_fe99148fe4ce


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
local notation "𝟙" => (fun _ => (1 : ℝ))
namespace LevelTowerAlt.MuBd
theorem _root_.solution {N k : ℕ} (hk : k ≤ N) {t₀ : V} (hl : l ≤ 𝓝 t₀) {R : V → ℝ} (hR : ∀ᶠ t in l, Real.exp 1 ≤ R t)
    {A : V → Matrix (Fin N) (Fin k) ℂ} (hA : ContinuousAt A t₀) (h0 : ((A t₀)ᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * A t₀).PosDef)
    {H : V → Matrix (Fin N) (Fin N) ℂ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hH : ∀ᶠ t in l, (H t).PosDef ∧ ((H t)⁻¹ - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef ∧
      (((C * R t : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (H t)⁻¹).PosSemidef) :
    ∃ c' > (0 : ℝ), ∀ᶠ t in l, c' / R t ^ N ≤ ((A t)ᴴ * H t * A t).det.re := by
  rw [Matrix.mul_one] at h0
  have hp := (Complex.pos_iff.1 h0.det_pos).1
  have hΦ : Continuous fun M : Matrix (Fin N) (Fin k) ℂ => (Mᴴ * M).det.re :=
    Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_det)
  have hev : ∀ᶠ t in 𝓝 t₀, ((A t₀)ᴴ * A t₀).det.re / 2 < ((A t)ᴴ * A t).det.re :=
    (hΦ.continuousAt.comp hA).eventually (lt_mem_nhds (half_lt_self hp))
  refine ⟨C⁻¹ ^ k * (((A t₀)ᴴ * A t₀).det.re / 2), by positivity, ?_⟩
  filter_upwards [hH, hR, hev.filter_mono hl] with t h1 h2 h3
  have hR1 : 1 ≤ R t := (Real.one_le_exp zero_le_one).trans h2
  have hR0 : 0 < R t := one_pos.trans_le hR1
  refine le_trans ?_ (GramDetSandwich.proof (H t) (A t) c (C * R t) hc h1.1 h1.2.1 h1.2.2).1
  calc C⁻¹ ^ k * (((A t₀)ᴴ * A t₀).det.re / 2) / R t ^ N
      ≤ C⁻¹ ^ k * (((A t₀)ᴴ * A t₀).det.re / 2) / R t ^ k :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hR1 hk)
    _ = (C * R t)⁻¹ ^ k * (((A t₀)ᴴ * A t₀).det.re / 2) := by
        rw [mul_inv, mul_pow, inv_pow (R t)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3.le (by positivity)
end LevelTowerAlt.MuBd
