-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:12:27.685151+00:00
-- url     : https://prove2.me/submissions/4fa38115-c9a7-4554-9778-e592746a7af7

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Theorems.hex_0b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_num_bound_516e511eb345
import Theorems.hex_a2.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_along_of_shift_0138a8a9e908
import Theorems.hex_d3.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_charZero_of_horizontal_fbf104fede29


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
namespace GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
theorem _root_.solution (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.Statement) (hGD : GenDegGeomDeg.Statement)
    (hPk : PackingStatement)
    (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (P0 : Ideal (MRing ι))
    (II : IntersectionSystem) (hD : 1 ≤ D) (hII : IsIntersectionSystem II)
    (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y) (hA : IsNefBigDatum P0 y D A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ k : ℕ in atTop,
      (II K ι (mCoordIdeal y) (D + 1) (fun _ => A) - ε) *
          (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤
        smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (a * k) := by
  have : CharZero Ω := ArithmeticVolumeDegreeZero.charZero_of_horizontal y har.2.2.1
  let _ : LinearOrder K := LinearOrder.lift' _ (Fintype.equivFin K).injective
  let _ : ∀ k, LinearOrder (ι k) := fun k => LinearOrder.lift' _ (Fintype.equivFin (ι k)).injective
  obtain ⟨k, e, C, -, hC, he0, -, -, hpq, hconv⟩ := hG2 K ι Ω y D A P0 II hD hII har hb hA
  obtain ⟨δ, hδ, hδc⟩ := hconv (ε / 4) (by linarith)
  have hg0 : (0 : ℝ) < (genDeg (mCoordIdeal y) D A.a : ℝ) := by exact_mod_cast hA.big
  obtain ⟨q, hq⟩ := exists_nat_gt ((k : ℝ) + 1 / δ +
    4 * (((D : ℝ) + 1) * C * ((genDeg (mCoordIdeal y) D A.a : ℝ) + ε / 4)) / ε)
  have hX0 : 0 ≤ 4 * (((D : ℝ) + 1) * C * ((genDeg (mCoordIdeal y) D A.a : ℝ) + ε / 4)) / ε := by
    positivity
  have hδ' : 0 < 1 / δ := by positivity
  have hkq : k * 1 < q := by
    have : (k : ℝ) < q := by linarith
    rw [mul_one]
    exact_mod_cast this
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hpqδ : ((1 : ℕ) : ℝ) / q < δ := by
    have h1 : 1 / δ < q := by linarith
    rw [div_lt_iff₀ hδ] at h1
    rw [Nat.cast_one, div_lt_iff₀ hqpos]
    linarith
  have hqC : ((D : ℝ) + 1) * C * ((genDeg (mCoordIdeal y) D A.a : ℝ) + ε / 4) < q * (ε / 4) := by
    have h1 : 4 * (((D : ℝ) + 1) * C * ((genDeg (mCoordIdeal y) D A.a : ℝ) + ε / 4)) / ε < q := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  obtain ⟨hsp, hci, hamp, hampl, hmap⟩ := hpq 1 q one_pos hkq
  obtain ⟨htop, hdeg⟩ := hδc 1 q one_pos (by omega) hpqδ
  exact along_of_shift hAC hGD hPk hD hII har hb hA.normalForm_baseLattice_le_dualSpan_sup_line hA.semipos.1 hq1 hε hsp hci hamp hampl he0 hmap
    (num_bound hε hqpos hC htop hdeg hqC)
end GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
