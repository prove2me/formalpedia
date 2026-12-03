-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_top_nonpos_dfe529704a2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:26:58.819131+00:00
-- url     : https://prove2.me/submissions/a9be9a10-dd62-4312-ada3-d17f9ba87bd9

import Mathlib
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_21.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsAmpleVNefOnFibres
import Definitions.hex_69.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PAmpleCountAlongMultiplesX
import Theorems.hex_2f.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Targets_AmpleCountAlongMultiples_statementB_2328896afdcc
import Theorems.hex_d3.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_charZero_of_horizontal_fbf104fede29
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5
import Theorems.hex_59.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_statementB_e0102c0e88a0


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace AmpleCountAlongMultiples
theorem _root_.solution (hBig : NefBigCountAlongMultiples.Statement) (hPk : PackingStatement)
    (hN : ShiftNefBig.Statement) (hV : ShiftVolumeBound.Statement) (hI : ShiftIntersectionPolynomial.Statement)
    (hG : ShiftDegreePolynomial.Statement)
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {D : ℕ} {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {P0 : Ideal (MRing ι)}
    {II : IntersectionSystem} (hD : 1 ≤ D) (hII : IsIntersectionSystem II)
    (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y) (hP0 : P0 ≤ mCoordIdeal y)
    (hs : IsSemipositiveRel P0 (mCoordIdeal y) A) (hnef : NefOnFibres (mCoordIdeal y) A.a)
    (hc : IsConjInvariantH A) (hdeg : genDeg (mCoordIdeal y) D A.a ≤ 0) :
    II K ι (mCoordIdeal y) (D + 1) (fun _ => A) ≤ 0 := by
  have : CharZero Ω := ArithmeticVolumeDegreeZero.charZero_of_horizontal y har.2.2.1
  have hB := AmpleCountAlongMultiples.statementB hBig hPk
  obtain ⟨C, hC0, hC⟩ := hV K ι Ω y D A P0 hD har hb hP0 hs hnef hc
  obtain ⟨p, hpdeg, hpc, hp⟩ := hI K ι II (mCoordIdeal y) (D + 1) A (fsH ι) hII har hs.1
    (GroundTheory.Heights₂.Heights.Inter.isSmoothHerm_ofMetrics_fs 1)
  obtain ⟨r, hrdeg, hrc, hr⟩ := hG K ι (mCoordIdeal y) D A.a ((1 : ℤ) • (fsH ι).a) har
  have hbound : ∀ q : ℕ, 1 ≤ q → p.eval (q : ℝ) ≤ C * ((q : ℝ) + 1) * r.eval (q : ℝ) := by
    intro q hq
    rw [← hp q, ← hr q]
    exact (hB K ι Ω y D _ P0 II hD hII har hb (hN K ι Ω y D A P0 hD har hb hP0 hs hnef hc q hq)).trans (hC q hq)
  rw [← hpc]
  exact ArithmeticVolumeDegreeZero.coeff_le_of_eval_le_mul p r hC0 hpdeg hrdeg (by rw [hrc]; exact_mod_cast hdeg) hbound
end AmpleCountAlongMultiples
end GroundTheory.Heights₂.Heights.Targets
