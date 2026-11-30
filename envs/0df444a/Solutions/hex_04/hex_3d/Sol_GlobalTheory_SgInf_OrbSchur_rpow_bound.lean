-- Prove2me | solution 1 for GlobalTheory.SgInf.OrbSchur.rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:51:01.404215+00:00
-- url     : https://prove2.me/submissions/a6ee6bd4-7c57-418a-b753-f12e6d799d75

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_99.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitOpNormIntegralFiniteOnCompactRegularStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmul
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OrbSchur
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace GlobalTheory.SgInf.OrbSchur
theorem _root_.solution (hG : IsClosedSub k r (GG k r)) {y y' : Mat k r} (hy : y ∈ GG k r) (hy' : y' ∈ GG k r)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    opn y ^ (-a) * opn y' ^ (-a) ≤ opn (y * y'⁻¹) ^ (-b) * opn y ^ (-(a - b)) := by
  obtain ⟨hN, hmul, -⟩ := GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r
  have h1 := (hN y hy).2
  have h2 := (hN y' hy').2
  have h3 := (hN _ (hG.2.2.2.1 y hy _ (hG.2.2.2.2 y' hy'))).2
  have h4 : opn (y * y'⁻¹) ≤ opn y * opn y' := by
    have := hmul y y'⁻¹
    rwa [(hN y' hy').1] at this
  have h5 : (opn y * opn y') ^ (-b) ≤ opn (y * y'⁻¹) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h4 (by linarith)
  have h6 : opn y' ^ (-a) ≤ opn y' ^ (-b) := Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  have h7 : opn y ^ (-a) = opn y ^ (-b) * opn y ^ (-(a - b)) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [Real.mul_rpow (by linarith) (by linarith)] at h5
  have p1 : 0 ≤ opn y ^ (-b) := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ opn y ^ (-(a - b)) := Real.rpow_nonneg (by linarith) _
  calc opn y ^ (-a) * opn y' ^ (-a) = (opn y ^ (-b) * opn y' ^ (-a)) * opn y ^ (-(a - b)) := by
        rw [h7]; ring
    _ ≤ (opn y ^ (-b) * opn y' ^ (-b)) * opn y ^ (-(a - b)) := by gcongr
    _ ≤ _ := by gcongr
end GlobalTheory.SgInf.OrbSchur
