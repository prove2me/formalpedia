-- Prove2me | solution 1 for Formalism.L2.SG.ThmBUseR.pointSum_of_B3R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:06:59.638517+00:00
-- url     : https://prove2.me/submissions/aaa7544b-b0c1-4f64-a537-c65fbc5bcd0f

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUseR
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmBUseR
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
  {Cl Nu : Type} (N : PN.NGData τ D.host.E D.R.rS Cl Nu)
namespace Formalism.L2.SG.ThmBUseR
theorem _root_.solution {Ch Cg Cb : ℝ} {T T' A : ℕ} {b TB : ℝ} (hB3 : theoremBRotated D (A : ℝ) Ch Cg Cb)
    (hJ0 : ∀ γ, 0 ≤ N.jacobianSquareBound γ) (hTB : 0 ≤ TB) (h : TiesR X N Ch Cg T T' b A Cb TB) :
    PN.PointSumInput X N (A * (D.R.rS + 1) ^ 2) TB := by
  classical
  obtain ⟨Bd, Cw, Cj, hCw, hCj, hgap, hPt, hWt, hJ, hN⟩ := h
  intro S hS

  have hPt' : ∀ γ : S, ∃ w : Point D.host.E (D.R.rS + 1),
      Formalism.L2.SG.RowsConc.toPts w = γ.1 ∧ Formalism.L2.SG.ThmBUse.IsRowPt D T T' w :=
    fun γ => hPt γ.1 (hS γ.1 γ.2)
  choose w hw hwr using hPt'

  have key : ∀ γ : S, ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ.1 * N.n γ.1 * (N.NG γ.1 * N.ND γ.1) ^ (A * (D.R.rS + 1) ^ 2) * N.jacobianSquareBound γ.1) ≤
      ENNReal.ofReal (Cw * Cj) * (ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSqR D Bd (w γ)) := by
    intro γ
    have hγ := hS γ.1 γ.2
    have h1 := hWt γ.1 (w γ) hγ (hw γ) (hwr γ)
    have h2 := hJ γ.1 (w γ) hγ (hw γ) (hwr γ)
    calc _ ≤ ENNReal.ofReal (Cw * (wPt D (w γ) * ptWeightG D (rhoReal D) T T' (w γ).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * N.jacobianSquareBound γ.1) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (hJ0 γ.1))
      _ = ENNReal.ofReal Cw * ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * ENNReal.ofReal (N.jacobianSquareBound γ.1) := by
          rw [ENNReal.ofReal_mul' (hJ0 γ.1), ENNReal.ofReal_mul hCw]
      _ ≤ ENNReal.ofReal Cw * ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * (ENNReal.ofReal Cj * JSqR D Bd (w γ)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hCw]; ring

  have hinj : Function.Injective (fun γ : S =>
      (⟨w γ, (show IsBPt D T T' (w γ) ∧ _ from hwr γ).1⟩ :
        {p : Point D.host.E (D.R.rS + 1) // IsBPt D T T' p})) := by
    intro a b hab
    have hab' : w a = w b := congrArg Subtype.val hab
    apply Subtype.ext
    rw [← hw a, ← hw b, hab']
  have hpart : ∑' γ : S, ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSqR D Bd (w γ) ≤
      BSumR D Bd (fun γ => normWt D T T' γ ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun p : {p : Point D.host.E (D.R.rS + 1) // IsBPt D T T' p} =>
        ENNReal.ofReal (wPt D p.1 * ptWeightG D (rhoReal D) T T' (p.1).1 *
              normWt D T T' p.1 ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSqR D Bd p.1)
  have htot : ∑ γ : S, ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ.1 * N.n γ.1 * (N.NG γ.1 * N.ND γ.1) ^ (A * (D.R.rS + 1) ^ 2) * N.jacobianSquareBound γ.1) ≤ ENNReal.ofReal TB :=
    calc _ ≤ ∑ γ : S, ENNReal.ofReal (Cw * Cj) * (ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSqR D Bd (w γ)) :=
          Finset.sum_le_sum fun γ _ => key γ
      _ = ENNReal.ofReal (Cw * Cj) * ∑' γ : S, ENNReal.ofReal (wPt D (w γ) * ptWeightG D (rhoReal D) T T' ((w γ)).1 *
              normWt D T T' (w γ) ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) * JSqR D Bd (w γ) := by
          rw [tsum_fintype, Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Cw * Cj) *
          BSumR D Bd (fun γ => normWt D T T' γ ^ ((A : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2)) := by gcongr
      _ ≤ ENNReal.ofReal (Cw * Cj) *
          (ENNReal.ofReal (Real.exp (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5 * (Fintype.card D.what₂.Tau : ℝ) *
            Real.log b)) * jSqG D Bd) := by gcongr; exact hB3 T T' b Bd hgap
      _ ≤ ENNReal.ofReal TB := hN

  rw [← Finset.sum_coe_sort S]
  calc _ ≤ ∑ γ : S, (ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ.1 * N.n γ.1 * (N.NG γ.1 * N.ND γ.1) ^ (A * (D.R.rS + 1) ^ 2) * N.jacobianSquareBound γ.1)).toReal :=
        Finset.sum_le_sum fun γ _ => by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    _ = (∑ γ : S, ENNReal.ofReal (Formalism.HermitianLatticeCounting.ExpansionTerms.blockMinorWeight γ.1 * N.n γ.1 * (N.NG γ.1 * N.ND γ.1) ^ (A * (D.R.rS + 1) ^ 2) * N.jacobianSquareBound γ.1)).toReal :=
        (ENNReal.toReal_sum fun γ _ => ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal TB).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    _ = TB := ENNReal.toReal_ofReal hTB
end Formalism.L2.SG.ThmBUseR
