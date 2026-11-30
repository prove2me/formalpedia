-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurable_sizeQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:34.896344+00:00
-- url     : https://prove2.me/submissions/455801eb-38bf-4e4d-b165-997b5d8efaa9

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_93.hex_f0.Thm_GlobalTheory_FlagMeas_measurable_deg
import Theorems.hex_91.hex_11.Thm_GlobalTheory_FlagMeas_isLat
import Theorems.hex_29.hex_24.Thm_Formalism_F_covol_pos
import Theorems.hex_1e.hex_58.Thm_Formalism_F_degQuot
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (A B : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hA : A.FG)
    (h : ∀ x, IsSat (rho I x) A B) (hne : B ≠ A) :
    Measurable fun x : I.GA => sizeQ (bas I) (frm I x) A B := by
  have hB : B.FG := Submodule.FG.of_le hA (h 1).1
  have key : ∀ x : I.GA, sizeQ (bas I) (frm I x) A B =
      ((2 : ℝ) ^ ((nPl I.E : ℝ) * ((rkK A : ℝ) - rkK B)) *
        |(NumberField.discr I.E : ℝ)| ^ (-((rkK A : ℝ) - rkK B) / 2) *
        Real.exp (-(deg (rho I x) A - deg (rho I x) B))) ^
        ((1 : ℝ) / (2 * (nPl I.E : ℝ) * ((rkK A : ℝ) - rkK B))) := by
    intro x
    have hL := isLat I x A hA
    have hq := ((Formalism.HN.satBasic _ _ _ (rho I x) A hL).2.2.2.2.2.2.2 B (h x)).2.2
    obtain ⟨hdisc, -, -⟩ := Formalism.F.degQuot _ (zl (rho I x) A) (zl (rho I x) B) hL.2 (h x).2
    have := hdisc
    have hpos := Formalism.F.covol_pos (Formalism.F.quot (zl (rho I x) A) (zl (rho I x) B))
    have hc : Formalism.F.covol (Formalism.F.quot (zl (rho I x) A) (zl (rho I x) B)) =
        Real.exp (-(deg (rho I x) A - deg (rho I x) B)) := by
      rw [← hq]
      show _ = Real.exp (-(-Real.log _))
      rw [neg_neg, Real.exp_log hpos]
    show (2 ^ ((nPl I.E : ℝ) * ((rkK A : ℝ) - rkK B)) *
        |(NumberField.discr I.E : ℝ)| ^ (-((rkK A : ℝ) - rkK B) / 2) *
        Formalism.F.covol (Formalism.F.quot (zl (rho I x) A) (zl (rho I x) B))) ^
        ((1 : ℝ) / (2 * (nPl I.E : ℝ) * ((rkK A : ℝ) - rkK B))) = _
    rw [hc]
  rw [show (fun x : I.GA => sizeQ (bas I) (frm I x) A B) = _ from funext key]
  exact (measurable_const.mul ((measurable_deg I A hA).sub (measurable_deg I B hB)).neg.exp).pow_const _
end GlobalTheory.FlagMeas
