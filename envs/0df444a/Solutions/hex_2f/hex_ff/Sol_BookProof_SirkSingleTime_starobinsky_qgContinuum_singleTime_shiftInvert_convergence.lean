-- Prove2me | solution 1 for BookProof.SirkSingleTime.starobinsky_qgContinuum_singleTime_shiftInvert_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:21:18.457612+00:00
-- url     : https://prove2.me/submissions/9cf204d2-d3ed-426b-b383-eac15b2d9a28

-- Generated from ChapterSirkSingleTimeShift.lean — theorem BookProof.SirkSingleTime.starobinsky_qgContinuum_singleTime_shiftInvert_convergence
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_12.hex_1b.Def_ChapterQgBrstDerivativeGauge
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance

import Theorems.hex_1d.hex_0b.Thm_BookProof_SirkSingleTime_qgOuterFock_singleTime_shiftInvert_convergence
import Theorems.hex_a7.hex_e5.Thm_BookProof_QgTruncationResolvent_momWindow_exhausts
open BookProof.EsaClosure
open BookProof.HashimotoShiftInvert
open BookProof.SirkSingleTime
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgTruncationResolvent
open BookProof.QgBrstDerivativeGauge
open BookProof.QgContinuumModeInstance


open scoped InnerProductSpace


open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.HashimotoShiftInvert

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {T : UnboundedSelfAdjoint E} {S : ℕ → UnboundedSelfAdjoint E}
variable {Fin' : Type*} [NormedAddCommGroup Fin'] [InnerProductSpace ℂ Fin'] [CompleteSpace Fin']
variable {ι : Type*}

theorem solution (M alpha : ℝ)
    (halpha : 0 < alpha) (g : ℝ) :
    ∃ (T : UnboundedSelfAdjoint (Sec CMode)) (S : ℕ → UnboundedSelfAdjoint (Sec CMode)),
      IsSelfAdjointExtension
          (secHam (starobinskyWall M alpha halpha) (qgContinuumModes g)) T.op ∧
        (∀ n, IsSelfAdjointExtension (secHam (starobinskyWall M alpha halpha)
          (truncModes (qgContinuumModes g) (momWindow n))) (S n).op) ∧
        (∀ l : ℝ, l ≠ 0 →
          IsShiftInvertC T.op (((l : ℝ) : ℂ) * Complex.I) (-(T.resCLM l)) ∧
            (∀ n, IsShiftInvertC (S n).op (((l : ℝ) : ℂ) * Complex.I) (-((S n).resCLM l))) ∧
            ∀ u : Sec CMode,
              Tendsto (fun n => -((S n).resCLM l u)) atTop (𝓝 (-(T.resCLM l u)))) ∧
        ∀ (v : Sec CMode) (t : ℝ),
          Tendsto (fun n => (S n).stoneU t v) atTop (𝓝 (T.stoneU t v)) := by
  exact BookProof.SirkSingleTime.qgOuterFock_singleTime_shiftInvert_convergence
    (starobinskyWall M alpha halpha) (qgContinuumModes g) momWindow
    BookProof.QgTruncationResolvent.momWindow_exhausts

