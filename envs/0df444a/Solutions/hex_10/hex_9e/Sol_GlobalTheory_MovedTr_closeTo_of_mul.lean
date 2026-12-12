-- Prove2me | solution 1 for GlobalTheory.MovedTr.closeTo_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:10:50.830385+00:00
-- url     : https://prove2.me/submissions/1bef219b-9aa4-49d8-8fd7-dcfde9e15b3a

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_47.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevelStatement
import Definitions.hex_c2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharHalfSymplecticMovedFinitePointTriviaStatement
import Definitions.hex_93.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelCurvePhaseEqOfCloseStatement
import Definitions.hex_38.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairMovesPhasedHeisenbergTranslate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MovedTr
variable {D : D7}
namespace GlobalTheory.MovedTr
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {N N' : ℕ} {k m : ℕ} {g : GL (Fin N) (Formalism.MainNotions.StandardLatticesGL3.AE D)}
    {g' : GL (Fin N') (Formalism.MainNotions.StandardLatticesGL3.AE D)} {z z' : Matrix (Fin N') (Fin N) D.host.E}
    (h : Formalism.MainNotions.StandardLatticesGL3.CloseTo D cc (k * m) g g' z z') : Formalism.MainNotions.StandardLatticesGL3.CloseTo D cc m g g' z z' := by
  intro i j
  obtain ⟨t, ht, e⟩ := h i j
  refine ⟨(k : Formalism.MainNotions.StandardLatticesGL3.AE D) * t, ?_, ?_⟩
  · have : (k : Formalism.MainNotions.StandardLatticesGL3.AE D) * t = k • t := by rw [nsmul_eq_mul]
    rw [this]; exact AddSubgroup.nsmul_mem _ ht k
  · rw [e]; push_cast; ring
end GlobalTheory.MovedTr
