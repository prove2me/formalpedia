-- Prove2me | solution 1 for GlobalTheory.LevelTr.infPart_actO_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:58:34.337749+00:00
-- url     : https://prove2.me/submissions/6c20a423-e3e2-4da5-92c5-b8f1c277f56b

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory GlobalTheory.LevelTr
open GlobalTheory.BotClassDict
open scoped TensorProduct
theorem solution {D : D7} (S T : HSp D) (r : D.host.E) (g : GA D S) (h : GA D T) (hg : g ∈ GfC S)
    (hh : h ∈ GfC T) (z z' : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    (actO S T g h (finPt rfl rfl r z) - finPt rfl rfl r z').map (infPart D) = 0 := by
  have key : ∀ (V : HSp D) (g : GA D V), g ∈ GfC V →
      (Formalism.L2.Theta.mt V g).map (infPart D) = 1 := by
    intro V g hg
    have := (MonoidHom.mem_ker).1 hg
    have h2 := congrArg Units.val this
    simpa [Formalism.L2.Theta.infHom, Formalism.L2.Theta.mt, Formalism.UG.bc, Formalism.L2.Theta.infPart] using h2
  have fin0 : ∀ (r : D.host.E) (z : Matrix (Fin T.rank) (Fin S.rank) D.host.E),
      (finPt (D := D) (S := S) (T := T) rfl rfl r z).map (infPart D) = 0 := by
    intro r z
    ext i j
    simp only [finPt, VacUnique.finRat, pairA, Formalism.L2.Theta.infPart, fstA, Matrix.map_apply, Matrix.zero_apply]
    show (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E))
      ((0, 1) ⊗ₜ[D.host.F] (-(r⁻¹ * z i j))) = 0
    refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
    exact (congrArg (· ⊗ₜ[D.host.F] (AlgHom.id D.host.F D.host.E) (-(r⁻¹ * z i j))) (show (fstA D.host.F) ((0, 1) : AF D.host.F) = 0 from rfl)).trans (TensorProduct.zero_tmul _ _)
  have hg' : g⁻¹ ∈ GfC S := inv_mem hg
  show Matrix.map (Formalism.L2.Theta.mt T h * finPt (D := D) (S := S) (T := T) rfl rfl r z * Formalism.L2.Theta.mt S g⁻¹ - finPt (D := D) (S := S) (T := T) rfl rfl r z') (infPart D) = 0
  rw [Matrix.map_sub _ (map_sub (infPart D)), Matrix.map_mul, Matrix.map_mul, fin0, fin0]
  simp

