-- Prove2me | solution 1 for GlobalTheory.T.jN2_eq_normSq_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:50:09.223082+00:00
-- url     : https://prove2.me/submissions/fb0e6a85-48b2-45b9-bd4e-e7f2f5bb4f83

import Mathlib
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a7.hex_fc.Thm_GlobalTheory_jN2_eq_normSq_base_besselNormSq_eq_bigCellNormSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), TBB.jN2 p F = B.normSq p.T.base F := by
  first | exact @GlobalTheory.jN2_eq_normSq_base.besselNormSq_eq_bigCellNormSq | exact GlobalTheory.jN2_eq_normSq_base.besselNormSq_eq_bigCellNormSq | (intros; apply GlobalTheory.jN2_eq_normSq_base.besselNormSq_eq_bigCellNormSq <;> assumption)
end _root_.GlobalTheory.T
