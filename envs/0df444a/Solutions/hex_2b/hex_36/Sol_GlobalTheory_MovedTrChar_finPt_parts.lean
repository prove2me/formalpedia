-- Prove2me | solution 1 for GlobalTheory.MovedTrChar.finPt_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:21.148483+00:00
-- url     : https://prove2.me/submissions/d1d8620c-0980-46d2-8fcd-d691c9ac2023

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Definitions.hex_f4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulSymplecticPairingCharacterTrivialStatement
import Definitions.hex_61.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatMulInvIdealLatticeMemIntegralStatement
import Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharHalfSymplecticMovedFinitePointTrivia
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_MovedTrChar_finQ_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_e4.hex_56.Thm_GlobalTheory_BotClassDict_finQ_inclR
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
noncomputable section
open GlobalTheory GlobalTheory.MovedTrChar
open GlobalTheory.BotClassDict (finQ finStd)
open scoped TensorProduct
namespace GlobalTheory.MovedTrChar
theorem _root_.solution {D : D7} (S T : HSp D) (r : D.host.E) (z : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (i : Fin T.rank) (j : Fin S.rank) :
    infPart D (finPt (S := S) (T := T) rfl rfl r z i j) = 0 ∧
      finQ D (finPt (S := S) (T := T) rfl rfl r z i j) = -(Formalism.MainNotions.StandardLatticesGL3.inc D r⁻¹ * Formalism.MainNotions.StandardLatticesGL3.inc D (z i j)) := by
  have e0 : finPt (S := S) (T := T) rfl rfl r z i j = pairA D.host.F 0 1 ⊗ₜ[D.host.F] (-(r⁻¹ * z i j)) := rfl
  rw [e0]
  constructor
  · show fstA D.host.F (pairA D.host.F 0 1) ⊗ₜ[D.host.F] (-(r⁻¹ * z i j)) = 0
    rw [show fstA D.host.F (pairA D.host.F 0 1) = 0 from rfl]
    erw [TensorProduct.zero_tmul]
  · have e1 : finPart D (pairA D.host.F 0 1 ⊗ₜ[D.host.F] (-(r⁻¹ * z i j))) = finPart D (incA D (-(r⁻¹ * z i j))) := rfl
    rw [finQ_eq, e1, ← finQ_eq]
    erw [GlobalTheory.BotClassDict.finQ_inclR]
    rw [RingHom.map_neg, RingHom.map_mul]
end GlobalTheory.MovedTrChar
