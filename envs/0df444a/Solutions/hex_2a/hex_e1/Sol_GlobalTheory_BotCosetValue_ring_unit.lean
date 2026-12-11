-- Prove2me | solution 1 for GlobalTheory.BotCosetValue.ring_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:20.555699+00:00
-- url     : https://prove2.me/submissions/fc7ceed1-13c6-414d-b695-c2fea5f9ec6d

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_bb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondUnitBlockCosetRootOfUnity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7f.hex_81.Thm_Formalism_L2_Th1_A_ZSer_ring_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_29.hex_ad.Thm_GlobalTheory_BotFinLevel_ring_mul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.BotCosetValue
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Formalism.L2.DIV GlobalTheory.StdFrames
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.BotCosetValue
theorem _root_.solution {R : Type} [CommRing R] {ε ξ ξ' : R} (hε : ε * ε = ε) (hξ : ξ * ξ' = 1) {k : ℕ} (β : GL (Fin k) R) :
    (1 - ε + ε * ((ε * ξ) • (β⁻¹).1).det) * (1 - ε + ε * ((ε * ξ') • β.1).det) = 1 := by
  have h1 : ε * ξ' * (ε * ξ) = ε := by linear_combination ξ * ξ' * hε + ε * hξ
  rw [GlobalTheory.BotFinLevel.ring_mul hε, ← Matrix.det_mul, Matrix.smul_mul, Matrix.mul_smul, Units.inv_mul, smul_smul, mul_comm (ε * ξ),
    h1, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_succ', IsIdempotentElem.pow_succ_eq _ hε, sub_add_cancel]
end GlobalTheory.BotCosetValue
