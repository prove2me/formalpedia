-- Prove2me | solution 1 for GlobalTheory.LFun.Orbit.labInd_eq_dosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:47.655058+00:00
-- url     : https://prove2.me/submissions/fb3f5381-b1af-4941-bb30-9b6d867499ca

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricFunctionInverseInvariant
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeylConjugateOfUnitarySatakeDiagDoubleCosets
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_17.hex_78.Thm_GlobalTheory_InertThetaCompare_mono_injective
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_LGrp_bcParam_of_weylConj
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Orbit
open GlobalTheory.InertThetaCompare (mono mono_injective)
open GlobalTheory.LGrp (WeylConjU)
variable {m : ℕ}
open Formalism.UG GlobalTheory.InertThetaCompare
open GlobalTheory.LGrp (bcParam bcParam_of_weylConj)
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n q : ℕ} {ϖ ϖ' : L}
namespace GlobalTheory.LFun.Orbit
theorem _root_.solution {d : List ℤ} {t : GU σ n}
    (ht : t.1.1 = Matrix.diagonal fun i : Fin n => ϖ ^ d.getD i.1 0) : labInd σ n ϖ d = dosetInd ℂ (KU σ n) t := by
  unfold labInd dosetInd
  congr 1
  ext g
  rw [DoubleCoset.mem_doubleCoset, ← ht]
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => ?_
  rw [Subtype.ext_iff, Units.ext_iff]
  rfl
end GlobalTheory.LFun.Orbit
