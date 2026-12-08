-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.keeps_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:14:41.544621+00:00
-- url     : https://prove2.me/submissions/a13ef120-e7ce-4e49-aa5e-c3c19d0d1bb2

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_LatStabScalar_mt_mul
import Theorems.hex_6d.hex_e6.Thm_GlobalTheory_LatStabScalar_keeps_of_fwd
import Theorems.hex_65.hex_a3.Thm_GlobalTheory_LatStabScalar_keeps_inv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
namespace GlobalTheory.LatStabScalar
theorem _root_.solution {V : HSp D} {L : Set (Fin V.rank → D.host.E)} {a b : GA D V}
    (ha : ∀ y, y ∈ latHat D.host.F D.host.E L ↔ ((Formalism.L2.Theta.mt V a).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E L)
    (hb : ∀ y, y ∈ latHat D.host.F D.host.E L ↔ ((Formalism.L2.Theta.mt V b).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E L) :
    ∀ y, y ∈ latHat D.host.F D.host.E L ↔
      ((Formalism.L2.Theta.mt V (a * b)).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E L := by
  refine keeps_of_fwd (fun y hy => ?_) (fun y hy => ?_)
  · rw [mt_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact (ha _).1 ((hb y).1 hy)
  · rw [mul_inv_rev, mt_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact (keeps_inv hb _).1 ((keeps_inv ha y).1 hy)
end GlobalTheory.LatStabScalar
