-- Prove2me | solution 1 for GlobalTheory.MovedDat.isHalf_actO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:56.496091+00:00
-- url     : https://prove2.me/submissions/1312dbb3-37d7-4577-ba86-7e649d8729ba

import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_8c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RdAt
import Definitions.hex_20.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralFiniteAdeleOfSplitPlaceComponentsStatement
import Definitions.hex_e7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionAtLevelPlaceStatement
import Definitions.hex_66.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLocalFactorEqIteratedChainDatumStatement
import Definitions.hex_cd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalGroupsMatrixReadingStatement
import Definitions.hex_19.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DescentDataStepExponents
import Theorems.hex_bf.hex_98.Thm_GlobalTheory_MovedDat_mt_inv_mul
import Theorems.hex_60.hex_62.Thm_GlobalTheory_MovedDat_isHalf_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
noncomputable section
open GlobalTheory GlobalTheory.MovedDat
open GlobalTheory.LocMod.StepVec
namespace GlobalTheory.MovedDat
theorem _root_.solution {D : D7} (S T : HSp D) (g : GA D S) (h : GA D T) (e : AE D) (x : WO S T) :
    IsHalf e (actO S T g h x) ↔ IsHalf e x := by
  constructor
  · intro hx
    have e1 : x = actO S T g⁻¹ h⁻¹ (actO S T g h x) := by
      unfold actO
      rw [inv_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul, Matrix.mul_assoc,
        mt_inv_mul, Matrix.mul_one]
    rw [e1]
    exact isHalf_mul e _ _ _ hx
  · intro hx
    exact isHalf_mul e _ _ _ hx
end GlobalTheory.MovedDat
