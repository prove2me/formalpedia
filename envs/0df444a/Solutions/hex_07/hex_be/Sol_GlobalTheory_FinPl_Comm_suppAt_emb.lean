-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.suppAt_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:36:39.351987+00:00
-- url     : https://prove2.me/submissions/6aec96e6-3f2c-47c5-a98f-50ab3e71e02c

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToFourierJacobiHandedFamilyContinuousAutomStatement
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarianStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_df.hex_23.Thm_GlobalTheory_MixModel_OrthDec_mt_emb
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {p : SplitPt D k}
namespace GlobalTheory.FinPl.Comm
theorem _root_.solution {S₀ A L : HSp D} (o : OrthDec S₀ A L) {e : AE D} {a : GA D A} (ha : SuppAt e A a) :
    SuppAt e S₀ (o.emb (a, 1)) := by
  have e1 : mt S₀ (o.emb (a, 1)) - 1 = o.jA ⬝ (mt A a - 1) ⬝ o.pA := by
    rw [o.mt_emb, mt_one, Matrix.mul_one, ← o.sum_eq_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have e2 : (e + cA D e) • (mt A a - 1) = mt A a - 1 := by
    ext i j; exact ha i j
  intro i j
  have : (e + cA D e) • (mt S₀ (o.emb (a, 1)) - 1) = mt S₀ (o.emb (a, 1)) - 1 := by
    rw [e1, ← Matrix.smul_mul, ← Matrix.mul_smul, e2]
  exact congrFun (congrFun this i) j
end GlobalTheory.FinPl.Comm
