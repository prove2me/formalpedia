-- Prove2me | solution 1 for GlobalTheory.SgnFun.isCuspFun_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:52.829668+00:00
-- url     : https://prove2.me/submissions/74c346a7-1bf1-4ca2-b77b-ef503e1154b5

import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Theorems.hex_2c.hex_bf.Thm_GlobalTheory_Grid_continuous_ofSgn
import Theorems.hex_1d.hex_d7.Thm_GlobalTheory_Grid_continuous_ofSgn_symm
import Theorems.hex_0d.hex_dd.Thm_GlobalTheory_SgnFun_cusp_transport
import Theorems.hex_3a.hex_9a.Thm_GlobalTheory_SgnFun_mem_closure_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Grid
variable {D : D7}
section Sign
variable {E : Type} [Field E] [NumberField E] [StarRing E]
private theorem portHelper7be31b99834e (V : Formalism.BasicNotions.HSpace E) : (neg V).gram = -V.gram := rfl
end Sign
end GlobalTheory.Grid
end
end


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
private theorem portHelpere72100f7d49e {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) :
    IsIsoFrame (sgn true V) C ↔ IsIsoFrame V C := by
  unfold IsIsoFrame
  rw [GlobalTheory.Grid.portHelper7be31b99834e, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]
end GlobalTheory.SgnFun
end
end


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
namespace GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
private theorem portHelper95892c0c4544 {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (g : GA D (sgn true V)) :
    g ∈ NI (sgn true V) C ↔ ofSgn true V g ∈ NI V C := by
  unfold NI
  refine mem_closure_equiv (ofSgn true V) (fun x => ?_) g
  have e2 : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * (sgn true V).gram =
      -(Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram) := by
    rw [GlobalTheory.Grid.portHelper7be31b99834e, Matrix.mul_neg]
  simp only [Set.mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun y => imp_congr ?_ Iff.rfl))
  · rw [e2, Matrix.map_neg _ (fun a => map_neg _ a), Matrix.neg_mul, neg_eq_zero]
    rfl
  · rw [e2, Matrix.neg_mulVec, neg_eq_zero]
end GlobalTheory.SgnFun
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}

theorem solution (hL : SgnLaw θ true V) (φ : GA D V → ℂ) :
    IsCuspFun (sgn true V) (fun g => φ (ofSgn true V g)) ↔ IsCuspFun V φ := by
  constructor
  · intro h r C hC μ 𝓕 hμ h𝓕 g
    have := cusp_transport (ofSgn true V).symm (continuous_ofSgn_symm true V)
      (by rw [MulEquiv.symm_symm]; exact continuous_ofSgn true V)
      (fun x => by rw [hL.rat]; simp) C C (fun x => by rw [GlobalTheory.SgnFun.portHelper95892c0c4544]; simp)
      (fun g => φ (ofSgn true V g)) (h r C ((GlobalTheory.SgnFun.portHelpere72100f7d49e (V := V) C).2 hC)) μ 𝓕 hμ h𝓕 g
    simpa using this
  · intro h r C hC μ 𝓕 hμ h𝓕 g
    exact cusp_transport (ofSgn true V) (continuous_ofSgn true V) (continuous_ofSgn_symm true V)
      hL.rat C C (GlobalTheory.SgnFun.portHelper95892c0c4544 (V := V) C) φ (h r C ((GlobalTheory.SgnFun.portHelpere72100f7d49e (V := V) C).1 hC)) μ 𝓕 hμ h𝓕 g
