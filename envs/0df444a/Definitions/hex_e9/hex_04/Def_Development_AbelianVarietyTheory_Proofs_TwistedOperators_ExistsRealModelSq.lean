-- Prove2me | Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-11T05:27:17.086949+00:00
-- url     : https://prove2.me/theorems/e9040acc-e98a-5477-96b2-1eda4c9856af
-- title:
--   Exists Real Model Sq
-- statement:
--   Definitions and structural lemmas for Exists Real Model Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealModelSq.lean

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowClaim.RealTypeOf
section Wt
variable {ι : Type} [Fintype ι] {n : ℕ}
end Wt
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
def wtTopEquiv : VV ℂ (wt G (.top 0)) ≃ₗ[ℂ] VV ℂ (LaP G) := LinearEquiv.ofEq _ _ (congrArg (VV ℂ) (wt_top_eq G))
def colFun (θ : InfFam D) (ξ : Module.Dual ℂ (coefPlus G θ).W) : Module.Dual ℂ (VV ℂ (wt G (.top 0))) :=
  ξ ∘ₗ (GlobalTheory.CoefModel.toHilb (LaP G) (posDef_dual G)).toLinearMap ∘ₗ (wtTopEquiv G).toLinearMap
end GlobalTheory.RowClaim.RealTypeOf
namespace GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end GlobalTheory.RowClaim.RealTypeOf
namespace GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
def castGL {N n : ℕ} (h : N = n) : GL (Fin N) ℂ →* GL (Fin n) ℂ := h ▸ MonoidHom.id _
variable {D : D7}
end GlobalTheory.RowClaim.RealTypeOf
namespace GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end GlobalTheory.RowClaim.RealTypeOf


