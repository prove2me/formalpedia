-- Prove2me | Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisVec
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisVec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T22:27:24.066146+00:00
-- url     : https://prove2.me/theorems/28835243-b1c6-5d58-95d2-81f2c777830f
-- title:
--   Exists Basis Vec
-- statement:
--   Definitions and structural lemmas for Exists Basis Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisVec.lean

import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoMulRankWLt
import Definitions.hex_55.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryFundamentalDomainVolumePosFiniteStatement
import Definitions.hex_4e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurL2PairingRealFiniteTranslateStatement
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralEqTsumRealPointsLevelCosetTranslatesStatement
import Definitions.hex_83.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLowestKTypeMatrixCoeffSqPosStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisIntegrandFactorisesOnLevelCosetStatement
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimKKapAtWcPos
import Definitions.hex_72.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenLevelGroupFiniteAdelic
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
namespace GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def FinSumAt (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (th : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H)
    (μ : Measure (WO (Vc D i) (Wc D i))) (𝓕 : Set (WO (Vc D i) (Wc D i))) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x y,
    HasSum (fun q : GfC (Wc D i) ⧸ (levW R i).subgroupOf (GfC (Wc D i)) =>
      (a : ℂ) * (coef R i t μ 𝓕 (q.out : GfC (Wc D i)) * trPair R i (q.out : GfC (Wc D i)) x y))
      ⟪LinearMap.adjoint th x, LinearMap.adjoint th y⟫_ℂ
end GlobalTheory.RawLift
end


