-- Prove2me | solution 1 for GlobalTheory.RawLift.finSum_of_rallis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:41.03969+00:00
-- url     : https://prove2.me/submissions/bf2a9d5b-93fc-45e1-9a07-9433b2b923e7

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
import Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisVec
import Theorems.hex_d3.hex_35.Thm_GlobalTheory_RawLift_finSumAt_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open GlobalTheory GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.RawLift
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → RallisConv D → ∀ i t, AdjFormula R i t → LevFix R i t → FactInf R i t → RealLow R i t → VecNe R i t → LevProd R i → TransLaws R i → FinSum R i t :=
  fun hC _ _ _ _ _ _ _ _ _ _ _ R F hL _ hRal i t hAdj hLF hFI hRL hVN hLP hTL th hth μ 𝓕 hμ =>
    finSumAt_of hC R F hL hRal i t hAdj hLF hFI hRL hVN hLP hTL th hth μ 𝓕 hμ
end GlobalTheory.RawLift
