-- Prove2me | solution 1 for GlobalTheory.RowClaim.RealTypeOf.co_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:24.86053+00:00
-- url     : https://prove2.me/submissions/98be494a-d1c7-4335-bac3-10cdf1dc9962

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_9a.hex_97.Thm_GlobalTheory_RowClaim_RealTypeOf_exists_real_model_sq
import Theorems.hex_82.hex_e3.Thm_GlobalTheory_RowClaim_RealTypeOf_rhoK_rename
import Theorems.hex_34.hex_68.Thm_GlobalTheory_RowClaim_RealTypeOf_co_eq_of
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4f.hex_ae.Thm_GlobalTheory_ChiGrid_parV_zero
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_08.hex_34.Thm_GlobalTheory_ForcedWeights_lamRForced
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_92.hex_d2.Thm_GlobalTheory_FunObj_wtOf_entries_eq
import Theorems.hex_0b.hex_98.Thm_GlobalTheory_Grid_parV_zero
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.RowClaim.RealTypeOf
theorem _root_.solution (ch : Choice R) (hc : R.cX.Is) (u : GA D D.sp.X')
    (hu : u ∈ GinfC D.sp.X') (w : R.cX.W) :
    ch.S.co (R.cX.ρ u w) = rhoK (listedWt ch.G (.grid 0 D.R.m))
      (fun τ => castGL (rank_zero_m ch.G) (realGL ch.W.θ D.sp.X' u τ)) (ch.S.co w) := by
  have hF := GlobalTheory.ForcedWeights.lamRForced D
  obtain ⟨gram, c₀, c₁, ht, hco⟩ := ch.S.co_is
  obtain ⟨e, he, hre⟩ := exists_real_model_sq D.sp.X' ch.W.θ R.cX _ c₀ ch.W.θ_is hc ht.mapR
  obtain ⟨x, rfl⟩ := e.surjective w
  have hw : ∀ τ a, (listedWt ch.G (.grid 0 D.R.m) τ).w (Fin.cast (rank_zero_m ch.G) a) =
      (Bridge.lamRdef (Ptw D) τ).w a := fun τ a => by
    change (wtOf _ (GlobalTheory.SignedHC.entries (parV D ch.sc.cGap 0 D.R.m τ))).w _ = _
    rw [parV_zero D ch.sc.cGap le_rfl τ]
    exact wtOf_entries_eq (rank_zero_m ch.G) (hF τ) a
  rw [hre u hu x]
  refine Subtype.ext ?_
  rw [co_eq_of ch c₀ hco e he, rhoK_rename (rank_zero_m ch.G) _ _ hw _ x _ (co_eq_of ch c₀ hco e he x)]
end GlobalTheory.RowClaim.RealTypeOf
