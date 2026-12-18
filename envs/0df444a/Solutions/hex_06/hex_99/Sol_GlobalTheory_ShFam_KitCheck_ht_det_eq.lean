-- Prove2me | solution 1 for GlobalTheory.ShFam.KitCheck.ht_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:37.66571+00:00
-- url     : https://prove2.me/submissions/d35ec163-8c33-483a-a2b7-c9f3cc65227d

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSncStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBettiOfFlatStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Theorems.hex_fa.hex_7e.Thm_GlobalTheory_ShFam_KitCheck_innerPt_spec
import Theorems.hex_8d.hex_9a.Thm_GlobalTheory_ShFam_KitCheck_parOf_detSym
import Theorems.hex_d8.hex_e3.Thm_GlobalTheory_ShFam_KitCheck_metsOf_none_h
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitCheck
variable {D : D7}
variable {st : StFams D} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {L : CmList A} {jC : JC D}
namespace GlobalTheory.ShFam.KitCheck
theorem _root_.solution (x x' : ToroidalCompactificationData s) (Φ : s.Flag) (c : s.Comp) (a : ℕ → Bool) (τ : D.host.E →+* ℂ) :
    (adlOf (Φ.C c) (metsOf x Φ c) (detSym S.Dw a none τ)).ht (innerPt s Φ c) =
      (adlOf (Φ.C c) (metsOf x' Φ c) (detSym S.Dw a none τ)).ht (innerPt s Φ c) := by
  have key : ∀ (σ : D.what₂.LL →+* ℂ) (z : Pts (Φ.C c).Y σ), under z = innerPt s Φ c → ∀ (R : Option ℝ), R = none →
      ∀ n f, (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ c R σ n) f z = (cxSt D.what₂.LL).pn _ σ _ (metsOf x' Φ c R σ n) f z := by
    rintro σ z hz _ rfl n f
    exact congrArg (‖Var.fval (Var.eqn _ z) f z‖ ^ 2 * ·) (metsOf_none_h x x' Φ c σ n (hz ▸ (innerPt_spec Φ c).2) _)
  unfold Adl.ht
  refine congrArg₂ (· / ·) (congrArg Neg.neg (congrArg₂ (· + ·) ?_ rfl)) rfl
  refine Finset.sum_congr rfl fun σ _ => finsum_congr fun z => finsum_congr fun hz => ?_
  exact congrArg₂ (· - ·) (congrArg (Real.log · / 2) (key σ z hz _ (parOf_detSym a τ) _ _)) rfl
end GlobalTheory.ShFam.KitCheck
