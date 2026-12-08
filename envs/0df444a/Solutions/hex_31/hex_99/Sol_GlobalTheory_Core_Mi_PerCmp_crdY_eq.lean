-- Prove2me | solution 1 for GlobalTheory.Core.Mi.PerCmp.crdY_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:17:11.444496+00:00
-- url     : https://prove2.me/submissions/2d795b14-bcde-4562-8c3d-e17b4c967d5e

import Mathlib
import Definitions.hex_33.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_ConjugacyTypeUnfolding
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CexpTwoPiINegInvNatSmulAddStar
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemFlagUnipotentRadicalIffSecondModel
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RangeBesselAnisotropicEmbeddingEqSecondModelSubg
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramEqOfInst
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StarEqHostConj
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_36.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslateToSecondModelCuspFormMapValueAutomorphi
import Definitions.hex_b3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslationInvariant
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_f6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrorExponentStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.MixPer GlobalTheory.MixModel MeasureTheory
  GlobalTheory.Core.Mi GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyTypeUnfolding Formalism.L2.SG.InstExistsPf Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Matrix
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.PerCmp
namespace GlobalTheory.Core.Mi.PerCmp
theorem _root_.solution {D : D7} {I : Formalism.MainNotions.S.AutInst} (h : I = instOf D) (ιE : I.E ≃+* D.host.E)
    (hι : ∀ y, ιE y ≍ y) (hr : (D.sp.Y 0).rank = I.n) (x : Fin I.n → I.E) :
    crdY h x = fun k => ιE (x (Fin.cast hr k)) := by
  subst h; funext k; exact (eq_of_heq (hι _)).symm
end GlobalTheory.Core.Mi.PerCmp
