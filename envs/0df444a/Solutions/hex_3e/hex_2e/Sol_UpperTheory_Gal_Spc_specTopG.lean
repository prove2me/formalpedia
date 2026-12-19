-- Prove2me | solution 1 for UpperTheory.Gal.Spc.specTopG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:57:57.987646+00:00
-- url     : https://prove2.me/submissions/5695347b-4d1b-4199-a087-26980467e9ef

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_b7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecData
import Definitions.hex_ee.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryInertOddPrime
import Definitions.hex_2c.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_RelIndexNeZeroOfOpen
import Definitions.hex_c1.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_CnjApply
import Definitions.hex_a6.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ValOfNotMem
import Definitions.hex_c4.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecTopG
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_12.hex_79.Thm_Formalism_L2_Host_LevelTied_prime
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a7.hex_b9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTowerRecognition_ThetaSeriesSt_prime
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_da.hex_50.Thm_UpperTheory_Gal_Spc_auxiliary_prime_holds
import Theorems.hex_9b.hex_ff.Thm_UpperTheory_Gal_Spc_plTr
import Theorems.hex_d6.hex_40.Thm_UpperTheory_Gal_Spc_regTr
import Theorems.hex_5b.hex_31.Thm_UpperTheory_Gal_Spc_specData
import Theorems.hex_c4.hex_75.Thm_UpperTheory_Gal_Spc_tyEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Gal.Spc
theorem _root_.solution :
    UpperTheory.Gal.Int.Geo.Pl.WtOf → UpperTheory.Gal.Spc.SpecTopG := by
  intro hW E _ _ _ A n p _ S F x U w₀ Up V hodd hsc hgen hoff hq X
  obtain ⟨r, W, hrX, haux⟩ := UpperTheory.Gal.Spc.auxiliary_prime_holds E A n p S x U w₀ Up V hgen X
  refine ⟨r, haux.prime, hrX, haux.ne, ?_⟩
  intro N hrN hst J g θ hseen
  obtain ⟨L, hw, Ty, hTy⟩ := UpperTheory.Gal.Spc.tyEx E A n p S F x U w₀ Up V hoff r W haux N hrN hst
  have hx : UpperTheory.Gal.Spc.Extra S F.j := by
    rw [F.j_tr]
    exact ⟨fun w hp => UpperTheory.Gal.Spc.plTr E A n p S F.tr w hp,
      fun q hq' hqp g hg => UpperTheory.Gal.Spc.regTr E A n p S F.tr q hq' hqp g hg⟩
  exact UpperTheory.Gal.Spc.specData hW E A n p S F x U w₀ Up V hodd hsc hgen hoff hq r W haux N hrN hst
    L hw Ty hTy hx J g θ hseen
end UpperTheory.Gal.Spc
