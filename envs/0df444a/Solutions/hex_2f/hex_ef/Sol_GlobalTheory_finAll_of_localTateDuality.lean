-- Prove2me | solution 1 for GlobalTheory.finAll_of_localTateDuality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:50.517957+00:00
-- url     : https://prove2.me/submissions/452f8849-c93a-44a9-89a3-8a07db5c694a

import Mathlib
import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_d9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRingStatement
import Definitions.hex_7b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateFinitenessAllOfLocalTateDuality
import Theorems.hex_37.hex_16.Thm_Formalism_MainNotions_LargeLevelLemmas_tate_h1_finite_of_all_coefficients
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_T_finite_H1_period_datum
import Theorems.hex_32.hex_22.Thm_GlobalTheory_T_padicIntegers_finiteExt_goodCoefficientRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.FinAll D := by
  intro hT D i w hw C
  exact Formalism.MainNotions.LargeLevelLemmas.tate_h1_finite_of_all_coefficients _ _ _
    (GlobalTheory.T.finite_H1_period_datum hT (D.nd.l i) (D.loc (D.nd.l i)) (D.nbr i w hw).Kw)
    (GlobalTheory.T.padicIntegers_finiteExt_goodCoefficientRing (D.nd.l i) C.LL)
end GlobalTheory
