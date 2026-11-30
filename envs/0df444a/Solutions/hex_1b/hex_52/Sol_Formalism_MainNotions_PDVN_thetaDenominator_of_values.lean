-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.thetaDenominator_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:10.568081+00:00
-- url     : https://prove2.me/submissions/bcc28b19-eb68-4699-aa32-84f8ee9a0275

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.MainNotions.PDVN
theorem _root_.solution (X : Loc D) (C : ℝ) (h : ThetaDenominatorValues D X C) : ThetaDenominatorExists D := by
  classical
  obtain ⟨n, -, -, -, h4⟩ := h
  refine ⟨fun i => Finset.univ.sup (fun lam : D.ntw.abelian₂ i => X.cE i lam + n i lam), ?_⟩
  intro i hi Q hQ lam s hs δ
  exact IntAfter.mono (Finset.le_sup (f := fun lam : D.ntw.abelian₂ i => X.cE i lam + n i lam) (Finset.mem_univ lam))
    (h4 i hi Q hQ lam s hs δ)
end Formalism.MainNotions.PDVN
