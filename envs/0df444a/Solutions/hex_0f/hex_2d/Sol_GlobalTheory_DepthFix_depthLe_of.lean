-- Prove2me | solution 1 for GlobalTheory.DepthFix.depthLe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:55.660316+00:00
-- url     : https://prove2.me/submissions/10422b76-e9ba-46eb-b0c2-2bad31b75f94

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctions
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigenOfLocalComponentsFiniteAdelicPair
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifi
import Definitions.hex_c3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentComponentMemFrameStabilizer
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedGridArrowLatticeIffIntegralFrameMatr
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSubProdLe
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Theorems.hex_76.hex_11.Thm_GlobalTheory_DepthFix_char_eq_one
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_58.hex_ad.Thm_GlobalTheory_AdelicUnimod_char_eq_one
import Theorems.hex_8c.hex_7f.Thm_GlobalTheory_ChiGrid_Places_depth_pos
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_3f.hex_1a.Thm_GlobalTheory_Mem_CoefInv_char_eq_one
import Theorems.hex_43.hex_09.Thm_GlobalTheory_SuppLocal_supp_iff
import Theorems.hex_8b.hex_f0.Thm_GlobalTheory_UnitaryCharacter_char_eq_one
import Theorems.hex_ec.hex_40.Thm_GlobalTheory_UnramOver_unramAt_of_unrAt
import Theorems.hex_2c.hex_5b.Thm_GlobalTheory_VacStabFixed_supp_iff
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_WeilAtPlace_unramAt_of_unrAt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.SepRows GlobalTheory.StdFrames Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DepthFix
variable {D : D7}
variable {T₀ : Type} {L : LevCh D T₀} {sc : Consts}
namespace GlobalTheory.DepthFix
theorem _root_.solution {G : GridData L sc} {c : (AE D)ˣ →* Circle} {χ : Formalism.L2.Host.HChar D.host.E} (hc : ChrEq c χ)
    (h1 : ∀ P : Pl D.host.E, P.under (𝓞 D.host.F) ∉ G.pl.S0 → χ.UnrAt P)
    (h2 : ∀ v ∈ G.pl.S0, χ.LevelLe (G.pl.w v) (G.pl.depth sc v)) : DepthLe G c := by
  refine ⟨fun v hv x a1 a2 a3 a4 => ?_, fun v hv e he x a a1 a2 => char_eq_one hc (G.pl.depth_pos sc v) (h2 v hv) he a1 a2⟩
  obtain ⟨ε, hε⟩ := GlobalTheory.IdemSupport.exists_placeIdem (D := D) v
  refine GlobalTheory.UnramOver.unramAt_of_unrAt D c χ hc v ε hε (fun P hP => h1 P (hP ▸ hv)) x
    ((GlobalTheory.VacStabFixed.supp_iff hε _).2 ⟨?_, fun w hw => ?_⟩) a3 a4
  · rw [RingHom.map_sub, RingHom.map_one, a1, sub_self]
  · rw [RingHom.map_sub, RingHom.map_one, RingHom.map_sub, RingHom.map_one, a2 w hw, sub_self]
end GlobalTheory.DepthFix
