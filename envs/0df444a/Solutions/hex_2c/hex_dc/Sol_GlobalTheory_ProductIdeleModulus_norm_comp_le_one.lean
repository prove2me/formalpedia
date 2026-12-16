-- Prove2me | solution 1 for GlobalTheory.ProductIdeleModulus.norm_comp_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:54:12.539484+00:00
-- url     : https://prove2.me/submissions/b745f189-c1ef-421f-bb35-458c4f9244c1

import Mathlib
import Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOOneResGCompl
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_32.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteIdeleModulusProdLocalUnitIdeles
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_1b.hex_d7.Thm_GlobalTheory_CMPrimeIdele_finPart_cA_mem
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_9a.hex_9a.Thm_GlobalTheory_SplitDetCharacter_algebraMap_norm
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_SplitLatBasis_mul_mem_intAE
import Theorems.hex_48.hex_7a.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_norm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
open Formalism.IndefR.Fin.LevelGroupLemmas (resG detAt)
noncomputable section
open GlobalTheory GlobalTheory.ProductIdeleModulus
namespace GlobalTheory.ProductIdeleModulus
theorem _root_.solution {D : D7} {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E} (hΦ : GlobalTheory.IdemSupport.Comp D Φ)
    {z : AE D} (hz : finPart D z ∈ intAE D) (Q : HeightOneSpectrum (𝓞 D.host.E)) :
    Valued.v (GlobalTheory.AdeleBaseChange.locMap D.host.F Q
      ((Algebra.norm (AF D.host.F) z).2 (Q.under (𝓞 D.host.F)))) ≤ 1 := by
  have hm : finPart D (z * cA D z) ∈ intAE D := by
    rw [map_mul]
    exact GlobalTheory.SplitLatBasis.mul_mem_intAE D hz (GlobalTheory.IdemSupport.finPart_cA_mem hz)
  have h := (hΦ.int _).1 hm Q
  rw [← GlobalTheory.SplitDetCharacter.algebraMap_norm, hΦ.base] at h
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h
end GlobalTheory.ProductIdeleModulus
