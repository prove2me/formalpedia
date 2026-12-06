-- Prove2me | Definitions.hex_42.hex_da.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_OffUnitsLeUnitIdl
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_OffUnitsLeUnitIdl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:13:03.105495+00:00
-- url     : https://prove2.me/theorems/42dacce4-bb06-5180-9252-9ecd4dad186c
-- title:
--   Off Units Le Unit Idl
-- statement:
--   Definitions and structural lemmas for Off Units Le Unit Idl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/OffUnitsLeUnitIdl.lean

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_ca.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BorelCasselman
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommGroupDivEqMulDivMulInvDiv
import Definitions.hex_e5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjQuotNsUnitsEqOneStatement
import Definitions.hex_ec.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjIdeleMapMaxRealSubfieldStatement
import Definitions.hex_d0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjMemFiniteUnitIdelesStatement
import Definitions.hex_32.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfPrincipalUnitIdeleNormOneStatement
import Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnityStatement
import Definitions.hex_21.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiniteUnitIdelesOfMapMaxRealSubfieldStatement
import Definitions.hex_ec.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticHeckeCharCMEqIdeleInfiniteSignFiniteTriStatement
import Definitions.hex_64.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInertStatement
import Definitions.hex_d6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.ConvolutionTheory.D.MultiplierQuotient
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj conj finiteCompletionMap)
open Neutral.B1 (Ideles diagUnits localIdele)
open GlobalTheory.ConsEta (unitDir infSign conjQuot)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable def offUnits (w₀ : HeightOneSpectrum (𝓞 E)) : Subgroup (Ideles E) :=
  Subgroup.closure {x | ∃ (w : HeightOneSpectrum (𝓞 E)) (u : (w.adicCompletion E)ˣ),
    w.under (𝓞 (maximalRealSubfield E)) ≠ w₀.under (𝓞 (maximalRealSubfield E)) ∧
      Valued.v (u : w.adicCompletion E) = 1 ∧ x = localIdele E w u}
noncomputable def dirAt (w : InfinitePlace E) : Ideles E →* ℂˣ :=
  unitDir.comp ((Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom).comp
    (Units.map (GlobalTheory.IdeleNormChar.infEval w)))
noncomputable def psi (e : InfinitePlace E → ℤ) : Ideles E →* ℂˣ := ∏ w, dirAt w ^ e w
noncomputable def opn (w₀ : HeightOneSpectrum (𝓞 E)) (V : Subgroup (w₀.adicCompletion E)ˣ) :
    Subgroup (Ideles E) :=
  GlobalTheory.Mem.Chr.unitIdl E ⊓ (GlobalTheory.Mem.Chr.unitIdl E).comap (ideleConj (maximalRealSubfield E) E) ⊓
    V.comap (conjQuot E w₀)
end UpperTheory.ConvolutionTheory.D.MultiplierQuotient


