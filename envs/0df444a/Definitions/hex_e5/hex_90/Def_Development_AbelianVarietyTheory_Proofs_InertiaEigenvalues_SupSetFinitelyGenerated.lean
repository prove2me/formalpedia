-- Prove2me | Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:36:04.864512+00:00
-- url     : https://prove2.me/theorems/e590d67d-0258-575a-83a2-8bc3348c070f
-- title:
--   Sup Set Finitely Generated
-- statement:
--   Definitions and structural lemmas for Sup Set Finitely Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupSetFinitelyGenerated.lean

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_8e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsModelPushInvertibleOverCompleteDVR
import Definitions.hex_81.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforward
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_c9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NoCommonZeroOfFiniteValues
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_c8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FullObjOfSecondTyping
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_62.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTopBaseModel
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfNoTwoTorsion
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3a.hex_34.Thm_Formalism_L2_Pj_evI_add
import Theorems.hex_cc.hex_b7.Thm_Formalism_L2_Pj_evI_smul
import Theorems.hex_4a.hex_49.Thm_Formalism_L2_Pj_isEval_evI
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_2b.hex_12.Thm_GlobalTheory_Reg_exists_valuationSubring_hom_of_overLa
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
namespace GlobalTheory.SupFinite
section Algebra
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (la : HeightOneSpectrum (𝓞 K))
end Algebra
section Geometry
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
def supModule (la : HeightOneSpectrum (𝓞 c.F)) (W : Submodule c.F (Rul Xo c)) :
    Submodule (la.valuation c.F).valuationSubring.toSubring (Rul Xo c) where
  carrier := supSet Xo c la W
  zero_mem' := ⟨W.zero_mem, fun T io e ho y hy => by
    rw [(isEval_evI y).zero (), mul_zero]; exact zero_mem _⟩
  add_mem' := fun {f g} hf hg => ⟨W.add_mem hf.1 hg.1, fun T io e ho y hy => by
    rw [evI_add, mul_add]; exact add_mem (hf.2 T io e ho y hy) (hg.2 T io e ho y hy)⟩
  smul_mem' := fun o f hf => ⟨W.smul_mem (o : c.F) hf.1, fun T io e ho y hy => by
    obtain ⟨b, hb⟩ := GlobalTheory.Reg.exists_valuationSubring_hom_of_overLa la T io e ho
    show InV T (io 1 * evI y ((o : c.F) • f))
    rw [evI_smul, mul_left_comm]
    exact mul_mem ⟨b o, RingHom.congr_fun hb o⟩ (hf.2 T io e ho y hy)⟩
end Geometry
end GlobalTheory.SupFinite


