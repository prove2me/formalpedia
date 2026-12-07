-- Prove2me | solution 1 for GlobalTheory.Published.LocalSCModel.conj_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:41.767989+00:00
-- url     : https://prove2.me/submissions/74eb30b4-bb98-441e-8bce-91da5c76ae17

import Mathlib
import Definitions.hex_f0.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormContinuous
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Definitions.hex_e6.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalCyclic_8da670892b0dac9c
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_Published_LocalSCModel_liesOver
import Theorems.hex_0b.hex_8d.Thm_GlobalTheory_Published_LocalSCModel_stab
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.FunExt
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LocalSCModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.Published.LocalSCModel
theorem _root_.solution (h : CycAt v u) (s : L ≃ₐ[K] L) :
    Conj s (IrrGL.ofChar (1 : (u.adicCompletion L)ˣ →* ℂˣ) isSmoothChar_one) (IrrGL.ofChar 1 isSmoothChar_one) := by
  have := liesOver h
  letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := (GroundTheory.Global.adicCompletionMap v u).toAlgebra
  have : ContinuousSMul (v.adicCompletion K) (u.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (GroundTheory.Global.continuous_adicCompletionMap v u)
  have : IsScalarTower K (v.adicCompletion K) (u.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [IsScalarTower.algebraMap_apply K L (u.adicCompletion L)]
      exact (GroundTheory.Global.adicCompletionMap_algebraMap v u z).symm
  let σ : MulAction.stabilizer (L ≃ₐ[K] L) u.asIdeal := ⟨s, stab h s⟩
  refine ⟨(GroundTheory.Global.decompositionAlgEquiv v u σ).toRingEquiv, GroundTheory.Global.continuous_decompositionAlgEquiv v u σ,
    GroundTheory.Global.decompositionAlgEquiv_algebraMap v u σ, 1, _, _, LinearEquiv.refl ℂ ℂ, rfl, rfl, fun g w => ?_⟩
  rfl
end GlobalTheory.Published.LocalSCModel
