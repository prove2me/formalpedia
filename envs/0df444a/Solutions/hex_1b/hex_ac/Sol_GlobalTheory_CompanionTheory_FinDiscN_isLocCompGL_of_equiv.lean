-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.isLocCompGL_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:46.717338+00:00
-- url     : https://prove2.me/submissions/68bb8893-d9ef-4669-8ecd-20434fd127fc

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_CompanionTheory_FinDiscN_equiv_val_smul
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
open GlobalTheory.CompanionTheory.AdmDiscFin
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    {V V' : Submodule ℂ (Sm E N)} (hV : IsStable V) (hV' : IsStable V')
    (e : toR V hV ≃ₗ[OpAlg E N] toR V' hV') (w : HeightOneSpectrum (𝓞 E))
    (σ : SmIrr (GL (Fin N) (w.adicCompletion E))) (h : IsLocCompGL V w σ) : IsLocCompGL V' w σ := by
  obtain ⟨f, h0, h1, hf⟩ := h
  let F : σ.V →ₗ[ℂ] Sm E N :=
    { toFun := fun v => (e ⟨f v, h1 v⟩).1
      map_add' := fun a b => by
        have : (⟨f (a + b), h1 (a + b)⟩ : toR V hV) = ⟨f a, h1 a⟩ + ⟨f b, h1 b⟩ := Subtype.ext (map_add f a b)
        rw [this, map_add]
        rfl
      map_smul' := fun c a => by
        exact equiv_val_smul e (algebraMap ℂ (OpAlg E N) c) ⟨f a, h1 a⟩ ⟨f (c • a), h1 _⟩ (map_smul f c a) }
  refine ⟨F, fun hF => h0 (LinearMap.ext fun v => ?_), fun v => (e ⟨f v, h1 v⟩).2, fun g v => ?_⟩
  · have h2 : e ⟨f v, h1 v⟩ = 0 := Subtype.ext (LinearMap.congr_fun hF v)
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 h2)
  · exact equiv_val_smul e (opOf (.fin (locGL E N w g))) ⟨f v, h1 v⟩ ⟨f (σ.ρ g v), h1 _⟩ (hf g v)
end GlobalTheory.CompanionTheory.FinDiscN
