-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.unram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:47.205052+00:00
-- url     : https://prove2.me/submissions/7ffc48aa-fc3e-463f-a9cf-4c21789b2d6a

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_b5.hex_b5.Thm_Formalism_FourierDecayAlt_P_S6x3_trace_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E]
    (h : ∀ P : Ideal (𝓞 E), P.IsMaximal → ∃ θ t : 𝓞 E,
      algebraMap (𝓞 E) E t = complexConj E (algebraMap (𝓞 E) E θ) ∧ θ - t ∉ P) :
    Formalism.FourierDecayAlt.S6.Unram E := by
  have key : ∀ θ t : 𝓞 E, algebraMap (𝓞 E) E t = complexConj E (algebraMap (𝓞 E) E θ) →
      θ - t ∈ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) := by
    intro θ t ht
    have h10 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := one_ne_zero
    have h1 : algebraMap (𝓞 E) E (θ - t) ∈
        ((differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) : Ideal (𝓞 E)) :
          FractionalIdeal (𝓞 E)⁰ E) := by
      rw [coeIdeal_differentIdeal (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E),
        FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero _ _ h10)]
      intro y hy
      rw [FractionalIdeal.mem_dual h10] at hy
      obtain ⟨a₁, ha₁⟩ := hy 1 (FractionalIdeal.one_mem_one _)
      obtain ⟨a₂, ha₂⟩ := hy (algebraMap (𝓞 E) E θ)
        ((FractionalIdeal.mem_one_iff _).2 ⟨θ, rfl⟩)
      rw [Algebra.traceForm_apply] at ha₁ ha₂
      have e₁ := Formalism.FourierDecayAlt.P.S6x3.trace_eq E (y * 1)
      have e₂ := Formalism.FourierDecayAlt.P.S6x3.trace_eq E (y * algebraMap (𝓞 E) E θ)
      rw [← ha₁] at e₁
      rw [← ha₂] at e₂
      rw [FractionalIdeal.mem_one_iff]
      refine ⟨algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a₂ -
        t * algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a₁, ?_⟩
      rw [map_sub, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) E a₂,
        IsScalarTower.algebraMap_apply (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) E a₁,
        e₁, e₂, map_sub, ht, map_mul, mul_one]
      ring
    obtain ⟨x, hx, hxe⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1
    have : x = θ - t := (FaithfulSMul.algebraMap_injective (𝓞 E) E) hxe
    rwa [← this]
  have top : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨θ, t, ht, hn⟩ := h P hP
    exact hn (hle (key θ t ht))
  unfold Formalism.FourierDecayAlt.S6.Unram
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (maximalRealSubfield E)) (𝓞 E), top,
    Ideal.top_mul]
end Formalism.MainNotions.LocalModelPeriodLattices
