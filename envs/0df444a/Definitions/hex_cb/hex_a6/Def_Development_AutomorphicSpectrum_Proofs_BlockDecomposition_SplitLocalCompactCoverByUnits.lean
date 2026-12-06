-- Prove2me | Definitions.hex_cb.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnits
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalCompactCoverByUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:32.844091+00:00
-- url     : https://prove2.me/theorems/cba6c155-06e9-5bf3-982d-935f57626900
-- title:
--   Split Local Compact Cover By Units
-- statement:
--   Definitions and structural lemmas for Split Local Compact Cover By Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitLocalCompactCoverByUnits.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqInv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_inv


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS
section Split
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU NumberField IsDedekindDomain
open scoped TensorProduct NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} {M : ℕ}
def comp (τ : E →ₐ[F] Fv F v) (X : Fin 1 → Fin M → Fv F v ⊗[F] E) : Fin 1 → Fin M → Fv F v :=
  fun p k => splitProj τ (X p k)
def glue (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (Y Z : Fin 1 → Fin M → Fv F v) :
    Fin 1 → Fin M → Fv F v ⊗[F] E :=
  fun p k => (splitAlgEquiv h τ).symm (Y p k, Z p k)
def unitVecs (σ : E →ₐ[F] E) (τ : E →ₐ[F] Fv F v) : Set (Fin 1 → Fin M → Fv F v ⊗[F] E) :=
  {X | ‖comp τ X‖ = 1 ∧ ‖comp (τ.comp σ) X‖ = 1}
def mkU (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (a b : (Fv F v)ˣ) : (Fv F v ⊗[F] E)ˣ where
  val := (splitAlgEquiv h τ).symm ((a : Fv F v), (b : Fv F v))
  inv := (splitAlgEquiv h τ).symm (((a⁻¹ : (Fv F v)ˣ) : Fv F v), ((b⁻¹ : (Fv F v)ˣ) : Fv F v))
  val_inv := by
    rw [← map_mul, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv, Prod.mk_one_one, map_one]
  inv_val := by
    rw [← map_mul, Prod.mk_mul_mk, Units.inv_mul, Units.inv_mul, Prod.mk_one_one, map_one]
end Split
section Main
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
end Main
end GlobalTheory.CompanionTheory.WeilSiegel.Free.CoverS


