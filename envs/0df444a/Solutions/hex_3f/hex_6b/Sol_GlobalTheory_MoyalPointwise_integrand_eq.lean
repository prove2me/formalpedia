-- Prove2me | solution 1 for GlobalTheory.MoyalPointwise.integrand_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:48:57.883012+00:00
-- url     : https://prove2.me/submissions/1a983f5e-6737-46c1-8f07-799e6f0c92a2

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffContinuousRapidDecayStatement
import Definitions.hex_d2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelation
import Theorems.hex_4c.hex_68.Thm_GlobalTheory_MoyalPointwise_ambU_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.MoyalPointwise
open Complex
open scoped Real RealInnerProductSpace FourierTransform
variable {l : Type} [Fintype l]
namespace GlobalTheory.MoyalPointwise
theorem _root_.solution (g g' f : Sch l) (x : EuclideanSpace ℝ l) (w : l ⊕ l → ℝ) :
    starRingEnd ℂ (∫ t, rhoFun w ⇑g t * starRingEnd ℂ (g' t)) * rhoFun w ⇑f x =
      cexp (((2 * π * ⟪qPart w, x⟫ : ℝ) : ℂ) * I) * 𝓕 (ambU g g' (pPart w)) (qPart w) * f (x + pPart w) := by
  have h1 : ∀ t, starRingEnd ℂ (rhoFun w ⇑g t * starRingEnd ℂ (g' t)) =
      cexp (((-π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * I) *
        (cexp (((-2 * π * ⟪t, qPart w⟫ : ℝ) : ℂ) * I) • ambU g g' (pPart w) t) := by
    intro t
    rw [ambU_apply, smul_eq_mul, rhoFun, phase, map_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    have e : cexp (((2 * π * ⟪qPart w, t⟫ + π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * -I) =
        cexp (((-π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * I) * cexp (((-2 * π * ⟪t, qPart w⟫ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, real_inner_comm t (qPart w)]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  have h2 : 𝓕 (ambU g g' (pPart w)) (qPart w) =
      ∫ t, cexp (((-2 * π * ⟪t, qPart w⟫ : ℝ) : ℂ) * I) • ambU g g' (pPart w) t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have h3 : starRingEnd ℂ (∫ t, rhoFun w ⇑g t * starRingEnd ℂ (g' t)) =
      cexp (((-π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * I) * 𝓕 (ambU g g' (pPart w)) (qPart w) := by
    rw [← integral_conj, integral_congr_ae (Filter.Eventually.of_forall h1), integral_const_mul, h2]
  have key : cexp (((-π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * I) *
      cexp (((2 * π * ⟪qPart w, x⟫ + π * ⟪pPart w, qPart w⟫ : ℝ) : ℂ) * I) =
      cexp (((2 * π * ⟪qPart w, x⟫ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3, rhoFun, phase]
  linear_combination (𝓕 (ambU g g' (pPart w)) (qPart w) * f (x + pPart w)) * key
end GlobalTheory.MoyalPointwise
