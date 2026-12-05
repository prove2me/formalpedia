-- Prove2me | Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T22:58:15.376428+00:00
-- url     : https://prove2.me/theorems/2e2f786a-ec6d-5e50-b95d-a1c6c1f74301
-- title:
--   Induced Section Smooth
-- statement:
--   Definitions and structural lemmas for Induced Section Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedSectionSmooth.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Theorems.hex_5c.hex_c0.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_Phi
import Theorems.hex_e5.hex_54.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_integral_comp
import Theorems.hex_6b.hex_41.Thm_CompanionTheory_D_gk_admitted_Gard_integral_mul_right_of_conj
import Theorems.hex_4d.hex_c3.Thm_CompanionTheory_D_gk_admitted_Gard_isCompact_mul_inv
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
namespace GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Abstract
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
def MatSmooth (φ : G → ℂ) : Prop :=
  ∀ (C : Set G) [CompactSpace C], ∃ Φ : Matrix (Fin N) (Fin N) ℂ → C(C, ℂ), ContDiff ℝ ∞ Φ ∧
    ∀ (c : C) (x : H), φ (c * j x) = Φ (ι x) c
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
structure IsBump (f : Matrix (Fin N) (Fin N) ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : 0 ≤ f
  one : f 1 ≠ 0
  supp : ∃ S, IsCompact S ∧ (∀ B ∈ S, B.det ≠ 0) ∧ ∀ y, f y ≠ 0 → y ∈ S
  conj : ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, ∀ y, f (kᴴ * y * k) = f y
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
variable [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable (j ι) in

def avg (f : Matrix (Fin N) (Fin N) ℂ → ℝ) (ψ : G → ℂ) : G → ℂ := fun g => ∫ y, f (ι y⁻¹ * 1) • ψ (g * j y) ∂μ
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
end Abstract
section Unitary
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.Orb
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end Unitary
end GlobalTheory.EisCont.Smooth
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Cont GlobalTheory.MixModel
  GlobalTheory.RegSW GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end


