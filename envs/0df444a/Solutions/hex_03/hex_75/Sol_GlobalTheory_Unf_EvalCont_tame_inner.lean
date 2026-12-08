-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.tame_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:17:07.495753+00:00
-- url     : https://prove2.me/submissions/da60ddb3-1800-4b57-a5ad-292c6cd148f8

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_Unf_EvalCont_Tame_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_Unf_EvalCont_Tame_mul
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Unf_EvalCont_tame_of_bounded
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_Unf_EvalCont_Tame_integral
import Theorems.hex_01.hex_3f.Thm_GlobalTheory_Unf_EvalCont_vol_lt_top
import Theorems.hex_d5.hex_6b.Thm_GlobalTheory_Unf_EvalCont_bounded_of_contAut
import Theorems.hex_76.hex_08.Thm_GlobalTheory_Unf_EvalCont_firstCountable_GA
import Theorems.hex_a6.hex_3c.Thm_GlobalTheory_Unf_EvalCont_tame_fjKer
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution (hd : Descent D) (hm : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedModelFormulas D) (hv : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedValues D)
    {Φ : WO B.V J.W → ℂ} (hΦ : IsThetaFunO ψ B.V J.W Φ) {φ : GA D B.A → ℂ} (hφ : IsContAut B.A φ) :
    Tame fun (h : GA D J.W) (q : GA D J.W × GA D J.W₀) => ∫ h₀ in B.vA.𝓕,
      φ h₀ * fjKer ψ J.d B.o B.ζ s.om₀ (evalBF s (s.om (1, h) Φ)) h₀ q.1 q.2 ∂B.vA.μ := by
  have := firstCountable_GA J.W
  have := firstCountable_GA J.W₀
  have : BorelSpace (GA D B.A) := ⟨rfl⟩
  obtain ⟨C, hC⟩ := bounded_of_contAut B.cpt hφ
  exact Tame.integral B.vA.μ B.vA.𝓕 (vol_lt_top B.cpt B.vA) (Tame.mul
    (tame_of_bounded (hφ.2.comp continuous_snd.snd) fun _ _ => hC _)
    ((tame_fjKer s hd hm hv hΦ).comp (u := fun q : (GA D J.W × GA D J.W₀) × GA D B.A => (q.2, q.1)) continuous_swap))
end GlobalTheory.Unf.EvalCont
