-- Prove2me | solution 1 for GlobalTheory.Grow.RapidDec.of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:44.186142+00:00
-- url     : https://prove2.me/submissions/3504e137-e68c-41c4-9f38-a750775d39e2

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_Grow_RapidDec_of_cover
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
variable (V)
variable {V}
namespace GlobalTheory.Grow
namespace RapidDec
theorem _root_.solution {Φ : GA D V → X} (hl : ∀ γ ∈ GQ V, ∀ g, Φ (γ * g) = Φ g) (hc : Continuous Φ)
    {K : Set (GA D V)} (hK : IsCompact K) (hS : ∀ g, ∃ γ ∈ GQ V, γ * g ∈ K) : RapidDec V Φ := by
  refine .of_cover hl hc hS fun N => ?_
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hc.norm.mul ((continuous_height V).pow N)).continuousOn
  exact ⟨C, fun g hg => hC ⟨g, hg, rfl⟩⟩
end RapidDec
end GlobalTheory.Grow
