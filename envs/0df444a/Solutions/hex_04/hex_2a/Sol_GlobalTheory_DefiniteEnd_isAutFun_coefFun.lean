-- Prove2me | solution 1 for GlobalTheory.DefiniteEnd.isAutFun_coefFun
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:13:56.732717+00:00
-- url     : https://prove2.me/submissions/080d20c4-e79a-4ccf-a1bd-bcc9ce0c4b56

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_54.hex_c1.Thm_GlobalTheory_DefiniteEnd_adForms_left
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_DefiniteEnd_adForms_right
import Theorems.hex_ed.hex_ae.Thm_GlobalTheory_DefiniteEnd_exists_open_level
import Theorems.hex_b5.hex_73.Thm_GlobalTheory_DefiniteEnd_rho_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteEnd
variable {D : D7}
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
variable {c}
variable {F : GA D V → c.W}
theorem solution (hc : c.Is) {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)}
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ) (ℓ : c.W →L[ℂ] ℂ) :
    IsAutFun V (coefFun c (fun g => f ((finHom V).rangeRestrict g)) ℓ) := by
  haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  obtain ⟨U, hU, hJ⟩ := exists_open_level V β L
  have hr : ∀ g, ∀ k ∈ U, f ((finHom V).rangeRestrict (g * k)) = f ((finHom V).rangeRestrict g) := by
    intro g k hk
    obtain ⟨h1, h2⟩ := hJ k hk
    rw [map_mul (finHom V).rangeRestrict]
    exact adForms_right hf _ h1 h2
  refine ⟨fun γ hγ g => ?_, ⟨U, hU, fun k hk hk' g => ?_⟩, continuous_iff_continuousAt.2 fun g₀ => ?_⟩
  · show ℓ (c.ρ (γ * g)⁻¹ (f ((finHom V).rangeRestrict (γ * g)))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : f ((finHom V).rangeRestrict (γ * g)) = c.ρ γ (f ((finHom V).rangeRestrict g)) := by
      rw [map_mul (finHom V).rangeRestrict]; exact adForms_left hf ⟨γ, hγ⟩ _
    exact congrArg ℓ ((congrArg (c.ρ (γ * g)⁻¹) e).trans (rho_mul_inv γ g _))
  · show ℓ (c.ρ (g * k)⁻¹ (f ((finHom V).rangeRestrict (g * k)))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : c.ρ (g * k)⁻¹ = c.ρ g⁻¹ := by
      rw [_root_.mul_inv_rev, map_mul c.ρ, hc.1 _ (inv_mem hk'), one_mul]
    exact congrArg ℓ ((congrArg (c.ρ (g * k)⁻¹) (hr g k hk)).trans (LinearMap.congr_fun e _))
  · have h1 : Continuous fun g : GA D V => ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g₀))) :=
      ℓ.continuous.comp ((hc.2.2.1 _).comp continuous_inv)
    refine h1.continuousAt.congr ?_
    have h2 : (fun g : GA D V => g₀⁻¹ * g) ⁻¹' U ∈ 𝓝 g₀ :=
      (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by
        show g₀⁻¹ * g₀ ∈ U
        rw [inv_mul_cancel]; exact one_mem _)
    refine Filter.mem_of_superset h2 fun g hg => ?_
    show ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g₀))) = ℓ (c.ρ g⁻¹ (f ((finHom V).rangeRestrict g)))
    have e : f ((finHom V).rangeRestrict g) = f ((finHom V).rangeRestrict g₀) :=
      (congrArg (fun x => f ((finHom V).rangeRestrict x)) (mul_inv_cancel_left g₀ g)).symm.trans (hr g₀ (g₀⁻¹ * g) hg)
    exact congrArg (fun w => ℓ (c.ρ g⁻¹ w)) e.symm
