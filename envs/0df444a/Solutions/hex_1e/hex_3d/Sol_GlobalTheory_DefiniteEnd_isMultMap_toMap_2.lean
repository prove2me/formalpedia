-- Prove2me | solution 2 for GlobalTheory.DefiniteEnd.isMultMap_toMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:50.278576+00:00
-- url     : https://prove2.me/submissions/07e68501-2ec7-4f99-a8de-212bd627de9f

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
import Theorems.hex_94.hex_3a.Thm_GlobalTheory_DefiniteEnd_isCuspFun_of_definite
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_DefiniteEnd_finiteDimensional_model
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_DefiniteEnd_coefFun_mul
import Theorems.hex_60.hex_94.Thm_GlobalTheory_DefiniteEnd_isAutFunSm_coefFun
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_DefiniteEnd_fin_mul_inf
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_DefiniteEnd_rho_inv_cancel
import Theorems.hex_12.hex_29.Thm_GlobalTheory_DefiniteEnd_exists_sobCont
import Theorems.hex_04.hex_2a.Thm_GlobalTheory_DefiniteEnd_isAutFun_coefFun
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem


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
namespace GlobalTheory.DefiniteEnd
theorem _root_.solution (hθ : IsInfFam θ) (hs : V.SigOK) (hd : V.IsDefinite) {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (hc : c.Is) {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ} (hpr : IsDualPair θ M c pr)
    {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} {f : Bridge.Gf V → c.W}
    (hf : f ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ (levEnv V β L).J (levEnv V β L).χ) :
    IsMultMap θ M ∅ 1 (PiTensorProduct.lift.symm (c.toMap pr f)) := by
  classical
  have e : ∀ v : M.Vec, PiTensorProduct.lift.symm (c.toMap pr f) v =
      coefFun c (fun g => f ((finHom V).rangeRestrict g))
        (LinearMap.toContinuousLinearMap (pr.flip (PiTensorProduct.tprod ℂ v))) := fun v => rfl
  refine ⟨fun v => ?_, fun v => isCuspFun_of_definite hs hd _, fun v k hk => absurd hk (Set.notMem_empty k),
    fun τ g hg v w hw => ?_, fun τ v x => ?_⟩
  · rw [e]
    exact isAutFunSm_coefFun hθ hc (fin_mul_inf f) _ (isAutFun_coefFun hc hf _)
  · funext h
    rw [e, e, rTr, coefFun_mul c (fin_mul_inf f) _ h (GlobalTheory.PointAtPlaceHom.atTau_mem V τ g)]
    have := hpr.2 τ g hg (c.ρ (atTau θ V τ g)⁻¹ (c.ρ h⁻¹ (f ((finHom V).rangeRestrict h)))) v w hw
    rw [rho_inv_cancel] at this
    exact this
  · haveI := finiteDimensional_model hs hd M τ
    exact exists_sobCont M τ _ v x
end GlobalTheory.DefiniteEnd
