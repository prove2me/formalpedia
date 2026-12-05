-- Prove2me | solution 1 for GlobalTheory.MatCoefDeriv.Rd_coef
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:06:28.541693+00:00
-- url     : https://prove2.me/submissions/289812d6-8b26-468b-b2d0-b8089f9c1c8f

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormula
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_MatCoefDeriv_exp_inUJ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem portHelper11841956165e {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
    (hv : SmoothVec (lieSet ε) ρ v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) :
    DifferentiableAt ℝ (fun t : ℝ => ρ (NormedSpace.exp (t • X)) v) 0 := by
  have h := (hv 1 (fun _ => X) fun _ => hX).comp
    (contDiff_pi.2 fun _ => contDiff_id : ContDiff ℝ ∞ fun (t : ℝ) (_ : Fin 1) => t)
  have := (h.differentiable (by simp)).differentiableAt (x := 0)
  simpa [Function.comp_def] using this
end GlobalTheory.GKLie
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.MatCoefDeriv
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hρ : Formalism.QuantumDeterminants.IsCRepOn (Formalism.MainNotions.S.UJset ε) ρ)
    {u : H} (hu : Formalism.L2.Theta.SmoothVec (GlobalTheory.SmoothGlob.lieSet ε) ρ u) (w : H)
    {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : ∀ g, Formalism.REAL.inUJ ε g → f g = ⟪w, ρ g u⟫_ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ GlobalTheory.SmoothGlob.lieSet ε)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : Formalism.REAL.inUJ ε g) :
    Formalism.REAL.Rd X f g = ⟪w, ρ g (PI.PhMeasCore.dsig ρ X u)⟫_ℂ := by
  set γ : ℝ → H := fun t => ρ (NormedSpace.exp ((t : ℂ) • X)) u with hγ
  let L : H →L[ℝ] ℂ := ((innerSL ℂ w).comp (ρ g)).restrictScalars ℝ
  have hfun : (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) = fun t => L (γ t) := by
    funext t
    have he := exp_inUJ hX t
    rw [hf _ (by
      unfold Formalism.REAL.inUJ at hg he ⊢
      rw [conjTranspose_mul]
      calc _ = (NormedSpace.exp ((t : ℂ) • X))ᴴ * (gᴴ * Formalism.REAL.Jm ε * g) *
            NormedSpace.exp ((t : ℂ) • X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hg, he])]
    rw [hρ.2 g hg _ he]
    rfl
  have hdiff : DifferentiableAt ℝ γ 0 := by
    have h := GlobalTheory.GKLie.portHelper11841956165e hu hX
    have e : γ = fun t : ℝ => ρ (NormedSpace.exp (t • X)) u := by
      funext t; simp only [hγ, Complex.coe_smul]
    rw [e]; exact h
  unfold Formalism.REAL.Rd
  rw [hfun]
  show deriv (⇑L ∘ γ) 0 = _
  rw [(L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiff.hasDerivAt).deriv]
  rfl
