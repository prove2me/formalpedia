-- Prove2me | solution 1 for GlobalTheory.Mem.GelfParts.gelf_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:15:29.875843+00:00
-- url     : https://prove2.me/submissions/0f80ec0a-3dc4-41b1-aff6-e12dee3d92e6

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_76.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotientStatement
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecaying
import Theorems.hex_ff.hex_d0.Thm_GlobalTheory_Mem_GelfParts_exists_adj
import Theorems.hex_91.hex_88.Thm_GlobalTheory_Mem_Lift_IsMod_rder
import Theorems.hex_fe.hex_f9.Thm_GlobalTheory_Mem_Lift_Rder_mem_Decay
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_Mem_Lift_glRel_derEnd
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_Mem_RealTranslate_gelf_eq
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_ba.hex_4d.Thm_GlobalTheory_T_integration_by_parts_rightDerivative_adelicQuotient
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GelfParts
open GlobalTheory.SmoothForms MulOpposite
variable {D : D7}
theorem solution : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D), ∀ μ 𝓕, IsQuot V μ 𝓕 → ∀ τ (Z : Submodule ℂ (GA D V → ℂ)), (∀ k, ∀ f ∈ Z, gelf θ V τ k f ∈ Z) → ∀ k, ∀ F ∈ Decay θ V ⊓ Z, ∃ F' ∈ Decay θ V ⊓ Z, ∀ φ, IsMod θ V φ → ∫ g in 𝓕, gelf θ V τ k φ g * F g ∂μ = ∫ g in 𝓕, φ g * F' g ∂μ := by
  intro D θ hθ V μ 𝓕 hq τ Z hZ k F hF
  have h0 : (0 : Matrix (Fin V.rank) (Fin V.rank) ℂ) ∈ lieAt V τ := by simp [lieAt]
  have hint : ∀ φ F, IsMod θ V φ → F ∈ Decay θ V → IntegrableOn (fun g => φ g * F g) 𝓕 μ :=
    fun φ F hφ hF => (GlobalTheory.T.integration_by_parts_rightDerivative_adelicQuotient D θ hθ V μ 𝓕 hq τ 0 h0 φ F hφ hF).1
  have hRC : ∀ (W : Submodule ℂ (GA D V → ℂ)) (Y : Matrix (Fin V.rank) (Fin V.rank) ℂ) (φ : GA D V → ℂ),
      (∀ X ∈ lieAt V τ, Rder θ V τ X φ ∈ W) → RderC θ V τ Y φ ∈ W := by
    intro W Y φ hW
    obtain ⟨m1, m2⟩ := GlobalTheory.SmoothAutCheck.parts_mem V τ Y
    exact W.add_mem (hW _ m1) (W.smul_mem _ (hW _ m2))
  let S := SmFun θ V
  let P : Submodule ℂ S := (ModS θ V).comap S.subtype
  let Q : Submodule ℂ S := (Decay θ V).comap S.subtype
  let B : S → S → ℂ := fun x y => ∫ g in 𝓕, x.1 g * y.1 g ∂μ
  have h1 : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ Q, B (x + x') y = B x y + B x' y := by
    intro x hx x' hx' y hy
    simp only [B, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint _ _ hx hy) (hint _ _ hx' hy)
  have h2 : ∀ x ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, B x (y + y') = B x y + B x y' := by
    intro x hx y hy y' hy'
    simp only [B, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (hint _ _ hx hy) (hint _ _ hx hy')
  let E : Fin V.rank → Fin V.rank → Module.End ℂ S :=
    fun a b => GlobalTheory.Mem.RealTranslate.derEnd hθ τ (Matrix.single a b 1)
  have hE : Formalism.REAL.GlRel E := glRel_derEnd hθ V τ
  have hEv : ∀ a b (x : S), (E a b x).1 = RderC θ V τ (Matrix.single a b 1) x.1 := fun _ _ _ => rfl
  have hP : ∀ a b, ∀ x ∈ P, E a b x ∈ P := by
    intro a b x hx
    have hx' : IsMod θ V x.1 := hx
    show (E a b x).1 ∈ ModS θ V
    rw [hEv]
    exact hRC (ModS θ V) _ _ fun X hX => hx'.rder hX
  have hQ : ∀ a b, ∀ y ∈ Q, E a b y ∈ Q := by
    intro a b y hy
    have hy' : y.1 ∈ Decay θ V := hy
    show (E a b y).1 ∈ Decay θ V
    rw [hEv]
    exact hRC (Decay θ V) _ _ fun X hX => Rder_mem_Decay hy' hX
  have hadj : ∀ a b, ∀ x ∈ P, ∀ y ∈ Q, B (E a b x) y = B x (-E a b y) := by
    intro a b x hx y hy
    have hx' : IsMod θ V x.1 := hx
    have hy' : y.1 ∈ Decay θ V := hy
    obtain ⟨m1, m2⟩ := GlobalTheory.SmoothAutCheck.parts_mem V τ (Matrix.single a b 1)
    have r1 := (GlobalTheory.T.integration_by_parts_rightDerivative_adelicQuotient D θ hθ V μ 𝓕 hq τ _ m1 x.1 y.1 hx' hy').2
    have r2 := (GlobalTheory.T.integration_by_parts_rightDerivative_adelicQuotient D θ hθ V μ 𝓕 hq τ _ m2 x.1 y.1 hx' hy').2
    have i1 := hint _ _ (hx'.rder m1) hy'
    have i2 := hint _ _ (hx'.rder m2) hy'
    have j1 := hint _ _ hx' (Rder_mem_Decay hy' m1)
    have j2 := hint _ _ hx' (Rder_mem_Decay hy' m2)
    simp only [B, Submodule.coe_neg, hEv, Pi.neg_apply, RderC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun g => (Rder θ V τ ((1 / 2 : ℂ) • (Matrix.single a b 1 + conjAt V τ (Matrix.single a b 1))) x.1 g +
        Complex.I * Rder θ V τ ((1 / (2 * Complex.I)) • (Matrix.single a b 1 - conjAt V τ (Matrix.single a b 1))) x.1 g) *
          y.1 g) = fun g => Rder θ V τ ((1 / 2 : ℂ) • (Matrix.single a b 1 + conjAt V τ (Matrix.single a b 1))) x.1 g *
          y.1 g + Complex.I * (Rder θ V τ ((1 / (2 * Complex.I)) • (Matrix.single a b 1 -
            conjAt V τ (Matrix.single a b 1))) x.1 g * y.1 g) from funext fun g => by ring,
      show (fun g => x.1 g * -(Rder θ V τ ((1 / 2 : ℂ) • (Matrix.single a b 1 + conjAt V τ (Matrix.single a b 1))) y.1 g +
        Complex.I * Rder θ V τ ((1 / (2 * Complex.I)) • (Matrix.single a b 1 - conjAt V τ (Matrix.single a b 1))) y.1 g)) =
          fun g => -(x.1 g * Rder θ V τ ((1 / 2 : ℂ) • (Matrix.single a b 1 + conjAt V τ (Matrix.single a b 1))) y.1 g +
          Complex.I * (x.1 g * Rder θ V τ ((1 / (2 * Complex.I)) • (Matrix.single a b 1 -
            conjAt V τ (Matrix.single a b 1))) y.1 g)) from funext fun g => by ring,
      integral_add i1 (i2.const_mul _), integral_neg, integral_add j1 (j2.const_mul _), integral_const_mul,
      integral_const_mul, r1, r2]
    ring
  obtain ⟨z, hz, hzQ, hzB⟩ := exists_adj P Q B h1 h2 hE hP hQ hadj k
  have hF' := Submodule.mem_inf.1 hF
  let Fs : S := ⟨F, hF'.1.1⟩
  have hFQ : Fs ∈ Q := hF'.1
  have hzZ : ∀ x : S, x.1 ∈ Z → (z x).1 ∈ Z := by
    refine Algebra.adjoin_induction (p := fun z _ => ∀ x : S, x.1 ∈ Z → (z x).1 ∈ Z) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩ x hx
      rw [← GlobalTheory.Mem.RealTranslate.gelf_eq hθ τ j x]
      exact hZ j _ hx
    · intro c x hx
      rw [Module.algebraMap_end_apply]
      exact Z.smul_mem c hx
    · intro u v _ _ hu hv x hx
      exact Z.add_mem (hu x hx) (hv x hx)
    · intro u v _ _ hu hv x hx
      exact hu _ (hv x hx)
  refine ⟨(z Fs).1, Submodule.mem_inf.2 ⟨hzQ Fs hFQ, hzZ Fs hF'.2⟩, fun φ hφ => ?_⟩
  have e : gelf θ V τ k φ = (gelfA E k ⟨φ, hφ.1⟩).1 := GlobalTheory.Mem.RealTranslate.gelf_eq hθ τ k ⟨φ, hφ.1⟩
  rw [e]
  exact hzB ⟨φ, hφ.1⟩ hφ Fs hFQ
