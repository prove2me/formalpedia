-- Prove2me | Definitions.hex_87.hex_08.Def_HodgeComputerFPT_GriffithsSurjAPI
-- name    : HodgeComputerFPT_GriffithsSurjAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:05:22.728559+00:00
-- url     : https://prove2.me/theorems/87082e6b-d4f1-5f2f-8301-601073e7dceb
-- title:
--   HodgeComputer definitions: GriffithsSurjAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurjAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_dc.hex_53.Def_HodgeComputerFPT_GriffithsSurj_Final
import Theorems.hex_e5.hex_69.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_global_final

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section GriffithsSurjFinalAPI

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

theorem globalCyclicZetaEquivEuler_res_open (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    {A₀ : Scheme.{u}} [A₀.IsSeparated] {sA₀ : A₀ ⟶ Spec (CommRingCat.of K)}
    (cA₀ : Nonempty (FinAffineCover A₀))
    (j₀ : A₀ ⟶ (openTH hS.isHomog).toScheme) (hj₀ : j₀ ≫ sTH hS.isHomog = sA₀) :
    H_dR_pullback (f := j₀ ≫ (openTH hS.isHomog).ι) (by rw [Category.assoc]; exact hj₀)
        cA₀ (tkHasFinAffineCover K H hS.isHomog) n x.1 =
      H_dR_pullback hj₀ cA₀ (openTHHasFinAffineCover hS.isHomog) n
        (openTH_H_dR_equiv hS n
          ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
            (((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n).symm
              (globalCyclicZetaEquivEuler hS ζ hζ n x)))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_final.{u}.globalCyclicZetaEquivEuler_res_open hS ζ hζ n x cA₀ j₀ hj₀

/-- Global vanishing theorem (`H^n_{dR}(T/K)[ζ] = 0` for all `n ≠ 3`),
as a corollary of `globalCyclicZetaEquivEuler` and `eulerTwisted_H_subsingleton_of_ne_three`. -/
theorem global_H_dR_zeta_subsingleton_of_ne_three (hS : SmoothSextic K H)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) (hn : n ≠ 3) :
    Subsingleton (H_dR_cyclic_zeta hS.isHomog ζ hζ n) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  have : Subsingleton ((eulerTwistedComplex H hS.isHomog).H n) :=
    eulerTwisted_H_subsingleton_of_ne_three H hS.isHomog D hD hn
  exact (globalCyclicZetaEquivEuler hS ζ hζ n).toEquiv.subsingleton

/-- Global surjectivity from `S_0 ⊕ S_6 ⊕ S_{12}` onto `H^3_{dR}(T/K)[ζ]`. -/
theorem global_griffiths_surj_S0_S6_S12 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    ∃ (P₀ P₁ P₂ : Poly4 K),
      P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
      x = global_griffithsSymbolMap hS ζ hζ (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨P₀, P₁, P₂, h0, h1, h2, heq⟩ :=
    griffiths_surj_S0_S6_S12 H hS.isHomog D hD (globalCyclicZetaEquivEuler hS ζ hζ 3 x)
  refine ⟨P₀, P₁, P₂, h0, h1, h2, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using heq

theorem mem_global_sigmaOddH3_iff (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) 3 x.1 = -x.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_final.{u}.mem_global_sigmaOddH3_iff hS ζ hζ hσH x

/-- Global `σ`-odd surjectivity (`S_6⁻ ⊕ S_{12}⁻ ↠ H^3_{dR}(T/K)[ζ, -]`). -/
theorem global_griffiths_surj_S6_S12_odd (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) {x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3}
    (hx : x ∈ global_sigmaOddH3 hS ζ hζ hσH) :
    ∃ (P₁ P₂ : Poly4 K),
      P₁.IsHomogeneous 6 ∧ sigmaPoly K P₁ = -P₁ ∧
      P₂.IsHomogeneous 12 ∧ sigmaPoly K P₂ = -P₂ ∧
      x = global_griffithsSymbolMap hS ζ hζ (symbol K H 1 P₁ + symbol K H 2 P₂) := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨P₁, P₂, h1, h1o, h2, h2o, heq⟩ :=
    griffiths_surj_S6_S12_odd H hS.isHomog hσH D hD
      ((mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).mp hx)
  refine ⟨P₁, P₂, h1, h1o, h2, h2o, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using heq

/-- Global frame surjectivity (`(Label → K) ↠ H^3_{dR}(T/K)[ζ, -]`):
under Jacobian spanning hypotheses for `B6` and `B12`, `global_griffithsSymbolMap ∘ vectorRealize H`
surjects onto `global_sigmaOddH3`. -/
theorem global_griffiths_surj_of_span_B6_B12 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H)
    (hB6 : ∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    (hB12 : ∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    {x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3} (hx : x ∈ global_sigmaOddH3 hS ζ hζ hσH) :
    ∃ v : Label → K, global_griffithsSymbolMap hS ζ hζ (vectorRealize H v) = x := by
  obtain ⟨D, hD⟩ := hS.jac_irrel
  obtain ⟨v, hv⟩ := griffiths_surj_of_span_B6_B12 H hS.isHomog hσH D hD hB6 hB12
    ((mem_global_sigmaOddH3_iff_euler hS ζ hζ hσH x).mp hx)
  refine ⟨v, ?_⟩
  apply (globalCyclicZetaEquivEuler hS ζ hζ 3).injective
  simpa only [global_griffithsSymbolMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hv

/-- Global realization triangle:
`global_H3_to_rationalQuot ∘ global_griffithsSymbolMap ∘ vectorRealize H = rationalRealize H ∘ vectorRealize H`. -/
theorem global_H3_to_rationalQuot_comp_vectorRealize (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (v : Label → K) :
    global_H3_to_rationalQuot hS ζ hζ (global_griffithsSymbolMap hS ζ hζ (vectorRealize H v)) =
      rationalRealize H (smoothSextic_ne_zero hS) (vectorRealize H v) := by
  simp only [global_H3_to_rationalQuot, global_griffithsSymbolMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact eulerH3ToRationalQuot_comp_vectorRealize H hS.isHomog (smoothSextic_ne_zero hS) v

/-- Global kernel inclusion (`ker (global_griffithsSymbolMap ∘ vectorRealize H) ≤ frameKernel H`). -/
theorem ker_global_griffithsVector_le_frameKernel (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    LinearMap.ker ((global_griffithsSymbolMap hS ζ hζ).comp (vectorRealize H)) ≤
      frameKernel H (smoothSextic_ne_zero hS) := by
  intro v hv
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
  change rationalRealize H (smoothSextic_ne_zero hS) (vectorRealize H v) = 0
  rw [← global_H3_to_rationalQuot_comp_vectorRealize hS ζ hζ v, hv, map_zero]

end GriffithsSurjFinalAPI

end FptGriffithsSurj


