-- Prove2me | Definitions.hex_dc.hex_53.Def_HodgeComputerFPT_GriffithsSurj_Final
-- name    : HodgeComputerFPT_GriffithsSurj_Final
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:03:05.671167+00:00
-- url     : https://prove2.me/theorems/dc53928d-d552-594c-a2b9-86da6290805b
-- title:
--   HodgeComputer definitions: GriffithsSurj Final
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_Final` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_33.hex_b8.Def_HodgeComputerFPT_GriffithsSurj_OpenChain
import Theorems.hex_08.hex_62.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_sigma
import Theorems.hex_ab.hex_ee.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_bij

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section FinalDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

theorem openZetaToEulerFun_bijective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Bijective (openZetaToEulerFun hS ζ hζ p) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_bij.{u}.openZetaToEulerFun_bijective hS ζ hζ p

theorem openZetaToEulerChain_isQuasiIso (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openZetaToEulerChain hS ζ hζ).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_bij.{u}.openZetaToEulerChain_isQuasiIso hS ζ hζ

lemma openZetaToEulerChain_sigma (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hσω : deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1 ∈
      eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1, hσω⟩ =
      (sigmaEulerChain H hS.isHomog hσH).f (Int.ofNat p) (openZetaToEulerFun hS ζ hζ p ω) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_sigma.{u}.openZetaToEulerChain_sigma hS ζ hζ hσH p ω hσω

/-- **MAIN GLOBAL ISOMORPHISM (`H^n_{dR}(T/K)[ζ] ≃ₗ[K] H^n(E•)`):**
Composes `H_dR_cyclic_zeta_equiv_open` with `(openZetaToEulerChain_isQuasiIso).equiv`! -/
def globalCyclicZetaEquivEuler (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℤ) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K] (eulerTwistedComplex H hS.isHomog).H n :=
  (H_dR_cyclic_zeta_equiv_open hS ζ hζ n).trans ((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n)

omit [CharZero K] in
lemma sigmaP3Poly_eq_of_sigmaPoly {H : Poly4 K} (hσH : sigmaPoly K H = H) :
    sigmaP3Poly K H = H := by
  rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH

/-- Global Griffiths symbol map `Symbols K H →ₗ[K] H^3_{dR}(T/K)[ζ]`. -/
def global_griffithsSymbolMap (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Symbols K H →ₗ[K] H_dR_cyclic_zeta hS.isHomog ζ hζ 3 :=
  (globalCyclicZetaEquivEuler hS ζ hζ 3).symm.toLinearMap.comp (griffithsSymbolMap H hS.isHomog)

/-- The `σ`-odd (`-1`-eigenspace) submodule of `H^3_{dR}(T/K)[ζ]` when `σ(H) = H`. -/
def global_sigmaOddH3 (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) : Submodule K (H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :=
  (sigmaOddH3 H hS.isHomog hσH).comap (globalCyclicZetaEquivEuler hS ζ hζ 3).toLinearMap

lemma mem_global_sigmaOddH3_iff_euler (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3) :
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      globalCyclicZetaEquivEuler hS ζ hζ 3 x ∈ sigmaOddH3 H hS.isHomog hσH :=
  Submodule.mem_comap

/-- Global bridge to `FptSymbols.RationalQuotient H`. -/
def global_H3_to_rationalQuot (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ 3 →ₗ[K] RationalQuotient H :=
  (eulerH3ToRationalQuot H hS.isHomog (smoothSextic_ne_zero hS)).comp
    (globalCyclicZetaEquivEuler hS ζ hζ 3).toLinearMap

end FinalDefs

/-- Bundled final global `σ`-equivariance and open-restriction theorems for `globalCyclicZetaEquivEuler`. -/
structure GriffithsGlobalFinalProp : Prop where
  globalCyclicZetaEquivEuler_res_open : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (n : ℤ) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n)
    {A₀ : Scheme.{u}} [A₀.IsSeparated] {sA₀ : A₀ ⟶ Spec (CommRingCat.of K)}
    (cA₀ : Nonempty (FinAffineCover A₀))
    (j₀ : A₀ ⟶ (openTH hS.isHomog).toScheme) (hj₀ : j₀ ≫ sTH hS.isHomog = sA₀),
    H_dR_pullback (f := j₀ ≫ (openTH hS.isHomog).ι) (by rw [Category.assoc]; exact hj₀)
        cA₀ (tkHasFinAffineCover K H hS.isHomog) n x.1 =
      H_dR_pullback hj₀ cA₀ (openTHHasFinAffineCover hS.isHomog) n
        (openTH_H_dR_equiv hS n
          ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
            (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
            (((openZetaToEulerChain_isQuasiIso hS ζ hζ).equiv n).symm
              (globalCyclicZetaEquivEuler hS ζ hζ n x))))
  mem_global_sigmaOddH3_iff : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (x : H_dR_cyclic_zeta hS.isHomog ζ hζ 3),
    x ∈ global_sigmaOddH3 hS ζ hζ hσH ↔
      H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog (sigmaP3Poly_eq_of_sigmaPoly hσH))
        (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) 3 x.1 = -x.1

end FptGriffithsSurj


