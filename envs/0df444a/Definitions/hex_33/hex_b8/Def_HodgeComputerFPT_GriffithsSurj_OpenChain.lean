-- Prove2me | Definitions.hex_33.hex_b8.Def_HodgeComputerFPT_GriffithsSurj_OpenChain
-- name    : HodgeComputerFPT_GriffithsSurj_OpenChain
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:44:58.378822+00:00
-- url     : https://prove2.me/theorems/33b871d1-e51c-5039-8c1b-88b960418f91
-- title:
--   HodgeComputer definitions: GriffithsSurj OpenChain
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_OpenChain` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_dc.hex_d5.Def_HodgeComputerFPT_GriffithsSurj_OpenZeta
import Theorems.hex_5b.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_global_open_b

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenChainDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma openTH_raw_eulerContr_zero (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    eulerContrH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_b.{u}.openTH_raw_eulerContr_zero hS ζ hζ p ω

private lemma openTH_raw_mem_wtNegTwo (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω) ∈
      wtNegTwoSub H hS.isHomog p :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_b.{u}.openTH_raw_mem_wtNegTwo hS ζ hζ p ω

/-- Forward map `Ω^p(openTH)[ζ] →ₗ[K] eulerSub H hS.isHomog p` induced by `openTHToCubicLoc`! -/
def openZetaToEulerFun (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) →ₗ[K]
      ↥(eulerSub H hS.isHomog p) where
  toFun ω :=
    ⟨⟨(etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω),
      openTH_raw_mem_wtNegTwo hS ζ hζ p ω⟩,
     openTH_raw_eulerContr_zero hS ζ hζ p ω⟩
  map_add' x y := Subtype.ext (Subtype.ext (by
    change (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p (x + y)) =
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p x) +
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p y)
    rw [map_add, map_add]))
  map_smul' c x := Subtype.ext (Subtype.ext (by
    change (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p (c • x)) =
      c • (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p x)
    rw [map_smul, map_smul]))

private lemma openZetaToEulerChain_comm_val (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    let dω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat (p + 1)) :=
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).d (Int.ofNat p) ω
    ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
        (twistedDiff (isUnit_toPolyLoc_H H) p (openZetaToEulerFun hS ζ hζ p ω).1.1)).1 =
      ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
        (openZetaToEulerFun hS ζ hζ (p + 1) dω).1.1).1 := by
  intro dω
  have hcomm := LinearMap.congr_fun
    ((etaleTwistedChainMap (K := K) (isUnit_toPolyLoc_H H) ζ hζ).comm (Int.ofNat p))
    (openZetaToEulerFun hS ζ hζ p ω).1.1
  have hcomm' : ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1))
      (twistedDiff (isUnit_toPolyLoc_H H) p (openZetaToEulerFun hS ζ hζ p ω).1.1)).1 =
    deRhamDiff K (CubicExt (toPolyLoc H H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 :=
    congrArg Subtype.val hcomm.symm
  have h1 : (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 =
      (openTHToCubEig hS ζ hζ p ω).1 :=
    congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply _)
  have h2 : (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)
        (openZetaToEulerFun hS ζ hζ (p + 1) dω).1.1).1 =
      (openTHToCubEig hS ζ hζ (p + 1) dω).1 :=
    congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)).apply_symm_apply _)
  have hstep1 : deRhamDiff K (CubicExt (toPolyLoc H H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 =
      deRhamDiff K (CubicExt (toPolyLoc H H)) p (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1) :=
    congrArg (deRhamDiff K (CubicExt (toPolyLoc H H)) p) h1
  have hstep2 : deRhamDiff K (CubicExt (toPolyLoc H H)) p (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1) =
      deRhamMap (openTHToCubicLoc hS.isHomog) (p + 1)
        (deRhamDiff K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)) p ω.1) :=
    (deRhamMap_diff (openTHToCubicLoc hS.isHomog) p ω.1).symm
  exact hcomm'.trans (hstep1.trans (hstep2.trans h2.symm))

private lemma openZetaToEulerChain_comm_ofNat (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) :
    (eulerTwistedComplex H hS.isHomog).d (Int.ofNat p) ∘ₗ openZetaToEulerFun hS ζ hζ p =
      openZetaToEulerFun hS ζ hζ (p + 1) ∘ₗ
        (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).d (Int.ofNat p) :=
  LinearMap.ext fun ω => Subtype.ext <| Subtype.ext <|
    (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ (p + 1)).injective <|
      Subtype.ext (openZetaToEulerChain_comm_val hS ζ hζ p ω)

/-- Forward chain map `Ω•(openTH)[ζ] → eulerTwistedComplex H hS.isHomog`! -/
def openZetaToEulerChain (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ)
      (eulerTwistedComplex H hS.isHomog) where
  f n := match n with
    | Int.ofNat p => openZetaToEulerFun hS ζ hζ p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => openZetaToEulerChain_comm_ofNat hS ζ hζ p
    | Int.negSucc 0 => LinearMap.ext fun _ => (map_zero (openZetaToEulerFun hS ζ hζ 0)).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

end OpenChainDefs

/-- Bundled `σ`-intertwining lemma for `openZetaToEulerChain`. -/
structure GriffithsOpenSigmaProp : Prop where
  openZetaToEulerChain_sigma : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaPoly K H = H) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p))
    (hσω : deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1 ∈
      eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)),
    openZetaToEulerFun hS ζ hζ p ⟨deRhamMap (sigmaOpenTHAlg hS (by rw [← sigmaPoly_eq_sigmaP3Poly]; exact hσH)) p ω.1, hσω⟩ =
      (sigmaEulerChain H hS.isHomog hσH).f (Int.ofNat p) (openZetaToEulerFun hS ζ hζ p ω)

/-- Bundled bijectivity and quasi-isomorphism of `openZetaToEulerChain`. -/
structure GriffithsOpenBijProp : Prop where
  openZetaToEulerFun_bijective : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
    Function.Bijective (openZetaToEulerFun hS ζ hζ p)
  openZetaToEulerChain_isQuasiIso : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    (openZetaToEulerChain hS ζ hζ).IsQuasiIso

end FptGriffithsSurj


