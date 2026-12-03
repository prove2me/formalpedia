-- Prove2me | Definitions.hex_dc.hex_d5.Def_HodgeComputerFPT_GriffithsSurj_OpenZeta
-- name    : HodgeComputerFPT_GriffithsSurj_OpenZeta
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:41:45.308592+00:00
-- url     : https://prove2.me/theorems/dcd55c36-f584-5d9c-90dc-0a81770af6a5
-- title:
--   HodgeComputer definitions: GriffithsSurj OpenZeta
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_OpenZeta` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_31.hex_f6.Def_HodgeComputerFPT_GriffithsSurj_Global
import Theorems.hex_90.hex_a4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_global_open_a

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenZetaDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

lemma valToCubicLoc_mk (hH : H.IsHomogeneous 6) (n : ℕ) (x : CubicExt H)
    (hx : x ∈ cyclicGrading K H (n • 6)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    valToCubicLoc hH
        (HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx) =
      ⟨(invH H) ^ n * toPolyLoc H x.p0, (invH H) ^ n * toPolyLoc H x.p1, (invH H) ^ n * toPolyLoc H x.p2⟩ :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_a.{u}.valToCubicLoc_mk hH n x hx

lemma openTHToCubicLoc_omega (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openTHToCubicLoc hS.isHomog).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp (openTHToCubicLoc hS.isHomog) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_a.{u}.openTHToCubicLoc_omega hS ζ hζ

omit [CharZero K] in
private lemma deRhamMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap f₁ p (deRhamMap f₂ p ω) = deRhamMap g₁ p (deRhamMap g₂ p ω) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp, ← deRhamMap_comp, h]

def openTHToCubEig (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p) →ₗ[K]
    eigenSubmodule (deRhamComplex K (CubicExt (toPolyLoc H H))) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) where
  toFun := fun ⟨ω, hω⟩ =>
    let ω' : deRhamModule K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)) p := ω
    ⟨deRhamMap (openTHToCubicLoc hS.isHomog) p ω', (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) _).mpr (by
      have h1 : deRhamMap (omegaOpenTHAlg hS ζ hζ) p ω' = ζ • ω' :=
        (mem_eigenSubmodule_iff _ _ ζ (Int.ofNat p) ω).mp hω
      change deRhamMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom p
          (deRhamMap (openTHToCubicLoc hS.isHomog) p ω') =
        ζ • deRhamMap (openTHToCubicLoc hS.isHomog) p ω'
      rw [deRhamMap_square (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom (openTHToCubicLoc hS.isHomog)
            (openTHToCubicLoc hS.isHomog) (omegaOpenTHAlg hS ζ hζ) (openTHToCubicLoc_omega hS ζ hζ).symm p ω',
          h1, map_smul])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

end OpenZetaDefs

/-- Bundled Euler-contraction and weight-`-2` membership lemmas for `openZetaToEulerFun`. -/
structure GriffithsGlobalOpenBProp : Prop where
  openTH_raw_eulerContr_zero : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)),
    eulerContrH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 = 0
  openTH_raw_mem_wtNegTwo : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)),
    (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω) ∈
      wtNegTwoSub H hS.isHomog p

end FptGriffithsSurj


