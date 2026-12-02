-- Prove2me | Definitions.hex_30.hex_7c.Def_HodgeComputerFPT_Cyclic_SmoothCoordAPI
-- name    : HodgeComputerFPT_Cyclic_SmoothCoordAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:05:28.105017+00:00
-- url     : https://prove2.me/theorems/307c376d-3d71-5f52-a681-4fad65c676bd
-- title:
--   HodgeComputer definitions: Cyclic SmoothCoordAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_SmoothCoordAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_b6.hex_56.Def_HodgeComputerFPT_Cyclic_SmoothCoord
import Theorems.hex_35.hex_84.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_bicomplex_row_qi
import Theorems.hex_9b.hex_8a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_smooth_tr
import Theorems.hex_37.hex_b5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_affine_pole_qi

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

theorem KBicomplexMap.totMap_isQuasiIso_of_row_isQuasiIso {K : Type u} [Field K]
    {B₁ B₂ : KBicomplex.{u, v} K}
    (Φ : KBicomplexMap B₁ B₂) (hrow : ∀ q : ℕ, (Φ.rowMap q).IsQuasiIso) :
    Φ.totMap.IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_bicomplex_row_qi.{u, v}.totMap_isQuasiIso_of_row_isQuasiIso Φ hrow

def smooth_tr_equiv {K : Type u} [Field K] [CharZero K]
    {A : Type u} [CommRing A] [Algebra K A] {h : A} {r : ℕ}
    (D : SmoothCoordData K A h r) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) :=
  LinearEquiv.ofBijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p)
    (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_smooth_tr.{u}.smoothTrFwd_bijective D ζ hζ p)

theorem affine_cyclic_pole_isQuasiIso {K : Type u} [Field K] [CharZero K]
    {A Ah : Type u} [CommRing A] [CommRing Ah] [Algebra K A] [Algebra K Ah]
    {h : A} {r : ℕ} (D : SmoothCoordData K A h r)
    (f : A →ₐ[K] Ah) (hLoc : @IsLocalization.Away A _ h Ah _ f.toRingHom.toAlgebra)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hreg : ∀ a : A, h * a = 0 → a = 0) :
    (eigenChainMap
      (ωC := deckDeRhamChain (K := K) (h := h) ζ hζ)
      (ωD := deckDeRhamChain (K := K) (h := f h) ζ hζ)
      (deRhamComplexMap (CubicExt.map (h := h) f))
      (by
        dsimp only [deckDeRhamChain]
        rw [← deRhamComplexMap_comp, ← deRhamComplexMap_comp]
        congr 1; apply AlgHom.ext; intro x; apply CubicExt.ext <;> simp [CubicExt.map, CubicExt.deckAut])
      ζ).IsQuasiIso :=
  HodgeComputer.FourPlusTwoResidual.Proof.cyclic_affine_pole_qi.{u}.affine_cyclic_pole_isQuasiIso D f hLoc ζ hζ hreg

end FptCyclicHomotopy


