-- Prove2me | Definitions.hex_55.hex_94.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietoris
-- name    : HodgeComputerFormal_CechDeRham_KunnethMayerVietoris
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:18:25.764849+00:00
-- url     : https://prove2.me/theorems/5594b8ac-12f8-5375-943c-871a8e2a124b
-- title:
--   KunnethMayerVietoris: Abstract Mayer–Vietoris Five-Lemma Statements for Künneth
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethMayerVietoris` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethMayerVietoris.lean

import Definitions.hex_33.hex_45.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraAPI

/-!
# KunnethMayerVietoris: Abstract Mayer–Vietoris Five-Lemma Statements for Künneth
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

/-- Bundled homological Mayer–Vietoris and tensor-excision theorems over `KComplex K`. -/
structure KunnethMayerVietorisBundle : Prop where
  isQuasiIso_of_comp_left : ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
    {g : KChainMap B C} {f : KChainMap A B}, (g.comp f).IsQuasiIso → g.IsQuasiIso → f.IsQuasiIso
  isQuasiIso_of_comp_right : ∀ {K : Type u} [CommRing K] {A B C : KComplex.{u, v} K}
    {g : KChainMap B C} {f : KChainMap A B}, (g.comp f).IsQuasiIso → f.IsQuasiIso → g.IsQuasiIso
  isQuasiIso_of_square : ∀ {K : Type u} [CommRing K] {A B C D : KComplex.{u, v} K}
    {t : KChainMap A B} {a : KChainMap A C} {b : KChainMap B D} {r : KChainMap C D},
    b.comp t = r.comp a → a.IsQuasiIso → r.IsQuasiIso → b.IsQuasiIso → t.IsQuasiIso
  isQuasiIso_of_mv : ∀ {K : Type u} [CommRing K]
    {A A₁ A₂ A₁₂ B B₁ B₂ B₁₂ : KComplex.{u, v} K}
    {rA : KChainMap A A₁} {rA' : KChainMap A₂ A₁₂} {sA : KChainMap A A₂}
    {sA₁ : KChainMap A₁ A₁₂} (hA : rA'.comp sA = sA₁.comp rA)
    {rB : KChainMap B B₁} {rB' : KChainMap B₂ B₁₂} {sB : KChainMap B B₂}
    {sB₁ : KChainMap B₁ B₁₂} (hB : rB'.comp sB = sB₁.comp rB)
    (κ : KChainMap A B) (κ₁ : KChainMap A₁ B₁) (κ₂ : KChainMap A₂ B₂) (κ₁₂ : KChainMap A₁₂ B₁₂),
    rB.comp κ = κ₁.comp rA → sB.comp κ = κ₂.comp sA →
    rB'.comp κ₂ = κ₁₂.comp rA' → sB₁.comp κ₁ = κ₁₂.comp sA₁ →
    (KComplex.fibMap sA sA₁ hA).IsQuasiIso →
    (KComplex.fibMap sB sB₁ hB).IsQuasiIso →
    κ₁.IsQuasiIso → κ₂.IsQuasiIso → κ₁₂.IsQuasiIso → κ.IsQuasiIso
  tensorSwap_isQuasiIso : ∀ {K : Type u} [CommRing K] (A B : KComplex.{u, v} K),
    (tensorSwap A B).IsQuasiIso
  f_objEq : ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    {i j : ℤ} (hij : i = j) (x : A.obj i), φ.f j (A.objEq hij x) = B.objEq hij (φ.f i x)
  tensorFibMap_natural : ∀ {K : Type u} [CommRing K] {A₁ B₁ A₂ B₂ C : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂}
    (gA : KChainMap A₁ A₂) (gB : KChainMap B₁ B₂) (hsq : f₂.comp gA = gB.comp f₁)
    (hB₁ : B₁.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (hsq' : (tensorChainMap f₂ (KChainMap.id C)).comp (tensorChainMap gA (KChainMap.id C)) =
      (tensorChainMap gB (KChainMap.id C)).comp (tensorChainMap f₁ (KChainMap.id C))),
    (KComplex.fibMap (tensorChainMap gA (KChainMap.id C)) (tensorChainMap gB (KChainMap.id C))
        hsq').comp (tensorFibMap (C := C) f₁ hB₁) =
      (tensorFibMap (C := C) f₂ hB₂).comp
        (tensorChainMap (KComplex.fibMap gA gB hsq) (KChainMap.id C))
  tensor_excision_left : ∀ {K : Type u} [Field K] {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r),
    A.IsNatSupported → A₁.IsNatSupported → A₂.IsNatSupported → A₁₂.IsNatSupported →
    C.IsNatSupported →
    ∀ (h' : (tensorChainMap r' (KChainMap.id C)).comp (tensorChainMap s (KChainMap.id C)) =
      (tensorChainMap s₁ (KChainMap.id C)).comp (tensorChainMap r (KChainMap.id C))),
    (KComplex.fibMap s s₁ h).IsQuasiIso →
    (KComplex.fibMap (tensorChainMap s (KChainMap.id C)) (tensorChainMap s₁ (KChainMap.id C))
      h').IsQuasiIso
  tensor_excision_right : ∀ {K : Type u} [Field K] {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r),
    A.IsNatSupported → A₁.IsNatSupported → A₂.IsNatSupported → A₁₂.IsNatSupported →
    C.IsNatSupported →
    ∀ (h' : (tensorChainMap (KChainMap.id C) r').comp (tensorChainMap (KChainMap.id C) s) =
      (tensorChainMap (KChainMap.id C) s₁).comp (tensorChainMap (KChainMap.id C) r)),
    (KComplex.fibMap s s₁ h).IsQuasiIso →
    (KComplex.fibMap (tensorChainMap (KChainMap.id C) s) (tensorChainMap (KChainMap.id C) s₁)
      h').IsQuasiIso

end HodgeComputer.CechDeRham


