-- Prove2me | Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:21:58.178431+00:00
-- url     : https://prove2.me/theorems/a5b76c0c-6f09-5543-94d2-d9a3f7c9f8a8
-- title:
--   KunnethMayerVietorisAPI: Thin Re-Exports of Mayer–Vietoris & Tensor-Excision Theorems
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethMayerVietoris.lean

import Definitions.hex_55.hex_94.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietoris
import Theorems.hex_f3.hex_76.Thm_HodgeComputer_Formal_CechDeRham_kunnethMayerVietoris_theorems

/-!
# KunnethMayerVietorisAPI: Thin Re-Exports of Mayer–Vietoris & Tensor-Excision Theorems
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section TwoOfThree

variable {K : Type u} [CommRing K]

theorem KChainMap.isQuasiIso_of_comp_left {A B C : KComplex.{u, v} K} {g : KChainMap B C}
    {f : KChainMap A B} (hgf : (g.comp f).IsQuasiIso) (hg : g.IsQuasiIso) : f.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.isQuasiIso_of_comp_left hgf hg

theorem KChainMap.isQuasiIso_of_comp_right {A B C : KComplex.{u, v} K} {g : KChainMap B C}
    {f : KChainMap A B} (hgf : (g.comp f).IsQuasiIso) (hf : f.IsQuasiIso) : g.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.isQuasiIso_of_comp_right hgf hf

theorem KChainMap.isQuasiIso_of_square {A B C D : KComplex.{u, v} K}
    {t : KChainMap A B} {a : KChainMap A C} {b : KChainMap B D} {r : KChainMap C D}
    (hsq : b.comp t = r.comp a) (ha : a.IsQuasiIso) (hr : r.IsQuasiIso) (hb : b.IsQuasiIso) :
    t.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.isQuasiIso_of_square hsq ha hr hb

theorem KChainMap.isQuasiIso_of_mv
    {A A₁ A₂ A₁₂ B B₁ B₂ B₁₂ : KComplex.{u, v} K}
    {rA : KChainMap A A₁} {rA' : KChainMap A₂ A₁₂} {sA : KChainMap A A₂}
    {sA₁ : KChainMap A₁ A₁₂} (hA : rA'.comp sA = sA₁.comp rA)
    {rB : KChainMap B B₁} {rB' : KChainMap B₂ B₁₂} {sB : KChainMap B B₂}
    {sB₁ : KChainMap B₁ B₁₂} (hB : rB'.comp sB = sB₁.comp rB)
    (κ : KChainMap A B) (κ₁ : KChainMap A₁ B₁) (κ₂ : KChainMap A₂ B₂) (κ₁₂ : KChainMap A₁₂ B₁₂)
    (h₁ : rB.comp κ = κ₁.comp rA) (h₂ : sB.comp κ = κ₂.comp sA)
    (h₁₂ : rB'.comp κ₂ = κ₁₂.comp rA') (h₁₂' : sB₁.comp κ₁ = κ₁₂.comp sA₁)
    (hexA : (KComplex.fibMap sA sA₁ hA).IsQuasiIso)
    (hexB : (KComplex.fibMap sB sB₁ hB).IsQuasiIso)
    (hκ₁ : κ₁.IsQuasiIso) (hκ₂ : κ₂.IsQuasiIso) (hκ₁₂ : κ₁₂.IsQuasiIso) : κ.IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.isQuasiIso_of_mv hA hB κ κ₁ κ₂ κ₁₂ h₁ h₂ h₁₂ h₁₂' hexA hexB hκ₁ hκ₂ hκ₁₂

lemma tensorSwap_isQuasiIso (A B : KComplex.{u, v} K) : (tensorSwap A B).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.tensorSwap_isQuasiIso A B

lemma KChainMap.f_objEq {A B : KComplex.{u, v} K} (φ : KChainMap A B) {i j : ℤ} (hij : i = j)
    (x : A.obj i) : φ.f j (A.objEq hij x) = B.objEq hij (φ.f i x) :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.f_objEq φ hij x

lemma tensorFibMap_natural {A₁ B₁ A₂ B₂ C : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂}
    (gA : KChainMap A₁ A₂) (gB : KChainMap B₁ B₂) (hsq : f₂.comp gA = gB.comp f₁)
    (hB₁ : B₁.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (hsq' : (tensorChainMap f₂ (KChainMap.id C)).comp (tensorChainMap gA (KChainMap.id C)) =
      (tensorChainMap gB (KChainMap.id C)).comp (tensorChainMap f₁ (KChainMap.id C))) :
    (KComplex.fibMap (tensorChainMap gA (KChainMap.id C)) (tensorChainMap gB (KChainMap.id C))
        hsq').comp (tensorFibMap (C := C) f₁ hB₁) =
      (tensorFibMap (C := C) f₂ hB₂).comp
        (tensorChainMap (KComplex.fibMap gA gB hsq) (KChainMap.id C)) :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.tensorFibMap_natural gA gB hsq hB₁ hB₂ hsq'

end TwoOfThree

section FieldExcision

variable {K : Type u} [Field K]

theorem tensor_excision_left {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r)
    (hA : A.IsNatSupported) (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hA₁₂ : A₁₂.IsNatSupported) (hC : C.IsNatSupported)
    (h' : (tensorChainMap r' (KChainMap.id C)).comp (tensorChainMap s (KChainMap.id C)) =
      (tensorChainMap s₁ (KChainMap.id C)).comp (tensorChainMap r (KChainMap.id C)))
    (hex : (KComplex.fibMap s s₁ h).IsQuasiIso) :
    (KComplex.fibMap (tensorChainMap s (KChainMap.id C)) (tensorChainMap s₁ (KChainMap.id C))
      h').IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.tensor_excision_left h hA hA₁ hA₂ hA₁₂ hC h' hex

theorem tensor_excision_right {A A₁ A₂ A₁₂ C : KComplex.{u, v} K}
    {r : KChainMap A A₁} {r' : KChainMap A₂ A₁₂} {s : KChainMap A A₂} {s₁ : KChainMap A₁ A₁₂}
    (h : r'.comp s = s₁.comp r)
    (hA : A.IsNatSupported) (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hA₁₂ : A₁₂.IsNatSupported) (hC : C.IsNatSupported)
    (h' : (tensorChainMap (KChainMap.id C) r').comp (tensorChainMap (KChainMap.id C) s) =
      (tensorChainMap (KChainMap.id C) s₁).comp (tensorChainMap (KChainMap.id C) r))
    (hex : (KComplex.fibMap s s₁ h).IsQuasiIso) :
    (KComplex.fibMap (tensorChainMap (KChainMap.id C) s) (tensorChainMap (KChainMap.id C) s₁)
      h').IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethMayerVietoris_theorems.{u, v}.tensor_excision_right h hA hA₁ hA₂ hA₁₂ hC h' hex

end FieldExcision

end HodgeComputer.CechDeRham


