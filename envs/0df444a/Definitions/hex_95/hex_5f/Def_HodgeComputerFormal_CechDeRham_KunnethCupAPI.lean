-- Prove2me | Definitions.hex_95.hex_5f.Def_HodgeComputerFormal_CechDeRham_KunnethCupAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethCupAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:19:21.909817+00:00
-- url     : https://prove2.me/theorems/955f20f9-d9f6-5583-abbc-3e35d55b4561
-- title:
--   KunnethCupAPI: Thin Re-Exports of Čech Cup Chain Map Laws
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethCupAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethCup.lean

import Definitions.hex_19.hex_5b.Def_HodgeComputerFormal_CechDeRham_KunnethCup
import Theorems.hex_23.hex_d3.Thm_HodgeComputer_Formal_CechDeRham_kunnethCup_laws

/-!
# KunnethCupAPI: Thin Re-Exports of Čech Cup Chain Map Laws
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

lemma cechCupChainMap_pullback {K : Type u} [CommRing K] {Z Z' : Scheme.{u}}
    {sZ : Z ⟶ Spec (CommRingCat.of K)} {sZ' : Z' ⟶ Spec (CommRingCat.of K)} {f : Z' ⟶ Z}
    (hf : f ≫ sZ = sZ') (W' : FinAffineCover Z') (W : FinAffineCover Z)
    (ρ : Fin W'.m → Fin W.m) (hρ : ∀ i, W'.open_ i ≤ f ⁻¹ᵁ W.open_ (ρ i)) :
    (pullbackChainMap hf W' W ρ hρ).comp (cechCupChainMap sZ W) =
      (cechCupChainMap sZ' W').comp
        (tensorChainMap (pullbackChainMap hf W' W ρ hρ) (pullbackChainMap hf W' W ρ hρ)) :=
  HodgeComputer.Formal.CechDeRham.kunnethCup_laws.{u}.cechCupChainMap_pullback hf W' W ρ hρ

lemma cechCupChainMap_aug {K : Type u} [CommRing K] {Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (CommRingCat.of K)) (W : FinAffineCover Z) :
    (cechCupChainMap sZ W).comp (tensorChainMap (cechDeRhamAug sZ W) (cechDeRhamAug sZ W)) =
      (cechDeRhamAug sZ W).comp
        (deRhamTensorMap K (AlgHom.id K (Sec sZ ⊤)) (AlgHom.id K (Sec sZ ⊤))) :=
  HodgeComputer.Formal.CechDeRham.kunnethCup_laws.{u}.cechCupChainMap_aug sZ W

end HodgeComputer.CechDeRham


