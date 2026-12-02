-- Prove2me | Definitions.hex_82.hex_c6.Def_HodgeComputerFormal_CechDeRham_KunnethSchemeAPI
-- name    : HodgeComputerFormal_CechDeRham_KunnethSchemeAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:27:26.123466+00:00
-- url     : https://prove2.me/theorems/82c6ca4e-a264-4714-94dc-7a5d39ed7a1d
-- title:
--   KunnethSchemeAPI: Thin Re-Exports of Scheme-Level Künneth Naturality & Affine Base Case
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_KunnethSchemeAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethScheme.lean

import Definitions.hex_f4.hex_16.Def_HodgeComputerFormal_CechDeRham_KunnethScheme
import Theorems.hex_d0.hex_a7.Thm_HodgeComputer_Formal_CechDeRham_kunnethScheme_theorems

/-!
# KunnethSchemeAPI: Thin Re-Exports of Scheme-Level Künneth Naturality & Affine Base Case
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

theorem kunnethChainMap_natural {K : Type u} [CommRing K]
    {X Y P X' Y' P' : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sP : P ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
    {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
    {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP} (F : KProdHom D' D)
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) :
    (pullbackChainMap F.hP (D'.cover U' V') (D.cover U V) (prodIdx ρU ρV)
        (F.cover_le U' U V' V ρU hρU ρV hρV)).comp (kunnethChainMap D U V) =
      (kunnethChainMap D' U' V').comp
        (tensorChainMap (pullbackChainMap F.hX U' U ρU hρU) (pullbackChainMap F.hY V' V ρV hρV)) :=
  HodgeComputer.Formal.CechDeRham.kunnethScheme_theorems.{u}.kunnethChainMap_natural F U' U V' V ρU hρU ρV hρV

theorem kunnethChainMap_isQuasiIso_affine {K : Type u} [Field K]
    {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    (D : KProdData sX sY sP) [IsAffine X] [IsAffine Y]
    (U : FinAffineCover X) (V : FinAffineCover Y) : (kunnethChainMap D U V).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.kunnethScheme_theorems.{u}.kunnethChainMap_isQuasiIso_affine D U V

end HodgeComputer.CechDeRham


