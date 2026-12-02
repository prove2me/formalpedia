-- Prove2me | Definitions.hex_36.hex_52.Def_HodgeComputerFormal_CechDeRham_Support2API
-- name    : HodgeComputerFormal_CechDeRham_Support2API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:19:27.178683+00:00
-- url     : https://prove2.me/theorems/3652f11a-e6fd-5886-9b42-75d4620947d7
-- title:
--   HodgeComputer definitions: CechDeRham Support2API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Support2API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_21.hex_f1.Def_HodgeComputerFormal_CechDeRham_Support2b
import Theorems.hex_8b.hex_08.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_props

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

theorem H_dR_pullback_bijective_of_support_vanish {X U : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hj hX hU n))
    (h1 : Subsingleton (H_dR_support hj hX hU (n + 1))) :
    Function.Bijective (H_dR_pullback hj hU hX n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props.H_dR_pullback_bijective_of_support_vanish hj hX hU n h0 h1

theorem H_dR_support_restrict_bijective {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (h0 : Subsingleton (H_dR_support hj hX hU n))
    (h1 : Subsingleton (H_dR_support hj hX hU (n + 1))) :
    Function.Bijective (H_dR_support_restrict hj hi hX hU hW n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props.H_dR_support_restrict_bijective hj hi hX hU hW n h0 h1

theorem H_dR_support_vanish_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (h1 : Subsingleton (H_dR_support hj hX hU n))
    (h2 : Subsingleton (H_dR_support hi hU hW n)) :
    Subsingleton (H_dR_support (j := i ≫ j) (by rw [Category.assoc, hj, hi]) hX hW n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props.H_dR_support_vanish_of_strat hj hi hX hU hW n h1 h2

theorem H_dR_support_vanish_left_of_strat {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (hcomp : Subsingleton (H_dR_support (j := i ≫ j) (by rw [Category.assoc, hj, hi]) hX hW n))
    (hright : Subsingleton (H_dR_support hi hU hW (n - 1))) :
    Subsingleton (H_dR_support hj hX hU n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props.H_dR_support_vanish_left_of_strat hj hi hX hU hW n hcomp hright

theorem H_dR_support_vanish_of_isIso {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} [IsIso j] (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    Subsingleton (H_dR_support hj hX hU n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_props.H_dR_support_vanish_of_isIso hj hX hU n

end HodgeComputer.CechDeRham


