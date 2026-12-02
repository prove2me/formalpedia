-- Prove2me | Definitions.hex_b1.hex_30.Def_HodgeComputerFPT_DerivedBridge_HC
-- name    : HodgeComputerFPT_DerivedBridge_HC
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:47.550176+00:00
-- url     : https://prove2.me/theorems/b1300c8d-2111-5c8a-ae51-5c07803a25fb
-- title:
--   HodgeComputer definitions: DerivedBridge HC
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_DerivedBridge_HC` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptDerivedBridge.lean

import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

namespace FptDerivedBridge

open AlgebraicGeometry CategoryTheory Limits HodgeComputer.CechDeRham

def addHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x y : H_dR sX hX n) : H_dR sX hX n :=
  x + y

/-- Explicit scalar multiplication helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def smulHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (a : L) (x : H_dR sX hX n) : H_dR sX hX n :=
  a • x

/-- Explicit negation helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def negHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x : H_dR sX hX n) : H_dR sX hX n :=
  -x

/-- Explicit zero helper on `H_dR` parameterized by the base `CommRing` instance `c`. -/
def zeroHC {L : Type} [c : CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ} : H_dR sX hX n :=
  0

/-- Explicit pullback application helper parameterized by the base `CommRing` instance `c`. -/
def applyPullbackC {L : Type} [c : CommRing L]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) : H_dR sX hX n :=
  H_dR_pullback hf hX hY n x

lemma smulHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (a : L) (x : H_dR sX hX n) : smulHC a x = a • x := rfl

lemma negHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ}
    (x : H_dR sX hX n) : negHC x = -x := rfl

lemma zeroHC_eq {L : Type} [CommRing L]
    {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of L)}
    {hX : Nonempty (FinAffineCover X)} {n : ℤ} :
    (zeroHC (sX := sX) (hX := hX) (n := n)) = 0 := rfl

lemma applyPullbackC_eq {L : Type} [CommRing L]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (x : H_dR sY hY n) :
    applyPullbackC hf hX hY n x = H_dR_pullback hf hX hY n x := rfl

/-- Transport a cohomology class across equal base `CommRing` instances, structure maps, and covers. -/
def castH_dR {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {Z : Scheme.{0}}
    {sZ1 : Z ⟶ Spec (@CommRingCat.of L c1)} {sZ2 : Z ⟶ Spec (@CommRingCat.of L c2)}
    (hsZ : sZ2 = sZ1 ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    {hZ1 hZ2 : Nonempty (FinAffineCover Z)} (hZ_eq : hZ2 = hZ1) (n : ℤ)
    (x : @H_dR L c2 Z sZ2 hZ2 n) : @H_dR L c1 Z sZ1 hZ1 n := by
  subst hc
  subst hZ_eq
  have hsZ' : sZ2 = sZ1 := by simpa using hsZ
  subst hsZ'
  exact x

/-- Pullback across two definitionally equal `CommRing` instances on the base ring `L`. -/
def pullbackSwitch {L : Type} {c1 c2 : CommRing L} (hc : c1 = c2)
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (@CommRingCat.of L c1)} {sY : Y ⟶ Spec (@CommRingCat.of L c2)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (n : ℤ) (y : @H_dR L c2 Y sY hY n) : @H_dR L c1 X sX hX n := by
  subst hc
  exact applyPullbackC (c := c1) (by simpa using hf) hX hY n y

end FptDerivedBridge


