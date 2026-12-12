-- Prove2me | Definitions.hex_23.hex_60.Def_P06AndDecoder
-- name    : P06AndDecoder
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:21:23.757221+00:00
-- url     : https://prove2.me/theorems/23605ff7-373b-50ae-96bd-b15c4536cb17
-- title:
--   AND Clause Slots and F₂ Algebra Operations
-- statement:
--   F₂Ops axiomatizes the ordinary characteristic-two commutative ring operations used by the source-slot expressions. The definitions give the literal inputs, standard AND violations, the prefix-guarded second violation, three Boolean slots, an affine decoder including the constant source, and the two Boolean clause relations.
-- source:
--   Comparison of standard and prefix-guarded AND slots over characteristic two, 11 December 2026.

import Std

namespace P06AndDecoder

/-- Operations of an ordinary commutative F₂-algebra, in xor/and notation. -/
structure F2Ops (R : Type) where
  z : R
  u : R
  a : R → R → R
  m : R → R → R
  az : ∀ x, a z x = x
  aa : ∀ x y t, a (a x y) t = a x (a y t)
  ac : ∀ x y, a x y = a y x
  self : ∀ x, a x x = z
  mu : ∀ x, m u x = x
  mz : ∀ x, m z x = z
  ma : ∀ x y t, m (m x y) t = m x (m y t)
  mc : ∀ x y, m x y = m y x
  dist : ∀ x y t, m x (a y t) = a (m x y) (m x t)

variable {R : Type} (o : F2Ops R)

def onePlus (x : R) : R := o.a o.u x
def d₁ (y v : R) : R := o.m y (onePlus o v)
def d₂ (y t : R) : R := o.m y (onePlus o t)
def d₃ (y v t : R) : R := o.m (o.m (onePlus o y) v) t
def guardedD₂ (y v t : R) : R := o.m v (d₂ o y t)
def boolSlot (x : R) : R := o.m x (onePlus o x)

/-- The standard-clause degree-two identity. -/
def standardDecode (y v t : R) : R :=
  o.a (o.a (o.a y (d₁ o y v)) (o.m v (d₂ o y t))) (d₃ o y v t)

/-- The prefix-guarded degree-one identity. -/
def guardedDecode (y v t : R) : R :=
  o.a (o.a (o.a y (d₁ o y v)) (guardedD₂ o y v t)) (d₃ o y v t)

/-- F₂ truth-value operations used to rule out a degree-one decoder. -/
def boolOps : F2Ops Bool where
  z := false
  u := true
  a := fun x y => x != y
  m := (· && ·)
  az := by intro x; cases x <;> rfl
  aa := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  ac := by intro x y; cases x <;> cases y <;> rfl
  self := by intro x; cases x <;> rfl
  mu := by intro x; cases x <;> rfl
  mz := by intro x; cases x <;> rfl
  ma := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  mc := by intro x y; cases x <;> cases y <;> rfl
  dist := by intro x y z; cases x <;> cases y <;> cases z <;> rfl

def source (y v t : Bool) : Fin 10 → Bool
  | 0 => true
  | 1 => y
  | 2 => v
  | 3 => t
  | 4 => d₁ boolOps y v
  | 5 => d₂ boolOps y t
  | 6 => d₃ boolOps y v t
  | 7 => boolSlot boolOps y
  | 8 => boolSlot boolOps v
  | 9 => boolSlot boolOps t

def bxor (x y : Bool) : Bool := x != y

def affineDecode (a : Fin 10 → Bool) (y v t : Bool) : Bool :=
  bxor (a 0 && true) (bxor (a 1 && y) (bxor (a 2 && v)
    (bxor (a 3 && t) (bxor (a 4 && source y v t 4)
      (bxor (a 5 && source y v t 5) (bxor (a 6 && source y v t 6)
        (bxor (a 7 && source y v t 7) (bxor (a 8 && source y v t 8)
          (a 9 && source y v t 9)))))))))

def standardModels (y v t : Bool) : Bool :=
  (!y || v) && (!y || t) && (!(v && t) || y)

def guardedModels (y v t : Bool) : Bool :=
  (!y || v) && (!(v && y) || t) && (!(v && t) || y)

end P06AndDecoder


