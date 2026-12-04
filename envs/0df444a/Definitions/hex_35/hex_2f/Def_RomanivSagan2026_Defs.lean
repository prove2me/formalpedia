-- Prove2me | Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
-- name    : RomanivSagan2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T10:41:23.287592+00:00
-- url     : https://prove2.me/theorems/352f3d50-f5a4-5f84-b64b-a3c20b555644
-- title:
--   Romaniv and Sagan (2026): clear, strongly clear and related elements; T_2(R) encoding
-- statement:
--   For an associative ring with identity: unit-regular ($r=rvr$, $v$ a unit), strongly regular ($r\in r^2R\cap Rr^2$), group inverse, clear ($a=r+u$, $r$ unit-regular, $u$ a unit), $\mathrm{SClear}_{ur}$ and $\mathrm{SClear}_{sr}$ (the same with $ru=ur$ and $r$ unit-regular, respectively strongly regular), strongly clean, strongly 2-good, 2-good, abelian ring. $T_2(R)$ is encoded inside $2\times2$ matrices: a matrix is in $T_2(R)$ when its $(2,1)$ entry is zero, and every witness (unit, inverse, $V$, $X$, $Y$) is required to be upper triangular too.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Sections 1 to 5

import Mathlib

/-!
# Romaniv and Sagan (2026): strongly clear rings and matrices

Definitions for O. Romaniv, A. Sagan, "Strongly clear rings and strongly clear matrices over local
rings and integral domains", arXiv:2612.05413v1 (2026).

`R` is an associative ring with identity. Units are taken as elements `u` with `IsUnit u`.
The upper triangular ring `T₂(R)` is encoded inside `Matrix (Fin 2) (Fin 2) R`: a matrix lies in
`T₂(R)` when its `(1, 0)` entry is zero, and a matrix is a unit of `T₂(R)` when it has a two-sided
inverse that is again upper triangular.
-/

namespace RomanivSagan2026

section Ring

variable {R : Type*} [Ring R]

/-- `r` is unit-regular: `r = r v r` for some unit `v`. -/
def IsUnitRegular (r : R) : Prop := ∃ v : R, IsUnit v ∧ r * v * r = r

/-- `r` is strongly regular: `r ∈ r²R ∩ Rr²`. -/
def IsStronglyRegular (r : R) : Prop := (∃ x : R, r * r * x = r) ∧ ∃ y : R, y * (r * r) = r

/-- `s` is a group inverse of `r`: `r² s = r`, `r s = s r`, `s r s = s`. -/
def IsGroupInverse (r s : R) : Prop := r * r * s = r ∧ r * s = s * r ∧ s * r * s = s

/-- `a` is clear (G-clean): `a = r + u` with `r` unit-regular and `u` a unit. -/
def IsClear (a : R) : Prop := ∃ r u : R, IsUnitRegular r ∧ IsUnit u ∧ a = r + u

/-- `a` is strongly clear in the sense of unit-regularity. -/
def IsSClearUR (a : R) : Prop :=
  ∃ r u : R, IsUnitRegular r ∧ IsUnit u ∧ a = r + u ∧ r * u = u * r

/-- `a` is strongly clear in the sense of strong regularity. -/
def IsSClearSR (a : R) : Prop :=
  ∃ r v : R, IsStronglyRegular r ∧ IsUnit v ∧ a = r + v ∧ r * v = v * r

/-- `a` is strongly clean: `a = e + v` with `e` idempotent, `v` a unit, `ev = ve`. -/
def IsStronglyClean (a : R) : Prop :=
  ∃ e v : R, IsIdempotentElem e ∧ IsUnit v ∧ a = e + v ∧ e * v = v * e

/-- `a` is strongly 2-good: a sum of two commuting units. -/
def IsStrongly2Good (a : R) : Prop :=
  ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v ∧ u * v = v * u

/-- `a` is 2-good: a sum of two units. -/
def IsTwoGood (a : R) : Prop := ∃ u v : R, IsUnit u ∧ IsUnit v ∧ a = u + v

/-- `R` is abelian: every idempotent is central. -/
def IsAbelianRing (R : Type*) [Ring R] : Prop :=
  ∀ e : R, IsIdempotentElem e → ∀ x : R, e * x = x * e

end Ring

section T2

variable {R : Type*} [Ring R]

/-- The matrix lies in `T₂(R)`: its `(1, 0)` entry is zero. -/
def IsUpper (A : Matrix (Fin 2) (Fin 2) R) : Prop := A 1 0 = 0

/-- `A` is a unit of `T₂(R)`: upper triangular with an upper triangular two-sided inverse. -/
def IsUnitT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  IsUpper A ∧ ∃ B : Matrix (Fin 2) (Fin 2) R, IsUpper B ∧ A * B = 1 ∧ B * A = 1

/-- `A` is unit-regular in `T₂(R)`. -/
def IsUnitRegularT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  IsUpper A ∧ ∃ V : Matrix (Fin 2) (Fin 2) R, IsUnitT2 V ∧ A * V * A = A

/-- `A` is strongly regular in `T₂(R)`. -/
def IsStronglyRegularT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  IsUpper A ∧ (∃ X, IsUpper X ∧ A * A * X = A) ∧ ∃ Y, IsUpper Y ∧ Y * (A * A) = A

/-- `A` is clear in `T₂(R)`. -/
def IsClearT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ R₀ U : Matrix (Fin 2) (Fin 2) R, IsUnitRegularT2 R₀ ∧ IsUnitT2 U ∧ A = R₀ + U

/-- `A` is strongly clear in `T₂(R)` in the sense of unit-regularity. -/
def IsSClearURT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ R₀ U : Matrix (Fin 2) (Fin 2) R,
    IsUnitRegularT2 R₀ ∧ IsUnitT2 U ∧ A = R₀ + U ∧ R₀ * U = U * R₀

/-- `A` is strongly clear in `T₂(R)` in the sense of strong regularity. -/
def IsSClearSRT2 (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ R₀ U : Matrix (Fin 2) (Fin 2) R,
    IsStronglyRegularT2 R₀ ∧ IsUnitT2 U ∧ A = R₀ + U ∧ R₀ * U = U * R₀

end T2

end RomanivSagan2026


