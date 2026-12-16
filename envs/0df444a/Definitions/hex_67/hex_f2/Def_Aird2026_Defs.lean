-- Prove2me | Definitions.hex_67.hex_f2.Def_Aird2026_Defs
-- name    : Aird2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:41:33.50763+00:00
-- url     : https://prove2.me/theorems/67f2df51-19ea-54b6-9e7b-8d8fc8abae15
-- title:
--   Ranks of groups and monoids; GL_n, SL_n, PGL_n, PSL_n, M_n, PM_n over Z_m; r(m), r_n(m), delta, omega, c_q; E_ij(a), P(c), L(b)
-- statement:
--   grank G is the least size of a finite subset generating the group G (sInf of the possible sizes); mrank M is the same for generation as a monoid; relRank M G is the relative rank d(M : G), the least size of T with <G u T> = M. GLnm, SLnm are GL_n(Z_m), SL_n(Z_m) with Z_m = ZMod m; PGLnm is Mathlib's ProjGenLinGroup (GL modulo its center, which equals the unit scalars); PSLnm is the image of SL_n(Z_m) in PGL_n(Z_m); Mnm is the matrix monoid M_n(Z_m); PMnm is its quotient by the congruence A ~ uA for units u. unitRank m = r(m) = d(Z_m^x); projUnitRank n m = r_n(m) = d(U/U^n). delta n m is 1 if n = 2 and m is even, else 0; omega m is the number of prime divisors of m; cq q m = #{p | m prime, p = 1 mod q} + [q^2 | m]. elem n m i j a is E_ij(a) = I + a e_ij, cycP n m c is P(c) (ones at (i, i+1), c at (n, 1)), lowL m b is [[b, 0], [1, 1]].
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Sections 1, 2, 4 and 5

import Mathlib

/-!
# Definitions for T. Aird, "Minimum generating sets of matrix groups and monoids over
finite integer rings" (arXiv:2612.24475)

All notions follow Section 2 of the paper. `ZMod m` is the ring `Z_m`; the statements that use
these definitions always assume `2 ≤ m` (and `2 ≤ n`), as the paper does.

* `grank G` is the rank `d(G)` of a group: the least size of a finite generating set.
* `mrank M` is the rank `d(M)` of a monoid (generation as a monoid).
* `relRank M G` is the relative rank `d(M : G)`.
* `GLnm`, `SLnm`, `PGLnm`, `Mnm`, `PMnm` are `GL_n(Z_m)`, `SL_n(Z_m)`, `PGL_n(Z_m)`,
  `M_n(Z_m)` and `PM_n(Z_m)`; `PSLnm` is the image of `SL_n(Z_m)` in `PGL_n(Z_m)`.
  `PGL_n(Z_m)` is Mathlib's `ProjGenLinGroup`, the quotient of `GL` by its center, which equals
  the group of unit scalar matrices (`Matrix.GeneralLinearGroup.center_eq_range_scalar`).
  `PM_n(Z_m)` is the quotient of the matrix monoid by the congruence `A ~ B ↔ A = u • B`, `u` a unit.
* `unitRank m = r(m) = d(Z_m^×)` and `projUnitRank n m = r_n(m) = d(U / U^n)`.
* `delta n m` is `δ_{n,m}`, `omega m` is the number of distinct prime divisors of `m`,
  and `cq q m` is `c_q(m)` from Section 5.
* `elem n m i j a` is the elementary matrix `E_ij(a) = I + a e_ij`, `cycP n m c` is `P(c)`, and
  `lowL m b` is `L(b)`.
-/

open Matrix
open scoped MatrixGroups

namespace Aird2026

/-- The rank `d(G)` of a group: the least cardinality of a finite generating set. -/
noncomputable def grank (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤}

/-- The rank `d(M)` of a monoid: the least cardinality of a finite set generating it
as a monoid. -/
noncomputable def mrank (M : Type*) [Monoid M] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset M, S.card = k ∧ Submonoid.closure (S : Set M) = ⊤}

/-- The relative rank `d(M : G) = min {|T| : ⟨G ∪ T⟩ = M}` of a monoid with respect to a
submonoid. -/
noncomputable def relRank (M : Type*) [Monoid M] (G : Submonoid M) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset M, T.card = k ∧ Submonoid.closure ((G : Set M) ∪ (T : Set M)) = ⊤}

/-- `GL_n(Z_m)`. -/
abbrev GLnm (n m : ℕ) := GL (Fin n) (ZMod m)

/-- `SL_n(Z_m)`. -/
abbrev SLnm (n m : ℕ) := SpecialLinearGroup (Fin n) (ZMod m)

/-- `PGL_n(Z_m) = GL_n(Z_m) / {u I_n}`. -/
abbrev PGLnm (n m : ℕ) := ProjGenLinGroup (Fin n) (ZMod m)

/-- `PSL_n(Z_m)`: the image of `SL_n(Z_m)` in `PGL_n(Z_m)`. -/
abbrev PSLnm (n m : ℕ) := (SpecialLinearGroup.toPGL : SLnm n m →* PGLnm n m).range

/-- The full matrix monoid `M_n(Z_m)` (under multiplication). -/
abbrev Mnm (n m : ℕ) := Matrix (Fin n) (Fin n) (ZMod m)

/-- The congruence `A ~ B ↔ A = u B` for a unit `u ∈ Z_m^×`. -/
def scalarCon (n m : ℕ) : Con (Mnm n m) where
  r A B := ∃ u : (ZMod m)ˣ, A = (u : ZMod m) • B
  iseqv := by
    refine ⟨fun A => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro A B ⟨u, rfl⟩
      exact ⟨u⁻¹, by rw [smul_smul, Units.inv_mul, one_smul]⟩
    · rintro A B C ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, by rw [smul_smul, Units.val_mul]⟩
  mul' := by
    rintro A B C D ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]⟩

/-- The projective matrix monoid `PM_n(Z_m) = M_n(Z_m) / ~`. -/
abbrev PMnm (n m : ℕ) := (scalarCon n m).Quotient

/-- `r(m) = d(Z_m^×)`. -/
noncomputable def unitRank (m : ℕ) : ℕ := grank (ZMod m)ˣ

/-- The subgroup `U^n = {u^n : u ∈ U}` of `U = Z_m^×`. -/
def powSubgroup (n m : ℕ) : Subgroup (ZMod m)ˣ := (powMonoidHom n : (ZMod m)ˣ →* (ZMod m)ˣ).range

/-- `r_n(m) = d(U / U^n)`. -/
noncomputable def projUnitRank (n m : ℕ) : ℕ := grank ((ZMod m)ˣ ⧸ powSubgroup n m)

/-- `δ_{n,m} = 1` if `n = 2` and `m` is even, and `0` otherwise. -/
def delta (n m : ℕ) : ℕ := if n = 2 ∧ 2 ∣ m then 1 else 0

/-- `ω(m)`: the number of distinct prime divisors of `m`. -/
def omega (m : ℕ) : ℕ := m.primeFactors.card

/-- `c_q(m) = #{p prime : p ∣ m, p ≡ 1 (mod q)} + [q^2 ∣ m]`. -/
def cq (q m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p => p % q = 1)).card + (if q ^ 2 ∣ m then 1 else 0)

/-- The elementary matrix `E_ij(a) = I_n + a e_ij`. -/
def elem (n m : ℕ) (i j : Fin n) (a : ZMod m) : Mnm n m := 1 + Matrix.single i j a

/-- `P(c)`: entry `1` in positions `(i, i+1)`, entry `c` in position `(n, 1)`, zero elsewhere
(0-indexed: `(i, i+1)` and `(n-1, 0)`). -/
def cycP (n m : ℕ) (c : ZMod m) : Mnm n m := fun i j =>
  if i.val + 1 = j.val then 1 else if i.val = n - 1 ∧ j.val = 0 then c else 0

/-- `L(b) = [[b, 0], [1, 1]]`. -/
def lowL (m : ℕ) (b : ZMod m) : Mnm 2 m := !![b, 0; 1, 1]

end Aird2026


