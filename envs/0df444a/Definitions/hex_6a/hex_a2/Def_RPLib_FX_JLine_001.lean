-- Prove2me | Definitions.hex_6a.hex_a2.Def_RPLib_FX_JLine_001
-- name    : RPLib_FX_JLine_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:24:36.66537+00:00
-- url     : https://prove2.me/theorems/6aa2d59e-5a0c-57a5-8a59-988fcbb1b7e9
-- title:
--   The j-line systems W_(k,M) and the k = 2 class in H^2_c, library file 001
-- statement:
--   File 001 of the library for the j-line systems $W_{(k,M)}$ and the $k = 2$ class in $H^2_c$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
--   * `S2.GoodRedTorsion_A`: S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)
--   * `S2.SymTrace`: Symmetric powers of a rank-2 operator: traces `U_n(t, d)` and eigenvalues
--   * `S4.Def_RP_Lisse`: S4-GalCover (S4b) Def_RP_Lisse: lisse sheaves as representations of Galois covers (S4_DESIGN section 2)
--   * `S2.GoodRedTorsion_B`: S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)
--   * `S2.TateModule_A`: S2-TateModule part A1: the `l`-adic Tate module of an abelian group (pure algebra)
--   * `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
--   * `S4.Def_RP_JLine_Base`: The j-line `U_j = Spec F_p[j, 1/(j(j-1728))]` and its elliptic curve `E_j` (unit S4-JLine, part J1)
--   * `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
--   * `S4.Def_RP_JLine_Pts`: Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)
--   * `S4.Def_RP_JLine_Ind`: Signed induced matrices (unit S4-JLine, part J4: the `±P` bookkeeping of `W_(k,M)`)
--   * `S4.Def_RP_JLine_W`: The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)
--   * `S4.Def_RP_JLine_H2`: The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)
--
--   **Formalization note.** One file of a library formalizing, on the $j$-line $U_j = \operatorname{Spec} \mathbb{F}_p[j, 1/(j(j-1728))]$ with the elliptic curve $E_j$ of $j$-invariant $j$, the Galois systems $W_{(k,M)}$ (the level-$M$ points of exact order $M$ modulo $\pm$, signed induced representations with coefficients $\operatorname{Sym}^{k-2}$ of the dual Tate module, as compatible families of representations over $\mathbb{Z}/\ell^n$ factoring through the division fields $K(E_j[M\ell^n])$) and the all-ones class in $H^2_c(U_j \otimes \overline{\mathbb{F}}_p, W_{(2,M)})$ (coinvariants of the geometric fundamental group). It builds on `RPLib_F2_*` and the other published `RPLib_FX_*` files it imports. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Formes modulaires et représentations l-adiques, Sém. Bourbaki 355 (1969); P. Deligne, La conjecture de Weil I, Publ. Math. IHÉS 43 (1974); J. H. Silverman, The Arithmetic of Elliptic Curves, Chapters III and VII (torsion points, Tate modules, good reduction)

import Mathlib
import Definitions.hex_d9.hex_94.Def_RPLib_F2_002

/-!
# The j-line family W_(k,M) and the k = 2 class in H^2_c, library file 001

Declarations of the formalization of the lisse systems W_(k,M) on the j-line
U_j = Spec F_p[j, 1/(j(j-1728))] (the elliptic curve E_j, its torsion and Tate module, the level-M
points modulo ±, signed induced representations, Galois systems over Z/l^n) and of the all-ones
class in H^2_c(U_j ⊗ F̄_p, W_(2,M)), re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_* and the other published RPLib_FX_* files it imports.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
* `S2.GoodRedTorsion_A`: S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)
* `S2.SymTrace`: Symmetric powers of a rank-2 operator: traces `U_n(t, d)` and eigenvalues
* `S4.Def_RP_Lisse`: S4-GalCover (S4b) Def_RP_Lisse: lisse sheaves as representations of Galois covers (S4_DESIGN section 2)
* `S2.GoodRedTorsion_B`: S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)
* `S2.TateModule_A`: S2-TateModule part A1: the `l`-adic Tate module of an abelian group (pure algebra)
* `S4.Def_RP_Coeffs_Tower`: S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)
* `S4.Def_RP_JLine_Base`: The j-line `U_j = Spec F_p[j, 1/(j(j-1728))]` and its elliptic curve `E_j` (unit S4-JLine, part J1)
* `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
* `S4.Def_RP_JLine_Pts`: Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)
* `S4.Def_RP_JLine_Ind`: Signed induced matrices (unit S4-JLine, part J4: the `±P` bookkeeping of `W_(k,M)`)
* `S4.Def_RP_JLine_W`: The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)
* `S4.Def_RP_JLine_H2`: The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)
-/

set_option autoImplicit false

-- ===== S2.Torsion =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)

For a Weierstrass curve `W` over a field and `n ≠ 0` in the field:
* `kummer`, `mult_formula`, `kumId`, `local_formula`: the x-only addition law and the multiplication
  formula `x(n • P) = Φₙ(x) / ΨSqₙ(x)` (proved here; Mathlib only defines the division polynomials);
* `nsmul_eq_zero_iff`: `n • (x, y) = 0 ↔ ΨSqₙ(x) = 0`;
* `card_tors` (O5): over a separably closed field, `Nat.card (tors W n) = n ^ 2`;
* `tors_equiv` (O6): over a separably closed field, `tors W n ≃+ ZMod n × ZMod n`;
* `card_tors_baseChange`, `tors_equiv_baseChange`, `card_tors_sepClosure`, `tors_equiv_sepClosure`:
  the same over any separably closed extension `L / K`, in particular `K^sep = SeparableClosure K`;
* `tors_coords_separable`, `tors_coords_separable_algClosure`, `tors_map_bijective` (O7): every
  `n`-torsion point over a separably closed `L ⊇ K` has coordinates separable over `K`; the base change
  map `E(K^sep)[n] → E(L)[n]` is bijective.

Separability argument (O5): generic fibre / Wronskian. `Φₙ - t ΨSqₙ` is monic of degree `n²` and
separable for all `t` outside a finite set (roots of the Wronskian `Φₙ'ΨSqₙ - ΦₙΨSqₙ'`, whose
`X^(2n²-2)` coefficient is `n² ≠ 0`, and the 2-torsion abscissae), so the fibre of `[n]` over `±R₀`
has `2n²` points and is two cosets of `E[n]`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RPLib.Torsion

/-! ## Part A: the x-only (Kummer) addition law -/

section Kummer

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- Projective `x`-coordinate `(X, Z)` of a point: `O ↦ (1, 0)`, `(x, y) ↦ (x, 1)`. -/
def xP : W.toAffine.Point → F × F
  | .zero => (1, 0)
  | .some x _ _ => (x, 1)

@[simp] lemma xP_zero : xP (0 : W.toAffine.Point) = (1, 0) := rfl

@[simp] lemma xP_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    xP (Point.some x y h) = (x, 1) := rfl

@[simp] lemma xP_neg (P : W.toAffine.Point) : xP (-P) = xP P := by
  cases P <;> rfl

lemma xP_ne_zero (P : W.toAffine.Point) : xP P ≠ 0 := by
  cases P <;> simp [xP, Prod.ext_iff]

lemma xP_snd_eq_zero_iff (P : W.toAffine.Point) : (xP P).2 = 0 ↔ P = 0 := by
  cases P
  · simp [xP, Point.zero_def]
  · simp [xP, Point.zero_def]

/-- Symmetric product of two binary linear forms: coefficients `(ZZ, XZ, XX)`. -/
def sym (p q : F × F) : F × F × F := (p.2 * q.2, p.1 * q.2 + q.1 * p.2, p.1 * q.1)

lemma sym_comm (p q : F × F) : sym p q = sym q p := by
  simp only [sym, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma sym_smul_right (p q : F × F) (c : F) : sym p (c • q) = c • sym p q := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  simp only [sym, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- Cancellation: `sym p r = μ • sym q r` with `r ≠ 0` forces `p = μ • q`. -/
lemma sym_cancel {p q r : F × F} {μ : F} (hr : r ≠ 0) (h : sym p r = μ • sym q r) :
    p = μ • q := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨r1, r2⟩ := r
  simp only [sym, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hr2 : r2 = 0
  · subst hr2
    have hr1 : r1 ≠ 0 := by rintro rfl; exact hr rfl
    refine ⟨mul_right_cancel₀ hr1 (by linear_combination h3), mul_left_cancel₀ hr1 ?_⟩
    linear_combination h2
  · have e2 : p2 = μ * q2 := mul_right_cancel₀ hr2 (by linear_combination h1)
    refine ⟨mul_right_cancel₀ hr2 ?_, e2⟩
    linear_combination h2 - r1 * e2

/-- Affine Kummer sum form `S(a, b)`. -/
def S1 (W : WeierstrassCurve F) (a b : F) : F :=
  2 * a * b * (a + b) + W.b₂ * a * b + W.b₄ * (a + b) + W.b₆

/-- Affine Kummer product form `Q(a, b)`. -/
def Q1 (W : WeierstrassCurve F) (a b : F) : F :=
  a ^ 2 * b ^ 2 - W.b₄ * a * b - W.b₆ * (a + b) - W.b₈

/-- The Kummer biquadratic forms `(B_ZZ, B_XZ, B_XX)`. -/
def kB (W : WeierstrassCurve F) (p q : F × F) : F × F × F :=
  ((p.1 * q.2 - q.1 * p.2) ^ 2,
    2 * p.1 * q.1 * (p.1 * q.2 + q.1 * p.2) + W.b₂ * p.1 * q.1 * p.2 * q.2 +
      W.b₄ * (p.1 * q.2 + q.1 * p.2) * p.2 * q.2 + W.b₆ * p.2 ^ 2 * q.2 ^ 2,
    p.1 ^ 2 * q.1 ^ 2 - W.b₄ * p.1 * q.1 * p.2 * q.2 - W.b₆ * (p.1 * q.2 + q.1 * p.2) * p.2 * q.2 -
      W.b₈ * p.2 ^ 2 * q.2 ^ 2)

lemma kB_smul_left (p q : F × F) (c : F) : kB W (c • p) q = c ^ 2 • kB W p q := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  simp only [kB, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

lemma kB_affine (a b : F) : kB W (a, 1) (b, 1) = ((a - b) ^ 2, S1 W a b, Q1 W a b) := by
  simp only [kB, S1, Q1, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

/-- `ψ₂` of an affine point: `2y + a₁x + a₃`. -/
def yψ (W : WeierstrassCurve F) (x y : F) : F := 2 * y + W.a₁ * x + W.a₃

/-- `Ψ₂Sq(x) = 4x³ + b₂x² + 2b₄x + b₆`. -/
def fx (W : WeierstrassCurve F) (x : F) : F := 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

lemma eqn {x y : F} (h : W.toAffine.Equation x y) :
    y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
  (equation_iff x y).mp h

lemma yψ_sq {x y : F} (h : W.toAffine.Equation x y) : yψ W x y ^ 2 = fx W x := by
  have e := eqn h
  simp only [yψ, fx, b₂, b₄, b₆]
  linear_combination 4 * e

lemma S1_self (a : F) : S1 W a a = fx W a := by simp only [S1, fx]; ring

lemma yψ_eq_zero_iff {x y : F} : yψ W x y = 0 ↔ y = W.toAffine.negY x y := by
  simp only [yψ, negY]; constructor <;> intro h <;> linear_combination h

/-- Doubling at a non-2-torsion affine point. -/
lemma double_some {x y : F} (h : W.toAffine.Nonsingular x y) (hy : yψ W x y ≠ 0) :
    ∃ (x₃ y₃ : F) (h₃ : W.toAffine.Nonsingular x₃ y₃),
      Point.some x y h + Point.some x y h = Point.some x₃ y₃ h₃ ∧ x₃ * yψ W x y ^ 2 = Q1 W x x := by
  have hy' : y ≠ W.toAffine.negY x y := fun e => hy (yψ_eq_zero_iff.mpr e)
  refine ⟨_, _, _, Point.add_self_of_Y_ne hy', ?_⟩
  have e := eqn h.1
  rw [addX, slope_of_Y_ne rfl hy']
  have hd : y - W.toAffine.negY x y = yψ W x y := by simp only [yψ, negY]; ring
  rw [hd]
  field_simp
  simp only [yψ, Q1, b₂, b₄, b₆, b₈]
  linear_combination (-8 * x - W.a₁ ^ 2 - 4 * W.a₂) * e

/-- At a 2-torsion point `Φ₂(x) = Q(x, x) ≠ 0` (nonsingularity). -/
lemma Q1_self_ne_zero_of_two_torsion {x y : F} (h : W.toAffine.Nonsingular x y)
    (hy : yψ W x y = 0) : Q1 W x x ≠ 0 := by
  have e := eqn h.1
  have hD : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ≠ 0 := by
    rcases ((nonsingular_iff' x y).mp h).2 with h' | h'
    · exact h'
    · exact absurd hy h'
  have key : Q1 W x x = (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    simp only [yψ] at hy
    simp only [Q1, b₄, b₆, b₈]
    linear_combination (8 * x + W.a₁ ^ 2 + 4 * W.a₂) * e +
      ((-4 * x - W.a₁ ^ 2 - 2 * W.a₂) * y +
        (W.a₁ * x ^ 2 + W.a₁ * W.a₂ * x - 2 * W.a₃ * x + W.a₁ * W.a₄ - W.a₂ * W.a₃)) * hy
  rw [key]; exact pow_ne_zero 2 hD

/-- Addition and subtraction of affine points with distinct `x`-coordinates. -/
lemma add_sub_of_X_ne {x₁ y₁ x₂ y₂ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ (x₃ y₃ : F) (h₃ : W.toAffine.Nonsingular x₃ y₃) (x₄ y₄ : F)
      (h₄ : W.toAffine.Nonsingular x₄ y₄),
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x₃ y₃ h₃ ∧
      Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = Point.some x₄ y₄ h₄ ∧
      (x₃ + x₄) * (x₁ - x₂) ^ 2 = S1 W x₁ x₂ ∧
      x₃ * x₄ * (x₁ - x₂) ^ 2 = Q1 W x₁ x₂ ∧
      (x₃ - x₄) * (x₁ - x₂) ^ 2 = -(yψ W x₁ y₁ * yψ W x₂ y₂) := by
  have h₂' : W.toAffine.Nonsingular x₂ (W.toAffine.negY x₂ y₂) := (nonsingular_neg ..).mpr h₂
  refine ⟨_, _, nonsingular_add h₁ h₂ (fun e => hx e.1), _, _,
    nonsingular_add h₁ h₂' (fun e => hx e.1), Point.add_of_X_ne hx, ?_, ?_⟩
  · rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have e₁ := eqn h₁.1
  have e₂ := eqn h₂.1
  have E3 : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) * (x₁ - x₂) ^ 2 =
      (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    rw [addX, slope_of_X_ne hx]; field_simp; ring
  have E4 : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) *
      (x₁ - x₂) ^ 2 = (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
        W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    rw [addX, slope_of_X_ne hx, negY]; field_simp; ring
  set x₃ := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
  set x₄ := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))
  refine ⟨?_, ?_, ?_⟩
  · simp only [S1, b₂, b₄, b₆]
    linear_combination E3 + E4 + 2 * e₁ + 2 * e₂
  · have key : (x₁ - x₂) ^ 2 * (x₃ * x₄ * (x₁ - x₂) ^ 2 - Q1 W x₁ x₂) = 0 := by
      simp only [Q1, b₄, b₆, b₈]
      linear_combination (x₄ * (x₁ - x₂) ^ 2) * E3 +
        ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) * E4 +
        (-x₁ ^ 3 + 2 * x₁ ^ 2 * x₂ - x₁ ^ 2 * W.a₂ + x₁ * y₁ * W.a₁ + 2 * x₁ * x₂ ^ 2 +
          x₁ * x₂ * W.a₁ ^ 2 + 4 * x₁ * x₂ * W.a₂ + x₁ * W.a₁ * W.a₃ + x₁ * W.a₄ + y₁ ^ 2 +
          y₁ * W.a₃ - 2 * x₂ ^ 3 - x₂ ^ 2 * W.a₁ ^ 2 - 2 * x₂ ^ 2 * W.a₂ - 2 * x₂ * y₂ * W.a₁ -
          x₂ * W.a₁ * W.a₃ - 2 * y₂ ^ 2 - 2 * y₂ * W.a₃ + W.a₆) * e₁ +
        (-4 * x₁ ^ 3 + 2 * x₁ ^ 2 * x₂ - x₁ ^ 2 * W.a₁ ^ 2 - 4 * x₁ ^ 2 * W.a₂ +
          2 * x₁ * x₂ ^ 2 + x₁ * x₂ * W.a₁ ^ 2 + 4 * x₁ * x₂ * W.a₂ - x₁ * W.a₁ * W.a₃ -
          2 * x₁ * W.a₄ - x₂ ^ 3 - x₂ ^ 2 * W.a₂ + x₂ * y₂ * W.a₁ + x₂ * W.a₁ * W.a₃ +
          x₂ * W.a₄ + y₂ ^ 2 + y₂ * W.a₃ - W.a₆) * e₂
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hd)
    linear_combination this
  · simp only [yψ]
    linear_combination E3 - E4

end Kummer

/-! ## Part B: the generic multiplication formula (O2) -/

section Mult

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- `Q` is an affine point with `x`-coordinate `a`. -/
def HasX (Q : W.toAffine.Point) (a : F) : Prop :=
  ∃ (b : F) (h : W.toAffine.Nonsingular a b), Q = Point.some a b h

lemma HasX_of_eq {Q : W.toAffine.Point} {a b c : F} {h : W.toAffine.Nonsingular a b}
    (hQ : Q = Point.some a b h) (hac : a = c) : HasX Q c := by
  subst hac; exact ⟨b, h, hQ⟩

lemma HasX_unique {Q : W.toAffine.Point} {a a' : F} (h : HasX Q a) (h' : HasX Q a') : a = a' := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', e⟩ := h'
  simp only [Point.some.injEq] at e
  exact e.1

/-- The division polynomial `ψₙ` evaluated at `(x, y)`. -/
noncomputable def wv (W : WeierstrassCurve F) (x y : F) (n : ℤ) : F := (W.ψ n).evalEval x y

/-- The rational function `x - ψ_{n+1} ψ_{n-1} / ψ_n²` at `(x, y)`. -/
noncomputable def xs (W : WeierstrassCurve F) (x y : F) (n : ℤ) : F :=
  x - wv W x y (n + 1) * wv W x y (n - 1) / wv W x y n ^ 2

lemma wv_zero (x y : F) : wv W x y 0 = 0 := by simp [wv]

lemma wv_one (x y : F) : wv W x y 1 = 1 := by simp [wv]

lemma wv_two (x y : F) : wv W x y 2 = yψ W x y := by
  simp only [wv, ψ_two, ψ₂, evalEval_polynomialY, yψ]

lemma wv_three (x y : F) :
    wv W x y 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  rw [wv, ψ_three, evalEval_C]; simp [Ψ₃]

lemma wv_four (x y : F) : wv W x y 4 = (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 +
    10 * W.b₆ * x ^ 3 + 10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x +
    (W.b₄ * W.b₈ - W.b₆ ^ 2)) * yψ W x y := by
  rw [wv, ψ_four, evalEval_mul, evalEval_C, ψ₂, evalEval_polynomialY, yψ]
  congr 1
  simp [preΨ₄]

lemma wv_odd (x y : F) (m : ℤ) : wv W x y (2 * m + 1) =
    wv W x y (m + 2) * wv W x y m ^ 3 - wv W x y (m - 1) * wv W x y (m + 1) ^ 3 := by
  simp only [wv, ψ_odd, evalEval_sub, evalEval_mul, evalEval_pow]

lemma wv_even (x y : F) (m : ℤ) : wv W x y (2 * m) * yψ W x y =
    wv W x y (m - 1) ^ 2 * wv W x y m * wv W x y (m + 2) -
      wv W x y (m - 2) * wv W x y m * wv W x y (m + 1) ^ 2 := by
  have := congrArg (evalEval x y) (W.ψ_even m)
  simp only [evalEval_sub, evalEval_mul, evalEval_pow, ψ₂, evalEval_polynomialY] at this
  simpa only [wv, yψ] using this

lemma xs_rel (x y : F) (n : ℤ) (hn : wv W x y n ≠ 0) :
    wv W x y (n + 1) * wv W x y (n - 1) = wv W x y n ^ 2 * (x - xs W x y n) := by
  rw [xs, sub_sub_cancel]; field_simp

lemma xs_eq_of {x y s : F} {n : ℤ} (hn : wv W x y n ≠ 0)
    (h : wv W x y (n + 1) * wv W x y (n - 1) = (x - s) * wv W x y n ^ 2) : s = xs W x y n := by
  rw [xs, h, mul_div_assoc, div_self (pow_ne_zero 2 hn), mul_one]; ring

lemma odd_alg (x y : F) (j : ℤ) (hb : wv W x y j ≠ 0) (hc : wv W x y (j + 1) ≠ 0) :
    wv W x y (2 * j + 1) =
      wv W x y j ^ 2 * wv W x y (j + 1) ^ 2 * (xs W x y j - xs W x y (j + 1)) := by
  have R1 := xs_rel x y j hb
  have R2 := xs_rel x y (j + 1) hc
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at R2
  rw [wv_odd]
  linear_combination wv W x y j ^ 2 * R2 - wv W x y (j + 1) ^ 2 * R1

lemma even_alg (x y : F) (j : ℤ) (ha : wv W x y (j - 1) ≠ 0) (hc : wv W x y (j + 1) ≠ 0) :
    wv W x y (2 * j) * yψ W x y =
      wv W x y (j - 1) ^ 2 * wv W x y (j + 1) ^ 2 * (xs W x y (j - 1) - xs W x y (j + 1)) := by
  have R3 := xs_rel x y (j - 1) ha
  have R2 := xs_rel x y (j + 1) hc
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at R2
  rw [show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring] at R3
  rw [wv_even]
  linear_combination wv W x y (j - 1) ^ 2 * R2 - wv W x y (j + 1) ^ 2 * R3

end Mult

/-! ## Part C: universal Kummer identities via the generic point (O3) -/

section Universal

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The `ZZ` component of the Kummer identity, straight from the definitions. -/
lemma zz_id (n : ℤ) : W.ΨSq (n + 1) * W.ΨSq (n - 1) = (W.Φ n - X * W.ΨSq n) ^ 2 := by
  by_cases hn : Even n <;>
    simp only [WeierstrassCurve.Φ, WeierstrassCurve.ΨSq, Int.even_add_one, Int.even_sub_one, hn,
      not_true_eq_false, not_false_eq_true, if_true, if_false] <;> ring

/-- The `XZ` and `XX` components of the Kummer identity `I_n`. -/
def KumId (n : ℤ) : Prop :=
  W.Φ (n + 1) * W.ΨSq (n - 1) + W.Φ (n - 1) * W.ΨSq (n + 1) =
      2 * W.Φ n * X * (W.Φ n + X * W.ΨSq n) + C W.b₂ * W.Φ n * X * W.ΨSq n +
        C W.b₄ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n + C W.b₆ * W.ΨSq n ^ 2 ∧
    W.Φ (n + 1) * W.Φ (n - 1) = W.Φ n ^ 2 * X ^ 2 - C W.b₄ * W.Φ n * X * W.ΨSq n -
      C W.b₆ * (W.Φ n + X * W.ΨSq n) * W.ΨSq n - C W.b₈ * W.ΨSq n ^ 2

lemma kumId_one : KumId W 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [WeierstrassCurve.Φ_two, WeierstrassCurve.ΨSq_two, Ψ₂Sq, map_mul, map_ofNat] <;> ring

end Universal

section Generic

open WeierstrassCurve.Affine.CoordinateRing

/-- The universal Weierstrass curve over `ℤ[A₁, A₂, A₃, A₄, A₆]`. -/
noncomputable def Wu : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
  ⟨.X 0, .X 1, .X 2, .X 3, .X 4⟩

/-- Evaluation at the generic point of the universal curve. -/
noncomputable def θ : Polynomial (Polynomial (MvPolynomial (Fin 5) ℤ)) →+* (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) :=
  (algebraMap (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))).comp (mk Wu.toAffine)

lemma θ_CC (r : (MvPolynomial (Fin 5) ℤ)) : θ (C (C r)) = algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) r := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin 5) ℤ) (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))]; rfl

lemma θ_eq (p : Polynomial (Polynomial (MvPolynomial (Fin 5) ℤ))) :
    θ p = (p.map (mapRingHom (algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))))).evalEval (θ (C X)) (θ X) := by
  have key : θ = eval₂RingHom (eval₂RingHom (algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))) (θ (C X))) (θ X) := by
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp)
    rw [coe_eval₂RingHom, eval₂_C]
    show (θ.comp C) a = eval₂RingHom (algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))) (θ (C X)) a
    congr 1
    exact Polynomial.ringHom_ext (fun r => by simp [θ_CC]) (by simp)
  conv_lhs => rw [key]
  rw [coe_eval₂RingHom, eval₂_eval₂RingHom_apply]

lemma θC_inj : Function.Injective (fun q : Polynomial (MvPolynomial (Fin 5) ℤ) => θ (C q)) := by
  have e : (fun q : Polynomial (MvPolynomial (Fin 5) ℤ) => θ (C q)) = (algebraMap (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))) ∘ (algebraMap (Polynomial (MvPolynomial (Fin 5) ℤ)) (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) := by
    funext q; rfl
  rw [e]
  exact (IsFractionRing.injective (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu)))).comp (FaithfulSMul.algebraMap_injective _ _)

/-- The universal curve base changed to the function field. -/
noncomputable abbrev Wk : WeierstrassCurve (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) := Wu.map (algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))))

lemma wv_generic (n : ℤ) : wv Wk (θ (C X)) (θ X) n = θ (Wu.ψ n) := by
  rw [wv, map_ψ, ← θ_eq]

lemma wv_generic_sq (n : ℤ) : wv Wk (θ (C X)) (θ X) n ^ 2 = θ (C (Wu.ΨSq n)) := by
  rw [wv_generic, ← map_pow]
  simp only [θ, RingHom.comp_apply, map_pow, mk_ψ]
  rw [← map_pow]
  exact congrArg (algebraMap _ _) (mk_Ψ_sq Wu n)

lemma Φ_generic (n : ℤ) : θ (C (Wu.Φ n)) = θ (C X) * wv Wk (θ (C X)) (θ X) n ^ 2 -
    wv Wk (θ (C X)) (θ X) (n + 1) * wv Wk (θ (C X)) (θ X) (n - 1) := by
  simp only [wv_generic]
  have : θ (C (Wu.Φ n)) = θ (Wu.φ n) := by
    simp only [θ, RingHom.comp_apply, mk_φ]
  have e : Wu.φ n + Wu.ψ (n + 1) * Wu.ψ (n - 1) = C X * Wu.ψ n ^ 2 := by
    rw [WeierstrassCurve.φ]; ring
  have e2 := congrArg θ e
  rw [map_add, map_mul, map_mul, map_pow] at e2
  rw [this]
  linear_combination e2

lemma equation_generic : Wk.toAffine.Equation (θ (C X)) (θ X) := by
  rw [Affine.Equation]
  have hp := Affine.map_polynomial (W := Wu.toAffine) (f := algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))))
  rw [show (Wk.toAffine).polynomial = _ from hp, ← θ_eq]
  simp only [θ, RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]

end Generic

/-! ## Part D: the Kummer identities over every ring (O3) and the local formula (O4) -/

section GenericKum

open WeierstrassCurve.Affine.CoordinateRing

end GenericKum

section AnyRing

end AnyRing

section Local

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- The pair `(Φₙ(x), ΨSqₙ(x))`. -/
noncomputable def vP (W : WeierstrassCurve F) (x : F) (n : ℤ) : F × F :=
  ((W.Φ n).eval x, (W.ΨSq n).eval x)

end Local

/-! ## Part E: `#E[n] = n²` over a separably closed field (O5) -/

section Torsion

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `n`-torsion subgroup `E[n]`. -/
def tors (W : WeierstrassCurve F) (n : ℕ) : AddSubgroup W.toAffine.Point where
  carrier := {P | n • P = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, nsmul_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, smul_neg] at *
    rw [ha, neg_zero]

lemma mem_tors {W : WeierstrassCurve F} {n : ℕ} {P : W.toAffine.Point} :
    P ∈ tors W n ↔ n • P = 0 := Iff.rfl

end Torsion

section Quadratic

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- The quadratic in `y` cutting out the points with `x`-coordinate `a`. -/
noncomputable def yq (a : F) : F[X] :=
  X ^ 2 + C (W.a₁ * a + W.a₃) * X - C (a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆)

lemma equation_of_yq {a y : F} (h : (yq W a).eval y = 0) : W.toAffine.Equation a y := by
  rw [Affine.equation_iff]
  simp only [yq, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  linear_combination h

lemma yq_degree (a : F) : (yq W a).degree = 2 := by
  unfold yq; compute_degree!

lemma exists_y_alg [IsAlgClosed F] (a : F) : ∃ y, W.toAffine.Equation a y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (yq W a) (by rw [yq_degree]; norm_num)
  exact ⟨y, equation_of_yq W hy⟩

lemma yq_separable (a : F) (hD : fx W a ≠ 0) : (yq W a).Separable := by
  have hd : derivative (yq W a) = 2 * X + C (W.a₁ * a + W.a₃) := by
    rw [yq, derivative_sub, derivative_C, sub_zero]
    simp [derivative_X_pow]
    try ring
  have hfx : fx W a = (W.a₁ * a + W.a₃) ^ 2 + 4 * (a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆) := by
    simp only [fx, b₂, b₄, b₆]; ring
  have key : (2 * X + C (W.a₁ * a + W.a₃)) ^ 2 - 4 * yq W a = C (fx W a) := by
    rw [hfx]; simp only [yq, map_add, map_mul, map_pow, map_ofNat]; ring
  have hCD : C (fx W a)⁻¹ * C (fx W a) = 1 := by rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  refine ⟨-4 * C (fx W a)⁻¹, C (fx W a)⁻¹ * (2 * X + C (W.a₁ * a + W.a₃)), ?_⟩
  rw [hd]
  linear_combination C (fx W a)⁻¹ * key + hCD

lemma eval_Ψ₂Sq (a : F) : W.Ψ₂Sq.eval a = fx W a := by
  simp [Ψ₂Sq, fx]

lemma Ψ₂Sq_ne_zero_of_elliptic [W.IsElliptic] : W.Ψ₂Sq ≠ 0 := by
  intro h
  have h2 : W.b₂ = 0 := by
    have := congrArg (coeff · 2) h; simpa [Ψ₂Sq, coeff_X, coeff_C, coeff_X_pow] using this
  have h1 : 2 * W.b₄ = 0 := by
    have := congrArg (coeff · 1) h; simpa [Ψ₂Sq, coeff_X, coeff_C, coeff_X_pow] using this
  have h0 : W.b₆ = 0 := by
    have := congrArg (coeff · 0) h; simpa [Ψ₂Sq, coeff_X, coeff_C, coeff_X_pow] using this
  have hΔ := (W.isUnit_Δ).ne_zero
  apply hΔ
  simp only [Δ]
  linear_combination (-(W.b₂ * W.b₈) + 9 * W.b₄ * W.b₆) * h2 - 4 * W.b₄ ^ 2 * h1 +
    (-27 * W.b₆) * h0

end Quadratic

section Coprime

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- Points with the same `x`-coordinate are equal up to sign. -/
lemma some_eq_or_neg {x y y' : F} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x y') :
    Point.some x y' h' = Point.some x y h ∨ Point.some x y' h' = -Point.some x y h := by
  rcases Y_eq_of_X_eq h'.1 h.1 rfl with e | e
  · subst e; exact Or.inl rfl
  · right; subst e; rw [Point.neg_some]

end Coprime

section GroupCount

/-- Counting a fibre pair of `[n]`: if `T = [n]⁻¹{R, -R}` has `2M` elements with `R ≠ -R`, then
`#ker [n] = M`. -/
lemma card_ker_of_fibres {G : Type*} [AddCommGroup G] (n : ℕ) (R : G) (hR : R ≠ -R)
    (T : Set G) (hT : ∀ P, P ∈ T ↔ n • P = R ∨ n • P = -R) {M : ℕ} (hTc : Nat.card T = 2 * M)
    (hM : 0 < M) : Nat.card {P : G // n • P = 0} = M := by
  classical
  have hTf : T.Finite := Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (by omega))
  set A : Set G := {P | n • P = R}
  set A' : Set G := {P | n • P = -R}
  have hTA : T = A ∪ A' := by ext P; simp only [hT, Set.mem_union, Set.mem_setOf_eq, A, A']
  have hdis : Disjoint A A' := by
    rw [Set.disjoint_left]
    intro P hP hP'
    simp only [Set.mem_setOf_eq, A, A'] at hP hP'
    exact hR (hP.symm.trans hP')
  have hAf : A.Finite := hTf.subset (by rw [hTA]; exact Set.subset_union_left)
  have hA'f : A'.Finite := hTf.subset (by rw [hTA]; exact Set.subset_union_right)
  have hneg : A' = (fun P => -P) '' A := by
    ext P
    simp only [Set.mem_image, Set.mem_setOf_eq, A, A']
    constructor
    · intro h; exact ⟨-P, by rw [smul_neg, h, neg_neg], neg_neg P⟩
    · rintro ⟨Q, hQ, rfl⟩; rw [smul_neg, hQ]
  have hcA' : A'.ncard = A.ncard := by
    rw [hneg]; exact Set.ncard_image_of_injective _ neg_injective
  have hcT : T.ncard = 2 * A.ncard := by
    rw [hTA, Set.ncard_union_eq hdis hAf hA'f, hcA']; ring
  have hTn : T.ncard = 2 * M := by rw [← Nat.card_coe_set_eq]; exact hTc
  have hAc : A.ncard = M := by omega
  have hAne : A.Nonempty := by
    rw [← Set.ncard_pos hAf]; omega
  obtain ⟨P0, hP0⟩ := hAne
  simp only [Set.mem_setOf_eq, A] at hP0
  rw [← hAc, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun Q => ⟨P0 + Q.1, by simp only [Set.mem_setOf_eq, A, nsmul_add, hP0, Q.2, add_zero]⟩
      invFun := fun P => ⟨P.1 - P0, by
        have := P.2; simp only [Set.mem_setOf_eq, A] at this; rw [nsmul_sub, this, hP0, sub_self]⟩
      left_inv := fun Q => by ext; simp
      right_inv := fun P => by ext; simp }

end GroupCount

section SepClosed

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K] {W : WeierstrassCurve K}

lemma infinite_of_isSepClosed : Infinite K := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  haveI : Finite K := h
  haveI : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  exact not_finite K

/-- The Wronskian `Φₙ' ΨSqₙ - Φₙ ΨSqₙ'`. -/
noncomputable def wr (W : WeierstrassCurve K) (n : ℕ) : K[X] :=
  derivative (W.Φ n) * W.ΨSq n - W.Φ n * derivative (W.ΨSq n)

lemma coeff_wr (n : ℕ) (hn : 2 ≤ n) : (wr W n).coeff (2 * n ^ 2 - 2) = (n : K) ^ 2 := by
  have hN : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
  have dΦ := W.natDegree_Φ_le (n : ℤ)
  have cΦ := W.coeff_Φ (n : ℤ)
  have dΨ := W.natDegree_ΨSq_le (n : ℤ)
  have cΨ := W.coeff_ΨSq (n : ℤ)
  rw [hN] at dΦ cΦ dΨ cΨ
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have d1 : (derivative (W.Φ n)).natDegree ≤ n ^ 2 - 1 :=
    (natDegree_derivative_le _).trans (by omega)
  have d2 : (derivative (W.ΨSq n)).natDegree ≤ n ^ 2 - 2 :=
    (natDegree_derivative_le _).trans (by omega)
  have c1 : ((n ^ 2 - 1 : ℕ) : K) = (n : K) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]; push_cast; ring
  have c2 : ((n ^ 2 - 2 : ℕ) : K) = (n : K) ^ 2 - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n ^ 2)]; push_cast; ring
  have e1 := coeff_mul_add_eq_of_natDegree_le d1 dΨ
  have e2 := coeff_mul_add_eq_of_natDegree_le dΦ d2
  rw [wr, coeff_sub, show 2 * n ^ 2 - 2 = n ^ 2 - 1 + (n ^ 2 - 1) by omega, e1,
    show n ^ 2 - 1 + (n ^ 2 - 1) = n ^ 2 + (n ^ 2 - 2) by omega, e2, coeff_derivative,
    coeff_derivative, show n ^ 2 - 1 + 1 = n ^ 2 by omega, show n ^ 2 - 2 + 1 = n ^ 2 - 1 by omega,
    cΦ, cΨ, c1, c2]
  push_cast; ring

end SepClosed

/-! ## Part F: `E[n] ≃+ (ℤ/n)²` (O6) -/

section GroupStructure

variable {G : Type*} [AddCommGroup G]

lemma card_sub_univ {d : ℕ} (h : ∀ g : G, d • g = 0) :
    Nat.card {g : G // d • g = 0} = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv h)

/-- **O6, group part.** A finite abelian group killed by `n > 0` that has exactly `d²` elements
killed by `d` for every `d ∣ n` is isomorphic to `(ℤ/n)²`.
Elementary proof: the exponent is `n`; take `P` of order `n`, `H = ⟨P⟩`; the quotient `G ⧸ H` has
`n` elements and exponent `n` (for `e' = exp (G ⧸ H)`, `e' • G` is a cyclic subgroup of `H` with
`n² / e'²` elements killed by `n / e'`); lift an element of order `n` of `G ⧸ H` to `Q`; then
`(a, b) ↦ a • P + b • Q` is injective, hence bijective by counting. -/
theorem nonempty_equiv_zmod_sq [Finite G] (n : ℕ) (hn : 0 < n) (hG : ∀ g : G, n • g = 0)
    (hcard : ∀ d, d ∣ n → Nat.card {g : G // d • g = 0} = d ^ 2) :
    Nonempty (G ≃+ ZMod n × ZMod n) := by
  classical
  have hGc : Nat.card G = n ^ 2 := by rw [← card_sub_univ hG, hcard n dvd_rfl]
  -- the exponent of `G` is `n`
  have hexp : AddMonoid.exponent G = n := by
    have hdvd : AddMonoid.exponent G ∣ n := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hG
    have h1 := hcard _ hdvd
    rw [card_sub_univ (fun g => AddMonoid.exponent_nsmul_eq_zero g), hGc] at h1
    exact (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h1).symm
  obtain ⟨P, hP⟩ :=
    AddMonoid.exists_addOrderOf_eq_exponent (AddMonoid.ExponentExists.of_finite (G := G))
  rw [hexp] at hP
  let H : AddSubgroup G := AddSubgroup.zmultiples P
  have hHc : Nat.card H = n := by rw [Nat.card_zmultiples, hP]
  have hQc : Nat.card (G ⧸ H) = n := by
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [hGc, hHc, sq] at this
    exact (Nat.eq_of_mul_eq_mul_right hn this).symm
  -- the exponent of the quotient is `n`
  have hexpQ : AddMonoid.exponent (G ⧸ H) = n := by
    set e' := AddMonoid.exponent (G ⧸ H) with he'
    have he'dvd : e' ∣ n := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (fun q => by
      induction q using QuotientAddGroup.induction_on with
      | H g => rw [← QuotientAddGroup.mk_nsmul, hG, QuotientAddGroup.mk_zero])
    have he'pos : 0 < e' := Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
    have hmemH : ∀ g : G, e' • g ∈ H := fun g => by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact AddMonoid.exponent_nsmul_eq_zero _
    let f : G →+ G := nsmulAddMonoidHom e'
    have hRle : f.range ≤ H := by
      rintro _ ⟨g, rfl⟩
      exact hmemH g
    haveI : IsAddCyclic f.range := AddSubgroup.isAddCyclic_of_le hRle
    have hker : Nat.card f.ker = e' ^ 2 := by
      rw [← hcard e' he'dvd]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
        simp [f, AddMonoidHom.mem_ker]))
    have hrange : Nat.card f.range * e' ^ 2 = n ^ 2 := by
      rw [← hker, ← hGc, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
      exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker).symm
    have hRdvd : Nat.card f.range ∣ n / e' := by
      rw [← IsAddCyclic.exponent_eq_card]
      refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (fun r => ?_)
      obtain ⟨_, g, rfl⟩ := r
      apply Subtype.ext
      change (n / e') • (e' • g) = 0
      rw [smul_smul, Nat.div_mul_cancel he'dvd, hG]
    have hpos : 0 < n / e' := Nat.div_pos (Nat.le_of_dvd hn he'dvd) he'pos
    have hle := Nat.le_of_dvd hpos hRdvd
    have hne : n / e' * e' = n := Nat.div_mul_cancel he'dvd
    have key : n * n ≤ n * e' := by
      calc n * n = n ^ 2 := (sq n).symm
        _ = Nat.card f.range * e' ^ 2 := hrange.symm
        _ ≤ n / e' * e' ^ 2 := Nat.mul_le_mul_right _ hle
        _ = n / e' * e' * e' := by ring
        _ = n * e' := by rw [hne]
    exact Nat.le_antisymm (Nat.le_of_dvd hn he'dvd) (Nat.le_of_mul_le_mul_left key hn)
  obtain ⟨Q', hQ'⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := G ⧸ H))
  rw [hexpQ] at hQ'
  obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective Q'
  have hPn : zmultiplesHom G P (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, hG]
  have hQn : zmultiplesHom G Q (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, hG]
  let φ : ZMod n × ZMod n →+ G :=
    (ZMod.lift n ⟨zmultiplesHom G P, hPn⟩).coprod (ZMod.lift n ⟨zmultiplesHom G Q, hQn⟩)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective b
    simp only [φ, AddMonoidHom.coprod_apply, ZMod.lift_coe, zmultiplesHom_apply] at hab
    have hl : (n : ℤ) ∣ l := by
      rw [← hQ', addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
        QuotientAddGroup.eq_zero_iff]
      have : l • Q = -(k • P) := eq_neg_of_add_eq_zero_right hab
      rw [this]
      exact H.neg_mem (H.zsmul_mem (AddSubgroup.mem_zmultiples P) k)
    obtain ⟨c, rfl⟩ := hl
    have hlQ : ((n : ℤ) * c) • Q = 0 := by
      rw [mul_comm, ← smul_smul, natCast_zsmul, hG, smul_zero]
    rw [hlQ, add_zero] at hab
    have hk : (n : ℤ) ∣ k := by
      rw [← hP, addOrderOf_dvd_iff_zsmul_eq_zero]
      exact hab
    simp only [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨hk, dvd_mul_right _ _⟩
  have hbij : Function.Bijective φ :=
    hinj.bijective_of_nat_card_le (by rw [hGc, Nat.card_prod, Nat.card_zmod, sq])
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

end GroupStructure

section TorsStructure

variable {F : Type*} [Field F] [DecidableEq F]

lemma tors_mono {W : WeierstrassCurve F} {d n : ℕ} (h : d ∣ n) : tors W d ≤ tors W n := by
  intro P hP
  rw [mem_tors] at hP ⊢
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, ← smul_smul, hP, smul_zero]

lemma card_sub_tors {W : WeierstrassCurve F} {d n : ℕ} (h : d ∣ n) :
    Nat.card {g : tors W n // d • g = 0} = Nat.card (tors W d) :=
  Nat.card_congr
    { toFun := fun g => ⟨g.1.1, by
        have h2 := congrArg Subtype.val g.2
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
        exact mem_tors.mpr h2⟩
      invFun := fun P => ⟨⟨P.1, tors_mono h P.2⟩, by
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
        exact mem_tors.mp P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end TorsStructure

/-! ## Part G: torsion over a separable closure (O7) -/

section SepCoords

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

lemma natCast_ne_zero_of_algebra (L : Type*) [Field L] [Algebra K L] {n : ℕ} (hnK : (n : K) ≠ 0) :
    (n : L) ≠ 0 := by
  rw [← map_natCast (algebraMap K L)]
  exact (_root_.map_ne_zero _).mpr hnK

instance isElliptic_baseChange (L : Type*) [Field L] [Algebra K L] [W.IsElliptic] :
    (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K L)).IsElliptic

end SepCoords

section SepClosureK

end SepClosureK

end RPLib.Torsion


end

-- ===== S2.GoodRedTorsion_A =====
section

/-! # S2-GoodRedTorsion, part A: abstract reduction of `N`-torsion (O1-O3)

`R` a ring, `W/R` elliptic, `L` a field over `R`, `O ⊆ L` an `R`-subalgebra, `π : O → k` to an algebraically
closed field.  Under the standing hypotheses `Good` (torsion coordinates in `O`, `#E[N](L) = N²`, `ΨSq_N` splits over
`L` and its roots lift to points) the coordinatewise reduction `E[N](L) → E[N](k)` is a bijective group
homomorphism, compatible with automorphisms preserving `O`. -/

set_option autoImplicit false

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RPLib.Torsion

namespace RamanujanPetersson.GoodRed

section Reduction

variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
  {L : Type} [Field L] [Algebra R L] [DecidableEq L] (O : Subalgebra R L)
  {k : Type} [Field k] [IsAlgClosed k] [Algebra R k] [DecidableEq k] (π : O →ₐ[R] k)
  (N : ℕ) [NeZero N]

instance isElliptic_bc (S : Type) [CommRing S] [Algebra R S] : (W.baseChange S).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R S)).IsElliptic

lemma some_congr' {F : Type} [CommRing F] {V : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : V.Nonsingular x y} {h' : V.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

lemma eval_ΨSq_bc (S : Type) [CommRing S] [Algebra R S] (n : ℤ) (x : S) :
    ((W.baseChange S).ΨSq n).eval x = aeval x (W.ΨSq n) := by
  rw [WeierstrassCurve.baseChange, map_ΨSq, eval_map_algebraMap]

/-- Standing hypotheses of the reduction argument. -/
structure Good : Prop where
  unit : IsUnit (N : R)
  coords : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
    N • (Point.some x y h : (W.baseChange L).toAffine.Point) = 0 → x ∈ O ∧ y ∈ O
  card : Nat.card (tors (W.baseChange L) N) = N ^ 2
  splits : ((W.ΨSq N).map (algebraMap R L)).Splits
  lift : ∀ v : L, ((W.ΨSq N).map (algebraMap R L)).eval v = 0 →
    ∃ y : L, (W.baseChange L).toAffine.Equation v y

variable {W O π} in
lemma redNS {a b : O} (h : (W.baseChange L).toAffine.Nonsingular (a : L) (b : L)) :
    (W.baseChange k).toAffine.Nonsingular (π a) (π b) := by
  have hO : (W.baseChange O).toAffine.Equation a b :=
    (W.toAffine.baseChange_equation (f := O.val) Subtype.val_injective a b).mp h.1
  exact equation_iff_nonsingular.mp (hO.baseChange π)

open scoped Classical in
/-- Reduction of a point with coordinates in `O` (others go to `0`). -/
noncomputable def red : (W.baseChange L).toAffine.Point → (W.baseChange k).toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hxy : x ∈ O ∧ y ∈ O then
      Point.some (π ⟨x, hxy.1⟩) (π ⟨y, hxy.2⟩) (redNS (a := ⟨x, hxy.1⟩) (b := ⟨y, hxy.2⟩) h)
    else 0

lemma red_zero : red W O π 0 = 0 := rfl

lemma red_some {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y) (hx : x ∈ O) (hy : y ∈ O) :
    red W O π (Point.some x y h) =
      Point.some (π ⟨x, hx⟩) (π ⟨y, hy⟩) (redNS (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) h) := by
  classical
  simp only [red, dif_pos (And.intro hx hy)]

variable {W O π} in
lemma negY_mem {x y : L} (hx : x ∈ O) (hy : y ∈ O) : (W.baseChange L).toAffine.negY x y ∈ O := by
  simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
  exact O.sub_mem (O.sub_mem (O.neg_mem hy) (O.mul_mem (O.algebraMap_mem _) hx)) (O.algebraMap_mem _)

variable {W O π} in
lemma pi_negY {a b c : O} (e : (c : L) = (W.baseChange L).toAffine.negY a b) :
    π c = (W.baseChange k).toAffine.negY (π a) (π b) := by
  have e' : c = -b - algebraMap R O W.a₁ * a - algebraMap R O W.a₃ := by
    apply Subtype.ext
    rw [e]
    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
    push_cast
    rfl
  rw [e']
  simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃, map_sub, map_neg, map_mul,
    AlgHom.commutes]

lemma red_neg_some {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y) (hx : x ∈ O) (hy : y ∈ O) :
    red W O π (-(Point.some x y h)) = -red W O π (Point.some x y h) := by
  rw [Point.neg_some, red_some W O π _ hx (negY_mem hx hy), red_some W O π h hx hy, Point.neg_some]
  exact some_congr' rfl (pi_negY (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (c := ⟨_, negY_mem hx hy⟩) rfl)

omit [W.IsElliptic] [NeZero N] in
lemma natCast_ne_zero_of_good (hG : Good W O N) (S : Type) [CommRing S] [Nontrivial S] [Algebra R S] :
    (N : S) ≠ 0 := by
  have h := hG.unit.map (algebraMap R S)
  rw [map_natCast] at h
  exact h.ne_zero

variable {W O π} in
/-- Transfer of the chord-tangent formulas: if the `L`-slope is `n/d` with `n, d ∈ O` and `π d ≠ 0`, the
coordinates of the sum reduce to the coordinates of the reduced sum. -/
lemma red_addXY {x1 x2 y1 x3 y3 n d : O} {ℓ : L} {ℓk : k} (hd : (d : L) ≠ 0) (hπd : π d ≠ 0)
    (hℓ : ℓ = n / d) (hℓk : ℓk = π n / π d)
    (hx3 : (x3 : L) = (W.baseChange L).toAffine.addX x1 x2 ℓ)
    (hy3 : (y3 : L) = (W.baseChange L).toAffine.addY x1 x2 y1 ℓ) :
    π x3 = (W.baseChange k).toAffine.addX (π x1) (π x2) ℓk ∧
    π y3 = (W.baseChange k).toAffine.addY (π x1) (π x2) (π y1) ℓk := by
  subst hℓ hℓk
  have e1 : x3 * d ^ 2 = n ^ 2 + algebraMap R O W.a₁ * n * d -
      (algebraMap R O W.a₂ + x1 + x2) * d ^ 2 := by
    apply Subtype.ext
    push_cast
    rw [hx3]
    simp only [Affine.addX, WeierstrassCurve.baseChange, map_a₁, map_a₂]
    field_simp
    ring
  have e2 : y3 * d = -(n * (x3 - x1) + y1 * d) -
      (algebraMap R O W.a₁ * x3 + algebraMap R O W.a₃) * d := by
    apply Subtype.ext
    push_cast
    rw [hy3, Affine.addY, Affine.negAddY, Affine.negY, ← hx3]
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
    field_simp
    ring
  have f1 := congrArg π e1
  have f2 := congrArg π e2
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, AlgHom.commutes] at f1 f2
  have hx3k : π x3 = (W.baseChange k).toAffine.addX (π x1) (π x2) (π n / π d) := by
    simp only [Affine.addX, WeierstrassCurve.baseChange, map_a₁, map_a₂]
    field_simp
    linear_combination f1
  refine ⟨hx3k, ?_⟩
  rw [Affine.addY, Affine.negAddY, Affine.negY, ← hx3k]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  field_simp
  linear_combination f2

/-- O3 (equivariance) for a point with coordinates in `O`. -/
lemma red_map_some (σ : L →ₐ[R] L) (hσ : ∀ a ∈ O, σ a ∈ O) (f : k →ₐ[R] k)
    (hf : ∀ a : O, π ⟨σ a, hσ a a.2⟩ = f (π a)) {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) (hx : x ∈ O) (hy : y ∈ O) :
    red W O π (Point.map (W' := W.toAffine) σ (Point.some x y h)) =
      Point.map (W' := W.toAffine) f (red W O π (Point.some x y h)) := by
  rw [Point.map_some, red_some W O π _ (hσ x hx) (hσ y hy), red_some W O π h hx hy, Point.map_some]
  exact some_congr' (hf ⟨x, hx⟩) (hf ⟨y, hy⟩)

/-- O3 (equivariance) on `N`-torsion. -/
lemma red_map (hG : Good W O N) (σ : L →ₐ[R] L) (hσ : ∀ a ∈ O, σ a ∈ O) (f : k →ₐ[R] k)
    (hf : ∀ a : O, π ⟨σ a, hσ a a.2⟩ = f (π a)) {P : (W.baseChange L).toAffine.Point}
    (hP : P ∈ tors (W.baseChange L) N) :
    red W O π (Point.map (W' := W.toAffine) σ P) = Point.map (W' := W.toAffine) f (red W O π P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨hx, hy⟩ := hG.coords x y h hP
    exact red_map_some W O π σ hσ f hf h hx hy

end Reduction

end RamanujanPetersson.GoodRed


end

-- ===== S2.SymTrace =====
section

/-!
# Symmetric powers of a rank-2 operator: traces `U_n(t, d)` and eigenvalues

Unit S2-SymTrace of the Ramanujan-Petersson project (pure linear algebra).

Model. `Sym^n (R^2)` is the space of homogeneous polynomials of degree `n` in two variables
`x = X 0`, `y = X 1`, with the monomial basis `x^i y^(n-i)` (`i = 0..n`). A `2 x 2` matrix `A`
acts on `R^2` (column `i` is the image of the `i`-th basis vector) and hence on the polynomial
ring by the algebra substitution `X i ↦ ∑ j, A j i • X j` (`subst A`). `symMat n A` is the
matrix of this substitution on the degree-`n` part, in the monomial basis. It is multiplicative
(`symHom n` is a monoid hom), natural in the ring (`symMat_map`), and for a free module `V` with a
basis `b` the endomorphism `Sym^n f` has matrix `symMat n (LinearMap.toMatrix b b f)`.

Main results.
* `trace_symMat` : over any commutative ring, `trace (Sym^n A) = U n (trace A) (det A)`.
* `trace_symMat_of_charpoly` : the same for an endomorphism of a free rank-2 module with
  characteristic polynomial `X^2 - t X + d`.
* `charpoly_symMat` : over a field, if `charpoly A = (X - α)(X - β)` then
  `charpoly (Sym^n A) = ∏ i, (X - α^i β^(n-i))`; `isRoot_charpoly_symMat_iff` (the eigenvalues).
* `trace_symMat_pow` : `trace (Sym^n A ^ m) = ∑ i, α^(m i) β^(m (n-i))`.
* `norm_eigenvalue_symMat` : over `ℂ`, if `|α| = |β| = √q` then every eigenvalue of `Sym^n A` has
  absolute value `√q ^ n = q^(n/2)`.
* `U_mul_genFun` : `(∑ n, U_n(t,d) X^n) * (1 - t X + d X^2) = 1` in `R⟦X⟧`.
* `U_two_mul_one` / `U_eq_pow_mul_chebyshev` : relation with Mathlib's Chebyshev `U`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.SymTrace

/-! ## The recursion `U_n(t, d)` -/

section URec

end URec

/-! ## The symmetric power of a `2 x 2` matrix -/

section SymPow

variable {R : Type*} [CommRing R]

/-- The algebra substitution of `MvPolynomial (Fin 2) R` induced by `A`: `X i ↦ ∑ j, A j i • X j`. -/
noncomputable def subst (A : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (A j i) * MvPolynomial.X j

lemma subst_X (A : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    subst A (MvPolynomial.X i) = ∑ j, MvPolynomial.C (A j i) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ _

lemma subst_C (A : Matrix (Fin 2) (Fin 2) R) (r : R) :
    subst A (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]

lemma subst_mul (A B : Matrix (Fin 2) (Fin 2) R) : subst (A * B) = (subst A).comp (subst B) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, subst_X, subst_X, map_sum]
  simp only [map_mul, subst_C, subst_X, Matrix.mul_apply, Fin.sum_univ_two, map_add]
  ring

lemma subst_one : subst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [subst_X]
  fin_cases i <;> simp [Matrix.one_apply]

/-- Exponent of the basis monomial `x^i y^(n-i)`. -/
noncomputable def mon (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i)

@[simp] lemma mon_apply_zero (n i : ℕ) : mon n i 0 = i := by simp [mon]

@[simp] lemma mon_apply_one (n i : ℕ) : mon n i 1 = n - i := by simp [mon]

lemma degree_mon {n i : ℕ} (h : i ≤ n) : (mon n i).degree = n := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, mon_apply_zero, mon_apply_one]
  omega

lemma mon_injective {n i j : ℕ} (h : mon n i = mon n j) : i = j := by
  have := congrArg (fun m => m 0) h
  simpa using this

lemma eq_mon_of_degree {n : ℕ} (d : Fin 2 →₀ ℕ) (hd : d.degree = n) : d = mon n (d 0) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, mon_apply_one]
    omega

/-- The basis monomial `x^i y^(n-i)`. -/
noncomputable def smon (n i : ℕ) : MvPolynomial (Fin 2) R := MvPolynomial.monomial (mon n i) 1

lemma smon_eq (n i : ℕ) :
    (smon n i : MvPolynomial (Fin 2) R) = MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i) := by
  simp [smon, mon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]

lemma subst_smon (A : Matrix (Fin 2) (Fin 2) R) (n i : ℕ) :
    subst A (smon n i) = subst A (MvPolynomial.X 0) ^ i * subst A (MvPolynomial.X 1) ^ (n - i) := by
  rw [smon_eq, map_mul, map_pow, map_pow]

lemma isHomogeneous_subst_X (A : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    (subst A (MvPolynomial.X i)).IsHomogeneous 1 := by
  rw [subst_X]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

lemma isHomogeneous_subst_smon (A : Matrix (Fin 2) (Fin 2) R) {n i : ℕ} (h : i ≤ n) :
    (subst A (smon n i)).IsHomogeneous n := by
  rw [subst_smon]
  have := ((isHomogeneous_subst_X A 0).pow i).mul ((isHomogeneous_subst_X A 1).pow (n - i))
  convert this using 1
  omega

/-- **The symmetric power.** `symMat n A` is the matrix of `Sym^n A` in the basis `x^i y^(n-i)`:
its `(i, j)` entry is the coefficient of `x^i y^(n-i)` in `A • (x^j y^(n-j))`. -/
noncomputable def symMat (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => MvPolynomial.coeff (mon n i) (subst A (smon n j))

lemma symMat_apply_coeff (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    symMat n A i j = MvPolynomial.coeff (mon n i) (subst A (smon n j)) := rfl

lemma symMat_one (n : ℕ) : symMat n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  rw [symMat_apply_coeff, subst_one, AlgHom.id_apply, smon, MvPolynomial.coeff_monomial,
    Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg, if_neg h]
    intro h'
    exact h (Fin.ext (mon_injective h').symm)

/-- Dehomogenisation `x ↦ X`, `y ↦ 1`. -/
noncomputable def deh : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.X, 1]

/-! ### Triangular matrices -/

/-! ### Conjugation -/

end SymPow

/-! ## Triangularisation over a field -/

section Field

end Field

/-! ## The trace formula over an arbitrary commutative ring (generic matrix argument) -/

section Generic

end Generic

/-! ## Over `ℂ`: absolute values of the eigenvalues -/

end RamanujanPetersson.SymTrace


end

-- ===== S4.Def_RP_Lisse =====
section

/-!
# S4-GalCover (S4b) Def_RP_Lisse: lisse sheaves as representations of Galois covers (S4_DESIGN section 2)

* `LisseOn C Λ`: a lisse sheaf of finite free `Λ`-modules trivialised by the cover `C`
  (a representation of `C.G`); `Lisse Λ A` bundles the cover; `LisseModN l n A`.
* stalks: `stalkEnd` (= `ρ(Frob_Q)`), `stalkCharpoly`, `stalkTrace`; conjugation invariance and
  independence of the prime above a given prime of `A`; pullback along cover maps.
* operations: `tprod`, `dual`, `hom` (with their trace formulas), `sym` (via `SymTrace.symEnd`,
  trace `U n t d`), induction `ind` (transversal model, Frobenius trace formula over fixed cosets).
* `LisseZl A l r`: compatible families of `GL_r(ℤ/l^n)` representations along cover maps;
  level charpolys are compatible; `ℤ_[l]`-valued stalk charpolys along prime towers.
* `iota l : AlgebraicClosure ℚ_[l] ≃+* ℂ`, `IsPure`, `LisseZl.IsPointwisePure`, Hasse-shape sanity.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson

/-! ## Induced representations (transversal model) and the Frobenius trace formula -/

section Induced

end Induced

/-! ## Lisse sheaves -/

namespace LisseOn

section Stalk

end Stalk

/-! ### Pullback along cover maps -/

/-! ### The unit sheaf, tensor product, dual, internal Hom -/

/-! ### Symmetric powers of a rank-2 sheaf (S2 `SymTrace`) -/

/-! ### Induction (pushforward along the intermediate cover `B^H`) -/

end LisseOn

namespace Lisse

end Lisse

/-! ## `ℤ_[l]`-sheaves -/

section Zl

variable (l : ℕ)

/-- Compatible sequences `(x_n) ∈ ∏ ℤ/l^n` (`x_{n+1} ≡ x_n mod l^n`). -/
def compatSeq : Subring (∀ n : ℕ, ZMod (l ^ n)) :=
  ⨅ n : ℕ, RingHom.eqLocus
    ((ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))).comp
      (Pi.evalRingHom (fun k => ZMod (l ^ k)) (n + 1)))
    (Pi.evalRingHom (fun k => ZMod (l ^ k)) n)

theorem mem_compatSeq (x : ∀ n : ℕ, ZMod (l ^ n)) :
    x ∈ compatSeq l ↔
      ∀ n, ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (x (n + 1)) = x n := by
  simp [compatSeq, Subring.mem_iInf, RingHom.mem_eqLocus]

/-- The `k`-th coordinate. -/
def seqHom (k : ℕ) : compatSeq l →+* ZMod (l ^ k) :=
  (Pi.evalRingHom (fun n => ZMod (l ^ n)) k).comp (compatSeq l).subtype

theorem seqHom_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow l hk) (ZMod (l ^ k1))).comp (seqHom l k2) = seqHom l k1 := by
  induction k2, hk using Nat.le_induction with
  | base => rw [ZMod.castHom_self]; rfl
  | succ k2 hk ih =>
    rw [← ih, ← ZMod.castHom_comp (pow_dvd_pow l hk) (pow_dvd_pow l (Nat.le_succ k2)),
      RingHom.comp_assoc]
    congr 1
    ext x
    exact (mem_compatSeq l x.1).1 x.2 k2

variable [Fact l.Prime]

/-- The limit `ℤ_[l]` of a compatible sequence. -/
noncomputable def toZl : compatSeq l →+* ℤ_[l] := PadicInt.lift (seqHom_compat l)

theorem toZModPow_toZl (n : ℕ) (x : compatSeq l) : PadicInt.toZModPow n (toZl l x) = x.1 n :=
  RingHom.congr_fun (PadicInt.lift_spec (seqHom_compat l) n) x

end Zl

namespace LisseZl

end LisseZl

/-! ## The embedding `ι : Q̄_l ≃ ℂ` and purity -/

section Iota

open Cardinal

end Iota

namespace LisseZl

end LisseZl

end RamanujanPetersson


end

-- ===== S2.GoodRedTorsion_B =====
section

/-! # S2-GoodRedTorsion, part B: the `N`-division field, its cover and the lisse sheaf `E[N]` (O4-O7)

`A` an integrally closed noetherian domain with fraction field `K`, `W/A` elliptic (good reduction at every prime),
`N` a unit of `A`.  The field `K(E[N]) ⊆ K̄` generated by the `N`-torsion coordinates is finite Galois over `K`, its
torsion coordinates are integral over `A`, and every inertia group of the integral closure of `A` in it is trivial
(reduction of torsion is injective, part A).  So it is a `GalCover` of `Spec A`, carrying the lisse `ℤ/N`-sheaf
`E[N]`. -/

set_option autoImplicit false

open Polynomial WeierstrassCurve WeierstrassCurve.Affine RPLib.Torsion

namespace RamanujanPetersson.GoodRed

/-! ## O4: torsion coordinates are integral -/

section Integral

variable {A : Type} [CommRing A] [IsDomain A] (W : WeierstrassCurve A) (N : ℕ)

/-- A root of `ΨSq_N` is integral when `N` is a unit (`ΨSq_N / N²` is monic). -/
lemma isIntegral_of_ΨSq {L : Type} [CommRing L] [Algebra A L] (hN : IsUnit (N : A)) {x : L}
    (hx : aeval x (W.ΨSq N) = 0) : IsIntegral A x := by
  obtain ⟨u, hu⟩ := hN
  have hN0 : ((N : ℤ) : A) ≠ 0 := by
    rw [Int.cast_natCast, ← hu]; exact u.ne_zero
  have hlc : (W.ΨSq N).leadingCoeff = (N : A) ^ 2 := by
    have h := W.coeff_ΨSq (N : ℤ)
    rw [leadingCoeff, W.natDegree_ΨSq hN0]
    exact_mod_cast h
  refine ⟨C (((u⁻¹ : Aˣ) : A) ^ 2) * W.ΨSq N, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hlc, ← hu, ← mul_pow, Units.inv_mul, one_pow]
  · rw [← aeval_def, map_mul, aeval_C, hx, mul_zero]

/-- The `y`-coordinate of a point with integral `x` is integral (monic quadratic over `A[x]`). -/
lemma isIntegral_y {L : Type} [Field L] [Algebra A L] {x y : L}
    (h : (W.baseChange L).toAffine.Equation x y) (hx : IsIntegral A x) : IsIntegral A y := by
  rw [Affine.equation_iff] at h
  have hxI : x ∈ integralClosure A L := hx
  have h1 : ((W.baseChange L).a₁ : L) ∈ integralClosure A L := Subalgebra.algebraMap_mem _ W.a₁
  have h2 : ((W.baseChange L).a₂ : L) ∈ integralClosure A L := Subalgebra.algebraMap_mem _ W.a₂
  have h3 : ((W.baseChange L).a₃ : L) ∈ integralClosure A L := Subalgebra.algebraMap_mem _ W.a₃
  have h4 : ((W.baseChange L).a₄ : L) ∈ integralClosure A L := Subalgebra.algebraMap_mem _ W.a₄
  have h6 : ((W.baseChange L).a₆ : L) ∈ integralClosure A L := Subalgebra.algebraMap_mem _ W.a₆
  have ha : (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ∈ integralClosure A L :=
    add_mem (mul_mem h1 hxI) h3
  have hb : x ^ 3 + (W.baseChange L).a₂ * x ^ 2 + (W.baseChange L).a₄ * x + (W.baseChange L).a₆ ∈
      integralClosure A L :=
    add_mem (add_mem (add_mem (pow_mem hxI 3) (mul_mem h2 (pow_mem hxI 2))) (mul_mem h4 hxI)) h6
  have hyI : IsIntegral (integralClosure A L) y := by
    refine ⟨X ^ 2 + C (⟨_, ha⟩ : integralClosure A L) * X - C (⟨_, hb⟩ : integralClosure A L), ?_, ?_⟩
    · monicity!
    · simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
      show y ^ 2 + ((W.baseChange L).a₁ * x + (W.baseChange L).a₃) * y -
        (x ^ 3 + (W.baseChange L).a₂ * x ^ 2 + (W.baseChange L).a₄ * x + (W.baseChange L).a₆) = 0
      linear_combination h
  exact isIntegral_trans y hyI

end Integral

/-! ## Torsion maps between base changes -/

section TorsMap

variable {R : Type} [CommRing R] (W : WeierstrassCurve R) (N : ℕ)

/-- `Point.map` restricted to `N`-torsion. -/
noncomputable def torsMap {F F' : Type} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    [Algebra R F] [Algebra R F'] (f : F →ₐ[R] F') :
    tors (W.baseChange F) N →+ tors (W.baseChange F') N where
  toFun P := ⟨Point.map (W' := W.toAffine) f P.1, by
    rw [mem_tors, ← map_nsmul, mem_tors.mp P.2]
    exact map_zero _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.1 Q.1)

lemma torsMap_val {F F' : Type} [Field F] [Field F'] [DecidableEq F] [DecidableEq F']
    [Algebra R F] [Algebra R F'] (f : F →ₐ[R] F') (P : tors (W.baseChange F) N) :
    (torsMap W N f P : (W.baseChange F').toAffine.Point) = Point.map (W' := W.toAffine) f P.1 := rfl

lemma map_algHom_id {F : Type} [Field F] [DecidableEq F] [Algebra R F]
    (P : (W.baseChange F).toAffine.Point) : Point.map (W' := W.toAffine) (AlgHom.id R F) P = P := by
  cases P <;> rfl

end TorsMap

/-! ## O5: the division field -/

section Cover

open scoped Classical

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic] (N : ℕ) [NeZero N]

/-- Coordinates of the `N`-torsion points over `K̄`. -/
def torsCoords : Set (AlgebraicClosure K) :=
  {z | ∃ (x y : AlgebraicClosure K) (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y),
    N • (Point.some x y h : (W.baseChange (AlgebraicClosure K)).toAffine.Point) = 0 ∧ (z = x ∨ z = y)}

/-- The `N`-division field `K(E[N])`. -/
noncomputable def torsField : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (torsCoords K W N)

/-- The coordinates of an affine point, as a set. -/
def ptCoords {F : Type} [CommRing F] {V : WeierstrassCurve.Affine F} : V.Point → Set F
  | .zero => ∅
  | .some x y _ => {x, y}

variable {K W N}

lemma natCast_ne_zero_of_unit (hN : IsUnit (N : A)) (S : Type) [CommRing S] [Nontrivial S] [Algebra A S] :
    (N : S) ≠ 0 := by
  have h := hN.map (algebraMap A S)
  rw [map_natCast] at h
  exact h.ne_zero

lemma mem_torsField {z : AlgebraicClosure K} (hz : z ∈ torsCoords K W N) : z ∈ torsField K W N :=
  IntermediateField.subset_adjoin K _ hz

theorem torsField_normal : Normal K (torsField K W N) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [torsField, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, ⟨x, y, h, hP, hz⟩, rfl⟩
  have hP' : N • Point.map (W' := W.toAffine) (σ.restrictScalars A) (Point.some x y h) = 0 := by
    rw [← map_nsmul, hP, map_zero]
  rw [Point.map_some] at hP'
  apply IntermediateField.subset_adjoin
  rcases hz with rfl | rfl
  · exact ⟨_, _, _, hP', Or.inl rfl⟩
  · exact ⟨_, _, _, hP', Or.inr rfl⟩

/-! ## O6: unramified at every prime -/

/-! ## O7: the lisse sheaf `E[N]` -/

end Cover

end RamanujanPetersson.GoodRed


end

-- ===== S2.TateModule_A =====
section

/-!
# S2-TateModule part A1: the `l`-adic Tate module of an abelian group (pure algebra)

`tor A m = A[m]`, `Tate A l = lim A[l^n]` (compatible sequences), its `ℤ_[l]`-module structure, and,
when every `A[l^n] ≃+ (ℤ/l^n)²`, compatible bases and a `ℤ_[l]`-basis of rank 2.
-/

set_option autoImplicit false

namespace RPLib.Tate

noncomputable section

section Tower

variable (A : Type*) [AddCommGroup A]

/-- `A[m]`. -/
def tor (m : ℕ) : AddSubgroup A where
  carrier := {x | m • x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, nsmul_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, smul_neg] at *
    rw [ha, neg_zero]

variable {A} in
lemma mem_tor {m : ℕ} {x : A} : x ∈ tor A m ↔ m • x = 0 := Iff.rfl

variable (l : ℕ)

/-- Compatible sequences `x₀ = 0`, `l • x_{n+1} = x_n`. -/
def tateSub : AddSubgroup (ℕ → A) where
  carrier := {f | f 0 = 0 ∧ ∀ n, l • f (n + 1) = f n}
  add_mem' := by
    rintro f g ⟨hf0, hf⟩ ⟨hg0, hg⟩
    refine ⟨by simp [hf0, hg0], fun n => ?_⟩
    simp only [Pi.add_apply, nsmul_add, hf, hg]
  zero_mem' := ⟨rfl, fun n => by simp⟩
  neg_mem' := by
    rintro f ⟨hf0, hf⟩
    refine ⟨by simp [hf0], fun n => ?_⟩
    simp only [Pi.neg_apply, smul_neg, hf]

/-- The `l`-adic Tate module `T_l(A) = lim_n A[l^n]`. -/
abbrev Tate := ↥(tateSub A l)

variable {A l}

lemma tate_zero (f : Tate A l) : (f : ℕ → A) 0 = 0 := f.2.1

lemma tate_succ (f : Tate A l) (n : ℕ) : l • (f : ℕ → A) (n + 1) = (f : ℕ → A) n := f.2.2 n

lemma tate_pow (f : Tate A l) (m n : ℕ) : l ^ m • (f : ℕ → A) (n + m) = (f : ℕ → A) n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_comm, mul_smul, ← Nat.add_assoc, ← ih n, smul_comm, tate_succ]

lemma tate_mem (f : Tate A l) (n : ℕ) : (f : ℕ → A) n ∈ tor A (l ^ n) := by
  have h := tate_pow f n 0
  rw [Nat.zero_add, tate_zero] at h
  exact h

lemma Tate.ext {f g : Tate A l} (h : ∀ n, (f : ℕ → A) n = (g : ℕ → A) n) : f = g :=
  Subtype.ext (funext h)

/-- The key congruence: on `m`-torsion, `a • x` only depends on `a mod m`. -/
lemma nsmul_eq_of_cast {m : ℕ} {x : A} (hx : m • x = 0) {a b : ℕ} (h : (a : ZMod m) = b) :
    a • x = b • x := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.mod_add_div' a m, ← Nat.mod_add_div' b m, add_nsmul, add_nsmul, mul_smul, mul_smul, hx,
    smul_zero, smul_zero, h]

variable [hl : Fact l.Prime]

instance neZero_pow (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero n hl.out.ne_zero⟩

lemma cast_val_toZModPow (a : ℤ_[l]) {m k : ℕ} (h : m ≤ k) :
    (((PadicInt.toZModPow k a).val : ℕ) : ZMod (l ^ m)) = PadicInt.toZModPow m a := by
  rw [ZMod.natCast_val]
  show ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (PadicInt.toZModPow k a) = _
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m k h]

lemma cast_val_toZModPow_self (a : ℤ_[l]) (m : ℕ) :
    (((PadicInt.toZModPow m a).val : ℕ) : ZMod (l ^ m)) = PadicInt.toZModPow m a :=
  ZMod.natCast_zmod_val _

/-- `(a • f)_n = (a mod l^n) • f_n`. -/
instance : SMul ℤ_[l] (Tate A l) where
  smul a f := ⟨fun n => (PadicInt.toZModPow n a).val • (f : ℕ → A) n, by
    refine ⟨by simp [tate_zero], fun n => ?_⟩
    rw [smul_comm, tate_succ]
    exact nsmul_eq_of_cast (tate_mem f n)
      (by rw [cast_val_toZModPow a (Nat.le_succ n), cast_val_toZModPow_self])⟩

lemma smul_apply (a : ℤ_[l]) (f : Tate A l) (n : ℕ) :
    ((a • f : Tate A l) : ℕ → A) n = (PadicInt.toZModPow n a).val • (f : ℕ → A) n := rfl

instance : Module ℤ_[l] (Tate A l) where
  one_smul f := Tate.ext fun n => by
    rw [smul_apply, nsmul_eq_of_cast (tate_mem f n) (b := 1)
      (by rw [cast_val_toZModPow_self, map_one, Nat.cast_one]), one_smul]
  mul_smul a b f := Tate.ext fun n => by
    rw [smul_apply, smul_apply, smul_apply, ← mul_smul]
    exact nsmul_eq_of_cast (tate_mem f n)
      (by rw [cast_val_toZModPow_self, Nat.cast_mul, cast_val_toZModPow_self,
        cast_val_toZModPow_self, map_mul])
  smul_zero a := Tate.ext fun n => by
    rw [smul_apply]
    exact nsmul_zero _
  smul_add a f g := Tate.ext fun n => by
    simp only [smul_apply, AddSubgroup.coe_add, Pi.add_apply, nsmul_add]
  add_smul a b f := Tate.ext fun n => by
    simp only [smul_apply, AddSubgroup.coe_add, Pi.add_apply]
    rw [← add_nsmul]
    exact nsmul_eq_of_cast (tate_mem f n)
      (by rw [cast_val_toZModPow_self, Nat.cast_add, cast_val_toZModPow_self,
        cast_val_toZModPow_self, map_add])
  zero_smul f := Tate.ext fun n => by
    rw [smul_apply, map_zero, ZMod.val_zero, zero_smul]
    rfl

/-- `A[l^n]` as a `ℤ/l^n`-module. -/
instance torModule (n : ℕ) : Module (ZMod (l ^ n)) (tor A (l ^ n)) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2))

lemma zsmul_coe {n : ℕ} (c : ZMod (l ^ n)) (x : tor A (l ^ n)) :
    ((c • x : tor A (l ^ n)) : A) = c.val • (x : A) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  rfl

/-- Reduction `T_l → A[l^n]`. -/
def red (n : ℕ) : Tate A l →+ tor A (l ^ n) where
  toFun f := ⟨(f : ℕ → A) n, tate_mem f n⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma red_coe (n : ℕ) (f : Tate A l) : ((red n f : tor A (l ^ n)) : A) = (f : ℕ → A) n := rfl

lemma red_smul (n : ℕ) (a : ℤ_[l]) (f : Tate A l) :
    red n (a • f) = PadicInt.toZModPow n a • red n f :=
  Subtype.ext (by rw [zsmul_coe, red_coe, red_coe, smul_apply])

end Tower

section Zl

variable (l : ℕ)

/-- Compatible sequences `(x_n) ∈ ∏ ℤ/l^n` (`x_{n+1} ≡ x_n mod l^n`). -/
def compatSeq : Subring (∀ n : ℕ, ZMod (l ^ n)) :=
  ⨅ n : ℕ, RingHom.eqLocus
    ((ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))).comp
      (Pi.evalRingHom (fun k => ZMod (l ^ k)) (n + 1)))
    (Pi.evalRingHom (fun k => ZMod (l ^ k)) n)

theorem mem_compatSeq (x : ∀ n : ℕ, ZMod (l ^ n)) :
    x ∈ compatSeq l ↔
      ∀ n, ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (x (n + 1)) = x n := by
  simp [compatSeq, Subring.mem_iInf, RingHom.mem_eqLocus]

/-- The `k`-th coordinate. -/
def seqHom (k : ℕ) : compatSeq l →+* ZMod (l ^ k) :=
  (Pi.evalRingHom (fun n => ZMod (l ^ n)) k).comp (compatSeq l).subtype

theorem seqHom_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow l hk) (ZMod (l ^ k1))).comp (seqHom l k2) = seqHom l k1 := by
  induction k2, hk using Nat.le_induction with
  | base => rw [ZMod.castHom_self]; rfl
  | succ k2 hk ih =>
    rw [← ih, ← ZMod.castHom_comp (pow_dvd_pow l hk) (pow_dvd_pow l (Nat.le_succ k2)),
      RingHom.comp_assoc]
    congr 1
    ext x
    exact (mem_compatSeq l x.1).1 x.2 k2

variable [Fact l.Prime]

/-- The limit in `ℤ_[l]` of a compatible sequence. -/
def toZl : compatSeq l →+* ℤ_[l] := PadicInt.lift (seqHom_compat l)

theorem toZModPow_toZl (n : ℕ) (x : compatSeq l) : PadicInt.toZModPow n (toZl l x) = x.1 n :=
  RingHom.congr_fun (PadicInt.lift_spec (seqHom_compat l) n) x

end Zl

section Basis

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime]

lemma tor_mono {m k : ℕ} (h : m ∣ k) {x : A} (hx : x ∈ tor A m) : x ∈ tor A k := by
  obtain ⟨c, rfl⟩ := h
  rw [mem_tor, mul_comm, mul_smul, mem_tor.mp hx, smul_zero]

lemma dvd_val_of_pow_nsmul {n : ℕ} {u : ZMod (l ^ (n + 1))} (h : l ^ n • u = 0) : l ∣ u.val := by
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.out.pos n) (by rw [← pow_succ]; exact h)

variable (hA : ∀ n, Nonempty (tor A (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n)))
include hA

/-- Multiplication by `l` maps `A[l^(n+1)]` onto `A[l^n]`. -/
lemma exists_div (n : ℕ) {y : A} (hy : y ∈ tor A (l ^ n)) :
    ∃ x ∈ tor A (l ^ (n + 1)), l • x = y := by
  obtain ⟨e⟩ := hA (n + 1)
  have hy' : y ∈ tor A (l ^ (n + 1)) := tor_mono (pow_dvd_pow l (Nat.le_succ n)) hy
  have h0 : l ^ n • e ⟨y, hy'⟩ = 0 := by
    rw [← map_nsmul]
    have : l ^ n • (⟨y, hy'⟩ : tor A (l ^ (n + 1))) = 0 :=
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hy)
    rw [this, map_zero]
  have h1 : l ^ n • (e ⟨y, hy'⟩).1 = 0 := by rw [← Prod.smul_fst, h0, Prod.fst_zero]
  have h2 : l ^ n • (e ⟨y, hy'⟩).2 = 0 := by rw [← Prod.smul_snd, h0, Prod.snd_zero]
  obtain ⟨a, ha⟩ := dvd_val_of_pow_nsmul h1
  obtain ⟨b, hb⟩ := dvd_val_of_pow_nsmul h2
  refine ⟨(e.symm ((a : ZMod (l ^ (n + 1))), (b : ZMod (l ^ (n + 1)))) : A), (e.symm _).2, ?_⟩
  have hv : l • ((a : ZMod (l ^ (n + 1))), (b : ZMod (l ^ (n + 1)))) = e ⟨y, hy'⟩ := by
    ext
    · rw [Prod.smul_fst, nsmul_eq_mul, ← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]
    · rw [Prod.smul_snd, nsmul_eq_mul, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]
  rw [← AddSubgroup.coe_nsmul, ← map_nsmul, hv, AddEquiv.symm_apply_apply]

/-- Lifts of `x ∈ A[l]`: `s k ∈ A[l^(k+1)]`, `s 0 = x`, `l • s (k+1) = s k`. -/
def liftSeq (x : A) (hx : x ∈ tor A (l ^ 1)) : (k : ℕ) → {y : A // y ∈ tor A (l ^ (k + 1))}
  | 0 => ⟨x, hx⟩
  | k + 1 => ⟨Classical.choose (exists_div hA (k + 1) (liftSeq x hx k).2),
      (Classical.choose_spec (exists_div hA (k + 1) (liftSeq x hx k).2)).1⟩

lemma liftSeq_succ (x : A) (hx : x ∈ tor A (l ^ 1)) (k : ℕ) :
    l • (liftSeq hA x hx (k + 1)).1 = (liftSeq hA x hx k).1 :=
  (Classical.choose_spec (exists_div hA (k + 1) (liftSeq hA x hx k).2)).2

/-- The underlying sequence of `tateLift`. -/
def liftFun (x : A) (hx : x ∈ tor A (l ^ 1)) : ℕ → A
  | 0 => 0
  | k + 1 => (liftSeq hA x hx k).1

/-- A Tate-module element through `x ∈ A[l]`. -/
def tateLift (x : A) (hx : x ∈ tor A (l ^ 1)) : Tate A l :=
  ⟨liftFun hA x hx, by
    refine ⟨rfl, fun n => ?_⟩
    cases n with
    | zero =>
      show l • x = 0
      have := mem_tor.mp hx
      rwa [pow_one] at this
    | succ k => exact liftSeq_succ hA x hx k⟩

lemma tateLift_one (x : A) (hx : x ∈ tor A (l ^ 1)) :
    ((tateLift hA x hx : Tate A l) : ℕ → A) 1 = x := rfl

/-- The chosen isomorphism `A[l] ≃ (ℤ/l)²`. -/
def eOne : tor A (l ^ 1) ≃+ ZMod (l ^ 1) × ZMod (l ^ 1) := Classical.choice (hA 1)

/-- First basis vector of `T_l`. -/
def bP : Tate A l := tateLift hA ((eOne hA).symm (1, 0) : A) ((eOne hA).symm (1, 0)).2

end Basis

section Endo

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime]

/-- An additive endomorphism of `A` acting on `T_l(A)`. -/
def tateEnd (u : A →+ A) : Tate A l →ₗ[ℤ_[l]] Tate A l where
  toFun f := ⟨fun n => u ((f : ℕ → A) n), by
    refine ⟨by show u ((f : ℕ → A) 0) = 0; rw [tate_zero, map_zero], fun n => ?_⟩
    show l • u ((f : ℕ → A) (n + 1)) = u ((f : ℕ → A) n)
    rw [← map_nsmul, tate_succ]⟩
  map_add' f g := Tate.ext fun n => map_add u _ _
  map_smul' a f := Tate.ext fun n => by
    simp only [RingHom.id_apply, smul_apply]
    exact map_nsmul u _ _

lemma tateEnd_apply (u : A →+ A) (f : Tate A l) (n : ℕ) :
    ((tateEnd u f : Tate A l) : ℕ → A) n = u ((f : ℕ → A) n) := rfl

variable (l) in
/-- `u` restricted to `A[l^n]`. -/
def torHom (n : ℕ) (u : A →+ A) : tor A (l ^ n) →+ tor A (l ^ n) where
  toFun x := ⟨u (x : A), by rw [mem_tor, ← map_nsmul, mem_tor.mp x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero u)
  map_add' x y := Subtype.ext (map_add u (x : A) y)

variable (l) in
/-- `u` on `A[l^n]` as a `ℤ/l^n`-linear map. -/
def torEnd (n : ℕ) (u : A →+ A) : tor A (l ^ n) →ₗ[ZMod (l ^ n)] tor A (l ^ n) :=
  (torHom l n u).toZModLinearMap (l ^ n)

lemma torEnd_coe (n : ℕ) (u : A →+ A) (x : tor A (l ^ n)) :
    ((torEnd l n u x : tor A (l ^ n)) : A) = u (x : A) := rfl

lemma red_tateEnd (n : ℕ) (u : A →+ A) (f : Tate A l) :
    red n (tateEnd u f) = torEnd l n u (red n f) := rfl

end Endo

section Rep

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime] {G : Type*} [Group G]
  (hA : ∀ n, Nonempty (tor A (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n))) (ρA : G →* AddMonoid.End A)

/-- The representation of `G` on `T_l(A)` induced by an action of `G` on `A` by group maps. -/
def tateRep : Representation ℤ_[l] G (Tate A l) where
  toFun g := tateEnd (ρA g)
  map_one' := LinearMap.ext fun f => Tate.ext fun n => by
    show ρA 1 ((f : ℕ → A) n) = (f : ℕ → A) n
    rw [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun f => Tate.ext fun n => by
    show ρA (g * h) ((f : ℕ → A) n) = ρA g (ρA h ((f : ℕ → A) n))
    rw [map_mul]
    rfl

lemma tateRep_apply (g : G) : tateRep (l := l) ρA g = tateEnd (ρA g) := rfl

include hA

end Rep

section Topology

end Topology

section Rational

end Rational

end

end RPLib.Tate


end

-- ===== S4.Def_RP_Coeffs_Tower =====
section

/-!
# S4-Coeffs Def_RP_Coeffs_Tower: coefficient towers `O ↠ Λ n` (review END-2, R19)

* `CoeffTower O`: an inverse system of rings `Λ n` (transition maps `t n : Λ (n+1) → Λ n`) together with
  projections `π n : O → Λ n` exhibiting `O` as its inverse limit (`ext` + `exists_lim`). This replaces
  `compatSeq l → ℤ_[l]` of `Def_RP_Lisse`.
* `lim`, `limHom`: the limit of a compatible sequence.
* instances: `zl l` (`ℤ/l^n → ℤ_[l]`, literally `compatSeq`/`toZl`), `adic I` for `[IsAdicComplete I O]`
  (`O ⧸ I^n → O`), `localField K` (`𝒪[K] ⧸ 𝓂[K]^n → 𝒪[K]` for any non-archimedean local field `K`, e.g. a finite
  extension `E_λ` of `ℚ_l`).
* completeness transfer: `isAdicComplete_of_basis` (finite free algebras over a complete ring), the cofinality lemma
  `isAdicComplete_of_le_of_pow_le`, and `isAdicComplete_maximalIdeal` for DVRs.
-/

set_option autoImplicit false

namespace RamanujanPetersson

/-- A coefficient tower: rings `Λ n` with transition maps `t n : Λ (n+1) →+* Λ n` and compatible projections
`π n : O →+* Λ n` identifying `O` with the inverse limit. -/
structure CoeffTower (O : Type) [CommRing O] where
  Λ : ℕ → Type
  [ring : ∀ n, CommRing (Λ n)]
  t : ∀ n, Λ (n + 1) →+* Λ n
  π : ∀ n, O →+* Λ n
  t_π : ∀ n (x : O), t n (π (n + 1) x) = π n x
  ext : ∀ x y : O, (∀ n, π n x = π n y) → x = y
  exists_lim : ∀ s : ∀ n, Λ n, (∀ n, t n (s (n + 1)) = s n) → ∃ x : O, ∀ n, π n x = s n

attribute [instance] CoeffTower.ring

namespace CoeffTower

end CoeffTower

/-! ## The `ℤ_[l]` tower (the old `compatSeq → ℤ_[l]` of `Def_RP_Lisse`) -/

/-- `ℤ_[l] = lim ℤ/l^n`. The transition maps are those of `compatSeq` and `LisseZl`. -/
noncomputable def CoeffTower.zl (l : ℕ) [Fact l.Prime] : CoeffTower ℤ_[l] where
  Λ n := ZMod (l ^ n)
  t n := ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))
  π n := PadicInt.toZModPow n
  t_π n x := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) x
  ext x y h := PadicInt.ext_of_toZModPow.mp h
  exists_lim s hs := ⟨toZl l ⟨s, (mem_compatSeq l s).2 hs⟩, fun n => toZModPow_toZl l n _⟩

/-! ## Adic towers -/

section Adic

end Adic

/-! ## Non-archimedean local fields: `O_λ = 𝒪[E_λ]`, `λ = 𝓂[E_λ]` -/

end RamanujanPetersson


end

-- ===== S4.Def_RP_JLine_Base =====
section

/-!
# The j-line `U_j = Spec F_p[j, 1/(j(j-1728))]` and its elliptic curve `E_j` (unit S4-JLine, part J1)

* `Aj p = F_p[j][1/(j(j-1728))]` (a Dedekind domain), `Kj p = F_p(j)` (`RatFunc`), `IsFractionRing (Aj p) (Kj p)`.
* `Ej p = ofJNe0Or1728 j` (Mathlib model `Y² + (j-1728)XY = X³ - 36(j-1728)³X - (j-1728)⁵`), elliptic over `Aj p`
  with `j`-invariant `j`.  Any model with `j`-invariant `j` differs by a quadratic twist; the `±P` bookkeeping of
  `W_(k,M)` makes the stalk traces twist-invariant, so this choice is harmless.
* `N` is a unit of `Aj p` when `p ∤ N`; the division covers `torsCoverJ p N` of `U_j` (S2-GoodRedTorsion).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.JLine

variable (p : ℕ) [Fact p.Prime]

/-- `j (j - 1728) ∈ F_p[j]`. -/
noncomputable def jPoly : (ZMod p)[X] := X * (X - C 1728)

theorem jPoly_ne_zero : jPoly p ≠ 0 :=
  mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1728)

/-- The coordinate ring of `U_j`. -/
abbrev Aj : Type := Localization.Away (jPoly p)

/-- The function field `F_p(j)`. -/
abbrev Kj : Type := RatFunc (ZMod p)

theorem isUnit_jPoly_K : IsUnit (algebraMap (ZMod p)[X] (Kj p) (jPoly p)) :=
  ((map_ne_zero_iff _ (IsFractionRing.injective (ZMod p)[X] (Kj p))).mpr (jPoly_ne_zero p)).isUnit

noncomputable instance algebraAK : Algebra (Aj p) (Kj p) :=
  (IsLocalization.Away.lift (jPoly p) (isUnit_jPoly_K p)).toAlgebra

instance scalarTowerAK : IsScalarTower (ZMod p)[X] (Aj p) (Kj p) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (M := Submonoid.powers (jPoly p)) (S := Aj p) _ x).symm

instance isDomainA : IsDomain (Aj p) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (jPoly_ne_zero p))

instance isFractionRingAK : IsFractionRing (Aj p) (Kj p) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (jPoly p)) (Aj p) (Kj p)

instance isDedekindDomainA : IsDedekindDomain (Aj p) :=
  IsLocalization.isDedekindDomain (ZMod p)[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors (jPoly_ne_zero p)) (Aj p)

/-- The coordinate `j ∈ Aj p`. -/
noncomputable def jA : Aj p := algebraMap (ZMod p)[X] (Aj p) X

theorem isUnit_jA_mul : IsUnit (jA p * (jA p - 1728)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Aj p) (jPoly p)
  have e : algebraMap (ZMod p)[X] (Aj p) (jPoly p) = jA p * (jA p - 1728) := by
    simp only [jPoly, jA, map_mul, map_sub, map_ofNat]
  rwa [e] at h

theorem isUnit_jA : IsUnit (jA p) := isUnit_of_mul_isUnit_left (isUnit_jA_mul p)

theorem isUnit_jA_sub : IsUnit (jA p - 1728) := isUnit_of_mul_isUnit_right (isUnit_jA_mul p)

instance factUnitJ : Fact (IsUnit (jA p)) := ⟨isUnit_jA p⟩

instance factUnitJ1728 : Fact (IsUnit (jA p - 1728)) := ⟨isUnit_jA_sub p⟩

/-- The elliptic curve `E_j` over `U_j` (Mathlib model with `j`-invariant `j`). -/
noncomputable def Ej : WeierstrassCurve (Aj p) := WeierstrassCurve.ofJNe0Or1728 (jA p)

instance isElliptic_Ej : (Ej p).IsElliptic := by
  unfold Ej
  infer_instance

/-- `N` is a unit on `U_j` when it is prime to `p`. -/
theorem isUnit_natCast (N : ℕ) (hN : (N : ZMod p) ≠ 0) : IsUnit (N : Aj p) := by
  have h1 : IsUnit (C (N : ZMod p) : (ZMod p)[X]) := Polynomial.isUnit_C.mpr hN.isUnit
  have h2 := h1.map (algebraMap (ZMod p)[X] (Aj p))
  rwa [map_natCast, map_natCast] at h2

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_Sys =====
section

/-!
# From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)

A compatible family of matrix representations `ρ n : π₁(U) →* GL_r(Λ n)` whose `n`-th member is trivial on the
subgroup fixing a finite unramified Galois extension `L n` (increasing in `n`) descends to a `LisseSys`:
`cover n = coverOf (L n)`, `ρ' n (σ|_{L n}) = ρ n σ`, transition maps by inclusion/restriction. The level Frobenius
matrices are `ρ n σ` for any `σ ∈ π₁` restricting to `frobAt Q`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson

section Res

variable (K : Type) [Field K]

/-- Restriction `Gal(L₂/K) → Gal(L₁/K)` for subextensions `L₁ ≤ L₂` of `K̄/K`, `L₁` normal. -/
noncomputable def resLE {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁] :
    (L₂ ≃ₐ[K] L₂) →* (L₁ ≃ₐ[K] L₁) :=
  letI : Algebra L₁ L₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L₁ L₂ := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  AlgEquiv.restrictNormalHom L₁

/-- Restriction from the absolute Galois group `Gal(K̄/K)` to a normal subextension `L`. -/
noncomputable def resAbs (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (L ≃ₐ[K] L) :=
  AlgEquiv.restrictNormalHom L

theorem resAbs_val (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : L) :
    ((resAbs K L σ x : L) : AlgebraicClosure K) = σ (x : AlgebraicClosure K) :=
  AlgEquiv.restrictNormal_commutes σ L x

theorem resAbs_surjective (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    Function.Surjective (resAbs K L) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)

/-- `σ` restricts to the identity on `L` iff it fixes `L` pointwise. -/
theorem resAbs_eq_one_iff (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : resAbs K L σ = 1 ↔ ∀ x ∈ L, σ x = x := by
  constructor
  · intro h1 x hx
    have := resAbs_val K L σ ⟨x, hx⟩
    rw [h1] at this
    exact this.symm
  · intro h1
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [resAbs_val, h1 x x.2]
    rfl

end Res

section Pi1

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

theorem le_maxUnram {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    L ≤ maxUnram A K := by
  rw [maxUnram_eq_sSup]
  exact le_sSup hL

/-- Restriction `π₁(U) → Gal(L/K)` for `L ∈ unramSet`. -/
noncomputable def resHom {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) :
    Pi1 A K →* (L ≃ₐ[K] L) :=
  haveI := hL.2.1
  resLE K (le_maxUnram A K hL)

end Pi1

section Cover

end Cover

section Sys

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {O : Type} [CommRing O] (T : CoeffTower O) (r : ℕ)
  (G : Type) [Group G]

/-- A compatible family of matrix representations of a group `G` mapping onto every `Gal(L n / K)`
(e.g. `G = π₁(U)` via `resHom`, or `G = Gal(K̄/K)` via `resAbs`), the `n`-th trivial on the kernel of
`G → Gal(L n / K)`. -/
structure GalSys where
  L : ℕ → IntermediateField K (AlgebraicClosure K)
  mem : ∀ n, L n ∈ unramSet A K
  mono : ∀ n, L n ≤ L (n + 1)
  res : ∀ n, G →* (L n ≃ₐ[K] L n)
  res_surj : ∀ n, Function.Surjective (res n)
  res_compat : ∀ n g, (haveI := (mem n).2.1; resLE K (mono n) (res (n + 1) g)) = res n g
  ρ : ∀ n, G →* GL (Fin r) (T.Λ n)
  ker : ∀ n σ, res n σ = 1 → ρ n σ = 1
  compat : ∀ n σ, ((ρ n σ : GL (Fin r) (T.Λ n)) : Matrix (Fin r) (Fin r) (T.Λ n)) =
    ((ρ (n + 1) σ : GL (Fin r) (T.Λ (n + 1))) : Matrix (Fin r) (Fin r) (T.Λ (n + 1))).map (T.t n)

namespace GalSys

variable {A K T r G} (S : GalSys A K T r G)

/-- The descended level-`n` representation of `Gal(L n / K)`. -/
noncomputable def descend (n : ℕ) : (S.L n ≃ₐ[K] S.L n) →* GL (Fin r) (T.Λ n) :=
  (S.res n).liftOfRightInverse (Function.surjInv (S.res_surj n)) (Function.rightInverse_surjInv _)
    ⟨S.ρ n, fun σ hσ => MonoidHom.mem_ker.mpr (S.ker n σ (MonoidHom.mem_ker.mp hσ))⟩

theorem descend_res (n : ℕ) (σ : G) : S.descend n (S.res n σ) = S.ρ n σ :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ σ

end GalSys

end Sys

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_Pts =====
section

/-!
# Points over `K̄`, the Galois action and the Tate representation (unit S4-JLine, part J3)

For an elliptic curve `W` over a domain `A` with fraction field `K`, the absolute Galois group `Gal(K̄/K)` acts on
`E(K̄)` (`ptRep`); `E[l^n](K̄) ≃ (ℤ/l^n)²` for `l` a unit in `A` (`hA`), so `RPLib.Tate` gives the `l`-adic
representation `tateK` and its levels `levelK n`. Kernel facts: `σ` fixing `K(E[N])` fixes `E[N](K̄)` (`ptRep_fix`),
`K(E[N]) ≤ K(E[N'])` for `N ∣ N'`. Comparison with the `GoodRed` model: `torsMap` along `K(E[N]) → K̄` intertwines
`torsRep (σ|_{K(E[N])})` with `ptRep σ` (`torsMap_torsRep`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

section Pts

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic]

/-- `E(K̄)`. -/
abbrev PtK : Type := (W.baseChange (AlgebraicClosure K)).toAffine.Point

/-- The Galois action on `E(K̄)`. -/
noncomputable def ptRep : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* AddMonoid.End (PtK K W) where
  toFun σ := Point.map (W' := W.toAffine) ((σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).restrictScalars A)
  map_one' := by
    ext P
    rcases P with _ | ⟨x, y, h⟩ <;> rfl
  map_mul' σ τ := by
    ext P
    rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem ptRep_some (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) {x y : AlgebraicClosure K}
    (h : (W.baseChange (AlgebraicClosure K)).toAffine.Nonsingular x y) :
    ∃ h', ptRep K W σ (Point.some x y h) = Point.some (σ x) (σ y) h' :=
  ⟨_, rfl⟩

theorem nsmul_eq_zero_of_dvd {M : Type} [AddCommGroup M] {N N' : ℕ} (hd : N ∣ N') {P : M} (hP : N • P = 0) :
    N' • P = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP).trans hd)

/-- `K(E[N]) ≤ K(E[N'])` for `N ∣ N'`. -/
theorem torsField_mono {N N' : ℕ} [NeZero N] [NeZero N'] (hd : N ∣ N') :
    GoodRed.torsField K W N ≤ GoodRed.torsField K W N' := by
  apply IntermediateField.adjoin.mono
  rintro z ⟨x, y, h, hP, hz⟩
  exact ⟨x, y, h, nsmul_eq_zero_of_dvd hd hP, hz⟩

variable {l : ℕ} [Fact l.Prime]

theorem isUnit_pow_cast {N : ℕ} (hN : IsUnit (N : A)) (n : ℕ) : IsUnit ((N ^ n : ℕ) : A) := by
  rw [Nat.cast_pow]
  exact hN.pow n

end Pts

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_Ind =====
section

/-!
# Signed induced matrices (unit S4-JLine, part J4: the `±P` bookkeeping of `W_(k,M)`)

`X` is a finite `Γ`-set with a free involution `ι` commuting with `Γ` (`X = P_M`, `ι = -`), `R` a set of
representatives of `X / ι` (`rep : R → X`) and `ε` with `ε² = 1` (`ε = (-1)^k`). The module
`{φ : X → Λ^d | φ(ι x) = ε φ(x)}` with `(σ φ)(x) = g σ (φ (σ⁻¹ x))` has the basis `e_(P,j)` (`P ∈ R`), and the matrix of `σ`
in it is the Kronecker product `sMat ε σ ⊗ g σ`, where `sMat ε σ Q P = 1` if `σ P = Q`, `ε` if `σ P = ι Q`, else `0`.
Main results: `indHom` (a homomorphism `Γ →* GL`), `trace_indMat`
(`tr = (#{P ∈ R | σ P = P} + ε #{P ∈ R | σ P = ι P}) tr (g σ)`), compatibility with ring maps (`map_indMat`).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

/-- A finite `Γ`-set with a free `Γ`-equivariant involution and a set of representatives of its orbits. -/
structure PmSystem (Γ X : Type) [Group Γ] [MulAction Γ X] where
  ι : X → X
  ι_ι : ∀ x, ι (ι x) = x
  ι_ne : ∀ x, ι x ≠ x
  smul_ι : ∀ (σ : Γ) (x : X), σ • ι x = ι (σ • x)
  R : Type
  fin : Fintype R
  dec : DecidableEq R
  rep : R → X
  cover : ∀ x, ∃ r, x = rep r ∨ x = ι (rep r)
  uniq : ∀ r r', rep r = rep r' ∨ rep r = ι (rep r') → r = r'

attribute [instance] PmSystem.fin PmSystem.dec

namespace PmSystem

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [DecidableEq X] (D : PmSystem Γ X)
  {Λ : Type} [CommRing Λ]

theorem ι_inj {x y : X} (h : D.ι x = D.ι y) : x = y := by
  rw [← D.ι_ι x, h, D.ι_ι]

/-- The signed permutation matrix of `σ`. -/
def sMat (ε : Λ) (σ : Γ) : Matrix D.R D.R Λ := fun Q P =>
  if σ • D.rep P = D.rep Q then 1 else if σ • D.rep P = D.ι (D.rep Q) then ε else 0

theorem sMat_apply (ε : Λ) (σ : Γ) (Q P : D.R) :
    D.sMat ε σ Q P =
      if σ • D.rep P = D.rep Q then 1 else if σ • D.rep P = D.ι (D.rep Q) then ε else 0 := rfl

/-- The entries of column `P` vanish away from the representative of `σ P`. -/
theorem sMat_eq_zero (ε : Λ) (σ : Γ) {P C : D.R} (h : σ • D.rep P = D.rep C ∨ σ • D.rep P = D.ι (D.rep C))
    {Q : D.R} (hQ : Q ≠ C) : D.sMat ε σ Q P = 0 := by
  rw [sMat_apply, if_neg, if_neg]
  · intro h'
    rcases h with h | h
    · exact hQ (D.uniq Q C (Or.inr (by rw [← D.ι_ι (D.rep Q), ← h', h])))
    · exact hQ (D.uniq Q C (Or.inl (D.ι_inj (h'.symm.trans h))))
  · intro h'
    rcases h with h | h
    · exact hQ (D.uniq Q C (Or.inl (h'.symm.trans h)))
    · exact hQ (D.uniq Q C (Or.inr (h'.symm.trans h)))

theorem sMat_one (ε : Λ) : D.sMat ε (1 : Γ) = 1 := by
  ext Q P
  rw [sMat_apply, one_smul, Matrix.one_apply]
  by_cases hPQ : P = Q
  · subst hPQ
    simp
  · rw [if_neg (fun h => hPQ (D.uniq _ _ (Or.inl h))), if_neg (fun h => hPQ (D.uniq _ _ (Or.inr h))),
      if_neg (Ne.symm hPQ)]

theorem sMat_mul (ε : Λ) (hε : ε * ε = 1) (σ τ : Γ) : D.sMat ε (σ * τ) = D.sMat ε σ * D.sMat ε τ := by
  ext Q P
  obtain ⟨C, hC⟩ := D.cover (τ • D.rep P)
  rw [Matrix.mul_apply, Finset.sum_eq_single C (fun C' _ hC' => by
      rw [D.sMat_eq_zero ε τ (P := P) (C := C) (by rcases hC with h | h <;> simp [h]) hC', mul_zero])
    (fun h => absurd (Finset.mem_univ C) h)]
  rw [D.sMat_apply ε (σ * τ), mul_smul]
  rcases hC with hC | hC
  · rw [hC, D.sMat_apply ε τ C P, if_pos hC, mul_one, D.sMat_apply]
  · have hne : ¬ τ • D.rep P = D.rep C := fun h => D.ι_ne (D.rep C) (hC.symm.trans h)
    rw [D.sMat_apply ε τ C P, if_neg hne, if_pos hC, hC, D.smul_ι, D.sMat_apply]
    set y := σ • D.rep C
    by_cases h1 : y = D.rep Q
    · have h2 : ¬ D.ι y = D.rep Q := fun h => D.ι_ne y (h.trans h1.symm)
      rw [if_pos h1, if_neg h2, if_pos (congrArg D.ι h1), one_mul]
    · by_cases h3 : y = D.ι (D.rep Q)
      · rw [if_neg h1, if_pos h3, if_pos (by rw [h3, D.ι_ι]), hε]
      · rw [if_neg h1, if_neg h3, zero_mul, if_neg (fun h => h3 (by rw [← h, D.ι_ι])),
          if_neg (fun h => h1 (D.ι_inj h))]

theorem map_sMat {Λ' : Type} [CommRing Λ'] (f : Λ →+* Λ') (ε : Λ) (σ : Γ) :
    (D.sMat ε σ).map f = D.sMat (f ε) σ := by
  ext Q P
  simp only [Matrix.map_apply, sMat_apply]
  split_ifs <;> simp

variable {d : ℕ}

/-- The induced (signed) matrix: `sMat ε σ ⊗ g σ`, indexed by `R × Fin d`. -/
def indMat (ε : Λ) (g : Γ → Matrix (Fin d) (Fin d) Λ) (σ : Γ) : Matrix (D.R × Fin d) (D.R × Fin d) Λ :=
  Matrix.kronecker (D.sMat ε σ) (g σ)

/-- The induced representation `Γ →* GL`. -/
def indHom (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ) : Γ →* GL (D.R × Fin d) Λ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => D.indMat ε (fun τ => (g τ : Matrix (Fin d) (Fin d) Λ)) σ
      map_one' := by
        simp only [indMat, map_one, Units.val_one, D.sMat_one]
        exact Matrix.one_kronecker_one
      map_mul' := fun σ τ => by
        simp only [indMat, map_mul, Units.val_mul, D.sMat_mul ε hε]
        exact Matrix.mul_kronecker_mul _ _ _ _ }

theorem indHom_apply (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ) (σ : Γ) :
    (D.indHom ε hε g σ : Matrix (D.R × Fin d) (D.R × Fin d) Λ) =
      Matrix.kronecker (D.sMat ε σ) (g σ : Matrix (Fin d) (Fin d) Λ) := rfl

/-- Compatibility with ring maps (levels of a coefficient tower). -/
theorem map_indHom {Λ' : Type} [CommRing Λ'] (f : Λ →+* Λ') (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ)
    (g' : Γ →* GL (Fin d) Λ') (hg : ∀ σ, (g' σ : Matrix (Fin d) (Fin d) Λ') = (g σ : Matrix _ _ Λ).map f)
    (hε' : f ε * f ε = 1) (σ : Γ) :
    (D.indHom ε hε g σ : Matrix (D.R × Fin d) (D.R × Fin d) Λ).map f =
      (D.indHom (f ε) hε' g' σ : Matrix (D.R × Fin d) (D.R × Fin d) Λ') := by
  rw [indHom_apply, indHom_apply, hg, ← D.map_sMat f]
  ext a b
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, map_mul]

/-! ## Reindexing to `Fin r` -/

/-- `r = #R · d`. -/
def rank (d : ℕ) : ℕ := Fintype.card (D.R × Fin d)

/-- The induced representation on `Fin r`. -/
noncomputable def indGL (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ) : Γ →* GL (Fin (D.rank d)) Λ :=
  (Units.map (Matrix.reindexAlgEquiv Λ Λ (Fintype.equivFin (D.R × Fin d))).toMonoidHom).comp (D.indHom ε hε g)

theorem indGL_apply (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ) (σ : Γ) :
    (D.indGL ε hε g σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ) =
      Matrix.reindex (Fintype.equivFin (D.R × Fin d)) (Fintype.equivFin (D.R × Fin d))
        (D.indHom ε hε g σ : Matrix (D.R × Fin d) (D.R × Fin d) Λ) := rfl

theorem map_indGL {Λ' : Type} [CommRing Λ'] (f : Λ →+* Λ') (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ)
    (g' : Γ →* GL (Fin d) Λ') (hg : ∀ σ, (g' σ : Matrix (Fin d) (Fin d) Λ') = (g σ : Matrix _ _ Λ).map f)
    (hε' : f ε * f ε = 1) (σ : Γ) :
    (D.indGL ε hε g σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ).map f =
      (D.indGL (f ε) hε' g' σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ') := by
  rw [indGL_apply, indGL_apply, ← D.map_indHom f ε hε g g' hg hε' σ]
  rfl

/-- If `σ` fixes `X` pointwise, its signed permutation matrix is `1`. -/
theorem sMat_eq_one_of_fix (ε : Λ) (σ : Γ) (hX : ∀ x : X, σ • x = x) : D.sMat ε σ = 1 := by
  have h : D.sMat ε σ = D.sMat ε (1 : Γ) := by
    ext Q P
    simp only [sMat_apply, hX, one_smul]
  rw [h, D.sMat_one]

/-- Kernel: if `σ` fixes `X` pointwise and `g σ = 1`, the induced matrix is `1`. -/
theorem indGL_eq_one (ε : Λ) (hε : ε * ε = 1) (g : Γ →* GL (Fin d) Λ) (σ : Γ) (hX : ∀ x : X, σ • x = x)
    (hg : g σ = 1) : D.indGL ε hε g σ = 1 := by
  apply Units.ext
  rw [Units.val_one, indGL_apply, indHom_apply, D.sMat_eq_one_of_fix ε σ hX, hg, Units.val_one]
  ext i j
  show Matrix.kroneckerMap (· * ·) (1 : Matrix D.R D.R Λ) (1 : Matrix (Fin d) (Fin d) Λ)
      ((Fintype.equivFin (D.R × Fin d)).symm i) ((Fintype.equivFin (D.R × Fin d)).symm j) =
    (1 : Matrix (Fin (Fintype.card (D.R × Fin d))) (Fin (Fintype.card (D.R × Fin d))) Λ) i j
  rw [Matrix.one_kronecker_one, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h, if_neg ((Fintype.equivFin (D.R × Fin d)).symm.injective.ne h)]

end PmSystem

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_W =====
section

/-!
# The induced level-`M` system `W_(k,M)` and its stalk traces (unit S4-JLine, part J5)

`P_M` = points of exact order `M` of `E(K̄)` (`PtM`), a finite `Gal(K̄/K)`-set with the free involution `P ↦ -P`
(`M ≥ 3`); `pmPtM` is the `±`-system (representatives from `PmSystem.ofInv`). The coefficient system is the
contragredient `Sym^(k-2)` of the Tate module, `gK n σ = Sym^(k-2) ((levelK n σ)⁻¹)ᵀ`, and
`W_(k,M)` (`Wsys`) is the `GalSys` with covers `K(E[M l^n])` and level-`n` matrices the signed induced
`indGL ((-1)^k) (gK n)`. Its geometric Frobenius traces (`geomTrace_Wsys`): for a Frobenius lift `σ`,
`tr(Frob_Q⁻¹ | W_(k,M)) = (n₊(σ) + (-1)^k n₋(σ)) · U_(k-2)(a_𝔭, q_𝔭)`, `n₊` (`n₋`) the number of `±`-classes of
`P_M` fixed (negated) by `σ`, `𝔭 = Q ∩ A`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical Matrix

attribute [local instance] GoodRed.torsField_normal

section OfInv

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [Finite X]

/-- A `±`-system from a free involution commuting with the action (representatives: the smaller of `x, ι x` in
a fixed enumeration). -/
noncomputable def PmSystem.ofInv (ι : X → X) (ι_ι : ∀ x, ι (ι x) = x) (ι_ne : ∀ x, ι x ≠ x)
    (smul_ι : ∀ (σ : Γ) (x : X), σ • ι x = ι (σ • x)) : PmSystem Γ X where
  ι := ι
  ι_ι := ι_ι
  ι_ne := ι_ne
  smul_ι := smul_ι
  R := {x : X // Finite.equivFin X x < Finite.equivFin X (ι x)}
  fin := Fintype.ofFinite _
  dec := Classical.decEq _
  rep := Subtype.val
  cover x := by
    rcases lt_or_gt_of_ne (fun h => ι_ne x ((Finite.equivFin X).injective h).symm) with h | h
    · exact ⟨⟨x, h⟩, Or.inl rfl⟩
    · refine ⟨⟨ι x, ?_⟩, Or.inr (ι_ι x).symm⟩
      show Finite.equivFin X (ι x) < Finite.equivFin X (ι (ι x))
      rw [ι_ι]
      exact h
  uniq r r' h := by
    rcases h with h | h
    · exact Subtype.ext h
    · exfalso
      have h1 : Finite.equivFin X r.1 < Finite.equivFin X (ι r.1) := r.2
      have h2 : Finite.equivFin X r'.1 < Finite.equivFin X (ι r'.1) := r'.2
      rw [h, ι_ι] at h1
      exact lt_asymm h1 h2

end OfInv

section PtM

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic]

/-- The points of exact order `M` of `E(K̄)`. -/
abbrev PtM (M : ℕ) : Type := {P : PtK K W // addOrderOf P = M}

theorem ptRep_inv_apply (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (P : PtK K W) :
    ptRep K W σ⁻¹ (ptRep K W σ P) = P := by
  show (ptRep K W σ⁻¹ * ptRep K W σ) P = P
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- `σ` as an additive automorphism of `E(K̄)`. -/
noncomputable def ptAut (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : PtK K W ≃+ PtK K W where
  toFun := ptRep K W σ
  invFun := ptRep K W σ⁻¹
  left_inv := ptRep_inv_apply K W σ
  right_inv P := by
    have h := ptRep_inv_apply K W σ⁻¹ P
    rwa [inv_inv] at h
  map_add' := map_add (ptRep K W σ)

theorem addOrderOf_ptRep (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (P : PtK K W) :
    addOrderOf (ptRep K W σ P) = addOrderOf P :=
  addOrderOf_injective (ptAut K W σ).toAddMonoidHom (ptAut K W σ).injective P

/-- The Galois action on `P_M`. -/
noncomputable instance ptMAction (M : ℕ) : MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (PtM K W M) where
  smul σ P := ⟨ptRep K W σ P.1, (addOrderOf_ptRep K W σ P.1).trans P.2⟩
  one_smul P := Subtype.ext (by
    show ptRep K W 1 P.1 = P.1
    rw [map_one]
    rfl)
  mul_smul σ τ P := Subtype.ext (by
    show ptRep K W (σ * τ) P.1 = ptRep K W σ (ptRep K W τ P.1)
    rw [map_mul]
    rfl)

theorem smul_PtM_val {M : ℕ} (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (P : PtM K W M) :
    (σ • P).1 = ptRep K W σ P.1 := rfl

theorem nsmul_PtM {M : ℕ} (P : PtM K W M) : M • P.1 = 0 := by
  have h := addOrderOf_nsmul_eq_zero P.1
  rwa [P.2] at h

end PtM

section Contra

variable {R : Type} [CommRing R]

/-- The contragredient `g ↦ (g⁻¹)ᵀ` on `GL₂`. -/
noncomputable def contra : GL (Fin 2) R →* GL (Fin 2) R where
  toFun g := ⟨((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ, (g : Matrix (Fin 2) (Fin 2) R)ᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := Units.ext (by
    show (((1 : GL (Fin 2) R)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ = 1
    rw [inv_one, Units.val_one, Matrix.transpose_one])
  map_mul' g h := Units.ext (by
    show (((g * h)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ =
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ * ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem contra_val (g : GL (Fin 2) R) :
    ((contra g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ :=
  rfl

theorem contra_map {S : Type} [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    ((contra (Units.map f.mapMatrix.toMonoidHom g) : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) =
      ((contra g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).map f := by
  ext i j
  rfl

theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : R) ^ k) * ((-1 : R) ^ k) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

end Contra

/-- `indGL` along a ring map, with the sign named on both sides. -/
theorem PmSystem.map_indGL_eq {Γ X : Type} [Group Γ] [MulAction Γ X] [DecidableEq X] (D : PmSystem Γ X)
    {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {d : ℕ} (f : Λ →+* Λ') (ε : Λ) (hε : ε * ε = 1) (ε' : Λ')
    (hε' : ε' * ε' = 1) (hf : f ε = ε') (g : Γ →* GL (Fin d) Λ) (g' : Γ →* GL (Fin d) Λ')
    (hg : ∀ σ, (g' σ : Matrix (Fin d) (Fin d) Λ') = (g σ : Matrix (Fin d) (Fin d) Λ).map f) (σ : Γ) :
    (D.indGL ε' hε' g' σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ') =
      (D.indGL ε hε g σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ).map f := by
  subst hf
  exact (D.map_indGL f ε hε g g' hg hε' σ).symm

section W

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K]
  (W : WeierstrassCurve A) [W.IsElliptic] {l : ℕ} [Fact l.Prime]

variable [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]

theorem isUnit_ML {M : ℕ} (hl : IsUnit (l : A)) (hM : IsUnit (M : A)) (n : ℕ) :
    IsUnit ((M * l ^ n : ℕ) : A) := by
  rw [Nat.cast_mul]
  exact hM.mul (isUnit_pow_cast hl n)

end W

end RamanujanPetersson.JLine


end

-- ===== S4.Def_RP_JLine_H2 =====
section

/-!
# The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)

* Signed permutation matrices are orthogonal (`sMat_inv_apply`); for `ε = 1` every row and every column of
  `sMat` sums to `1` (`sum_sMat_row`, `sum_sMat_col`), so an induced matrix with trivial coefficients fixes the
  all-ones vector from both sides (`indGL_mulVec_ones`, `indGL_vecMul_ones`).
* A `GalSys` gives at every level a matrix representation of `π₁(U)` (`GalSys.pi1Mat = descend n ∘ resHom`) and a
  `Representation` on `Λ_n^r` (`GalSys.pi1Rep`), the input of S4-CurveCoh.
* For `k = 2` (`Sym^0 = 1`: `gK_two`; `ε = (-1)^2 = 1`) the representation `W_(2,M)` fixes the all-ones vector
  (`W2_ones_fixed`): it is the permutation module `Λ_n[P_M/±]`. Its class `onesClass` in
  `H²_c(U ⊗ 𝔽̄_q, W_(2,M)) = (Λ_n[P_M/±])_{π₁^geo}` is an eigenvector of the geometric Frobenius with eigenvalue
  `q` (`geomFrobH2c_onesClass`, the Tate twist `(-1)`). The coordinate sum descends to a Frobenius-equivariant
  map `sumH2c : H²_c → Λ_n(-1)` (`sumH2c_geomFrob`) with `sumH2c onesClass = #(P_M/±)` (`sumH2c_onesClass`), so the
  class is nonzero as soon as `lⁿ ∤ #(P_M/±)` (`onesClass_ne_zero`), e.g. for every `n` with `#(P_M/±) < lⁿ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JLine

open RamanujanPetersson RamanujanPetersson.CurveCoh
open scoped Classical Matrix

attribute [local instance] GoodRed.torsField_normal

namespace PmSystem

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [DecidableEq X] (D : PmSystem Γ X) {Λ : Type} [CommRing Λ]

/-- Signed permutation matrices are orthogonal: `sMat ε σ⁻¹ = (sMat ε σ)ᵀ`. -/
theorem sMat_inv_apply (ε : Λ) (σ : Γ) (Q P : D.R) : D.sMat ε σ⁻¹ P Q = D.sMat ε σ Q P := by
  have h1 : σ⁻¹ • D.rep Q = D.rep P ↔ σ • D.rep P = D.rep Q := by
    rw [inv_smul_eq_iff, eq_comm]
  have h2 : σ⁻¹ • D.rep Q = D.ι (D.rep P) ↔ σ • D.rep P = D.ι (D.rep Q) := by
    rw [inv_smul_eq_iff, D.smul_ι]
    constructor
    · intro h
      rw [h, D.ι_ι]
    · intro h
      rw [h, D.ι_ι]
  rw [sMat_apply, sMat_apply]
  by_cases ha : σ • D.rep P = D.rep Q
  · rw [if_pos (h1.mpr ha), if_pos ha]
  · rw [if_neg (fun h => ha (h1.mp h)), if_neg ha]
    by_cases hb : σ • D.rep P = D.ι (D.rep Q)
    · rw [if_pos (h2.mpr hb), if_pos hb]
    · rw [if_neg (fun h => hb (h2.mp h)), if_neg hb]

/-- For `ε = 1` every column of the signed permutation matrix sums to `1`. -/
theorem sum_sMat_col (σ : Γ) (P : D.R) : ∑ Q, D.sMat (1 : Λ) σ Q P = 1 := by
  obtain ⟨C, hC⟩ := D.cover (σ • D.rep P)
  rw [Finset.sum_eq_single C (fun Q _ hQ => D.sMat_eq_zero (1 : Λ) σ hC hQ)
    (fun h => absurd (Finset.mem_univ C) h), sMat_apply]
  rcases hC with h | h
  · rw [if_pos h]
  · rw [if_neg (fun h' => D.ι_ne (D.rep C) (h.symm.trans h')), if_pos h]

/-- For `ε = 1` every row of the signed permutation matrix sums to `1`. -/
theorem sum_sMat_row (σ : Γ) (Q : D.R) : ∑ P, D.sMat (1 : Λ) σ Q P = 1 := by
  rw [Finset.sum_congr rfl fun P _ => (D.sMat_inv_apply (1 : Λ) σ Q P).symm]
  exact D.sum_sMat_col σ⁻¹ Q

variable {d : ℕ}

theorem sum_kronecker_one_row (σ : Γ) (x : D.R × Fin d) :
    ∑ y, Matrix.kronecker (D.sMat (1 : Λ) σ) (1 : Matrix (Fin d) (Fin d) Λ) x y = 1 := by
  have h : ∀ y : D.R × Fin d, Matrix.kronecker (D.sMat (1 : Λ) σ) (1 : Matrix (Fin d) (Fin d) Λ) x y =
      D.sMat (1 : Λ) σ x.1 y.1 * (if x.2 = y.2 then 1 else 0) := fun y => rfl
  rw [Finset.sum_congr rfl fun y _ => h y, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact D.sum_sMat_row σ x.1

theorem sum_kronecker_one_col (σ : Γ) (y : D.R × Fin d) :
    ∑ x, Matrix.kronecker (D.sMat (1 : Λ) σ) (1 : Matrix (Fin d) (Fin d) Λ) x y = 1 := by
  have h : ∀ x : D.R × Fin d, Matrix.kronecker (D.sMat (1 : Λ) σ) (1 : Matrix (Fin d) (Fin d) Λ) x y =
      D.sMat (1 : Λ) σ x.1 y.1 * (if x.2 = y.2 then 1 else 0) := fun x => rfl
  rw [Finset.sum_congr rfl fun x _ => h x, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact D.sum_sMat_col σ y.1

/-- With `ε = 1` and trivial coefficients the induced matrix fixes the all-ones vector. -/
theorem indGL_mulVec_ones (ε : Λ) (hε : ε * ε = 1) (hε1 : ε = 1) (g : Γ →* GL (Fin d) Λ) (σ : Γ)
    (hg : g σ = 1) :
    (D.indGL ε hε g σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  subst hε1
  funext i
  rw [indGL_apply, indHom_apply, hg, Units.val_one]
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.reindex_apply]
  exact (Equiv.sum_comp (Fintype.equivFin (D.R × Fin d)).symm (fun y => Matrix.kronecker (D.sMat (1 : Λ) σ)
    (1 : Matrix (Fin d) (Fin d) Λ) ((Fintype.equivFin (D.R × Fin d)).symm i) y)).trans
    (D.sum_kronecker_one_row σ _)

/-- With `ε = 1` and trivial coefficients the all-ones covector is fixed (column sums `1`). -/
theorem indGL_vecMul_ones (ε : Λ) (hε : ε * ε = 1) (hε1 : ε = 1) (g : Γ →* GL (Fin d) Λ) (σ : Γ)
    (hg : g σ = 1) :
    (fun _ => (1 : Λ)) ᵥ* (D.indGL ε hε g σ : Matrix (Fin (D.rank d)) (Fin (D.rank d)) Λ) = fun _ => 1 := by
  subst hε1
  funext j
  rw [indGL_apply, indHom_apply, hg, Units.val_one]
  simp only [Matrix.vecMul, dotProduct, one_mul, Matrix.reindex_apply]
  exact (Equiv.sum_comp (Fintype.equivFin (D.R × Fin d)).symm (fun x => Matrix.kronecker (D.sMat (1 : Λ) σ)
    (1 : Matrix (Fin d) (Fin d) Λ) x ((Fintype.equivFin (D.R × Fin d)).symm j))).trans
    (D.sum_kronecker_one_col σ _)

theorem rank_one : D.rank 1 = Fintype.card D.R := by
  rw [rank, Fintype.card_prod, Fintype.card_fin, mul_one]

end PmSystem

section Pi1Rep

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {O : Type} [CommRing O] {T : CoeffTower O} {r : ℕ}
  {G : Type} [Group G]

namespace GalSys

variable (S : GalSys A K T r G)

/-- The level-`n` matrix representation of `π₁(U)`: `π₁(U) → Gal(L n / K) → GL_r(Λ n)`. -/
noncomputable def pi1Mat (n : ℕ) : Pi1 A K →* GL (Fin r) (T.Λ n) :=
  (S.descend n).comp (resHom A K (S.mem n))

theorem exists_pi1Mat_eq (n : ℕ) (g : Pi1 A K) :
    ∃ σ : G, S.res n σ = resHom A K (S.mem n) g ∧ S.pi1Mat n g = S.ρ n σ := by
  obtain ⟨σ, hσ⟩ := S.res_surj n (resHom A K (S.mem n) g)
  exact ⟨σ, hσ, by rw [pi1Mat, MonoidHom.comp_apply, ← hσ, descend_res]⟩

end GalSys

end Pi1Rep

/-- The coordinate sum `Λ^r → Λ`. -/
noncomputable def coordSum (Λ : Type) [CommRing Λ] (r : ℕ) : (Fin r → Λ) →ₗ[Λ] Λ where
  toFun v := (fun _ => (1 : Λ)) ⬝ᵥ v
  map_add' v w := dotProduct_add _ _ _
  map_smul' c v := by
    rw [dotProduct_smul]
    rfl

theorem coordSum_apply (Λ : Type) [CommRing Λ] (r : ℕ) (v : Fin r → Λ) :
    coordSum Λ r v = (fun _ => (1 : Λ)) ⬝ᵥ v := rfl

section W2

end W2

end RamanujanPetersson.JLine


end


