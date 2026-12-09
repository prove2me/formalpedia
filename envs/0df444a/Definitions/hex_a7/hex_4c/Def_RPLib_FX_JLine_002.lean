-- Prove2me | Definitions.hex_a7.hex_4c.Def_RPLib_FX_JLine_002
-- name    : RPLib_FX_JLine_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:25:55.41468+00:00
-- url     : https://prove2.me/theorems/a74ce467-6143-56eb-bf9f-cd0f14e0dcc1
-- title:
--   The j-line systems W_(k,M) and the k = 2 class in H^2_c, library file 002
-- statement:
--   File 002 of the library for the j-line systems $W_{(k,M)}$ and the $k = 2$ class in $H^2_c$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
--   * `S2.SymTrace`: Symmetric powers of a rank-2 operator: traces `U_n(t, d)` and eigenvalues
--   * `S2.TateModule_A`: S2-TateModule part A1: the `l`-adic Tate module of an abelian group (pure algebra)
--   * `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
--   * `S4.Def_RP_JLine_H2`: The `k = 2` class in `H²_c(U ⊗ 𝔽̄_q, W_(2,M))` (unit S4-JLine, part J7)
--
--   **Formalization note.** One file of a library formalizing, on the $j$-line $U_j = \operatorname{Spec} \mathbb{F}_p[j, 1/(j(j-1728))]$ with the elliptic curve $E_j$ of $j$-invariant $j$, the Galois systems $W_{(k,M)}$ (the level-$M$ points of exact order $M$ modulo $\pm$, signed induced representations with coefficients $\operatorname{Sym}^{k-2}$ of the dual Tate module, as compatible families of representations over $\mathbb{Z}/\ell^n$ factoring through the division fields $K(E_j[M\ell^n])$) and the all-ones class in $H^2_c(U_j \otimes \overline{\mathbb{F}}_p, W_{(2,M)})$ (coinvariants of the geometric fundamental group). It builds on `RPLib_F2_*` and the other published `RPLib_FX_*` files it imports. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Formes modulaires et représentations l-adiques, Sém. Bourbaki 355 (1969); P. Deligne, La conjecture de Weil I, Publ. Math. IHÉS 43 (1974); J. H. Silverman, The Arithmetic of Elliptic Curves, Chapters III and VII (torsion points, Tate modules, good reduction)

import Mathlib
import Definitions.hex_6a.hex_a2.Def_RPLib_FX_JLine_001

/-!
# The j-line family W_(k,M) and the k = 2 class in H^2_c, library file 002

Declarations of the formalization of the lisse systems W_(k,M) on the j-line
U_j = Spec F_p[j, 1/(j(j-1728))] (the elliptic curve E_j, its torsion and Tate module, the level-M
points modulo ±, signed induced representations, Galois systems over Z/l^n) and of the all-ones
class in H^2_c(U_j ⊗ F̄_p, W_(2,M)), re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_* and the other published RPLib_FX_* files it imports.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S2.Torsion`: Prime-to-`p` torsion of an elliptic curve (unit S2-Torsion)
* `S2.SymTrace`: Symmetric powers of a rank-2 operator: traces `U_n(t, d)` and eigenvalues
* `S2.TateModule_A`: S2-TateModule part A1: the `l`-adic Tate module of an abelian group (pure algebra)
* `S4.Def_RP_JLine_Sys`: From `π₁` matrix representations to lisse systems (unit S4-JLine, part J2)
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

/-- Kummer law for `A + A` (with `A - A = O`). -/
lemma kummer_double (A : W.toAffine.Point) :
    ∃ c : F, sym (xP (A + A)) (1, 0) = c • kB W (xP A) (xP A) := by
  rcases A with _ | ⟨x, y, h⟩
  · refine ⟨1, ?_⟩
    rw [← Point.zero_def, zero_add, xP_zero]
    simp only [sym, kB, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · rw [xP_some, kB_affine, S1_self]
    by_cases hy : yψ W x y = 0
    · have hy' : y = W.toAffine.negY x y := yψ_eq_zero_iff.mp hy
      rw [Point.add_self_of_Y_eq hy', xP_zero]
      have hf : fx W x = 0 := by rw [← yψ_sq h.1, hy]; ring
      have hQ := Q1_self_ne_zero_of_two_torsion h hy
      refine ⟨(Q1 W x x)⁻¹, ?_⟩
      simp only [sym, hf, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by field_simp⟩
    · obtain ⟨x₃, y₃, h₃, hA, hx₃⟩ := double_some h hy
      rw [hA, xP_some]
      refine ⟨(yψ W x y ^ 2)⁻¹, ?_⟩
      have hf : fx W x = yψ W x y ^ 2 := (yψ_sq h.1).symm
      simp only [sym, hf, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨by ring, by field_simp <;> ring_nf, ?_⟩
      rw [← hx₃]; field_simp

/-- **Kummer law.** For all points `A, B`, the pair `{x(A+B), x(A-B)}` is determined (projectively)
by `x(A)` and `x(B)` through the biquadratic forms `kB`. -/
theorem kummer (A B : W.toAffine.Point) :
    ∃ c : F, sym (xP (A + B)) (xP (A - B)) = c • kB W (xP A) (xP B) := by
  rcases A with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Point.zero_def, zero_add, zero_sub, xP_neg, xP_zero]
    refine ⟨1, ?_⟩
    simp only [sym, kB, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  rcases B with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero, sub_zero, xP_zero]
    refine ⟨1, ?_⟩
    simp only [sym, kB, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  by_cases hx : x₁ = x₂
  · subst hx
    rcases Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | rfl
    · rw [sub_self, xP_zero]
      exact kummer_double _
    · have hneg : Point.some x₁ (W.toAffine.negY x₁ y₂) h₁ = -Point.some x₁ y₂ h₂ := rfl
      rw [hneg, neg_add_cancel, show -Point.some x₁ y₂ h₂ - Point.some x₁ y₂ h₂ =
        -(Point.some x₁ y₂ h₂ + Point.some x₁ y₂ h₂) by abel, xP_neg, xP_zero, sym_comm, xP_neg]
      exact kummer_double _
  · obtain ⟨x₃, y₃, h₃, x₄, y₄, h₄, hadd, hsub, hS, hQ, -⟩ := add_sub_of_X_ne h₁ h₂ hx
    rw [hadd, hsub, xP_some, xP_some, xP_some, xP_some, kB_affine]
    have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    refine ⟨((x₁ - x₂) ^ 2)⁻¹, ?_⟩
    simp only [sym, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by field_simp, ?_, ?_⟩
    · rw [← hS]; field_simp <;> ring_nf
    · rw [← hQ]; field_simp

end Kummer

/-! ## Part B: the generic multiplication formula (O2) -/

section Mult

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- Sum, product and difference relations, packaged with the existence of the two points. -/
lemma rel_of_X_ne {x₁ y₁ x₂ y₂ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ a b : F, HasX (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) a ∧
      HasX (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) b ∧
      (a + b) * (x₁ - x₂) ^ 2 = S1 W x₁ x₂ ∧ a * b * (x₁ - x₂) ^ 2 = Q1 W x₁ x₂ ∧
      (a - b) * (x₁ - x₂) ^ 2 = -(yψ W x₁ y₁ * yψ W x₂ y₂) := by
  obtain ⟨x₃, y₃, h₃, x₄, y₄, h₄, hadd, hsub, hS, hQ, hD⟩ := add_sub_of_X_ne h₁ h₂ hx
  exact ⟨x₃, x₄, ⟨y₃, h₃, hadd⟩, ⟨y₄, h₄, hsub⟩, hS, hQ, hD⟩

lemma odd_step {x y : F} {h : W.toAffine.Nonsingular x y}
    (hw : ∀ n : ℤ, n ≠ 0 → wv W x y n ≠ 0) (j : ℤ) (hj : 2 ≤ j)
    {Qa Qb Qc Qd : W.toAffine.Point}
    (h1 : Qb + Point.some x y h = Qc) (h2 : Qb - Point.some x y h = Qa)
    (h3 : Qc + Point.some x y h = Qd) (h4 : Qc - Point.some x y h = Qb)
    (h5 : Qc - Qb = Point.some x y h)
    (ha : HasX Qa (xs W x y (j - 1))) (hb : HasX Qb (xs W x y j))
    (hc : HasX Qc (xs W x y (j + 1))) (hd : HasX Qd (xs W x y (j + 2))) :
    HasX (Qc + Qb) (xs W x y (2 * j + 1)) := by
  obtain ⟨yb, hyb, rfl⟩ := hb
  obtain ⟨yc, hyc, rfl⟩ := hc
  have ha0 : wv W x y (j - 1) ≠ 0 := hw _ (by omega)
  have hb0 : wv W x y j ≠ 0 := hw _ (by omega)
  have hc0 : wv W x y (j + 1) ≠ 0 := hw _ (by omega)
  have hd0 : wv W x y (j + 2) ≠ 0 := hw _ (by omega)
  have hε : yψ W x y ≠ 0 := by rw [← wv_two]; exact hw 2 (by norm_num)
  have A : (xs W x y j - x) * wv W x y j ^ 2 = -(wv W x y (j + 1) * wv W x y (j - 1)) := by
    linear_combination xs_rel x y j hb0
  have B : (xs W x y (j + 1) - x) * wv W x y (j + 1) ^ 2 = -(wv W x y (j + 2) * wv W x y j) := by
    have := xs_rel x y (j + 1) hc0
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at this
    linear_combination this
  have Eo := odd_alg x y j hb0 hc0
  have E1 := even_alg x y (j + 1) (by rw [show j + 1 - 1 = j by ring]; exact hb0)
    (by rw [show j + 1 + 1 = j + 2 by ring]; exact hd0)
  rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring] at E1
  have E2 := even_alg x y j ha0 hc0
  have hNw : wv W x y (2 * j + 1) ≠ 0 := hw _ (by omega)
  have huw : xs W x y j ≠ xs W x y (j + 1) := by
    intro e; apply hNw; rw [Eo, e, sub_self, mul_zero]
  have hux : xs W x y j ≠ x := by
    intro e; rw [e, sub_self, zero_mul] at A
    exact mul_ne_zero hc0 ha0 (neg_eq_zero.mp A.symm)
  have hwx : xs W x y (j + 1) ≠ x := by
    intro e; rw [e, sub_self, zero_mul] at B
    exact mul_ne_zero hd0 hb0 (neg_eq_zero.mp B.symm)
  -- DIFF on (Qb, P)
  obtain ⟨a1, b1, hA1, hB1, -, -, D1⟩ := rel_of_X_ne hyb h hux
  rw [h1] at hA1; rw [h2] at hB1
  have e1 : a1 = xs W x y (j + 1) := HasX_unique hA1 ⟨yc, hyc, rfl⟩
  have e1' : b1 = xs W x y (j - 1) := HasX_unique hB1 ha
  rw [e1, e1'] at D1
  -- DIFF on (Qc, P)
  obtain ⟨a2, b2, hA2, hB2, -, -, D2⟩ := rel_of_X_ne hyc h hwx
  rw [h3] at hA2; rw [h4] at hB2
  have e2 : a2 = xs W x y (j + 2) := HasX_unique hA2 hd
  have e2' : b2 = xs W x y j := HasX_unique hB2 ⟨yb, hyb, rfl⟩
  rw [e2, e2'] at D2
  -- DIFF on (Qc, Qb)
  obtain ⟨s, b3, hA3, hB3, -, -, D3⟩ := rel_of_X_ne hyc hyb (Ne.symm huw)
  rw [h5] at hB3
  have e3 : b3 = x := HasX_unique hB3 ⟨y, h, rfl⟩
  rw [e3] at D3
  obtain ⟨ys, hys, hs⟩ := hA3
  refine HasX_of_eq hs ?_
  -- algebra
  set t := xs W x y (j - 1)
  set u := xs W x y j
  set w' := xs W x y (j + 1)
  set z := xs W x y (j + 2)
  set η := yψ W u yb
  set η' := yψ W w' yc
  set ε := yψ W x y
  have hηε : η * ε = (t - w') * (u - x) ^ 2 := by linear_combination D1
  have hη'ε : η' * ε = (u - z) * (w' - x) ^ 2 := by linear_combination D2
  have hprod : wv W x y (2 * (j + 1)) * wv W x y (2 * j) =
      wv W x y j ^ 4 * wv W x y (j + 1) ^ 4 * η * η' := by
    have key : wv W x y (2 * (j + 1)) * wv W x y (2 * j) * ε ^ 2 =
        wv W x y j ^ 4 * wv W x y (j + 1) ^ 4 * η * η' * ε ^ 2 := by
      calc wv W x y (2 * (j + 1)) * wv W x y (2 * j) * ε ^ 2
          = (wv W x y (2 * (j + 1)) * ε) * (wv W x y (2 * j) * ε) := by ring
        _ = (wv W x y j ^ 2 * wv W x y (j + 2) ^ 2 * (u - z)) *
              (wv W x y (j - 1) ^ 2 * wv W x y (j + 1) ^ 2 * (t - w')) := by rw [E1, E2]
        _ = (t - w') * (u - z) * ((u - x) * wv W x y j ^ 2) ^ 2 *
              ((w' - x) * wv W x y (j + 1) ^ 2) ^ 2 := by rw [A, B]; ring
        _ = wv W x y j ^ 4 * wv W x y (j + 1) ^ 4 * ((t - w') * (u - x) ^ 2) *
              ((u - z) * (w' - x) ^ 2) := by ring
        _ = wv W x y j ^ 4 * wv W x y (j + 1) ^ 4 * (η * ε) * (η' * ε) := by rw [hηε, hη'ε]
        _ = _ := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hε) key
  apply xs_eq_of hNw
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, show 2 * j + 1 - 1 = 2 * j by ring, hprod, Eo]
  linear_combination wv W x y j ^ 4 * wv W x y (j + 1) ^ 4 * D3

lemma even_step {x y : F} {h : W.toAffine.Nonsingular x y}
    (hw : ∀ n : ℤ, n ≠ 0 → wv W x y n ≠ 0) (j : ℤ) (hj : 2 ≤ j)
    {Qa Qb Qc : W.toAffine.Point}
    (h1 : Qb + Point.some x y h = Qc) (h2 : Qb - Point.some x y h = Qa)
    (ha : HasX Qa (xs W x y (j - 1))) (hb : HasX Qb (xs W x y j))
    (hc : HasX Qc (xs W x y (j + 1))) :
    HasX (Qb + Qb) (xs W x y (2 * j)) := by
  obtain ⟨yb, hyb, rfl⟩ := hb
  have ha0 : wv W x y (j - 1) ≠ 0 := hw _ (by omega)
  have hb0 : wv W x y j ≠ 0 := hw _ (by omega)
  have hc0 : wv W x y (j + 1) ≠ 0 := hw _ (by omega)
  have hε : yψ W x y ≠ 0 := by rw [← wv_two]; exact hw 2 (by norm_num)
  have A : (xs W x y j - x) * wv W x y j ^ 2 = -(wv W x y (j + 1) * wv W x y (j - 1)) := by
    linear_combination xs_rel x y j hb0
  have Eo := odd_alg x y j hb0 hc0
  have Eo' := odd_alg x y (j - 1) ha0 (by rw [show j - 1 + 1 = j by ring]; exact hb0)
  rw [show j - 1 + 1 = j by ring, show 2 * (j - 1) + 1 = 2 * j - 1 by ring] at Eo'
  have Ee := even_alg x y j ha0 hc0
  have h2j : wv W x y (2 * j) ≠ 0 := hw _ (by omega)
  have hux : xs W x y j ≠ x := by
    intro e; rw [e, sub_self, zero_mul] at A
    exact mul_ne_zero hc0 ha0 (neg_eq_zero.mp A.symm)
  have htw : xs W x y (j - 1) - xs W x y (j + 1) ≠ 0 := by
    intro e; apply mul_ne_zero h2j hε; rw [Ee, e, mul_zero]
  obtain ⟨a1, b1, hA1, hB1, SUM, PROD, D1⟩ := rel_of_X_ne hyb h hux
  rw [h1] at hA1; rw [h2] at hB1
  have e1 : a1 = xs W x y (j + 1) := HasX_unique hA1 hc
  have e1' : b1 = xs W x y (j - 1) := HasX_unique hB1 ha
  rw [e1, e1'] at D1 SUM PROD
  set t := xs W x y (j - 1)
  set u := xs W x y j
  set w' := xs W x y (j + 1)
  set η := yψ W u yb
  set ε := yψ W x y
  have hηε : η * ε = (t - w') * (u - x) ^ 2 := by linear_combination D1
  have hη : η ≠ 0 := by
    intro e; rw [e, zero_mul] at hηε
    exact mul_ne_zero htw (pow_ne_zero 2 (sub_ne_zero.mpr hux)) hηε.symm
  obtain ⟨s, ys, hys, hD, hsx⟩ := double_some hyb hη
  refine HasX_of_eq hD ?_
  have hη2 : η ^ 2 = fx W u := yψ_sq hyb.1
  have hQ : Q1 W u u = x * fx W u - (u - w') * (t - u) * (u - x) ^ 2 := by
    simp only [Q1, S1, fx] at SUM PROD ⊢
    linear_combination u * SUM - PROD
  have hs2 : (x - s) * η ^ 2 = (u - w') * (t - u) * (u - x) ^ 2 := by
    linear_combination x * hη2 - hsx - hQ
  have hK : wv W x y (2 * j + 1) * wv W x y (2 * j - 1) * η ^ 2 =
      wv W x y (2 * j) ^ 2 * ((u - w') * (t - u) * (u - x) ^ 2) := by
    have key : wv W x y (2 * j + 1) * wv W x y (2 * j - 1) * η ^ 2 * ε ^ 2 =
        wv W x y (2 * j) ^ 2 * ((u - w') * (t - u) * (u - x) ^ 2) * ε ^ 2 := by
      calc wv W x y (2 * j + 1) * wv W x y (2 * j - 1) * η ^ 2 * ε ^ 2
          = (wv W x y j ^ 2 * wv W x y (j + 1) ^ 2 * (u - w')) *
              (wv W x y (j - 1) ^ 2 * wv W x y j ^ 2 * (t - u)) * (η * ε) ^ 2 := by
            rw [Eo, Eo']; ring
        _ = wv W x y (j - 1) ^ 2 * wv W x y (j + 1) ^ 2 * (t - w') ^ 2 * (u - w') * (t - u) *
              (u - x) ^ 2 * ((u - x) * wv W x y j ^ 2) ^ 2 := by rw [hηε]; ring
        _ = (wv W x y (j - 1) ^ 2 * wv W x y (j + 1) ^ 2 * (t - w')) ^ 2 *
              ((u - w') * (t - u) * (u - x) ^ 2) := by rw [A]; ring
        _ = (wv W x y (2 * j) * ε) ^ 2 * ((u - w') * (t - u) * (u - x) ^ 2) := by rw [Ee]
        _ = _ := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hε) key
  apply xs_eq_of h2j
  apply mul_right_cancel₀ (pow_ne_zero 2 hη)
  linear_combination hK - wv W x y (2 * j) ^ 2 * hs2

/-- **Generic multiplication formula (O2).** If no `ψₙ` vanishes at `P = (x, y)`, then
`x(nP) = x - ψ_{n+1} ψ_{n-1} / ψₙ²` for every `n ≥ 1`. -/
theorem mult_formula {x y : F} (h : W.toAffine.Nonsingular x y)
    (hw : ∀ n : ℤ, n ≠ 0 → wv W x y n ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    HasX (N • Point.some x y h) (xs W x y N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hε : yψ W x y ≠ 0 := by rw [← wv_two]; exact hw 2 (by norm_num)
  have hf : yψ W x y ^ 2 = fx W x := yψ_sq h.1
  have hxs1 : xs W x y 1 = x := by simp [xs, wv_zero]
  rcases (by omega : N = 1 ∨ N = 2 ∨ N = 3 ∨ 4 ≤ N) with rfl | rfl | rfl | hN4
  · rw [one_smul, Nat.cast_one, hxs1]; exact ⟨y, h, rfl⟩
  · obtain ⟨x₃, y₃, h₃, hA, hx₃⟩ := double_some h hε
    rw [Nat.cast_ofNat, two_nsmul, hA]
    refine HasX_of_eq rfl ?_
    apply xs_eq_of (hw 2 (by norm_num))
    rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, wv_three, wv_one,
      wv_two]
    simp only [Q1, fx] at hx₃ hf
    linear_combination hx₃ - x * hf
  · rw [Nat.cast_ofNat]
    have i2 := ih 2 (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat] at i2
    obtain ⟨y2, h2, e2⟩ := i2
    have R := xs_rel x y 2 (hw 2 (by norm_num))
    rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, wv_one, mul_one,
      wv_two, wv_three] at R
    have hx2 : xs W x y 2 ≠ x := by
      intro e
      have h3 := hw 3 (by norm_num)
      rw [wv_three] at h3
      apply h3; rw [R, e, sub_self, mul_zero]
    obtain ⟨a1, b1, hA1, hB1, SUM, -, -⟩ := rel_of_X_ne h2 h hx2
    rw [← e2] at hA1 hB1
    have e3 : (3 : ℕ) • Point.some x y h = 2 • Point.some x y h + Point.some x y h :=
      succ_nsmul _ 2
    have eP : 2 • Point.some x y h - Point.some x y h = Point.some x y h := by
      rw [two_nsmul, add_sub_cancel_right]
    rw [eP] at hB1
    have eb : b1 = x := HasX_unique hB1 ⟨y, h, rfl⟩
    rw [eb] at SUM
    rw [e3]
    obtain ⟨ya, hya, ha⟩ := hA1
    refine HasX_of_eq ha ?_
    apply xs_eq_of (hw 3 (by norm_num))
    rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num, wv_four, wv_two,
      wv_three]
    set x2 := xs W x y 2
    set ε := yψ W x y
    simp only [S1, fx] at SUM hf
    linear_combination (-(x - a1) * ((3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x +
      W.b₈) + ε ^ 2 * (x - x2)) + ε ^ 2 * (6 * x ^ 2 + W.b₂ * x + W.b₄)) * R + ε ^ 4 * SUM +
      ε ^ 2 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * hf + ε ^ 2 * x ^ 2 * W.b_relation
  · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' N
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      subst hk
      have iha := ih (m + 1) (by omega) (by omega)
      have ihb := ih (m + 2) (by omega) (by omega)
      have ihc := ih (m + 3) (by omega) (by omega)
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 2 - 1 by push_cast; ring] at iha
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring] at ihb
      rw [show ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 2 + 1 by push_cast; ring] at ihc
      have s1 : (m + 2) • Point.some x y h + Point.some x y h = (m + 3) • Point.some x y h :=
        (succ_nsmul _ (m + 2)).symm
      have s2 : (m + 1) • Point.some x y h + Point.some x y h = (m + 2) • Point.some x y h :=
        (succ_nsmul _ (m + 1)).symm
      have h2 : (m + 2) • Point.some x y h - Point.some x y h = (m + 1) • Point.some x y h := by
        rw [← s2]; abel
      rw [show ((2 * (m + 2) : ℕ) : ℤ) = 2 * ((m : ℤ) + 2) by push_cast; ring,
        show 2 * (m + 2) = (m + 2) + (m + 2) by ring, add_nsmul]
      exact even_step hw ((m : ℤ) + 2) (by omega) s1 h2 iha ihb ihc
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      subst hk
      have iha := ih (m + 1) (by omega) (by omega)
      have ihb := ih (m + 2) (by omega) (by omega)
      have ihc := ih (m + 3) (by omega) (by omega)
      have ihd := ih (m + 4) (by omega) (by omega)
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 2 - 1 by push_cast; ring] at iha
      rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring] at ihb
      rw [show ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 2 + 1 by push_cast; ring] at ihc
      rw [show ((m + 4 : ℕ) : ℤ) = (m : ℤ) + 2 + 2 by push_cast; ring] at ihd
      have s1 : (m + 2) • Point.some x y h + Point.some x y h = (m + 3) • Point.some x y h :=
        (succ_nsmul _ (m + 2)).symm
      have s2 : (m + 1) • Point.some x y h + Point.some x y h = (m + 2) • Point.some x y h :=
        (succ_nsmul _ (m + 1)).symm
      have s3 : (m + 3) • Point.some x y h + Point.some x y h = (m + 4) • Point.some x y h :=
        (succ_nsmul _ (m + 3)).symm
      have h2 : (m + 2) • Point.some x y h - Point.some x y h = (m + 1) • Point.some x y h := by
        rw [← s2]; abel
      have h4 : (m + 3) • Point.some x y h - Point.some x y h = (m + 2) • Point.some x y h := by
        rw [← s1]; abel
      have h5 : (m + 3) • Point.some x y h - (m + 2) • Point.some x y h = Point.some x y h := by
        rw [← s1]; abel
      rw [show ((2 * (m + 2) + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 2) + 1 by push_cast; ring,
        show 2 * (m + 2) + 1 = (m + 3) + (m + 2) by ring, add_nsmul]
      exact odd_step hw ((m : ℤ) + 2) (by omega) s1 h2 s3 h4 h5 iha ihb ihc ihd

end Mult

/-! ## Part C: universal Kummer identities via the generic point (O3) -/

section Universal

end Universal

section Generic

open WeierstrassCurve.Affine.CoordinateRing

lemma wv_generic_ne (n : ℤ) (hn : n ≠ 0) : wv Wk (θ (C X)) (θ X) n ≠ 0 := by
  intro h
  have h2 := wv_generic_sq n
  rw [h, zero_pow two_ne_zero] at h2
  have hne : Wu.ΨSq n ≠ 0 := Wu.ΨSq_ne_zero (by exact_mod_cast hn)
  exact hne (θC_inj (by simpa using h2.symm))

lemma nonsingular_generic : Wk.toAffine.Nonsingular (θ (C X)) (θ X) := by
  have h2 := wv_generic_ne 2 (by norm_num)
  rw [wv_two, yψ] at h2
  exact (nonsingular_iff' _ _).mpr ⟨equation_generic, Or.inr h2⟩

end Generic

/-! ## Part D: the Kummer identities over every ring (O3) and the local formula (O4) -/

section GenericKum

open WeierstrassCurve.Affine.CoordinateRing

lemma kumId_generic (n : ℕ) (hn : 2 ≤ n) : KumId Wu n := by
  classical
  have hns := nonsingular_generic
  have hw : ∀ j : ℤ, j ≠ 0 → wv Wk (θ (C X)) (θ X) j ≠ 0 := fun j hj => wv_generic_ne j hj
  have hF : ∀ j : ℤ, j ≠ 0 →
      θ (C (Wu.Φ j)) = xs Wk (θ (C X)) (θ X) j * wv Wk (θ (C X)) (θ X) j ^ 2 := by
    intro j hj
    rw [Φ_generic]
    have := xs_rel (θ (C X)) (θ X) j (hw j hj)
    linear_combination -this
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have c1 : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
  have c2 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have H0 := mult_formula hns hw (m + 2) (by omega)
  have H1 := mult_formula hns hw (m + 3) (by omega)
  have Hm := mult_formula hns hw (m + 1) (by omega)
  obtain ⟨b, hb, hnP⟩ := H0
  have Rn := xs_rel (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) (hw _ (by omega))
  rw [c1, c2] at Rn
  have hne : xs Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ≠ θ (C X) := by
    intro e
    rw [e, sub_self, mul_zero] at Rn
    exact mul_ne_zero (hw _ (by omega)) (hw _ (by omega)) Rn
  obtain ⟨a, c, Ha, Hc, SUM, PROD, -⟩ := rel_of_X_ne hb hns hne
  rw [← hnP, ← succ_nsmul] at Ha
  rw [← hnP, show m + 2 = (m + 1) + 1 from rfl, succ_nsmul, add_sub_cancel_right] at Hc
  have ea := HasX_unique Ha H1
  have ec := HasX_unique Hc Hm
  subst ea ec
  simp only [S1, Q1, map_b₂, map_b₄, map_b₆, map_b₈] at SUM PROD
  have hF1 := hF ((m + 3 : ℕ) : ℤ) (by omega)
  have hFm := hF ((m + 1 : ℕ) : ℤ) (by omega)
  have hF0 := hF ((m + 2 : ℕ) : ℤ) (by omega)
  refine ⟨?_, ?_⟩
  · apply θC_inj
    simp only [map_add, map_mul, map_pow, map_ofNat, θ_CC, ← wv_generic_sq, c1, c2]
    linear_combination
      wv Wk (θ (C X)) (θ X) ((m + 1 : ℕ) : ℤ) ^ 2 * hF1 +
      wv Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) ^ 2 * hFm +
      (xs Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) + xs Wk (θ (C X)) (θ X) ((m + 1 : ℕ) : ℤ)) *
        (wv Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) * wv Wk (θ (C X)) (θ X) ((m + 1 : ℕ) : ℤ) +
          wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2 *
            (θ (C X) - xs Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ))) * Rn +
      (wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) ^ 2 * SUM -
      (2 * θ (C X) * (θ (C (Wu.Φ ((m + 2 : ℕ) : ℤ))) + xs Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) *
          wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) +
        2 * θ (C X) ^ 2 * wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2 +
        algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) Wu.b₂ * θ (C X) * wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2 +
        algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) Wu.b₄ * wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) * hF0
  · rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    apply θC_inj
    simp only [map_add, map_mul, map_pow, map_ofNat, θ_CC, ← wv_generic_sq, c1, c2]
    linear_combination
      θ (C (Wu.Φ ((m + 1 : ℕ) : ℤ))) * hF1 +
      xs Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) * wv Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) ^ 2 * hFm +
      (xs Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) * xs Wk (θ (C X)) (θ X) ((m + 1 : ℕ) : ℤ)) *
        (wv Wk (θ (C X)) (θ X) ((m + 3 : ℕ) : ℤ) * wv Wk (θ (C X)) (θ X) ((m + 1 : ℕ) : ℤ) +
          wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2 *
            (θ (C X) - xs Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ))) * Rn +
      (wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) ^ 2 * PROD -
      (θ (C X) ^ 2 * (θ (C (Wu.Φ ((m + 2 : ℕ) : ℤ))) + xs Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) *
          wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) -
        algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) Wu.b₄ * θ (C X) * wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2 -
        algebraMap (MvPolynomial (Fin 5) ℤ) (FractionRing (WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine Wu))) Wu.b₆ * wv Wk (θ (C X)) (θ X) ((m + 2 : ℕ) : ℤ) ^ 2) * hF0

end GenericKum

section AnyRing

end AnyRing

section Local

end Local

/-! ## Part E: `#E[n] = n²` over a separably closed field (O5) -/

section Torsion

end Torsion

section Quadratic

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

lemma exists_y_sep [IsSepClosed F] (a : F) (hD : fx W a ≠ 0) : ∃ y, W.toAffine.Equation a y := by
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root (yq W a) (by rw [yq_degree]; norm_num)
    (yq_separable W a hD)
  exact ⟨y, equation_of_yq W hy⟩

end Quadratic

section Coprime

end Coprime

section GroupCount

end GroupCount

section SepClosed

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K] {W : WeierstrassCurve K}

lemma wr_ne_zero (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) : wr W n ≠ 0 := by
  intro h
  have := coeff_wr (W := W) n hn
  rw [h, coeff_zero] at this
  exact pow_ne_zero 2 hnK this.symm

end SepClosed

/-! ## Part F: `E[n] ≃+ (ℤ/n)²` (O6) -/

section GroupStructure

end GroupStructure

section TorsStructure

end TorsStructure

/-! ## Part G: torsion over a separable closure (O7) -/

section SepCoords

end SepCoords

section SepClosureK

end SepClosureK

end RPLib.Torsion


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

/-- A homogeneous polynomial of degree `n` in two variables is a combination of the
`x^k y^(n-k)`. -/
lemma eq_sum_mon {n : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous n) :
    p = ∑ k : Fin (n + 1), MvPolynomial.monomial (mon n k) (MvPolynomial.coeff (mon n k) p) := by
  ext d
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · have hd0 : d 0 < n + 1 := by
      have := hd
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
      omega
    have e : mon n (d 0) = d := (eq_mon_of_degree d hd).symm
    rw [Finset.sum_eq_single ⟨d 0, hd0⟩]
    · simp [e]
    · intro k _ hk
      rw [if_neg]
      intro h
      apply hk
      apply Fin.ext
      have := congrArg (fun m => m 0) h
      simpa using this
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hp.coeff_eq_zero hd]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro h
    apply hd
    rw [← h]
    exact degree_mon k.is_le

lemma symMat_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    symMat n (A * B) = symMat n A * symMat n B := by
  ext i j
  rw [symMat_apply_coeff, Matrix.mul_apply, subst_mul, AlgHom.comp_apply,
    eq_sum_mon (isHomogeneous_subst_smon B j.is_le), map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_one (MvPolynomial.coeff (mon n k) _), ← MvPolynomial.C_mul_monomial, map_mul, subst_C,
    MvPolynomial.coeff_C_mul, mul_comm]
  rfl

/-- `Sym^n` as a monoid homomorphism `M_2(R) →* M_{n+1}(R)`. -/
noncomputable def symHom (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun := symMat n
  map_one' := symMat_one n
  map_mul' := symMat_mul n

@[simp] lemma symHom_apply (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) : symHom n A = symMat n A := rfl

/-- `Sym^n` of a representation `G → GL_2(R)`. -/
noncomputable def symRep (n : ℕ) : GL (Fin 2) R →* GL (Fin (n + 1)) R :=
  Units.map (symHom n)

lemma symRep_val (n : ℕ) (g : GL (Fin 2) R) :
    ((symRep n g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = symMat n g := rfl

lemma coeff_deh {n : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous n) (i : Fin (n + 1)) :
    (deh p).coeff i = MvPolynomial.coeff (mon n i) p := by
  conv_lhs => rw [eq_sum_mon hp]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hm : ∀ k : Fin (n + 1), deh (MvPolynomial.monomial (mon n k) (MvPolynomial.coeff (mon n k) p))
      = Polynomial.C (MvPolynomial.coeff (mon n k) p) * Polynomial.X ^ (k : ℕ) := by
    intro k
    rw [← mul_one (MvPolynomial.coeff (mon n k) p), ← MvPolynomial.C_mul_monomial, mul_one]
    change deh (MvPolynomial.C _ * smon n k) = _
    rw [smon_eq, map_mul, map_mul, map_pow, map_pow]
    simp [deh]
  simp only [hm, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [if_neg]
    intro h
    exact hk (Fin.ext h).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Explicit formula: the `(i, j)` entry of `Sym^n A` is the coefficient of `X^i` in
`(A₀₀ X + A₁₀)^j (A₀₁ X + A₁₁)^(n-j)`. -/
lemma symMat_apply (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    symMat n A i j = ((Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 1 0)) ^ (j : ℕ) *
      (Polynomial.C (A 0 1) * Polynomial.X + Polynomial.C (A 1 1)) ^ (n - j)).coeff i := by
  rw [symMat_apply_coeff, ← coeff_deh (isHomogeneous_subst_smon A j.is_le), subst_smon, map_mul,
    map_pow, map_pow, subst_X, subst_X]
  simp [deh, Fin.sum_univ_two]

/-- Naturality of `Sym^n` in the ring. -/
lemma symMat_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    symMat n (A.map f) = (symMat n A).map f := by
  ext i j
  rw [Matrix.map_apply, symMat_apply, symMat_apply, ← Polynomial.coeff_map]
  simp [Polynomial.map_mul, Polynomial.map_pow]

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

end Tower

section Zl

end Zl

section Basis

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime]

variable (hA : ∀ n, Nonempty (tor A (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n)))
include hA

/-- Second basis vector of `T_l`. -/
def bQ : Tate A l := tateLift hA ((eOne hA).symm (0, 1) : A) ((eOne hA).symm (0, 1)).2

lemma inj_one (a b : ℕ) (h : a • (bP hA : ℕ → A) 1 + b • (bQ hA : ℕ → A) 1 = 0) :
    l ∣ a ∧ l ∣ b := by
  have h' : a • (eOne hA).symm (1, 0) + b • (eOne hA).symm (0, 1) = 0 :=
    Subtype.ext (by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]
      exact h)
  have h'' := congrArg (eOne hA) h'
  rw [map_zero, map_add, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply] at h''
  have h1 : (a : ZMod (l ^ 1)) = 0 := by
    have := congrArg Prod.fst h''
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, Prod.fst_zero] at this
    simpa using this
  have h2 : (b : ZMod (l ^ 1)) = 0 := by
    have := congrArg Prod.snd h''
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Prod.snd_zero] at this
    simpa using this
  have h1' := (ZMod.natCast_eq_zero_iff _ _).mp h1
  have h2' := (ZMod.natCast_eq_zero_iff _ _).mp h2
  rw [pow_one] at h1' h2'
  exact ⟨h1', h2'⟩

lemma inj_level (n : ℕ) (a b : ℕ)
    (h : a • (bP hA : ℕ → A) n + b • (bQ hA : ℕ → A) n = 0) : l ^ n ∣ a ∧ l ^ n ∣ b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have h1 : a • (bP hA : ℕ → A) 1 + b • (bQ hA : ℕ → A) 1 = 0 := by
      rw [← tate_pow (bP hA) n 1, ← tate_pow (bQ hA) n 1, smul_comm a, smul_comm b, ← smul_add,
        Nat.add_comm 1 n, h, smul_zero]
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := inj_one hA a b h1
    have h2 : a' • (bP hA : ℕ → A) n + b' • (bQ hA : ℕ → A) n = 0 := by
      rw [← tate_succ (bP hA) n, ← tate_succ (bQ hA) n, ← mul_smul, ← mul_smul, mul_comm a',
        mul_comm b']
      exact h
    obtain ⟨ha, hb⟩ := ih a' b' h2
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left l ha, mul_dvd_mul_left l hb⟩

/-- Level map `c ↦ c₀ • P_n + c₁ • Q_n`. -/
def levelMap (n : ℕ) : (Fin 2 → ZMod (l ^ n)) →ₗ[ZMod (l ^ n)] tor A (l ^ n) where
  toFun c := c 0 • red n (bP hA) + c 1 • red n (bQ hA)
  map_add' c d := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

lemma levelMap_apply (n : ℕ) (c : Fin 2 → ZMod (l ^ n)) :
    levelMap hA n c = c 0 • red n (bP hA) + c 1 • red n (bQ hA) := rfl

lemma levelMap_coe (n : ℕ) (c : Fin 2 → ZMod (l ^ n)) :
    ((levelMap hA n c : tor A (l ^ n)) : A) =
      (c 0).val • (bP hA : ℕ → A) n + (c 1).val • (bQ hA : ℕ → A) n := by
  rw [levelMap_apply, AddSubgroup.coe_add, zsmul_coe, zsmul_coe, red_coe, red_coe]

lemma levelMap_injective (n : ℕ) : Function.Injective (levelMap hA n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h : ((levelMap hA n c : tor A (l ^ n)) : A) = 0 := by rw [hc]; rfl
  rw [levelMap_coe] at h
  obtain ⟨h0, h1⟩ := inj_level hA n _ _ h
  funext i
  fin_cases i
  · show c 0 = 0
    rw [← ZMod.natCast_zmod_val (c 0), (ZMod.natCast_eq_zero_iff _ _).mpr h0]
  · show c 1 = 0
    rw [← ZMod.natCast_zmod_val (c 1), (ZMod.natCast_eq_zero_iff _ _).mpr h1]

lemma levelMap_bijective (n : ℕ) : Function.Bijective (levelMap hA n) := by
  obtain ⟨e⟩ := hA n
  haveI : Finite (tor A (l ^ n)) := Finite.of_equiv _ e.toEquiv.symm
  refine (levelMap_injective hA n).bijective_of_nat_card_le ?_
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  exact le_of_eq (by ring)

/-- `(ℤ/l^n)² ≃ A[l^n]` via the compatible basis. -/
def levelEquiv (n : ℕ) : (Fin 2 → ZMod (l ^ n)) ≃ₗ[ZMod (l ^ n)] tor A (l ^ n) :=
  LinearEquiv.ofBijective (levelMap hA n) (levelMap_bijective hA n)

/-- The level-`n` basis `(P_n, Q_n)` of `A[l^n]`. -/
def levelBasis (n : ℕ) : Module.Basis (Fin 2) (ZMod (l ^ n)) (tor A (l ^ n)) :=
  (Pi.basisFun (ZMod (l ^ n)) (Fin 2)).map (levelEquiv hA n)

/-- `c ↦ c₀ • P + c₁ • Q` on `T_l`. -/
def tateMap : (Fin 2 → ℤ_[l]) →ₗ[ℤ_[l]] Tate A l where
  toFun c := c 0 • bP hA + c 1 • bQ hA
  map_add' c d := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

lemma red_tateMap (n : ℕ) (c : Fin 2 → ℤ_[l]) :
    red n (tateMap hA c) = levelMap hA n (fun i => PadicInt.toZModPow n (c i)) := by
  show red n (c 0 • bP hA + c 1 • bQ hA) = _
  rw [map_add, red_smul, red_smul, levelMap_apply]

lemma tateMap_injective : Function.Injective (tateMap hA) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext i
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have h2 : levelMap hA n (fun i => PadicInt.toZModPow n (c i)) = levelMap hA n 0 := by
    rw [← red_tateMap, hc, map_zero, map_zero]
  have := congrFun (levelMap_injective hA n h2) i
  simpa using this

/-- Level-`n` coordinates of `f ∈ T_l`. -/
def coeffs (f : Tate A l) (n : ℕ) : Fin 2 → ZMod (l ^ n) := (levelEquiv hA n).symm (red n f)

lemma levelMap_coeffs (f : Tate A l) (n : ℕ) : levelMap hA n (coeffs hA f n) = red n f :=
  (levelEquiv hA n).apply_symm_apply (red n f)

lemma coeffs_compat (f : Tate A l) (n : ℕ) (i : Fin 2) :
    ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (coeffs hA f (n + 1) i) =
      coeffs hA f n i := by
  have hcast : ∀ d : ZMod (l ^ (n + 1)),
      (((ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) d).val : ℕ) : ZMod (l ^ n)) =
        ((d.val : ℕ) : ZMod (l ^ n)) := fun d => by
    rw [ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  have e1 : ((levelMap hA n (coeffs hA f n) : tor A (l ^ n)) : A) = (f : ℕ → A) n := by
    rw [levelMap_coeffs, red_coe]
  have e2 : ((levelMap hA (n + 1) (coeffs hA f (n + 1)) : tor A (l ^ (n + 1))) : A) =
      (f : ℕ → A) (n + 1) := by
    rw [levelMap_coeffs, red_coe]
  rw [levelMap_coe] at e2
  have key : levelMap hA n
      (fun i => ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (coeffs hA f (n + 1) i)) =
      levelMap hA n (coeffs hA f n) := Subtype.ext (by
    rw [e1, ← tate_succ f n, ← e2, levelMap_coe, smul_add, smul_comm l, smul_comm l, tate_succ,
      tate_succ]
    simp only [nsmul_eq_of_cast (tate_mem (bP hA) n) (hcast _),
      nsmul_eq_of_cast (tate_mem (bQ hA) n) (hcast _)])
  exact congrFun (levelMap_injective hA n key) i

/-- The coefficient sequence as a compatible sequence. -/
def coeffSeq (f : Tate A l) (i : Fin 2) : compatSeq l :=
  ⟨fun n => coeffs hA f n i, (mem_compatSeq l _).2 fun n => coeffs_compat hA f n i⟩

lemma tateMap_surjective : Function.Surjective (tateMap hA) := by
  intro f
  refine ⟨fun i => toZl l (coeffSeq hA f i), Tate.ext fun n => ?_⟩
  have h : red n (tateMap hA (fun i => toZl l (coeffSeq hA f i))) = red n f := by
    rw [red_tateMap, ← levelMap_coeffs hA f n]
    congr 1
    funext i
    exact toZModPow_toZl l n _
  exact congrArg Subtype.val h

/-- `(ℤ_l)² ≃ T_l`. -/
def tateEquiv : (Fin 2 → ℤ_[l]) ≃ₗ[ℤ_[l]] Tate A l :=
  LinearEquiv.ofBijective (tateMap hA) ⟨tateMap_injective hA, tateMap_surjective hA⟩

/-- **The `ℤ_l`-basis `(P, Q)` of `T_l(A)`.** -/
def tateBasis : Module.Basis (Fin 2) ℤ_[l] (Tate A l) :=
  (Pi.basisFun ℤ_[l] (Fin 2)).map (tateEquiv hA)

lemma tateBasis_zero : tateBasis hA 0 = bP hA := by
  simp [tateBasis, tateEquiv, tateMap]

lemma tateBasis_one : tateBasis hA 1 = bQ hA := by
  simp [tateBasis, tateEquiv, tateMap]

lemma levelBasis_zero (n : ℕ) : levelBasis hA n 0 = red n (bP hA) := by
  simp [levelBasis, levelEquiv, levelMap]

lemma levelBasis_one (n : ℕ) : levelBasis hA n 1 = red n (bQ hA) := by
  simp [levelBasis, levelEquiv, levelMap]

lemma levelBasis_apply (n : ℕ) (i : Fin 2) : levelBasis hA n i = red n (tateBasis hA i) := by
  fin_cases i
  · exact (levelBasis_zero hA n).trans (congrArg (red n) (tateBasis_zero hA).symm)
  · exact (levelBasis_one hA n).trans (congrArg (red n) (tateBasis_one hA).symm)

/-- Reduction of coordinates: `[f mod l^n]_{(P_n,Q_n)} = [f]_{(P,Q)} mod l^n`. -/
lemma levelBasis_repr_red (n : ℕ) (f : Tate A l) (i : Fin 2) :
    (levelBasis hA n).repr (red n f) i = PadicInt.toZModPow n ((tateBasis hA).repr f i) := by
  conv_lhs => rw [← (tateBasis hA).sum_repr f, map_sum]
  simp only [red_smul, ← levelBasis_apply]
  exact congrFun ((levelBasis hA n).repr_sum_self _) i

end Basis

section Endo

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime]

variable (hA : ∀ n, Nonempty (tor A (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n)))
include hA

/-- **Matrix compatibility**: the matrix of `u` on `A[l^n]` is that on `T_l` mod `l^n`. -/
lemma toMatrix_level (n : ℕ) (u : A →+ A) :
    LinearMap.toMatrix (levelBasis hA n) (levelBasis hA n) (torEnd l n u) =
      (LinearMap.toMatrix (tateBasis hA) (tateBasis hA) (tateEnd u)).map
        (PadicInt.toZModPow n) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, levelBasis_apply,
    ← red_tateEnd, levelBasis_repr_red]

end Endo

section Rep

variable {A : Type*} [AddCommGroup A] {l : ℕ} [hl : Fact l.Prime] {G : Type*} [Group G]
  (hA : ∀ n, Nonempty (tor A (l ^ n) ≃+ ZMod (l ^ n) × ZMod (l ^ n))) (ρA : G →* AddMonoid.End A)

include hA

/-- The matrix representation `G → GL₂(ℤ_l)` in the basis `(P, Q)`. -/
def tateMat : G →* GL (Fin 2) ℤ_[l] :=
  MonoidHom.toHomUnits
    ((LinearMap.toMatrixAlgEquiv (tateBasis hA)).toRingEquiv.toMonoidHom.comp (tateRep ρA))

lemma tateMat_apply (g : G) :
    ((tateMat hA ρA g : GL (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l]) =
      LinearMap.toMatrix (tateBasis hA) (tateBasis hA) (tateEnd (ρA g)) := by
  show LinearMap.toMatrixAlgEquiv (tateBasis hA) (tateEnd (ρA g)) = _
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- The level-`n` matrix representation `G → GL₂(ℤ/l^n)` (`tateMat` mod `l^n`). -/
def levelMat (n : ℕ) : G →* GL (Fin 2) (ZMod (l ^ n)) :=
  (Units.map (PadicInt.toZModPow n).mapMatrix.toMonoidHom).comp (tateMat hA ρA)

lemma levelMat_apply (n : ℕ) (g : G) :
    ((levelMat hA ρA n g : GL (Fin 2) (ZMod (l ^ n))) : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) =
      ((tateMat hA ρA g : GL (Fin 2) ℤ_[l]) : Matrix (Fin 2) (Fin 2) ℤ_[l]).map
        (PadicInt.toZModPow n) := rfl

/-- `levelMat n g` is the matrix of `g` on `A[l^n]` in the compatible basis `(P_n, Q_n)`. -/
lemma levelMat_eq_toMatrix (n : ℕ) (g : G) :
    ((levelMat hA ρA n g : GL (Fin 2) (ZMod (l ^ n))) : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) =
      LinearMap.toMatrix (levelBasis hA n) (levelBasis hA n) (torEnd l n (ρA g)) := by
  rw [levelMat_apply, tateMat_apply]
  exact (toMatrix_level hA n (ρA g)).symm

/-- **Compatibility** in the shape of `LisseZl.compat`: `ρ_n ≡ ρ_{n+1} mod l^n`. -/
lemma levelMat_compat (n : ℕ) (g : G) :
    ((levelMat hA ρA n g : GL (Fin 2) (ZMod (l ^ n))) : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) =
      ((levelMat hA ρA (n + 1) g : GL (Fin 2) (ZMod (l ^ (n + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n + 1)))).map
        (ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))) := by
  ext i j
  simp only [levelMat_apply, Matrix.map_apply]
  exact (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n)) _).symm

lemma levelMat_eq_one (n : ℕ) (g : G) (hg : ∀ x ∈ tor A (l ^ n), ρA g x = x) :
    levelMat hA ρA n g = 1 := by
  apply Units.ext
  rw [levelMat_eq_toMatrix, Units.val_one]
  have : torEnd l n (ρA g) = LinearMap.id := LinearMap.ext fun x => Subtype.ext (hg x x.2)
  rw [this, LinearMap.toMatrix_id]

end Rep

section Topology

end Topology

section Rational

end Rational

end

end RPLib.Tate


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

theorem resLE_val {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁]
    (σ : L₂ ≃ₐ[K] L₂) (x : L₁) :
    ((resLE K h σ x : L₁) : AlgebraicClosure K) = ((σ (IntermediateField.inclusion h x) : L₂) : AlgebraicClosure K) := by
  letI : Algebra L₁ L₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K L₁ L₂ := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ L₁ x)

theorem resLE_resAbs {L₁ L₂ : IntermediateField K (AlgebraicClosure K)} (h : L₁ ≤ L₂) [Normal K L₁]
    [Normal K L₂] (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    resLE K h (resAbs K L₂ σ) = resAbs K L₁ σ := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  rw [resLE_val, resAbs_val, resAbs_val]
  rfl

end Res

section Pi1

end Pi1

section Cover

end Cover

section Sys

namespace GalSys

end GalSys

end Sys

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

end PmSystem

section Pi1Rep

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {O : Type} [CommRing O] {T : CoeffTower O} {r : ℕ}
  {G : Type} [Group G]

namespace GalSys

variable (S : GalSys A K T r G)

/-- The level-`n` representation of `π₁(U)` on `Λ_n^r` (the coefficients of S4-CurveCoh). -/
noncomputable def pi1Rep (n : ℕ) : Representation (T.Λ n) (Pi1 A K) (Fin r → T.Λ n) where
  toFun g := Matrix.toLin' (S.pi1Mat n g : Matrix (Fin r) (Fin r) (T.Λ n))
  map_one' := by
    rw [map_one, Units.val_one, Matrix.toLin'_one]
    rfl
  map_mul' a b := by
    rw [map_mul, Units.val_mul, Matrix.toLin'_mul]
    rfl

theorem pi1Rep_apply (n : ℕ) (g : Pi1 A K) (v : Fin r → T.Λ n) :
    S.pi1Rep n g v = (S.pi1Mat n g : Matrix (Fin r) (Fin r) (T.Λ n)) *ᵥ v :=
  Matrix.toLin'_apply _ _

end GalSys

end Pi1Rep

/-- `Sym^0` is the trivial representation. -/
theorem symMat_zero {R : Type} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) : SymTrace.symMat 0 B = 1 := by
  ext i j
  have hi : i = 0 := Fin.fin_one_eq_zero i
  have hj : j = 0 := Fin.fin_one_eq_zero j
  subst hi
  subst hj
  rw [SymTrace.symMat_apply]
  simp

section W2

end W2

end RamanujanPetersson.JLine


end


