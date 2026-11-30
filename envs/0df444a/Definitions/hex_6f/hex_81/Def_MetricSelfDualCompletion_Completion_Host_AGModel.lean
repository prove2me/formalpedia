-- Prove2me | Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
-- name    : MetricSelfDualCompletion_Completion_Host_AGModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:29:09.544313+00:00
-- url     : https://prove2.me/theorems/6f813872-16b0-5a34-85c3-8c9099dd3030
-- title:
--   Function-field model of the explicit Garcia–Stichtenoth AG codes
-- statement:
--   Function-field model for the explicit AG codes of `Def_MetricSelfDualCompletion_Completion_Host_AGRows`.
--
--   Let $F_h$ be the height-$h$ field of the second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$), as constructed in the QEC library (`SourceField h`), with coordinates $x_0,\dots,x_h$ (`sourceCoordinates h i`) satisfying
--   $$x_{i+1}^{16}+x_{i+1}=\frac{x_i^{16}}{x_i^{15}+1}\qquad(0\le i<h),$$
--   and $x_0$ the variable of the rational subfield $\mathbb F_{256}(x_0)$.
--
--   This file provides:
--
--   1. the $\mathbb F_{256}[X]$-algebra structure on $F_h$ obtained through $\mathbb F_{256}(X)$ (needed by the library's genus and Riemann–Roch API), together with the fact that the constant-field structure it induces agrees with the given one;
--   2. the standard monomials $m_a=\prod_{r=0}^{h-1}x_{r+1}^{a_r}$ for $a\in\{0,\dots,15\}^h$;
--   3. the predicate "$Q$ lies over the good point $P$": a rational place $Q$ of $F_h/\mathbb F_{256}$ such that every coordinate $x_i$ ($0\le i\le h$) is regular at $Q$ with residue $x_i(Q)=P_i$.
--
--   These are the objects in which the distance and dual-distance properties of the explicit codes are proved: the good points index the rational places over the totally split fibres $x_0=\beta$, $\beta\in\mathbb F_{256}\setminus\mathbb F_{16}$.
--
--   **Formalization Note.** The polynomial algebra is declared as a global instance on `SourceField h`; the equality `agDirectConstant_eq` lets library theorems stated for the constant algebra `AffinePlace.constantAlgebra` be applied to the tower field.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996) 248–273 (second tower, q=16); Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., Sec. 2.2 (AG codes), Sec. 7.4 (towers)

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
import Definitions.hex_67.hex_a5.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceCoordinates
import Definitions.hex_76.hex_db.Def_QEC_Coding_AlgebraicGeometry_Places_AffineGlobalPlace
import Definitions.hex_ac.hex_67.Def_QEC_Coding_AlgebraicGeometry_Places_RationalPlace

set_option autoImplicit false

namespace MetricSelfDualCompletion.Completion.Host.AG

open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth

noncomputable section

/-- `F₂₅₆[X]`-algebra structure on the tower field, through `F₂₅₆(X)`. -/
instance agPolyAlgebra (h : ℕ) : Algebra (Polynomial F256) (SourceField h) :=
  ((algebraMap (RatFunc F256) (SourceField h)).comp
    (algebraMap (Polynomial F256) (RatFunc F256))).toAlgebra

instance agPolyTower (h : ℕ) :
    IsScalarTower (Polynomial F256) (RatFunc F256) (SourceField h) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The constant-field structure induced by the polynomial algebra is the given one. -/
theorem agDirectConstant_eq (h : ℕ) :
    @AffinePlace.constantAlgebra F256 (SourceField h) _ _ (agPolyAlgebra h) =
      sourceFieldConstantAlgebra h := by
  apply Algebra.algebra_ext
  intro c
  change algebraMap (RatFunc F256) (SourceField h)
    (algebraMap (Polynomial F256) (RatFunc F256) (Polynomial.C c)) =
      algebraMap F256 (SourceField h) c
  rw [RatFunc.algebraMap_C]
  exact (IsScalarTower.algebraMap_apply F256 (RatFunc F256) (SourceField h) c).symm

/-- The standard monomial `m_a = ∏_{r < h} x_{r+1}^{a_r}` of the tower field. -/
def agMono (h : ℕ) (a : Fin h → Fin 16) : SourceField h :=
  ∏ r : Fin h, sourceCoordinates h ((r : ℕ) + 1) ^ (a r : ℕ)

/-- `Q` is the rational place of the tower field lying over the good point `P`: every
coordinate `x_i` is regular at `Q` with residue `P_i`. -/
def IsAgPlace (h : ℕ) (P : Pt h) (Q : RationalPlace F256 (SourceField h)) : Prop :=
  ∀ i : Fin (h + 1), ∃ hr : GlobalPlace.RegularAt Q.place (sourceCoordinates h i),
    Q.evaluateRegular (sourceCoordinates h i) hr = P.1 i

end

end MetricSelfDualCompletion.Completion.Host.AG


