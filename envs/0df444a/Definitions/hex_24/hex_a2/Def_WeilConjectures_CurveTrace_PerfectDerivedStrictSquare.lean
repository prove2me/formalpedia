-- Prove2me | Definitions.hex_24.hex_a2.Def_WeilConjectures_CurveTrace_PerfectDerivedStrictSquare
-- name    : WeilConjectures_CurveTrace_PerfectDerivedStrictSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:31.637813+00:00
-- url     : https://prove2.me/theorems/24a29308-d25f-5d1a-888a-4bd20b565976
-- title:
--   Transport of a commutative square along isomorphisms of its target edge
-- statement:
--   Let $\mathcal D$ be a category, with morphisms $c_A\colon D_A\to A_0$, $c_B\colon D_B\to B_0$, $d\colon D_A\to D_B$, $u\colon A_0\to B_0$, isomorphisms $e_A\colon A_1\cong A_0$, $e_B\colon B_1\cong B_0$ and a morphism $v\colon A_1\to B_1$.
--
--   The file proves one statement.
--
--   - `comparison_inverse_tail`: if $d\,;c_B=c_A\,;u$ and $v\,;e_B=e_A\,;u$, then $d\,;c_B\,;e_B^{-1}=c_A\,;e_A^{-1}\,;v$.
--
--   Here $x\,;y$ denotes $x$ followed by $y$. The file also declares variables for a morphism in a bounded-below derived category represented by a morphism of complexes, but the statement proved does not use them.
--
--   **Formalization Note.** A purely categorical lemma; no additivity is used.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Plus
set_option autoImplicit false

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {K L : CochainComplex.Plus C} {A B : DerivedCategory.Plus C}
  (iA : A ≅ DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj K))
  (iB : B ≅ DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj L))
  (a : A ⟶ B) (b : K ⟶ L)
  (h : a ≫ iB.hom = iA.hom ≫ DerivedCategory.Plus.Qh.map
    ((HomotopyCategory.Plus.quotient C).map b))

variable {D : Type*} [Category* D] {DA DB A₀ B₀ A₁ B₁ : D}
  (cA : DA ⟶ A₀) (cB : DB ⟶ B₀) (d : DA ⟶ DB) (u : A₀ ⟶ B₀)
  (eA : A₁ ≅ A₀) (eB : B₁ ≅ B₀) (v : A₁ ⟶ B₁)
  (hd : d ≫ cB = cA ≫ u) (hv : v ≫ eB.hom = eA.hom ≫ u)

include hd hv in
theorem _root_.WeilConjectures.CurveTrace.comparison_inverse_tail :
    d ≫ cB ≫ eB.inv = cA ≫ eA.inv ≫ v := by
  apply (cancel_mono eB.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hv, Iso.inv_hom_id_assoc]
  exact hd

end WeilConjectures.CurveTrace

end


