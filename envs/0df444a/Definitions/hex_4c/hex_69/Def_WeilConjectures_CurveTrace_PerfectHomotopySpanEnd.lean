-- Prove2me | Definitions.hex_4c.hex_69.Def_WeilConjectures_CurveTrace_PerfectHomotopySpanEnd
-- name    : WeilConjectures_CurveTrace_PerfectHomotopySpanEnd
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:52.53829+00:00
-- url     : https://prove2.me/theorems/4c698b53-a236-551a-988b-9310d238fe42
-- title:
--   Endomorphisms transferred along homotopy equivalences are compatible up to homotopy
-- statement:
--   Let $e_P:P\simeq K$, $e_Q:Q\simeq L$ be homotopy equivalences of homological complexes in a preadditive category, $j:K\cong L$, and endomorphisms $a$ of $K$, $b$ of $L$ with $aj=jb$. `homotopy_span_end` is a homotopy between $(e_Pae_P^{-1})(e_Pje_Q^{-1})$ and $(e_Pje_Q^{-1})(e_Qbe_Q^{-1})$ (composition left to right, $e^{-1}$ the homotopy inverse).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.HomotopyCategory

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms transferred along homotopy equivalences are compatible up to homotopy -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {C : Type*} [Category* C] [Preadditive C] {I : Type*} {c : ComplexShape I}
  {P K Q L : HomologicalComplex C c}
  (eP : HomotopyEquiv P K) (eQ : HomotopyEquiv Q L) (j : K ≅ L)
  (a : End K) (b : End L) (h : a ≫ j.hom = j.hom ≫ b)

/-- A homotopy between the two composites of the transferred endomorphisms and the transferred comparison map. -/
def homotopy_span_end :
    Homotopy ((eP.hom ≫ a ≫ eP.inv) ≫ eP.hom ≫ j.hom ≫ eQ.inv)
      ((eP.hom ≫ j.hom ≫ eQ.inv) ≫ eQ.hom ≫ b ≫ eQ.inv) := by
  apply HomotopyCategory.homotopyOfEq
  let T := HomotopyCategory.quotient C c
  let α := HomotopyCategory.isoOfHomotopyEquiv eP
  let β := HomotopyCategory.isoOfHomotopyEquiv eQ
  have hm := congrArg (fun z => T.map z) h
  simp only [Functor.map_comp] at hm ⊢
  change (α.hom ≫ T.map a ≫ α.inv) ≫ α.hom ≫ T.map j.hom ≫ β.inv =
    (α.hom ≫ T.map j.hom ≫ β.inv) ≫ β.hom ≫ T.map b ≫ β.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (T.map a), hm, Category.assoc]

end WeilConjectures.CurveTrace


