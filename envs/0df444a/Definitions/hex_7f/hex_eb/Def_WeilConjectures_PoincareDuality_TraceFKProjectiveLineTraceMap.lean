-- Prove2me | Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:55.16778+00:00
-- url     : https://prove2.me/theorems/7feb0deb-5cee-57cd-96f6-3f24768906c8
-- title:
--   The Kummer map of the projective line
-- statement:
--   Here `projectiveLineKummerClass` is the Kummer class of $\mathcal O(1)$ in $H^2(\mathbb P^1_A,\mu_m)$, for $m$ invertible and a primitive $m$-th root of unity in $A$. `higherGlobalSection p n x`: the global section of $R^np_*F$ given by $x\in H^n(X,F)$; `projectiveLineKummerMap`: the map $\mathbb Z/m\to R^2\pi_*\mu_m$ given by the Kummer class.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer map of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Finiteness (zmodToAb)
open WeilConjectures.P1Proper.JShriek

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in

/-- The global section of `Rⁿp_* F` given by a class in `Hⁿ(X, F)`. -/
def higherGlobalSection {X Y : Scheme.{0}} (p : X ⟶ Y) (n : ℕ)
    {F : SmallEtaleAbelianSheaf X}
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F n) :
    ((higherDirectImage p n).obj F).obj.obj (op (topEtale Y)) :=
  let e := (freeSheafFunctor (smallEtaleSiteTopology X)).mapIso
    ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal X))
  (toHigherDirectImage p n F).app (op (topEtale Y)) (extPrecompIso e F n x)

private theorem constZN_killed (X : Scheme.{0}) (m : ℕ) [NeZero m] :
    m • 𝟙 (constZN X m) = 0 := by
  let C := constantSheaf (smallEtaleSiteTopology X) Ab.{1}
  have h : m • 𝟙 (ZN.{0} m) = 0 := by
    ext ⟨x⟩
    change m • x = (0 : ZMod m)
    simp [nsmul_eq_mul]
  change m • 𝟙 (C.obj (ZN.{0} m)) = 0
  rw [← C.map_id, ← Functor.map_nsmul, h, Functor.map_zero]

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `ℤ/m ⟶ R²π_* μ_m` given by the Kummer class of `𝒪(1)`. -/
def projectiveLineKummerMap (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) :
    constZN (Spec (.of A)) m ⟶ (higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m) := by
  let X := P1 A
  let Y := Spec (.of A)
  let D := higherDirectImage (P1.π A) 2
  let G := D.obj (constZN X m)
  let E := (sheafSections (smallEtaleSiteTopology Y) Ab.{1}).obj (op (topEtale Y))
  let v : E.obj G := higherGlobalSection (P1.π A) 2 (projectiveLineKummerClass A m hζ hu hm)
  have hD : m • 𝟙 G = 0 := by
    rw [← D.map_id, ← Functor.map_nsmul, constZN_killed, Functor.map_zero]
  have hE : m • 𝟙 (E.obj G) = 0 := by
    rw [← E.map_id, ← Functor.map_nsmul, hD, Functor.map_zero]
  have hv : m • v = 0 := ConcreteCategory.congr_hom hE v
  exact ((constantSheafAdj (smallEtaleSiteTopology Y) Ab.{1} (termIsTerminal Y)).homEquiv _ _).symm
    (zmodToAb (E.obj G) m v hv)

end WeilConjectures.PoincareDuality.TraceFK


