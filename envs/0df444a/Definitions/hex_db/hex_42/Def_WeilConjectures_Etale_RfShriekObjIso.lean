-- Prove2me | Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso
-- name    : WeilConjectures_Etale_RfShriekObjIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:04:38.712527+00:00
-- url     : https://prove2.me/theorems/db429c03-510e-5f8e-acae-49ac46cd75f9
-- title:
--   Identity isomorphisms reading $R^n(j,p)_!$ as $R^np_*\circ j_!$
-- statement:
--   For an open immersion $j:U\to P$, a morphism $p:P\to S$, $n\in\mathbb N$ and an abelian sheaf $A$ on $U_{\text{ét}}$, `rfShriekObjIso j p n A` is the identity isomorphism $R^n(j,p)_!A\cong R^np_*(j_!A)$ (the two sides are the same object, $R^n(j,p)_!$ being defined as $R^np_*\circ j_!$). For an open immersion $\iota:X\to Y$ and an abelian sheaf $B$ on $X_{\text{ét}}$, `rfShriekZeroObjIso ι B` is the identity isomorphism $R^{2\cdot0}(\iota,1_Y)_!B\cong R^0(1_Y)_*(\iota_!B)$.
--
--   **Formalization Note.** These named identities let the statement `lerayShriekCorner_open_zero_tail_of_objIso` write both ends of its two sides in the same form, which keeps the type check of the statement cheap.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–219 (definition of $R^nf_!$ for $f=p\circ j$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_3d.Def_WeilConjectures_Etale_LerayShriekCornerOpenZeroTailDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Identity isomorphisms reading $R^n(j,p)_!$ as $R^np_*\circ j_!$ -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale








namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.r2cShriekLimits

/-- `R^n(j, p)_! A` read as `R^n p_*(j_! A)` (the same object). -/
noncomputable def rfShriekObjIso {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ)
    (A : SmallEtaleAbelianSheaf U) :
    (RfShriek.higher j p n).obj A ≅ (higherDirectImage p n).obj ((shriek j).obj A) := Iso.refl _

/-- `R^{2·0}(ι, 𝟙)_! B` read as `R^0 𝟙_*(ι_! B)` (the same object). -/
noncomputable def rfShriekZeroObjIso {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (B : SmallEtaleAbelianSheaf X) :
    (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj B ≅ (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj B) := Iso.refl _

end WeilConjectures.Etale


