-- Prove2me | solution 1 for WeilConjectures.Etale.lerayThroughOpenIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:18.302623+00:00
-- url     : https://prove2.me/submissions/f617b4a0-5fcb-4d87-8737-a1cd73f39744

import Mathlib
import Definitions.hex_31.hex_10.Def_WeilConjectures_Etale_LerayThroughOpenIsoHeavy
import Theorems.hex_46.hex_64.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayThroughOpenIso_restrict`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The passage through an open subset is compatible with reindexing the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q)
    [IsOpenImmersion k] (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v]
    (q : Q ⟶ S) {D D' : Type*} [Category* D] [Category* D'] (F : D' ⥤ D)
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hFE : LerayLevelDiagram (F ⋙ E)) :
    lerayThroughOpenIso t s b hb k H v q (F ⋙ E) hFE =
      Functor.isoWhiskerLeft F (lerayThroughOpenIso t s b hb k H v q E hE) := by
  unfold lerayThroughOpenIso
  rw [lerayOpenExchangeNatIso_restrict t s b hb k H v F E hE hFE]
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp

end WeilConjectures.Etale
end

end
