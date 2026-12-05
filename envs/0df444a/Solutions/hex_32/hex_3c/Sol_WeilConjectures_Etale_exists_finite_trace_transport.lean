-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_trace_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:47.399025+00:00
-- url     : https://prove2.me/submissions/00909a73-7f91-4069-bd64-c67f3fe97673

import Mathlib
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Theorems.hex_d0.hex_40.Thm_WeilConjectures_PoincareDuality_TraceFK_etaleAug_comp
import Theorems.hex_a7.hex_c0.Thm_WeilConjectures_Etale_etale_supportedTrace_eq_counit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_trace_transport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (shriekEqIso)

namespace WeilConjectures.Etale

private theorem openFiniteConstTrace_read_etale {U P Y : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p] [Etale (j ≫ p)] (A : Ab.{1}) :
    (shriekCompFiniteIso j p).hom.app (const U A) ≫ openFiniteConstTrace j p A =
      etaleAug (j ≫ p) A := by
  have h : (shriek (j ≫ p)).map (constIso (j ≫ p) A).inv ≫ (shriekCompFiniteIso j p).hom.app _ =
      (shriekCompFiniteIso j p).hom.app (const U A) ≫
        (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) :=
    (shriekCompFiniteIso j p).hom.naturality (constIso (j ≫ p) A).inv
  change (shriekCompFiniteIso j p).hom.app _ ≫
      (smallEtalePushforward p).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
        (supportedTrace j p).app (const Y A) = _
  rw [← Category.assoc, ← h, Category.assoc, ← etale_supportedTrace_eq_counit j p (const Y A)]
  simp only [etaleAug, Iso.trans_inv, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

private theorem shriekEqIso_etaleAug {U Y : Scheme.{0}} {f g : U ⟶ Y}
    [Etale f] [Etale g] (h : f = g) (A : Ab.{1}) :
    (shriekEqIso h).hom.app (const U A) ≫ etaleAug g A = etaleAug f A := by
  subst g
  exact Category.id_comp _

/-- Transport of the finite trace along an étale refinement -/
theorem _root_.solution {V U W P Q Y : Scheme.{0}}
    (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p] [Etale (j ≫ p)]
    (a : V ⟶ Q) [IsOpenImmersion a] (r : Q ⟶ Y) [IsFinite r] [Etale (a ≫ r)]
    (b : V ⟶ U) [Etale b] (g : U ⟶ W) [Etale g]
    (h : a ≫ r = (b ≫ g) ≫ (j ≫ p)) (A : Ab.{1}) :
    ∃ T : (smallEtalePushforward r).obj ((shriek a).obj (const V A)) ⟶
        (smallEtalePushforward p).obj ((shriek j).obj ((shriek g).obj (const U A))),
      T ≫ (smallEtalePushforward p).map ((shriek j).map (etaleAug g A)) ≫
        openFiniteConstTrace j p A = openFiniteConstTrace a r A := by
  refine ⟨(shriekCompFiniteIso a r).inv.app (const V A) ≫ (shriekEqIso h).hom.app (const V A) ≫
      (shriekCompIso (b ≫ g) (j ≫ p)).hom.app (const V A) ≫
        (shriek (j ≫ p)).map (genTransition g b A) ≫
          (shriekCompFiniteIso j p).hom.app ((shriek g).obj (const U A)), ?_⟩
  have hnat : (shriekCompFiniteIso j p).hom.app ((shriek g).obj (const U A)) ≫
      (smallEtalePushforward p).map ((shriek j).map (etaleAug g A)) =
        (shriek (j ≫ p)).map (etaleAug g A) ≫ (shriekCompFiniteIso j p).hom.app (const W A) :=
    ((shriekCompFiniteIso j p).hom.naturality (etaleAug g A)).symm
  have htail : (shriekCompFiniteIso j p).hom.app ((shriek g).obj (const U A)) ≫
      (smallEtalePushforward p).map ((shriek j).map (etaleAug g A)) ≫ openFiniteConstTrace j p A =
        (shriek (j ≫ p)).map (etaleAug g A) ≫ etaleAug (j ≫ p) A := by
    rw [← Category.assoc, hnat, Category.assoc]
    exact congrArg ((shriek (j ≫ p)).map (etaleAug g A) ≫ ·) (openFiniteConstTrace_read_etale j p A)
  have hm : (shriek (j ≫ p)).map (genTransition g b A) ≫ (shriek (j ≫ p)).map (etaleAug g A) =
      (shriek (j ≫ p)).map (etaleAug (b ≫ g) A) := by
    rw [← CategoryTheory.Functor.map_comp, etaleAug_comp]
  have hk : (shriekCompIso (b ≫ g) (j ≫ p)).hom.app (const V A) ≫
      (shriek (j ≫ p)).map (etaleAug (b ≫ g) A) ≫ etaleAug (j ≫ p) A =
        etaleAug ((b ≫ g) ≫ (j ≫ p)) A :=
    (Category.assoc _ _ _).symm.trans (etaleAug_comp (b ≫ g) (j ≫ p) A)
  simp only [Category.assoc]
  rw [htail, ← Category.assoc ((shriek (j ≫ p)).map (genTransition g b A)), hm, hk,
    shriekEqIso_etaleAug h, ← openFiniteConstTrace_read_etale a r A, Iso.inv_hom_id_app_assoc]

end WeilConjectures.Etale
end

end
