-- Prove2me | Definitions.hex_61.hex_34.Def_WeilConjectures_CurveTrace_PerfectGodementAcyclic
-- name    : WeilConjectures_CurveTrace_PerfectGodementAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:14.133842+00:00
-- url     : https://prove2.me/theorems/6134fcfb-a53f-54dd-8f5b-81562ae36abb
-- title:
--   Skyscraper sheaves at a point are exact
-- statement:
--   Products of epimorphisms of abelian groups are epimorphisms. For a point $\Phi$ of the étale site, the skyscraper functor preserves epimorphisms, is additive, preserves homology and finite colimits (instances).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Skyscraper sheaves at a point are exact -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency.types false

theorem epi_product_map {I : Type} {A B : I → Ab.{1}}
    (φ : ∀ i, A i ⟶ B i) [∀ i, Epi (φ i)] : Epi (Limits.Pi.map φ) := by
  have : Epi (show A ⟶ B from φ) := by
    constructor
    intro Z a b h
    exact funext fun i => (cancel_epi (φ i)).1 (congrFun h i)
  have : AB4StarOfSize.{0} Ab.{1} := AB4StarOfSize_shrink.{0, 1} _
  have : PreservesFiniteColimits (lim (J := Discrete I) (C := Ab.{1})) := inferInstance
  have : (Pi.functor I : (I → Ab.{1}) ⥤ Ab.{1}).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso (piEquivalenceFunctorDiscreteCompLim (C := Ab.{1}) I)
  exact inferInstanceAs (Epi ((Pi.functor I : (I → Ab.{1}) ⥤ Ab.{1}).map φ))

variable {X : Scheme.{0}} (Φ : (smallEtaleSiteTopology X).Point.{0})

/-- The skyscraper functor at a point preserves epimorphisms. Registered as an instance. -/
instance skyscraper_preservesEpimorphisms :
    (Φ.skyscraperSheafFunctor (A := Ab.{1})).PreservesEpimorphisms where
  preserves {A B} φ _ := by
    have (V : X.Etaleᵒᵖ) : Epi ((Φ.skyscraperSheafFunctor.map φ).hom.app V) := by
      change Epi (Limits.Pi.map (fun _ : Φ.fiber.obj V.unop => φ))
      exact epi_product_map _
    have : Epi (Φ.skyscraperSheafFunctor.map φ).hom := NatTrans.epi_of_epi_app _
    infer_instance

/-- The skyscraper functor at a point is additive. Registered as an instance. -/
instance skyscraper_additive : (Φ.skyscraperSheafFunctor (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The skyscraper functor at a point preserves homology. Registered as an instance. -/
instance skyscraper_preservesHomology : (Φ.skyscraperSheafFunctor (A := Ab.{1})).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The skyscraper functor at a point preserves finite colimits. Registered as an instance. -/
instance skyscraper_preservesFiniteColimits :
    PreservesFiniteColimits (Φ.skyscraperSheafFunctor (A := Ab.{1})) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end WeilConjectures.CurveTrace.Godement


