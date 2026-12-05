-- Prove2me | Definitions.hex_a7.hex_fe.Def_WeilConjectures_Etale_TraceFlatNormalizationHeavy2
-- name    : WeilConjectures_Etale_TraceFlatNormalizationHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:03.124388+00:00
-- url     : https://prove2.me/theorems/a7fe24a5-f3a0-5301-8ab4-6a6496c1699f
-- title:
--   The unit followed by the weighted stalk trace is multiplication by the rank
-- statement:
--   For $f$ finite flat: at every geometric point $s$, the stalk of the unit $F\to f_*f^{*}F$ followed by the weighted stalk trace is multiplication by the rank at $s$ (`unit_weightedStalkTrace_rank`); hence any $\tau:f_*f^{*}F\to F$ with these stalks satisfies $\tau\circ\mathrm{unit}=\delta$ when the rank is constant $\delta$ (`rank_of_stalk_formula`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_da.hex_53.Def_WeilConjectures_Etale_TraceFlatNormalizationHeavy1
import Definitions.hex_26.hex_dd.Def_WeilConjectures_Etale_TraceFlatWeightedStalkHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit followed by the weighted stalk trace is multiplication by the rank -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale
open GrothendieckTopology

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]

variable [Flat f]

theorem unit_weightedStalkTrace_rank {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (F : SmallEtaleAbelianSheaf Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction f).unit.app F) ≫
      weightedStalkTrace f s F (fibreWeight f s) = f.finrank (s default) • 𝟙 _ :=
  (unit_weightedStalkTrace f s F (fibreWeight f s)).trans
    (congrArg (fun r : ℕ ↦ r • 𝟙 _) (finsum_fibreWeight f s))

set_option backward.isDefEq.respectTransparency.types false in
theorem rank_of_stalk_formula (F : SmallEtaleAbelianSheaf Y)
    (τ : (smallEtalePushforward f).obj ((smallEtalePullback f).obj F) ⟶ F)
    (hτ : ∀ y : Y, (Scheme.pointSmallEtale (algPt Y y)).sheafFiber.map τ =
      weightedStalkTrace f (algPt Y y) F (fibreWeight f (algPt Y y)))
    (δ : ℕ) (hδ : ∀ y : Y, f.finrank y = δ) :
    (smallEtalePullbackPushforwardAdjunction f).unit.app F ≫ τ = δ • 𝟙 F := by
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  have hpoint (y : Y) :
      (Scheme.pointSmallEtale (algPt Y y)).sheafFiber.map (η ≫ τ) =
        (Scheme.pointSmallEtale (algPt Y y)).sheafFiber.map (δ • 𝟙 F) := by
    let : ((Scheme.pointSmallEtale (algPt Y y)).sheafFiber (A := Ab.{1})).Additive :=
      Functor.additive_of_preserves_binary_products _
    rw [Functor.map_comp, hτ, unit_weightedStalkTrace_rank, algPt_default, hδ,
      Functor.map_nsmul]
    exact congrArg (fun h ↦ δ • h)
      (((Scheme.pointSmallEtale (algPt Y y)).sheafFiber (A := Ab.{1})).map_id F).symm
  have hP := isConservative_pointSmallEtale_ulift (fun y : Y ↦ algPt Y y) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, algPt_default Y y⟩)
  apply (hP.jointlyFaithful Ab.{1}).map_injective
  rintro ⟨_, ⟨y⟩⟩
  let pt := Scheme.pointSmallEtale (algPt Y y)
  let e : (Point.ulift.{0, 1} pt).sheafFiber (A := Ab.{1}) ≅ pt.sheafFiber :=
    sheafFiberUliftIso pt
  change (Point.ulift.{0, 1} pt).sheafFiber.map (η ≫ τ) =
    (Point.ulift.{0, 1} pt).sheafFiber.map (δ • 𝟙 F)
  apply (cancel_mono (e.hom.app F)).1
  exact (e.hom.naturality (η ≫ τ)).trans
    ((congrArg (fun a ↦ e.hom.app F ≫ a) (hpoint y)).trans
      (e.hom.naturality (δ • 𝟙 F)).symm)

end WeilConjectures.Etale.TraceFlat


