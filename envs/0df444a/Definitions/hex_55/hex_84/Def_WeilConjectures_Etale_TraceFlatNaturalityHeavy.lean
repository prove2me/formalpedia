-- Prove2me | Definitions.hex_55.hex_84.Def_WeilConjectures_Etale_TraceFlatNaturalityHeavy
-- name    : WeilConjectures_Etale_TraceFlatNaturalityHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:47.88655+00:00
-- url     : https://prove2.me/theorems/5584ca6b-a46c-54db-b8f4-074d400caa5b
-- title:
--   Naturality of weighted stalk traces and of the glued trace
-- statement:
--   For finite $f$, weighted stalk traces are natural in the sheaf, trace sections are preserved by morphisms of sheaves (`IsTraceSection.map`), and if every sheaf locally realizes its trace, the glued traces form a natural transformation $f_*f^{*}\to\mathrm{id}$ (`traceNatOfLocal`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_8e.hex_1b.Def_WeilConjectures_Etale_TraceFlatNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of weighted stalk traces and of the glued trace -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

local notation "A" => smallEtalePullback f ⋙ smallEtalePushforward f

section Stalk

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  {F G : SmallEtaleAbelianSheaf Y} (a : F ⟶ G)

variable [IsFinite f]

theorem weightedStalkTrace_naturality (w : FibPt f s → ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((A).map a) ≫ weightedStalkTrace f s G w =
      weightedStalkTrace f s F w ≫ (Scheme.pointSmallEtale s).sheafFiber.map a := by
  classical
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  rw [weightedStalkTrace, weightedStalkTrace, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, traceComponent_naturality]

end Stalk

variable [IsFinite f]

set_option backward.isDefEq.respectTransparency.types false in
theorem IsTraceSection.map {F G : SmallEtaleAbelianSheaf Y} (a : F ⟶ G)
    {V : Y.Etale} {z : ToType (((A).obj F).obj.obj (op V))}
    {b : ToType (F.obj.obj (op V))} (h : IsTraceSection f F z b) :
    IsTraceSection f G (((A).map a).hom.app (op V) z) (a.hom.app (op V) b) := by
  intro K _ _ s x
  let pt := Scheme.pointSmallEtale s
  let T := fibreWeight f s
  have h₁ := pt.toPresheafFiber_naturality_apply a.hom V x b
  have h₂ := pt.toPresheafFiber_naturality_apply ((A).map a).hom V x z
  have hn := ConcreteCategory.congr_hom (weightedStalkTrace_naturality f s a T)
    (germ ((A).obj F) x z)
  exact h₁.symm.trans
    ((congrArg (fun p ↦ pt.sheafFiber.map a p) (h K s x)).trans
      (hn.symm.trans (congrArg (fun p ↦ weightedStalkTrace f s G T p) h₂)))

set_option backward.isDefEq.respectTransparency.types false in

/-- The natural transformation `f_* f^* ⟶ id` glued from local trace sections. -/
def traceNatOfLocal (h : ∀ F : SmallEtaleAbelianSheaf Y, LocallyRealizesTrace f F) :
    A ⟶ 𝟭 _ where
  app F := traceOfLocal f F (h F)
  naturality F G a := by
    ext V z
    apply IsTraceSection.unique f G
      (exists_traceSection_of_local f G V.unop _ (h G V.unop _)).choose_spec
    exact (exists_traceSection_of_local f F V.unop z (h F V.unop z)).choose_spec.map f a

end WeilConjectures.Etale.TraceFlat


