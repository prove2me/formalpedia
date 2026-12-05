-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTraces_transfer_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:16:09.784596+00:00
-- url     : https://prove2.me/submissions/b3cec0f8-a3b4-41d5-aa3c-ee388d5bae6e

import Mathlib
import Theorems.hex_88.hex_ea.Thm_WeilConjectures_Etale_exists_chart_cover_finite_flat_models
import Theorems.hex_b6.hex_2b.Thm_WeilConjectures_Etale_eq_of_eq_on_chart_contributions
import Theorems.hex_02.hex_ee.Thm_WeilConjectures_Etale_generatorTrace_transfer_on_chart

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTraces_transfer_of_charts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Global (Var 3) for the generator traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν)
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g)
    (ν : ℕ) (z : SmallEtaleCohomology X (const X (Lam.{0} ℓ ν)) (2 * d)) :
    ((properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν) z =
      ((properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν)
        (transferH f (finiteFlatTrace f) (Lam.{0} ℓ ν) (2 * d) z) := by
  obtain ⟨I, W, W', ι, ι', hι, hι', D, b, hbF, hbFl, hbL, hN, hb, hcov, ha'⟩ :=
    WeilConjectures.Etale.exists_chart_cover_finite_flat_models ℓ hℓ g hproj d f hf
  have key : o4e8φ ℓ X f d ν ≫
      ((properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν) =
      (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν := by
    refine WeilConjectures.Etale.eq_of_eq_on_chart_contributions ℓ hℓ g hproj d ν ι' hcov _ _ (fun i => ?_)
    obtain ⟨a', _, ha'p⟩ := ha' i
    rw [WeilConjectures.Etale.generatorTrace_transfer_on_chart ℓ hℓ g hproj d T hT f hf ν (ι i) (ι' i) (D i) (b i) (hb i) a' ha'p,
      ← Category.assoc ((properLevelIso X (2 * d)).hom.app _), Iso.hom_inv_id_app, Category.id_comp,
      T.transition (𝟙 X) (ι' i) ν]
  let z' : ↑((Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν))) := z
  have hz := ConcreteCategory.congr_hom key z'
  have hφz : (o4e8φ ℓ X f d ν) z' = transferH f (finiteFlatTrace f) (Lam.{0} ℓ ν) (2 * d) z := rfl
  rw [ConcreteCategory.comp_apply, hφz] at hz
  exact hz.symm

end WeilConjectures.Etale
end

end
