-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_transfer_on_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:13:49.182971+00:00
-- url     : https://prove2.me/submissions/02268ea0-8db3-473d-ba42-d8f950819de8

import Mathlib
import Theorems.hex_71.hex_b4.Thm_WeilConjectures_Etale_finiteChart_traceSplit
import Theorems.hex_c9.hex_0d.Thm_WeilConjectures_Etale_sq10Exchange_chartCoeff_supportedTrace
import Theorems.hex_42.hex_46.Thm_WeilConjectures_Etale_chart_contribution_transfer

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_transfer_on_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.CurveTrace.Nonreduced (chartCoeff)
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The generator traces satisfy (Var 3) on one chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν)
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g) (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (D : ChartDatum K d (𝟙 X) g ι) (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W'] (hpb : IsPullback ι' b f ι)
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p) :
    (compactH (𝟙 X) (2 * d)).map (genTransition (𝟙 X) ι' (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).hom.app (const X (Lam.{0} ℓ ν)) ≫
        o4e8φ ℓ X f d ν ≫
        (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν =
      T.tr (ι' ≫ 𝟙 X) ν := by
  have hsq : (𝟙 W' ≫ ι') ≫ f = (𝟙 W' ≫ b) ≫ ι := by
    rw [Category.id_comp, Category.id_comp, hpb.w]
  obtain ⟨C, hC, hK⟩ := finiteChart_traceSplit ℓ hℓ g hproj d T hT f hf ν ι ι' D b hpb a' ha'
  have hrs := sq10Exchange_chartCoeff_supportedTrace (𝟙 W') ι' b f ι hpb hsq (Lam.{0} ℓ ν)
  have hY : ∀ {Z : AddCommGrpCat.{1}}
      (h : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj (const X (Lam.{0} ℓ ν)) ⟶ Z),
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
        ((sq10Exchange (𝟙 W') ι' b f ι hpb).app (const W' (Lam.{0} ℓ ν))) ≫
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
        ((smallEtalePushforward f).map ((shriek (𝟙 W' ≫ ι')).map
            (chartCoeff (𝟙 W' ≫ b) ι (𝟙 W' ≫ ι') f hsq (Lam.{0} ℓ ν))) ≫
          (supportedTrace (𝟙 W' ≫ ι') f).app ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ≫
          etaleAug ι (Lam.{0} ℓ ν)) ≫ h =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
        ((shriek ι).map ((qfTraceConst (openFiniteModel (𝟙 W') b)).app (Lam.{0} ℓ ν)) ≫
          etaleAug ι (Lam.{0} ℓ ν)) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← Functor.map_comp, ← hrs]
    simp only [Category.assoc]
  rw [WeilConjectures.Etale.chart_contribution_transfer ℓ d f ν ι ι' b hsq, ← hC]
  simp only [Category.assoc]
  rw [hY]
  exact hK

end WeilConjectures.Etale
end

end
