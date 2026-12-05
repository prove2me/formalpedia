-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTraces_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:46:07.056955+00:00
-- url     : https://prove2.me/submissions/68216449-6b0f-4ab2-be97-3a5f4313a5f4

import Mathlib
import Theorems.hex_1a.hex_d6.Thm_WeilConjectures_Etale_baseTraces_glue
import Theorems.hex_9e.hex_0e.Thm_WeilConjectures_Etale_chartBaseTrace_face
import Theorems.hex_e9.hex_44.Thm_WeilConjectures_Etale_chartBaseTraces

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTraces_of_charts`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.TraceFormula.Assembly (iotaLam)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The traces on étale schemes glued from chart traces -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)] :
    ∃ tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν,
      (∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
        (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν) ∧
      (∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
        (compactH j (2 * d)).map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫ tr a (ν + 1) =
          tr a ν ≫ iotaLam.{0} ℓ ν) ∧
      (∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
        tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν) := by
  obtain ⟨T, hBs, hTl, hBc, hTD⟩ := chartBaseTraces ℓ hℓ d j p hp

  have hT : ∀ ⦃W W' : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (hι : Nonempty (ChartDatum K d j p ι))
      (b : W' ⟶ W) [IsOpenImmersion b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition ι b (Lam.{0} ℓ ν)) ≫ T ι hι ν = T (b ≫ ι) (hBs ι b hι) ν := by
    intro W W' ι _ hι b _ ν
    obtain ⟨D⟩ := hι
    rw [hTD ι D ν, hTD (b ≫ ι) (D.restrict b) ν]
    exact chartBaseTrace_face ℓ hℓ d j p hp ι b D (D.restrict b) ν
  obtain ⟨tr, htr, hlev, hB⟩ := baseTraces_glue ℓ hℓ j p hp d
    (fun W ι => Nonempty (ChartDatum K d j p ι)) T hBs hT hTl hBc
  exact ⟨tr, htr, hlev, fun W ι _ D ν => (hB ι ⟨D⟩ ν).trans (hTD ι D ν)⟩

end WeilConjectures.Etale
end

end
