-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_indep_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:59:43.920965+00:00
-- url     : https://prove2.me/submissions/985d69ee-e44f-4255-b729-0aec2594e2e5

import Mathlib
import Theorems.hex_96.hex_57.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_surjective
import Theorems.hex_d8.hex_94.Thm_WeilConjectures_CurveTrace_Nonreduced_sheafHom_ext_of_fibre_spec
import Theorems.hex_ca.hex_17.Thm_WeilConjectures_Etale_chartLineAt_changeModel
import Theorems.hex_77.hex_d6.Thm_WeilConjectures_Etale_chartLineAt_fibre_transfer
import Theorems.hex_ce.hex_96.Thm_WeilConjectures_Etale_chartReading_indep
import Theorems.hex_28.hex_f0.Thm_WeilConjectures_Etale_exists_common_chart_graph_model

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_indep_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Over an algebraically closed field, the line chart trace does not depend on the chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of K)} (hu : u ≫ (P1.ιU K ≫ P1.π K) = x) (hv : v ≫ (P1.ιU K ≫ P1.π K) = x)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (c : Model x) (hc : LocallyProjective K c.p) :
    chartLineAt ℓ hℓ K u au hau hu c hc = chartLineAt ℓ hℓ K v av hav hv c hc := by
  obtain ⟨Γ, jΓ, pu, pv, b, hjΓ, hfu, hfv, hbp, hΓu, hΓv, hb, hd, hpu, hpv, hcΓ⟩ :=
    exists_common_chart_graph_model u v hu hv c hc
  have hfac : jΓ ≫ b ≫ c.p = x := by
    rw [← Category.assoc, ← hb.w, Category.id_comp, c.fac]
  let cΓ : Model x := { P := Γ, j := jΓ, p := b ≫ c.p, fac := hfac }
  obtain ⟨θ, hθ⟩ := chartLineAt_changeModel ℓ hℓ c cΓ hc hcΓ
  rw [hθ u hu au hau, hθ v hv av hav]
  refine congrArg (fun t ↦ θ.hom ≫ t) ?_
  haveI : Flat (jΓ ≫ pu) := hΓu ▸ inferInstance
  haveI : LocallyOfFinitePresentation (jΓ ≫ pu) := hΓu ▸ inferInstance
  haveI : Flat (jΓ ≫ pv) := hΓv ▸ inferInstance
  haveI : LocallyOfFinitePresentation (jΓ ≫ pv) := hΓv ▸ inferInstance
  ext ν : 2
  apply sheafHom_ext_of_fibre_spec
  ext w
  obtain ⟨z, rfl⟩ := higherFibreClass_surjective cΓ.p 2 _ w
  have eu := chartLineAt_fibre_transfer ℓ hℓ u hu au hau cΓ hcΓ pu hΓu hpu ν z
  have ev := chartLineAt_fibre_transfer ℓ hℓ v hv av hav cΓ hcΓ pv hΓv hpv ν z
  exact eu.trans ((chartReading_indep ℓ hℓ u v cΓ hcΓ hd pu hΓu hpu pv hΓv hpv ν z).trans ev.symm)

end WeilConjectures.Etale
end

end
