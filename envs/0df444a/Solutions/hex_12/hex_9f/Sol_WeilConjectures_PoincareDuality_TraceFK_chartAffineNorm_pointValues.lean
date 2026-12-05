-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_pointValues
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:06.539331+00:00
-- url     : https://prove2.me/submissions/8ee27aec-f50e-435b-bad4-e4ab7d3a702b

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
import Definitions.hex_7e.hex_2e.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffineFibre
import Definitions.hex_cf.hex_29.Def_WeilConjectures_PoincareDuality_TraceFKChartNormPointEval
import Theorems.hex_8f.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_fibrePoints
import Theorems.hex_68.hex_14.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_pointPushout

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_pointValues`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
theorem chartAffineNorm_fibre {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [IsLocallyNoetherian Y] [IsFinite f] [Flat f]
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) (x : Γ(X, ⊤)) :
    let : Algebra K Γ(pullback s f, ⊤) := (chartFibreRingMap f s).hom.toAlgebra
    (s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) (chartAffineNorm f x) =
      Algebra.norm K ((pullback.snd s f).appTop x) := by
  let ψ := chartFibreRingMap f s
  let q := s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
  have h := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback s f).flip
  have h' : IsPushout f.appTop q (pullback.snd s f).appTop ψ :=
    h.of_iso (Iso.refl _) (Iso.refl _) (Scheme.ΓSpecIso (.of K)) (Iso.refl _)
      (by simp) (by simp [q]) (by simp) (by simp [ψ, chartFibreRingMap])
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  exact chartNorm_pointPushout f.appTop q (pullback.snd s f).appTop ψ h'
    f.finite_appTop f.flat_appTop x

set_option backward.isDefEq.respectTransparency.types false in
theorem chartFibreRingMap_finite {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) :
    (chartFibreRingMap f s).hom.Finite := by
  have hfin : ((pullback.fst s f).appTop).hom.Finite := (pullback.fst s f).finite_appTop
  exact hfin.comp (.of_surjective _ (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective)

set_option backward.isDefEq.respectTransparency.types false in
theorem chartFibreRingMap_isoSpec {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) :
    (pullback s f).isoSpec.hom ≫ Spec.map (chartFibreRingMap f s) = pullback.fst s f := by
  rw [chartFibreRingMap, Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc,
    Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
/-- The norm at a point is the weighted product over the fibre -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [IsLocallyNoetherian Y] [IsFinite f] [Flat f]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (x : Γ(X, ⊤)) :
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    chartPointRingEval s (chartAffineNorm f x) =
      ∏ t : FibPt f s, chartPointRingEval t.val x ^ fibreWeight f s t := by
  let : Finite (FibPt f s) := fibPt_finite
  let : Fintype (FibPt f s) := Fintype.ofFinite _
  let e := (pullback s f).isoSpec
  let ψ := chartFibreRingMap f s
  have hψ := chartFibreRingMap_finite f s
  have he := chartFibreRingMap_isoSpec f s
  have h₁ := chartAffineNorm_fibre f s x
  let : Algebra K Γ(pullback s f, ⊤) := ψ.hom.toAlgebra
  have h₂ := chartNorm_fibrePoints f s ψ hψ e he ((pullback.snd s f).appTop x)
  refine h₁.trans (h₂.trans (Finset.prod_congr rfl (fun t _ ↦ ?_)))
  congr 1
  change (Spec.preimage (geometricLift f s t ≫ (pullback s f).toSpecΓ))
      ((pullback.snd s f).appTop x) = chartPointRingEval t.val x
  rw [chartPointRingEval_toSpec]
  have hh := chartPointRingEval_comp (geometricLift f s t) (pullback.snd s f)
  rw [geometricLift_snd] at hh
  exact (congrArg (fun a : Γ(X, ⊤) ⟶ CommRingCat.of K ↦ a.hom x) hh).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
