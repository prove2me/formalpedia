-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_isIso_isoSpec_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:44:32.187481+00:00
-- url     : https://prove2.me/submissions/d7831174-7720-4da8-84ab-fc2c19fdd970

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_da.hex_81.Thm_WeilConjectures_Etale_relativeChartTopLevels_isIso_of_etale_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_isIso_isoSpec_transport`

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

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Transport of the relative chart trace along an isomorphism with an affine scheme -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {V : Scheme.{0}} [TopologicalSpace.NoetherianSpace V] (R : Type) [CommRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (ι : V ≅ Spec (.of R))
    (v₀ : V ⟶ Spec (.of (MvPolynomial (Fin d) A))) [Flat v₀] [LocallyOfFinitePresentation v₀]
    [LocallyQuasiFinite v₀]
    (a : Model v₀) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : V ⟶ Spec (.of A)} (hf : v₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) (ν : ℕ)
    (h : IsIso ((relativeChartAt ℓ hℓ A d v₀ a ha C hC hf c hc).app ν))
    (v : Spec (.of R) ⟶ Spec (.of (MvPolynomial (Fin d) A))) [Flat v] [LocallyOfFinitePresentation v]
    [LocallyQuasiFinite v] (hv : ι.inv ≫ v₀ = v)
    (hf' : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = ι.inv ≫ f) :
    IsIso ((relativeChartAt ℓ hℓ A d v
      (⟨a.P, ι.inv ≫ a.j, a.p, by rw [Category.assoc, a.fac, hv]⟩ : Model v) ha C hC hf'
      (⟨c.P, ι.inv ≫ c.j, c.p, by rw [Category.assoc, c.fac]⟩ : Model (ι.inv ≫ f)) hc).app ν) := by
  have e0 : (AlgHom.id K A).toRingHom = RingHom.id A := rfl
  have hid0 : Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom) = 𝟙 _ := by
    rw [e0]; exact Spec.map_id _
  have hid : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom)) = 𝟙 _ := by
    have e1 : MvPolynomial.map (σ := Fin d) (RingHom.id A) = RingHom.id _ := RingHom.ext MvPolynomial.map_id
    rw [e0, e1]; exact Spec.map_id _
  haveI : Etale (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by rw [hid0]; infer_instance
  have hJa : IsPullback ι.inv (ι.inv ≫ a.j) a.j (𝟙 a.P) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hPa : IsPullback (𝟙 a.P) a.p a.p
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom))) := by
    rw [hid]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom)))
      C.j C.j (𝟙 C.P) := by
    rw [hid]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hPC : IsPullback (𝟙 C.P) C.p C.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hid0]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hJc : IsPullback ι.inv (ι.inv ≫ c.j) c.j (𝟙 c.P) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hPc : IsPullback (𝟙 c.P) c.p c.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hid0]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact relativeChartTopLevels_isIso_of_etale_baseChange ℓ hℓ (AlgHom.id K A) d v₀ a ha C hC
    ⟨c.P, c.j, c.p, by rw [c.fac, hf]⟩ hc v
    (⟨a.P, ι.inv ≫ a.j, a.p, by rw [Category.assoc, a.fac, hv]⟩ : Model v) ha C hC
    ⟨c.P, ι.inv ≫ c.j, c.p, by rw [Category.assoc, c.fac, hf']⟩ hc
    hJa hPa hJC hPC hJc hPc ν h

end WeilConjectures.Etale
end

end
