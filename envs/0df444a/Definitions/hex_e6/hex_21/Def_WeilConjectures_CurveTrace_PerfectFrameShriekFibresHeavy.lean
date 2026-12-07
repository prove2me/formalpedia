-- Prove2me | Definitions.hex_e6.hex_21.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibresHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFrameShriekFibresHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:15:32.05118+00:00
-- url     : https://prove2.me/theorems/e621e65e-c6f4-5649-83eb-68d30e986e92
-- title:
--   Stalks of the extended regular sheaf are injective
-- statement:
--   All stalks of $U_!$ of the regular sheaf are injective $\mathbb Z/n[\operatorname{Aut}M]$-modules (`injective_on_open`, `injective_fibre`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2d.hex_81.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibresHeavy
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres

attribute [local instance] WeilConjectures.CurveTrace.FrameShriek.fibre_additive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of the extended regular sheaf are injective -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M) (n : ℕ)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

variable [NeZero n]

theorem injective_on_open (t : Spec (.of Ω) ⟶ U.toScheme) :
    Injective (moduleObject U R n (t ≫ U.ι)) := by
  let e := (TorsionActions.compositionIso (shriek U.ι) (sf (Scheme.pointSmallEtale (t ≫ U.ι)))
      n (FrameCanonical.coefficients R n) (GaloisPush.nsmul_regularZMod R.P n)
      (FrameCanonical.action R n)).symm ≪≫
    TorsionActions.throughIso _ _ n (FrameCanonical.coefficients R n)
      (GaloisPush.nsmul_regularZMod R.P n) (FrameCanonical.action R n) (openFibreIso U t)
  exact Injective.of_iso e.symm (FrameCanonical.injective_fibre R t n)

theorem injective_fibre : Injective (moduleObject U R n s) := by
  classical
  by_cases hs : s default ∈ U
  · have hr : Set.range s ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change s x ∈ U
      simpa only [Subsingleton.elim x default] using hs
    let t := IsOpenImmersion.lift U.ι s hr
    have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
    have h := injective_on_open U R n t
    rwa [ht] at h
  · have hz := zero_outside U R n s hs
    have hsub : Subsingleton ((sf (Scheme.pointSmallEtale s)).obj (coefficients U R n)) :=
      AddCommGrpCat.isZero_iff_subsingleton.1 hz
    apply Limits.IsZero.injective
    apply ModuleCat.isZero_iff_subsingleton.2
    change Subsingleton ((sf (Scheme.pointSmallEtale s)).obj (coefficients U R n))
    exact hsub

end WeilConjectures.CurveTrace.FrameShriek


