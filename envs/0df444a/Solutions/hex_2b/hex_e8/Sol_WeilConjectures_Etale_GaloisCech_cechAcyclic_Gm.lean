-- Prove2me | solution 1 for WeilConjectures.Etale.GaloisCech.cechAcyclic_Gm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:41.082441+00:00
-- url     : https://prove2.me/submissions/8958e9b7-f3eb-47b6-8f7e-eb0aead23271

import Mathlib
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.GaloisCech.cechAcyclic_Gm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

section Ring

variable (A B : Type)
  [Field A]
  [Field B]
  [Algebra A B]
  [FiniteDimensional A B]
  [IsGalois A B]

end Ring

section Schemes

variable (K : Type) [Field K]

variable (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B] [Algebra A B]
  [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]

variable [FiniteDimensional A B]
  [IsGalois A B]

/-- $\mathbb G_m$ is Čech-acyclic for a Galois covering of a norm-surjective field -/
theorem _root_.solution {C : ∀ (L : Type) [Field L], Prop} (hC : NormClass C) (hA : C A) :
    Cech.CechAcyclic (galoisFamily K A B) (Gm (SpecK K)).obj := by
  intro m c hc
  have hc' : dU A B (m + 1) (gmEquiv K A B (m + 1) (fun _ ↦ PUnit.unit) (c (fun _ ↦ PUnit.unit))) =
      0 := by
    rw [← gmEquiv_dC K A B (m + 1) c (fun _ ↦ PUnit.unit), hc]
    exact map_zero _
  obtain ⟨b', hb'⟩ := dU_exact A B hC hA m _ hc'
  refine ⟨fun σ ↦ (gmEquiv K A B m σ).symm b', funext fun σ ↦ ?_⟩
  apply (gmEquiv K A B (m + 1) σ).injective
  rw [gmEquiv_dC]
  change dU A B m (gmEquiv K A B m _ ((gmEquiv K A B m _).symm b')) = _
  rw [AddEquiv.apply_symm_apply, hb']
  rfl

end Schemes

end WeilConjectures.Etale.GaloisCech
end

end
