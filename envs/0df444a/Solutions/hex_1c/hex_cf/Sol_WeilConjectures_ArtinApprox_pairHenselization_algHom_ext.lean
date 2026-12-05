-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.pairHenselization_algHom_ext
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:36.734514+00:00
-- url     : https://prove2.me/submissions/4ace1b34-6b9e-420e-b2e6-55b5188cadc6

import Mathlib
import Definitions.hex_4f.hex_76.Def_WeilConjectures_ArtinApprox_AlgPSUniv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.pairHenselization_algHom_ext`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing
open WeilConjectures.Etale WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

section Universal

variable {A : Type u} [CommRing A] (I : Ideal A)
variable {R : Type u} [CommRing R] [Algebra A R]

variable {I}

variable [HenselianLocalRing R] (hIR : I.map (algebraMap A R) ≤ maximalIdeal R)

include hIR in

/-- Maps out of the henselization to a henselian local ring are unique -/
theorem _root_.solution (ψ₁ ψ₂ : pairHenselization I →ₐ[A] R) : ψ₁ = ψ₂ := by
  have key : ∀ (ψ : pairHenselization I →ₐ[A] R) (j : PairNbhd I),
      ψ.comp (colimit.ι (pairAlg I) j).hom = levelLift hIR j := fun ψ j ↦ by
    refine eq_levelLift hIR _ ?_
    rw [← AlgHom.comp_assoc, mkₐ_comp_eq_of_le hIR, AlgHom.comp_assoc, counitₐ_comp_ι]
  have h : homOf (pairHenselization I) ψ₁ = homOf (pairHenselization I) ψ₂ := by
    refine colimit.hom_ext fun j ↦ CommAlgCat.hom_ext ?_
    rw [CommAlgCat.hom_comp, CommAlgCat.hom_comp]
    exact (key ψ₁ j).trans (key ψ₂ j).symm
  exact congrArg CommAlgCat.Hom.hom h

end Universal

end WeilConjectures.ArtinApprox
end

end
