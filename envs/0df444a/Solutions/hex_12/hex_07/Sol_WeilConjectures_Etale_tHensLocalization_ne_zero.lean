-- Prove2me | solution 1 for WeilConjectures.Etale.tHensLocalization_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:23.489384+00:00
-- url     : https://prove2.me/submissions/cf2f6d69-b611-4f65-8d51-78084bfe42ca

import Mathlib
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHensLocalization_ne_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- A nonzero element of $A$ stays nonzero in $A\{t\}$ localized -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [HenselianLocalRing A]
    [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0)
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R] [IsDomain R] :
    algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π) ≠ 0 := by
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  haveI : Module.Flat A (THens A (maximalIdeal A)) := tBase_flat A _
  haveI : IsDomain (THens A (maximalIdeal A)) := isDomain_tHens A _
  haveI : FaithfulSMul A (THens A (maximalIdeal A)) :=
    Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  have h1 : tBase A (maximalIdeal A) π ≠ 0 := fun h ↦
    hπ0 (FaithfulSMul.algebraMap_injective A (THens A (maximalIdeal A))
      (h.trans (map_zero _).symm))
  have hM : p.primeCompl.map (tBase A (maximalIdeal A)) ≤ nonZeroDivisors _ := by
    rintro _ ⟨s, hs, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h ↦ hs ?_
    have : s = 0 := FaithfulSMul.algebraMap_injective A (THens A (maximalIdeal A))
      (h.trans (map_zero _).symm)
    exact this ▸ p.zero_mem
  exact fun h ↦ h1 ((IsLocalization.injective R hM) (h.trans (map_zero _).symm))

end WeilConjectures.Etale
end

end
