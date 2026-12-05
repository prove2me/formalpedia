-- Prove2me | solution 1 for WeilConjectures.Etale.isSeparable_residueField_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:22:05.941727+00:00
-- url     : https://prove2.me/submissions/eb12fc3c-36c5-457e-bb83-49f9ac78b60b

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isSeparable_residueField_of_ringEquiv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open IsLocalRing

namespace WeilConjectures.Etale

/-- Separability of residue field extensions is invariant under isomorphism -/
theorem _root_.solution
    {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing R'] [IsLocalRing S']
    [Algebra R S] [Algebra R' S'] [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap R' S')]
    (φ : R ≃+* R') (ψ : S ≃+* S')
    (hc : (algebraMap R' S').comp φ.toRingHom = ψ.toRingHom.comp (algebraMap R S))
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)] :
    Algebra.IsSeparable (ResidueField R') (ResidueField S') := by
  refine Algebra.IsSeparable.of_equiv_equiv (ResidueField.mapEquiv φ) (ResidueField.mapEquiv ψ) ?_
  refine RingHom.ext fun x => ?_
  obtain ⟨r, rfl⟩ := residue_surjective x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, ResidueField.mapEquiv_apply,
    ResidueField.map_residue, ResidueField.algebraMap_residue]
  exact congrArg (residue S') (RingHom.congr_fun hc r)

end WeilConjectures.Etale

end
