-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.finrank_atPrime_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:44.660142+00:00
-- url     : https://prove2.me/submissions/59fce75c-7c43-4120-b1af-2f61a13a0c4d

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.finrank_atPrime_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat

/-- Ranks of localizations of a flat finite algebra over a field multiply along a prime -/
theorem _root_.solution {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Module.Finite K S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    letI := Localization.AtPrime.algebraOfLiesOver p q
    Module.finrank K (Localization.AtPrime q) =
      Module.finrank K (Localization.AtPrime p) *
        Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
          (IsLocalRing.ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p]
            Localization.AtPrime q) := by
  letI := Localization.AtPrime.algebraOfLiesOver p q
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : IsArtinianRing S := isArtinian_of_tower K inferInstance
  let : Module.Finite R S := Module.Finite.of_restrictScalars_finite K R S
  let : Module.Finite R Sq :=
    Module.Finite.of_surjective ((Algebra.linearMap S Sq).restrictScalars R)
      (IsArtinianRing.localization_surjective q.primeCompl Sq)
  let : Module.Finite Rp Sq := Module.Finite.of_restrictScalars_finite R Rp Sq
  let : Module.Free Rp Sq := Module.free_of_flat_of_isLocalRing
  rw [Module.finrank_baseChange]
  exact (Module.finrank_mul_finrank K Rp Sq).symm

end WeilConjectures.Etale.TraceFlat
end

end
