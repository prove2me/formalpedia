-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.finrank_atPrime_fibre_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:58.78356+00:00
-- url     : https://prove2.me/submissions/44a2b227-b225-430e-b153-82e9577645a1

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Theorems.hex_30.hex_63.Thm_WeilConjectures_Etale_TraceFlat_finrank_atPrime_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.finrank_atPrime_fibre_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.TraceFlat

/-- Lengths of local factors of a fibre over a field -/
theorem _root_.solution {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Module.Finite K S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal (p.Fiber S)) [q.IsPrime] :
    Module.finrank K (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)) =
      Module.finrank K (Localization.AtPrime p) *
        Module.finrank p.ResidueField (Localization.AtPrime q) := by
  let r := q.comap (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField))
  let : r.IsPrime := Ideal.comap_isPrime _ q
  let : r.LiesOver p := inferInstance
  let := Localization.AtPrime.algebraOfLiesOver p r
  let Rp := Localization.AtPrime p
  let Sr := Localization.AtPrime r
  let k := p.ResidueField
  have hm : (IsLocalRing.maximalIdeal Rp).map (algebraMap Rp Sr) = p.map (algebraMap R Sr) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := p), Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e : Localization.AtPrime q ≃ₐ[Rp] k ⊗[Rp] Sr :=
    (Ideal.Fiber.localizationAlgEquivQuotient p q).trans
      ((Ideal.quotientEquivAlgOfEq Rp hm).symm.trans
        ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor Sr
          (IsLocalRing.maximalIdeal Rp)).restrictScalars Rp))
  have hk : Function.Surjective (algebraMap Rp k) := IsLocalRing.residue_surjective
  have hdim : Module.finrank k (Localization.AtPrime q) = Module.finrank k (k ⊗[Rp] Sr) :=
    (e.toLinearEquiv.extendScalarsOfSurjective hk).finrank_eq
  exact (finrank_atPrime_comp (K := K) p r).trans
    (congrArg (fun n ↦ Module.finrank K Rp * n) hdim.symm)

end WeilConjectures.Etale.TraceFlat
end

end
