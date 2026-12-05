-- Prove2me | solution 1 for WeilConjectures.Etale.exists_separable_forall_splits_nonempty_algHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:56.400702+00:00
-- url     : https://prove2.me/submissions/e8b49698-89d8-42b3-9ba6-9214de6fe75a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_separable_forall_splits_nonempty_algHom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open Polynomial IntermediateField

namespace WeilConjectures.Etale

universe u v w x

/-- A finite separable extension embeds in every field where a fixed separable polynomial splits -/
theorem _root_.solution (k : Type u) (K : Type v) (L : Type w)
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Algebra.IsAlgebraic k K] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ h : k[X], h.Separable ∧ ∀ (M : Type x) [Field M] [Algebra K M] [Algebra k M]
      [IsScalarTower k K M], (h.map (algebraMap k M)).Splits → Nonempty (L →ₐ[K] M) := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K L
  have : Algebra.IsAlgebraic K L := inferInstance
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.trans k K L
  let q := ringExpChar k
  have : ExpChar k q := ringExpChar.expChar k
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  obtain ⟨n, hn⟩ := (isPurelyInseparable_iff_pow_mem (separableClosure k L) q).1 inferInstance β
  set γ := β ^ q ^ n
  have hγk : IsSeparable k γ := by
    obtain ⟨c, hc⟩ := hn
    rw [← hc]
    exact (mem_separableClosure_iff.1 c.2)
  have hβK : IsSeparable K β := Algebra.IsSeparable.isSeparable K β
  have hadj : K⟮γ⟯ = ⊤ := by
    rw [← adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable K L hβK q n, hβ]
  refine ⟨minpoly k γ, hγk, fun M _ _ _ _ hspl ↦ ?_⟩
  have hγint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ

  have hdvd : minpoly K γ ∣ (minpoly k γ).map (algebraMap k K) :=
    minpoly.dvd K γ (by rw [aeval_map_algebraMap, minpoly.aeval])
  have hdvdM : (minpoly K γ).map (algebraMap K M) ∣ (minpoly k γ).map (algebraMap k M) := by
    rw [IsScalarTower.algebraMap_eq k K M, ← Polynomial.map_map]
    exact Polynomial.map_dvd _ hdvd
  have hne : (minpoly k γ).map (algebraMap k M) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hγk.isIntegral)
  have hsplK : ((minpoly K γ).map (algebraMap K M)).Splits := hspl.of_dvd hne hdvdM
  have hdeg : ((minpoly K γ).map (algebraMap K M)).natDegree ≠ 0 := by
    rw [natDegree_map]
    exact (minpoly.natDegree_pos hγint).ne'
  obtain ⟨y, hy⟩ := hsplK.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdeg)
  have hyroot : y ∈ (minpoly K γ).aroots M := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hγint, ?_⟩
    rwa [aeval_def, eval₂_eq_eval_map]
  let φ : K⟮γ⟯ →ₐ[K] M := (algHomAdjoinIntegralEquiv K hγint).symm ⟨y, hyroot⟩
  exact ⟨φ.comp ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv).symm.toAlgHom⟩

end WeilConjectures.Etale

end
