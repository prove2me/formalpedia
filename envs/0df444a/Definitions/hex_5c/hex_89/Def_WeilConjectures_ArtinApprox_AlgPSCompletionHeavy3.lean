-- Prove2me | Definitions.hex_5c.hex_89.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy3
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletionHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:18.233263+00:00
-- url     : https://prove2.me/theorems/5c89397d-0599-57ff-a0ee-6e1cfaea6cc4
-- title:
--   The completion of $K\langle x\rangle$ is $K[[x]]$
-- statement:
--   For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. The file proves that `quotientPowMap k` is bijective and introduces:
--
--   - `quotientPowEquiv k`: the ring isomorphism $K\langle x\rangle/\mathfrak m^k\cong K[[x]]/(x)^k$;
--   - `mvPowerSeriesToCompletion`: the inverse map $K[[x]]\to\widehat{K\langle x\rangle}$;
--   - `completionEquiv`: the ring isomorphism $\widehat{K\langle x\rangle}\cong K[[x]]$, compatible with $\iota$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_27.hex_15.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy1
import Definitions.hex_72.hex_1b.Def_WeilConjectures_ArtinApprox_AlgPSCompletionHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The completion of $K\langle x\rangle$ is $K[[x]]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable (K : Type u) [Field K] (n : ℕ)

theorem quotientPowMap_bijective (k : ℕ) : Function.Bijective (quotientPowMap K n k) := by
  refine ⟨Ideal.quotientMap_injective' (comap_pow_le K n k), fun z ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨Ideal.Quotient.mk _
    (algebraMap (MvPolynomial (Fin n) K) (AlgPS K n) (MvPowerSeries.truncTotal k f)), ?_⟩
  rw [quotientPowMap_mk, toMvPowerSeries_algebraMap, Ideal.Quotient.eq]
  refine MvPowerSeries.mem_pow_span_X_of_coeff_eq_zero k _ fun d hd ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]

/-- The ring isomorphism `K⟨x⟩ ⧸ 𝔪^k ≃ K[[x]] ⧸ (x)^k`. -/
def quotientPowEquiv (k : ℕ) :
    AlgPS K n ⧸ maximalIdeal (AlgPS K n) ^ k ≃+* MvPowerSeries (Fin n) K ⧸ spanX K n ^ k :=
  RingEquiv.ofBijective _ (quotientPowMap_bijective K n k)

theorem quotientPowEquiv_apply (k : ℕ) (z : AlgPS K n ⧸ maximalIdeal (AlgPS K n) ^ k) :
    quotientPowEquiv K n k z = quotientPowMap K n k z := rfl

theorem factorPow_comp_quotientPowEquiv_symm_comp_mk {m k : ℕ} (hle : m ≤ k) :
    (Ideal.Quotient.factorPow (maximalIdeal (AlgPS K n)) hle).comp
      (((quotientPowEquiv K n k).symm : _ →+* _).comp (Ideal.Quotient.mk (spanX K n ^ k))) =
    ((quotientPowEquiv K n m).symm : _ →+* _).comp (Ideal.Quotient.mk (spanX K n ^ m)) :=
  RingHom.ext fun f ↦ by
    apply (quotientPowEquiv K n m).injective
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    rw [RingEquiv.apply_symm_apply, quotientPowEquiv_apply, ← factorPow_quotientPowMap,
      ← quotientPowEquiv_apply, RingEquiv.apply_symm_apply, Ideal.Quotient.factor_mk]

/-- The ring map `K[[x]] →` completion of `K⟨x⟩`. -/
def mvPowerSeriesToCompletion : MvPowerSeries (Fin n) K →+* AlgPSCompletion K n :=
  AdicCompletion.liftRingHom (maximalIdeal (AlgPS K n))
    (fun k ↦ ((quotientPowEquiv K n k).symm : _ →+* _).comp (Ideal.Quotient.mk (spanX K n ^ k)))
    (fun hle ↦ factorPow_comp_quotientPowEquiv_symm_comp_mk K n hle)

theorem evalₐ_mvPowerSeriesToCompletion (k : ℕ) (f : MvPowerSeries (Fin n) K) :
    AdicCompletion.evalₐ (maximalIdeal (AlgPS K n)) k (mvPowerSeriesToCompletion K n f) =
      (quotientPowEquiv K n k).symm (Ideal.Quotient.mk _ f) :=
  AdicCompletion.evalₐ_liftRingHom _ _
    (fun hle ↦ factorPow_comp_quotientPowEquiv_symm_comp_mk K n hle) k f

theorem completionToMvPowerSeries_bijective :
    Function.Bijective (completionToMvPowerSeries K n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun f ↦ ?_⟩
  · refine AdicCompletion.ext_evalₐ fun k ↦ ?_
    apply (quotientPowMap_bijective K n k).1
    rw [← mk_completionToMvPowerSeries, hz, map_zero, map_zero, map_zero]
  · refine ⟨mvPowerSeriesToCompletion K n f, eq_of_forall_sub_mem_pow K n fun k ↦ ?_⟩
    rw [← Ideal.Quotient.eq, mk_completionToMvPowerSeries, evalₐ_mvPowerSeriesToCompletion,
      ← quotientPowEquiv_apply, RingEquiv.apply_symm_apply]

/-- The ring isomorphism between the completion of `K⟨x⟩` and `K[[x]]`. -/
def completionEquiv : AlgPSCompletion K n ≃+* MvPowerSeries (Fin n) K :=
  RingEquiv.ofBijective _ (completionToMvPowerSeries_bijective K n)

theorem completionEquiv_algebraMap (a : AlgPS K n) :
    completionEquiv K n (algebraMap (AlgPS K n) (AlgPSCompletion K n) a) =
      toMvPowerSeries K n a := by
  refine eq_of_forall_sub_mem_pow K n fun k ↦ ?_
  rw [← Ideal.Quotient.eq]
  change Ideal.Quotient.mk _ (completionToMvPowerSeries K n _) = _
  rw [mk_completionToMvPowerSeries, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
    AdicCompletion.evalₐ_of, quotientPowMap_mk]

variable {K n}

end WeilConjectures.ArtinApprox


