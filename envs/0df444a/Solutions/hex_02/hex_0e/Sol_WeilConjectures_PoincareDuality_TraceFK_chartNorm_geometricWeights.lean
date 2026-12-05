-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_geometricWeights
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:21.443919+00:00
-- url     : https://prove2.me/submissions/3b40ba06-7685-41c1-98d8-0422a33d300e

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_16.hex_a9.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveNormSplit
import Theorems.hex_b7.hex_50.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_eq_residue_pow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_geometricWeights`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem chartNorm_mulSingle {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Module.Finite K (B i)] (i : ι) (x : B i) :
    Algebra.norm K (Pi.mulSingle i x) = Algebra.norm K x := by
  let V := ∀ j : {j // j ≠ i}, B j
  let e : (∀ j, B j) ≃ₗ[K] B i × V :=
    { toEquiv := Equiv.piSplitAt i B
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f := Algebra.lmul K (∀ j, B j) (Pi.mulSingle i x)
  let g := Algebra.lmul K (B i) x
  have hf : (e : (∀ j, B j) →ₗ[K] B i × V) ∘ₗ f ∘ₗ
      (e.symm : B i × V →ₗ[K] (∀ j, B j)) = LinearMap.prodMap g (LinearMap.id (R := K)) := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    change e (f (e.symm (e y))) = LinearMap.prodMap g LinearMap.id (e y)
    rw [LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · change (Pi.mulSingle i x) i * y i = x * y i
      rw [Pi.mulSingle_eq_same]
    · funext j
      change (Pi.mulSingle i x) j.val * y j.val = y j.val
      rw [Pi.mulSingle_eq_of_ne j.property, one_mul]
  change f.det = g.det
  rw [← LinearMap.det_conj f e, hf, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [Module.Finite K B]

omit [IsAlgClosed K] [Module.Finite K B] in
private theorem character_residue (β : B →ₐ[K] K) (p : PrimeSpectrum B)
    (hp : RingHom.ker β.toRingHom = p.asIdeal) (x : B) :
    let L := Localization.AtPrime p.asIdeal
    IsLocalRing.residue L (algebraMap B L x) =
      IsLocalRing.residue L (algebraMap K L (β x)) := by
  let L := Localization.AtPrime p.asIdeal
  change IsLocalRing.residue L (algebraMap B L x) =
    IsLocalRing.residue L (algebraMap K L (β x))
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsScalarTower.algebraMap_apply K B L, ← map_sub, ← Localization.AtPrime.map_eq_maximalIdeal]
  apply Ideal.mem_map_of_mem
  rw [← hp, RingHom.mem_ker]
  change β (x - algebraMap K B (β x)) = 0
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]

/-- The norm of an Artinian algebra over an algebraically closed field -/
theorem _root_.solution (x : B) :
    let : IsArtinianRing B := IsArtinianRing.of_finite K B
    let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
    let : Fintype (B →ₐ[K] K) := Fintype.ofEquiv (PrimeSpectrum B) (pointPrimeEquiv K B).symm
    Algebra.norm K x = ∏ β : B →ₐ[K] K, β x ^ pointWeight β := by
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let E := pointPrimeEquiv K B
  let : Fintype (B →ₐ[K] K) := Fintype.ofEquiv (PrimeSpectrum B) E.symm
  let L (p : PrimeSpectrum B) := Localization.AtPrime p.asIdeal
  let e : B ≃ₐ[K] ∀ p : PrimeSpectrum B, L p :=
    (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars K
  have (p : PrimeSpectrum B) : Module.Finite K (L p) :=
    Module.Finite.of_surjective (Algebra.algHom K B (L p)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (L p))
  rw [← Algebra.norm_eq_of_algEquiv e x, chartNorm_pi]
  apply Fintype.prod_equiv E.symm
  intro p
  let β := E.symm p
  have hp : RingHom.ker β.toRingHom = p.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (E.apply_symm_apply p)
  have hw : pointWeight β = Module.finrank K (L p) :=
    congrArg (fun q : PrimeSpectrum B ↦ Module.finrank K (L q)) (E.apply_symm_apply p)
  change Algebra.norm K (e x p) = β x ^ pointWeight β
  rw [hw]
  change Algebra.norm K (PrimeSpectrum.toPiLocalizationEquiv B x p) =
    β x ^ Module.finrank K (L p)
  rw [PrimeSpectrum.toPiLocalizationEquiv_apply_apply]
  exact chartNorm_eq_residue_pow _ _ (character_residue β p hp x)

open scoped TensorProduct

end WeilConjectures.PoincareDuality.TraceFK
end

end
