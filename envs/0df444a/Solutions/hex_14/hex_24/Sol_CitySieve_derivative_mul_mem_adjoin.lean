-- Prove2me | solution 1 for CitySieve.derivative_mul_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-05T02:32:24.541502+00:00
-- url     : https://prove2.me/submissions/b1081200-323e-42b5-b9f1-efc0e15f1502

import Mathlib
import Definitions.hex_b8.hex_62.Def_CitySieve


namespace CitySieve

open Polynomial IntermediateField

theorem derivative_mul_mem_adjoin' (f : ℤ[X]) (hmonic : f.Monic) (hirr : Irreducible f)
    (θ : ℂ) (hθ : aeval θ f = 0) (γ : ℂ) (hγ : γ ∈ IntermediateField.adjoin ℚ ({θ} : Set ℂ))
    (hint : IsIntegral ℤ γ) :
    aeval θ (derivative f) * γ ∈ Algebra.adjoin ℤ ({θ} : Set ℂ) := by
  have hθZ : IsIntegral ℤ θ := ⟨f, hmonic, by rwa [← aeval_def]⟩
  have hθQ : IsIntegral ℚ θ := hθZ.tower_top
  -- the minimal polynomial over ℚ is the image of `f`
  have hirrQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hmonic.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hminθ : f.map (algebraMap ℤ ℚ) = minpoly ℚ θ :=
    minpoly.eq_of_irreducible_of_monic hirrQ (by rw [aeval_map_algebraMap]; exact hθ)
      (hmonic.map _)
  set L := ℚ⟮θ⟯
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hθQ
  set x : L := AdjoinSimple.gen ℚ θ
  have hxval : (x : ℂ) = θ := AdjoinSimple.coe_gen ℚ θ
  have hx : Algebra.adjoin ℚ {x} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis hθQ).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  -- `val : L → ℂ` as a `ℤ`-algebra hom
  let ι : L →ₐ[ℤ] ℂ := (IsScalarTower.toAlgHom ℚ L ℂ).restrictScalars ℤ
  have hι : ∀ z : L, ι z = (z : ℂ) := fun _ => rfl
  have hιinj : Function.Injective ι := fun a b h => Subtype.ext h
  have hxZ : IsIntegral ℤ x := (isIntegral_algHom_iff ι hιinj).mp (by rw [hι, hxval]; exact hθZ)
  have hdual := traceForm_dualSubmodule_adjoin ℤ ℚ hx hxZ
  set γ' : L := ⟨γ, hγ⟩
  have hγ'Z : IsIntegral ℤ γ' := (isIntegral_algHom_iff ι hιinj).mp hint
  have hminx : minpoly ℚ x = f.map (algebraMap ℤ ℚ) := by
    rw [hminθ, ← hxval]; exact IntermediateField.minpoly_eq x
  -- `γ'` lies in the trace dual of `ℤ[x]`
  have hmem : γ' ∈ (Algebra.traceForm ℚ L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hzZ : IsIntegral ℤ z := by
      have : Algebra.adjoin ℤ {x} ≤ integralClosure ℤ L := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hxZ
      exact this hz
    have htr : IsIntegral ℤ (Algebra.trace ℚ L (γ' * z)) :=
      Algebra.isIntegral_trace (hγ'Z.mul hzZ)
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
    exact ⟨k, hk⟩
  rw [hdual, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨w, hw, hwγ⟩ := hmem
  have hder : aeval x (derivative (minpoly ℚ x)) = aeval x (derivative f) := by
    rw [hminx, derivative_map, aeval_map_algebraMap]
  have hne : aeval x (derivative (minpoly ℚ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hder] at hne hwγ
  have hprod : aeval x (derivative f) * γ' = w := by
    rw [← hwγ, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  -- transport to ℂ
  have hwC : ι w ∈ Algebra.adjoin ℤ ({θ} : Set ℂ) := by
    have : ι w ∈ (Algebra.adjoin ℤ ({x} : Set L)).map ι := Subalgebra.mem_map.mpr ⟨w, hw, rfl⟩
    rwa [AlgHom.map_adjoin_singleton, hι, hxval] at this
  have : ι (aeval x (derivative f) * γ') = aeval θ (derivative f) * γ := by
    rw [map_mul, show ι (aeval x (derivative f)) = aeval (ι x) (derivative f) from
      (aeval_algHom_apply ι x _).symm, hι, hxval]; rfl
  rw [← this, hprod]; exact hwC

end CitySieve

open CitySieve
open Polynomial



theorem solution (f : ℤ[X]) (hmonic : f.Monic) (hirr : Irreducible f)
    (θ : ℂ) (hθ : aeval θ f = 0) (γ : ℂ) (hγ : γ ∈ IntermediateField.adjoin ℚ ({θ} : Set ℂ))
    (hint : IsIntegral ℤ γ) :
    aeval θ (derivative f) * γ ∈ Algebra.adjoin ℤ ({θ} : Set ℂ) := by
  apply CitySieve.derivative_mul_mem_adjoin' <;> assumption
