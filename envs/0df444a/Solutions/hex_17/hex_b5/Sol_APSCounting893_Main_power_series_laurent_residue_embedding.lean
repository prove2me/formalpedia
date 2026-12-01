-- Prove2me | solution 1 for APSCounting893.Main.power_series_laurent_residue_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:52:08.865655+00:00
-- url     : https://prove2.me/submissions/cb4990b9-939a-4ea0-92d4-881e70c2d7d6

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_power_series_value_nonnegative {K:Type} [Field K]
    (D:LaurentValuationData K) (p:PowerSeries K) :
    0≤D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
      (HahnSeries.ofPowerSeries ℤ K p)) := by
  rw [D.base_order,HahnSeries.ofPowerSeries_apply,HahnSeries.orderTop_embDomain]
  generalize (HahnSeries.toPowerSeries.symm p).orderTop=z
  cases z <;> simp
noncomputable def laurentPowerSeriesMap {K:Type} [Field K] (D:LaurentValuationData K) :
    PowerSeries K →+* D.ring :=
  (((algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
    (HahnSeries.ofPowerSeries ℤ K)).codRestrict D.ring.toSubring (by
      intro p
      change 0≤D.valuation _
      exact laurent_power_series_value_nonnegative D p))
lemma laurent_power_series_map_underlying {K:Type} [Field K] (D:LaurentValuationData K)
    (p:PowerSeries K) :
    (laurentPowerSeriesMap D p).val=
      algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.ofPowerSeries ℤ K p) := rfl
lemma laurent_power_series_map_constant {K:Type} [Field K] (D:LaurentValuationData K) (c:K) :
    laurentPowerSeriesMap D (PowerSeries.C c)=D.coefficient c := by
  apply Subtype.ext
  simp only [laurent_power_series_map_underlying,HahnSeries.ofPowerSeries_C,
    LaurentValuationData.coefficient_val]
  rfl
lemma laurent_power_series_map_parameter {K:Type} [Field K] (D:LaurentValuationData K) :
    laurentPowerSeriesMap D PowerSeries.X=D.parameter := by
  apply Subtype.ext
  rw [laurent_power_series_map_underlying,HahnSeries.ofPowerSeries_X]
  rfl
lemma laurent_power_series_map_residue {K:Type} [Field K] (D:LaurentValuationData K)
    (p:PowerSeries K) : D.residue (laurentPowerSeriesMap D p)=p.constantCoeff := by
  have hDiv:PowerSeries.X ∣ p-PowerSeries.C p.constantCoeff := by
    apply PowerSeries.X_dvd_iff.mpr
    simp
  obtain ⟨q,hq⟩:=hDiv
  have hVal:0 < D.valuation (laurentPowerSeriesMap D (p-PowerSeries.C p.constantCoeff)).val := by
    rw [hq,map_mul]
    change 0 < D.valuation ((laurentPowerSeriesMap D PowerSeries.X).val*(laurentPowerSeriesMap D q).val)
    rw [D.valuation.map_mul,laurent_power_series_map_parameter,LaurentValuationData.parameter_order]
    have hNonnegative:=laurent_power_series_value_nonnegative D q
    change 0 < 1+D.valuation
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.ofPowerSeries ℤ K q))
    exact lt_of_lt_of_le (by norm_num: (0:WithTop ℚ) < 1) (le_add_of_nonneg_right hNonnegative)
  have hRes: D.residue (laurentPowerSeriesMap D (p-PowerSeries.C p.constantCoeff))=0 :=
    (D.residue_positive _).mpr hVal
  simp only [map_sub,laurent_power_series_map_constant,LaurentValuationData.residue_coefficient] at hRes
  exact sub_eq_zero.mp hRes
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma power_series_laurent_residue_embedding_proof (K:Type) [Field K] (D:LaurentValuationData K) :
    ∃iota:PowerSeries K →+* D.ring,Function.Injective iota ∧
      (∀p:PowerSeries K,(iota p).val=
        algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.ofPowerSeries ℤ K p)) ∧
      (∀p:PowerSeries K,D.residue (iota p)=p.constantCoeff) ∧
      iota.comp PowerSeries.C=D.coefficient ∧ iota PowerSeries.X=D.parameter := by
  refine ⟨laurentPowerSeriesMap D,?_,laurent_power_series_map_underlying D,
    laurent_power_series_map_residue D,?_,laurent_power_series_map_parameter D⟩
  · intro p q h
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    apply (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective
    exact congrArg Subtype.val h
  · apply RingHom.ext
    intro c
    exact laurent_power_series_map_constant D c
end APSCounting893.Main
end Component_2

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution (K:Type) [Field K] (D:LaurentValuationData K) :
    ∃iota:PowerSeries K →+* D.ring,Function.Injective iota ∧
      (∀p:PowerSeries K,(iota p).val=
        algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.ofPowerSeries ℤ K p)) ∧
      (∀p:PowerSeries K,D.residue (iota p)=p.constantCoeff) ∧
      iota.comp PowerSeries.C=D.coefficient ∧ iota PowerSeries.X=D.parameter := by
  exact power_series_laurent_residue_embedding_proof K D

