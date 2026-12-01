-- Prove2me | solution 1 for APSCounting893.Main.general_curve_prescribed_laurent_branch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:05:33.984208+00:00
-- url     : https://prove2.me/submissions/661b8d34-3f66-4938-83d5-d81d6bdafb12

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Regular.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Theorems.hex_17.hex_b5.Thm_APSCounting893_Main_power_series_laurent_residue_embedding
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_84.hex_7c.Thm_ValuationSubring_exists_ringHom_comp_eq_of_moduleFinite_of_flat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma curve_parameter_special_fiber_finite
    {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] (hdim : ringKrullDim B = 1)
    (t : B) (ht : t ≠ 0) :
    Module.Finite K (B ⧸ (Ideal.span {t} : Ideal B)) := by
  let I : Ideal B := Ideal.span {t}
  let q : B →+* B ⧸ I := Ideal.Quotient.mk I
  have hdim1 : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim.le
  have hMax := Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim1
  apply (Module.finite_iff_krullDimLE_zero K (B ⧸ I)).mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro P hP
  letI : P.IsPrime := hP
  let Q : Ideal B := P.comap q
  have hQ : Q.IsPrime := Ideal.comap_isPrime q P
  have htQ : t ∈ Q := by
    change q t ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)]
    exact P.zero_mem
  have hQne : Q ≠ ⊥ := by
    intro h
    exact ht (by simpa only [h, Ideal.mem_bot] using htQ)
  have hQM : Q.IsMaximal := hMax Q hQne hQ
  letI : Q.IsMaximal := hQM
  have hPMap : Q.map q = P := Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective P
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective hQM with htop | hm
  · exact False.elim (hP.ne_top (hPMap.symm.trans htop))
  · simpa only [hPMap] using hm
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open scoped TensorProduct
lemma tensor_parameter_special_fiber_finite
    {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra A B] (t : A)
    [Module.Finite A (B ⧸ (Ideal.span {algebraMap A B t} : Ideal B))] :
    Module.Finite R ((R ⊗[A] B) ⧸
      (Ideal.span {algebraMap R (R ⊗[A] B) (algebraMap A R t)} : Ideal (R ⊗[A] B))) := by
  let I : Ideal B := Ideal.span {algebraMap A B t}
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := A) R B R I
  have hIdeal : I.map (Algebra.TensorProduct.includeRight : B →ₐ[A] R ⊗[A] B) =
      Ideal.span {algebraMap R (R ⊗[A] B) (algebraMap A R t)} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A R (R ⊗[A] B)]
  rw [← hIdeal]
  exact Module.Finite.equiv e.toLinearEquiv
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma adic_separated_quotient_isHausdorff {S:Type} [CommRing S] (I:Ideal S) :
    IsHausdorff (I.map (Ideal.Quotient.mk (⨅n:ℕ,I^n))) (S ⧸ (⨅n:ℕ,I^n)) := by
  let J:Ideal S:=⨅n:ℕ,I^n
  let q:S →+* S ⧸ J:=Ideal.Quotient.mk J
  constructor
  intro x hx
  obtain ⟨s,rfl⟩:=Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change s∈⨅n:ℕ,I^n
  rw [Ideal.mem_iInf]
  intro n
  have hm:=hx n
  rw [SModEq.sub_mem,sub_zero] at hm
  have hMem:q s∈(I.map q)^n := by
    simpa only [Ideal.smul_top_eq_map,Algebra.algebraMap_self,Ideal.map_id,Submodule.restrictScalars_mem] using hm
  rw [←Ideal.map_pow] at hMem
  have hPre:s∈((I^n).map q).comap q:=hMem
  rw [Ideal.comap_map_of_surjective q (Ideal.Quotient.mk_surjective) (I^n),
    ←RingHom.ker_eq_comap_bot] at hPre
  have hKer:RingHom.ker q=J:=Ideal.mk_ker
  rw [hKer] at hPre
  have hJ:J≤I^n:=iInf_le (fun n:ℕ=>I^n) n
  simpa only [sup_of_le_left hJ] using hPre
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma principal_adic_intersection_saturated {S : Type} [CommRing S]
    (u : S) (hu : IsRegular u) (x : S)
    (hx : u * x ∈ ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n) :
    x ∈ ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n := by
  rw [Ideal.mem_iInf] at hx ⊢
  intro n
  have hn := hx (n + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn ⊢
  obtain ⟨y, hy⟩ := hn
  refine ⟨y, ?_⟩
  apply hu.left
  calc
    u * x = u ^ (n + 1) * y := hy
    _ = u * (u ^ n * y) := by rw [pow_succ']; ring

lemma principal_adic_separated_quotient_regular {S : Type} [CommRing S]
    (u : S) (hu : IsRegular u) :
    IsRegular (Ideal.Quotient.mk (⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n) u) := by
  let J : Ideal S := ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n
  let q : S →+* S ⧸ J := Ideal.Quotient.mk J
  have hinj : Function.Injective (fun x : S ⧸ J => q u * x) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply principal_adic_intersection_saturated u hu (a - b)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (u * (a - b)) = 0
    simpa only [map_mul, map_sub, mul_sub, sub_eq_zero] using hxy
  refine ⟨hinj, ?_⟩
  intro a b hab
  apply hinj
  change a * q u = b * q u at hab
  simpa only [mul_comm] using hab
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma adic_separated_dvr_torsionFree
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    (π : R) (hπ : Irreducible π) :
    Module.IsTorsionFree R
      (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) := by
  let J : Ideal S := ⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n
  let C := S ⧸ J
  have hRegular : IsRegular (algebraMap R S π) := by
    have hi := smul_right_injective S hπ.ne_zero
    constructor
    · intro a b hab
      apply hi
      simpa only [Algebra.smul_def] using hab
    · intro a b hab
      apply hi
      simpa only [Algebra.smul_def, mul_comm] using hab
  have hq : IsRegular (algebraMap R C π) :=
    principal_adic_separated_quotient_regular _ hRegular
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  have hu : IsUnit (algebraMap R C (u : R)) := (Units.isUnit u).map _
  have hPow := IsRegular.pow n hq
  have hMul : IsRegular (algebraMap R C ((u : R) * π ^ n)) := by
    rw [map_mul, map_pow]
    exact hu.isRegular.mul hPow
  apply hMul.left
  simpa only [Algebra.smul_def, mul_zero] using h
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma adic_separated_quotient_finite
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) [IsAdicComplete I R]
    [Module.Finite R (S ⧸ I.map (algebraMap R S))] :
    Module.Finite R (S ⧸ (⨅ n : ℕ, (I.map (algebraMap R S)) ^ n)) := by
  let H : Ideal S := I.map (algebraMap R S)
  let J : Ideal S := ⨅ n : ℕ, H ^ n
  let C := S ⧸ J
  let q : S →ₐ[R] C := Ideal.Quotient.mkₐ R J
  let H' : Ideal C := I.map (algebraMap R C)
  have hMap : H.map q.toRingHom = H' := by
    rw [Ideal.map_map]
    congr 1
  letI : IsHausdorff H' C := by
    have hh := adic_separated_quotient_isHausdorff H
    change IsHausdorff (H.map q.toRingHom) C at hh
    rwa [hMap] at hh
  letI : IsHausdorff I C := (IsHausdorff.map_algebraMap_iff (S := C)).mp (inferInstance : IsHausdorff H' C)
  have hLe : H ≤ H'.comap q.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, hMap]
  let f : S ⧸ H →ₐ[R] C ⧸ H' := Ideal.quotientMapₐ H' q hLe
  have hSurj : Function.Surjective f := Ideal.quotientMap_surjective (H := hLe) Ideal.Quotient.mk_surjective
  letI : Module.Finite R (C ⧸ H') := Module.Finite.of_surjective f.toLinearMap hSurj
  apply Module.Finite.of_isAdicComplete_of_isHausdorff_of_quotient I
  change Module.Finite R (C ⧸ (I • ⊤ : Submodule R C))
  let e := (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
    (Submodule.Quotient.restrictScalarsEquiv R H')
  exact Module.Finite.equiv e.symm
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma complete_dvr_separated_algebra_finite_flat
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    (π : R) (hπ : Irreducible π)
    [IsAdicComplete (Ideal.span {π} : Ideal R) R]
    [Module.Finite R (S ⧸ (Ideal.span {algebraMap R S π} : Ideal S))] :
    Module.Finite R (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) ∧
    Module.Flat R (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) := by
  letI := adic_separated_dvr_torsionFree (S := S) π hπ
  have hSpan : (Ideal.span {π} : Ideal R).map (algebraMap R S) =
      Ideal.span {algebraMap R S π} := by rw [Ideal.map_span, Set.image_singleton]
  constructor
  · have hf : Module.Finite R (S ⧸ (Ideal.span {π} : Ideal R).map (algebraMap R S)) := by
      rw [hSpan]
      infer_instance
    letI := hf
    have hh := adic_separated_quotient_finite (S := S) (Ideal.span {π} : Ideal R)
    rw [hSpan] at hh
    exact hh
  · infer_instance
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_base_change_finite_flat
    {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    (hdim : ringKrullDim B = 1) :
    let S := (PowerSeries K) ⊗[Polynomial K] B
    let I : Ideal S := Ideal.span {algebraMap (PowerSeries K) S PowerSeries.X}
    Module.Finite (PowerSeries K) (S ⧸ (⨅ n : ℕ, I ^ n)) ∧
      Module.Flat (PowerSeries K) (S ⧸ (⨅ n : ℕ, I ^ n)) := by
  let R := PowerSeries K
  let A := Polynomial K
  let S := R ⊗[A] B
  have ht : algebraMap A B Polynomial.X ≠ 0 := by
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective A B).ne Polynomial.X_ne_zero
  letI : Module.Finite K (B ⧸ (Ideal.span {algebraMap A B Polynomial.X} : Ideal B)) :=
    curve_parameter_special_fiber_finite hdim _ ht
  letI : Module.Finite A (B ⧸ (Ideal.span {algebraMap A B Polynomial.X} : Ideal B)) :=
    Module.Finite.of_restrictScalars_finite K A _
  have hPS : algebraMap A R Polynomial.X = PowerSeries.X := by
    change PowerSeries.map (algebraMap K K) (Polynomial.X : Polynomial K) = PowerSeries.X
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    exact Polynomial.coe_X
  have hFin := tensor_parameter_special_fiber_finite (A := A) (R := R) (B := B) (Polynomial.X : A)
  rw [hPS] at hFin
  letI := hFin
  letI : Module.Flat A B := inferInstance
  letI : Module.Flat R S := inferInstance
  letI : Module.IsTorsionFree R S := inferInstance
  exact complete_dvr_separated_algebra_finite_flat (S := S) PowerSeries.X PowerSeries.X_irreducible
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_point
    {K B : Type} [Field K] [CommRing B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ φ : (PowerSeries K ⊗[Polynomial K] B) →+* K,
      (∀ r : PowerSeries K, φ (algebraMap (PowerSeries K) _ r) = r.constantCoeff) ∧
      (∀ b : B, φ (1 ⊗ₜ[Polynomial K] b) = point b) := by
  let A := Polynomial K
  let R := PowerSeries K
  letI : Algebra A K := (Polynomial.evalRingHom (0 : K)).toAlgebra
  letI : Algebra A A := Algebra.id A
  letI : Module A R := Algebra.toModule
  letI : Module A B := Algebra.toModule
  let f : R →ₐ[A] K :=
    { PowerSeries.constantCoeff with
      commutes' := by
        intro p
        change PowerSeries.constantCoeff (algebraMap A R p) = p.eval 0
        rw [PowerSeries.algebraMap_apply']
        change PowerSeries.constantCoeff (PowerSeries.map (RingHom.id K) p) = p.eval 0
        rw [PowerSeries.map_id]
        exact (Polynomial.constantCoeff_coe p).trans (Polynomial.coeff_zero_eq_eval_zero p) }
  let g : B →ₐ[A] K :=
    { point.toRingHom with
      commutes' := by
        intro p
        change point (algebraMap A B p) = p.eval 0
        have hComp : point.toRingHom.comp (algebraMap A B) = Polynomial.evalRingHom (0 : K) := by
          apply Polynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K A B]
            exact point.commutes c
          · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
            exact hPoint
        exact RingHom.congr_fun hComp p }
  letI : IsScalarTower A A R := by
    constructor
    intro a b r
    change algebraMap A R (a * b) * r = algebraMap A R a * (algebraMap A R b * r)
    rw [map_mul, mul_assoc]
  let φ : (R ⊗[A] B) →ₐ[A] K := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  refine ⟨φ.toRingHom, ?_, ?_⟩
  · intro r
    change f r * g 1 = _
    rw [map_one, mul_one]
    rfl
  · intro b
    change f 1 * g b = _
    rw [map_one, one_mul]
    rfl
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma curve_residue_lift_injective
    {B O K : Type} [CommRing B] [IsDomain B] [CommRing O] [IsDomain O]
    [Field K] (hdim : ringKrullDim B = 1)
    (f : B →+* O) (res : O →+* K) (t : B)
    (ht : res (f t) = 0) (hnt : f t ≠ 0) : Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  by_contra hn
  have hdim1 : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim.le
  have hkPrime : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hkMax : (RingHom.ker f).IsMaximal :=
    Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim1 _ hn hkPrime
  have hle : RingHom.ker f ≤ RingHom.ker (res.comp f) := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [RingHom.comp_apply, hb, map_zero]
  have hProper : RingHom.ker (res.comp f) ≠ ⊤ := RingHom.ker_ne_top _
  have hEq : RingHom.ker f = RingHom.ker (res.comp f) :=
    hkMax.eq_of_le hProper hle
  apply hnt
  rw [← RingHom.mem_ker, hEq, RingHom.mem_ker]
  exact ht
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_valuation_lift
    {K B : Type} [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    (hdim : ringKrullDim B = 1) (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ f : B →+* D.ring, Function.Injective f ∧
      f.comp (algebraMap (Polynomial K) B) = D.polynomialMap ∧
      D.residue.comp f = point.toRingHom := by
  let A := Polynomial K
  let R := PowerSeries K
  let S := R ⊗[A] B
  let I : Ideal S := Ideal.span {algebraMap R S PowerSeries.X}
  let J : Ideal S := ⨅ n : ℕ, I ^ n
  let C := S ⧸ J
  let q : S →+* C := Ideal.Quotient.mk J
  obtain ⟨hFinite, hFlat⟩ := power_series_curve_base_change_finite_flat (K := K) (B := B) hdim
  letI : Module.Finite R C := hFinite
  letI : Module.Flat R C := hFlat
  obtain ⟨φS, hφR, hφB⟩ := power_series_curve_point (K := K) (B := B) point hPoint
  have hIKer : I ≤ RingHom.ker φS := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change φS (algebraMap R S PowerSeries.X) = 0
    rw [hφR]
    exact PowerSeries.constantCoeff_X
  have hJKer : J ≤ RingHom.ker φS := by
    have hJI : J ≤ I := by
      have h := iInf_le (fun n : ℕ => I ^ n) 1
      rw [Submodule.pow_one] at h
      exact h
    exact hJI.trans hIKer
  let φC : C →+* K := Ideal.Quotient.lift J φS hJKer
  obtain ⟨ι, hιInj, hιUnderlying, hιRes, hιC, hιX⟩ := power_series_laurent_residue_embedding K D
  letI : Algebra R D.ring := ι.toAlgebra
  have hComp : φC.comp (algebraMap R C) = D.residue.comp (algebraMap R D.ring) := by
    apply RingHom.ext
    intro r
    change φS (algebraMap R S r) = D.residue (ι r)
    rw [hφR, hιRes]
  obtain ⟨χ, hχ, hResχ⟩ :=
    ValuationSubring.exists_ringHom_comp_eq_of_moduleFinite_of_flat (R := R) (B := C) D.ring D.residue
      D.residue_surjective φC hComp
  let incl : B →ₐ[A] S := Algebra.TensorProduct.includeRight
  let f : B →+* D.ring := χ.comp (q.comp incl.toRingHom)
  have hPS (p : A) : algebraMap A R p = (p : PowerSeries K) := by
    change PowerSeries.map (algebraMap K K) p = (p : PowerSeries K)
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hBase (p : A) : f (algebraMap A B p) = ι (p : PowerSeries K) := by
    change χ (q (incl (algebraMap A B p))) = _
    rw [incl.commutes, IsScalarTower.algebraMap_apply A R S, hPS]
    exact RingHom.congr_fun hχ (p : PowerSeries K)
  have hParam : f (algebraMap A B Polynomial.X) = D.parameter := by
    rw [hBase, Polynomial.coe_X, hιX]
  have hRes : D.residue.comp f = point.toRingHom := by
    apply RingHom.ext
    intro b
    change D.residue (χ (q (incl b))) = point b
    rw [← RingHom.comp_apply D.residue χ, hResχ]
    exact hφB b
  refine ⟨f, ?_, ?_, hRes⟩
  · apply curve_residue_lift_injective hdim f D.residue (algebraMap A B Polynomial.X)
    · rw [← RingHom.comp_apply, hRes]
      exact hPoint
    · rw [hParam]
      intro h
      have hh := congrArg D.valuation (congrArg Subtype.val h)
      change D.valuation D.parameter.val = D.valuation 0 at hh
      rw [D.parameter_order, D.valuation.map_zero] at hh
      norm_num at hh
  · apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change f (algebraMap A B (Polynomial.C c)) = D.coefficient c
      rw [hBase, Polynomial.coe_C]
      exact RingHom.congr_fun hιC c
    · simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change f (algebraMap A B Polynomial.X) = D.parameter
      exact hParam
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma general_curve_prescribed_laurent_branch_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (hdim : ringKrullDim B = 1) (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
      (∀ c : K, ρ (algebraMap K M c) = LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X)) = D.parameter.val ∧
      ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b := by
  obtain ⟨φ, hInjective, hφ, hResidue⟩ := power_series_curve_valuation_lift D hdim point hPoint
  let f : B →+* AlgebraicLaurentField K := D.ring.subtype.comp φ
  have hf : Function.Injective f := Subtype.val_injective.comp hInjective
  letI : Algebra B (AlgebraicLaurentField K) := f.toAlgebra
  letI : Module.IsTorsionFree B (AlgebraicLaurentField K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let σ : M →ₐ[B] AlgebraicLaurentField K := IsAlgClosed.lift
  have hσ (b : B) : σ (algebraMap B M b) = f b := σ.commutes b
  refine ⟨σ.toRingHom, σ.toRingHom.injective, ?_, ?_, ?_⟩
  · intro c
    change σ (algebraMap K M c) = _
    rw [IsScalarTower.algebraMap_apply K B M, hσ,
      IsScalarTower.algebraMap_apply K (Polynomial K) B]
    have hh := RingHom.congr_fun hφ (Polynomial.C c)
    simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at hh
    change (φ (algebraMap (Polynomial K) B (Polynomial.C c))).val = _
    rw [hh]
    exact D.coefficient_val c
  · change σ _ = _
    rw [hσ]
    have hh := RingHom.congr_fun hφ Polynomial.X
    simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hh
    change (φ (algebraMap (Polynomial K) B Polynomial.X)).val = D.parameter.val
    rw [hh]
  · intro b
    refine ⟨φ b, ?_, RingHom.congr_fun hResidue b⟩
    change (φ b).val = σ (algebraMap B M b)
    exact (hσ b).symm
end APSCounting893.Main
end Component_12

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (hdim : ringKrullDim B = 1) (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
      (∀ c : K, ρ (algebraMap K M c) = LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X)) = D.parameter.val ∧
      ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b := by
  exact general_curve_prescribed_laurent_branch_proof K D B M hdim point hPoint

