-- Prove2me | solution 1 for APSCounting893.Main.field_normalization_bad_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:19:15.878985+00:00
-- url     : https://prove2.me/submissions/a3d1b520-2f2f-4cbf-8fe3-77a708ad2fcb

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Ideal.UFD
import Theorems.hex_27.hex_a5.Thm_Algebra_FiniteType_prime_quotient_dimension_formula
import Theorems.hex_98.hex_4d.Thm_ringKrullDim_le_of_ringHom_isIntegral
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial
namespace APSCounting893.Main

lemma zeroLocus_prime_nonempty {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (Polynomials K n)) (hI : I.IsPrime) : (zeroLocus K I).Nonempty := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨x, hMx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
  refine ⟨x, ?_⟩
  intro p hp
  have hpM := hIM hp
  rw [hMx] at hpM
  exact hpM x (Set.mem_singleton x)

lemma irreducibleAffine_zeroLocus_prime {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (Polynomials K n)) (hI : I.IsPrime) : IrreducibleAffine (zeroLocus K I) := by
  letI : I.IsPrime := hI
  apply prime_ideal_irreducibleAffine (zeroLocus_prime_nonempty I hI) (isAlgSet_zeroLocus I)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact hI

lemma affineComponent_ideal_minimal {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C W : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C) (hW : AffineComponent C W) :
    (vanishingIdeal K C).IsMinimalPrime (vanishingIdeal K W) := by
  refine ⟨⟨irreducibleAffine_ideal_prime hW.1, vanishingIdeal_anti_mono hW.2.1⟩, ?_⟩
  intro Q hQ hQW
  letI : Q.IsPrime := hQ.1
  have hWQ : W ⊆ zeroLocus K Q := by
    rw [isAlgSet_eq_zeroLocus hW.1.2.1]
    exact zeroLocus_anti_mono hQW
  have hQC : zeroLocus K Q ⊆ C := by
    rw [isAlgSet_eq_zeroLocus hC]
    exact zeroLocus_anti_mono hQ.2
  have heq := hW.2.2 (zeroLocus K Q) (irreducibleAffine_zeroLocus_prime Q hQ.1) hWQ hQC
  rw [← heq, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

lemma affineComponent_of_minimal {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C)
    (Q : Ideal (Polynomials K n)) (hQ : (vanishingIdeal K C).IsMinimalPrime Q) :
    AffineComponent C (zeroLocus K Q) := by
  letI : Q.IsPrime := hQ.isPrime
  refine ⟨irreducibleAffine_zeroLocus_prime Q hQ.isPrime, ?_, ?_⟩
  · rw [isAlgSet_eq_zeroLocus hC]
    exact zeroLocus_anti_mono hQ.le
  · intro W hW hQW hWC
    have hIWQ : vanishingIdeal K W ≤ Q := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) Q]
      exact vanishingIdeal_anti_mono hQW
    have hQI : Q ≤ vanishingIdeal K W := hQ.2
      ⟨irreducibleAffine_ideal_prime hW, vanishingIdeal_anti_mono hWC⟩ hIWQ
    rw [isAlgSet_eq_zeroLocus hW.2.1, hIWQ.antisymm hQI]

lemma exists_affineComponent_mem {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C) {x : Affine K n} (hx : x ∈ C) :
    ∃ W, AffineComponent C W ∧ x ∈ W := by
  have hI : vanishingIdeal K C ≤ vanishingIdeal K ({x} : Set (Affine K n)) :=
    vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le hI
  exact ⟨zeroLocus K Q, affineComponent_of_minimal hC Q hQ,
    fun p hp => hQx hp x (Set.mem_singleton x)⟩

lemma isAlgSet_inter {K : Type} [Field K] {n : ℕ} {A B : Set (Affine K n)}
    (hA : RSCapacity.IsAlgSet A) (hB : RSCapacity.IsAlgSet B) : RSCapacity.IsAlgSet (A ∩ B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  refine ⟨S ∪ T, ?_⟩
  ext x
  simp only [RSCapacity.zeroSet, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  aesop

lemma isAlgSet_preimage_evaluate {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) {A : Set (Affine K m)} (hA : RSCapacity.IsAlgSet A) :
    RSCapacity.IsAlgSet (evaluate F ⁻¹' A) := by
  obtain ⟨S, rfl⟩ := hA
  refine ⟨(eval₂Hom MvPolynomial.C F) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, RSCapacity.zeroSet, Set.mem_setOf_eq, Set.forall_mem_image, evaluation_substitution]

lemma isAlgSet_affineLine {K : Type} [Field K] {d : ℕ}
    (base direction : Affine K d) (hdir : direction ≠ 0) : RSCapacity.IsAlgSet (affineLine base direction) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, direction i ≠ 0 := by
    by_contra h
    push Not at h
    exact hdir (funext h)
  let p : Fin d → Polynomials K d := fun j =>
    MvPolynomial.C (direction i) * (MvPolynomial.X j - MvPolynomial.C (base j)) -
      MvPolynomial.C (direction j) * (MvPolynomial.X i - MvPolynomial.C (base i))
  refine ⟨Set.range p, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨t, rfl⟩ q ⟨j, rfl⟩
    simp only [p, map_sub, map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro x hx
    have hj (j : Fin d) : direction i * (x j - base j) - direction j * (x i - base i) = 0 := by
      simpa [p] using hx (p j) (Set.mem_range_self j)
    refine ⟨(x i - base i) / direction i, ?_⟩
    funext j
    have he : x j - base j = direction j * (x i - base i) / direction i :=
      (eq_div_iff hi).mpr (by simpa only [mul_comm] using sub_eq_zero.mp (hj j))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -he

lemma irreducibleAffine_affineLine {K : Type} [Field K] [Infinite K] {d : ℕ}
    (base direction : Affine K d) (hdir : direction ≠ 0) : IrreducibleAffine (affineLine base direction) := by
  let F : PolynomialMap K 1 d := fun j => MvPolynomial.C (base j) +
    MvPolynomial.C (direction j) * MvPolynomial.X 0
  have hrange : Set.range (evaluate F) = affineLine base direction := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, ?_⟩
      funext j
      simp [evaluate, F, mul_comm]
    · rintro ⟨t, rfl⟩
      refine ⟨fun _ => t, ?_⟩
      funext j
      simp [evaluate, F, mul_comm]
  have hcl : imageClosure F = affineLine base direction := by
    unfold imageClosure RSCapacity.zClosure
    rw [hrange, ← isAlgSet_eq_zeroLocus (isAlgSet_affineLine base direction hdir)]
  exact hcl ▸ irreducibleAffine_imageClosure F

lemma finiteMorphism_restrict {K : Type} [Field K] {n m : ℕ}
    {X W : Set (Affine K n)} (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F)
    (hWX : W ⊆ X) : FiniteMorphism W F := by
  obtain ⟨s, g, hg⟩ := hfinite
  refine ⟨s, g, ?_⟩
  intro p
  obtain ⟨c, hc⟩ := hg p
  exact ⟨c, fun x hx => hc x (hWX hx)⟩

lemma finiteMorphism_image {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (W : Set (Affine K n)) (hclosed : RSCapacity.IsAlgSet W)
    (F : PolynomialMap K n m) (hfinite : FiniteMorphism W F) :
    evaluate F '' W = zeroLocus K (RingHom.ker (coordinatePullback W F)) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing W) := coordinatePullbackAlgebra W F
  letI : Module.Finite (Polynomials K m) (CoordinateRing W) := finiteMorphism_module_finite W F hfinite
  have halg : algebraMap (Polynomials K m) (CoordinateRing W) = coordinatePullback W F := rfl
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩ p hp
    have hpI : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K W :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hpI x hx
  · intro y hy
    let P := vanishingIdeal K ({y} : Set (Affine K m))
    have hker : RingHom.ker (algebraMap (Polynomials K m) (CoordinateRing W)) ≤ P := by
      intro p hp
      rw [halg] at hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff y p).mpr (hy p hp)
    obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := CoordinateRing W) P hker
    letI : Q.IsMaximal := hQmax
    let N : Ideal (Polynomials K n) := Q.comap (Ideal.Quotient.mk (vanishingIdeal K W))
    have hNmax : N.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, hNx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hNmax
    have hxW : x ∈ W := by
      rw [isAlgSet_eq_zeroLocus hclosed]
      intro p hp
      have hpN : p ∈ N := by
        change Ideal.Quotient.mk (vanishingIdeal K W) p ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact Q.zero_mem
      rw [hNx] at hpN
      exact hpN x (Set.mem_singleton x)
    refine ⟨x, hxW, ?_⟩
    funext j
    have hpP : MvPolynomial.X j - MvPolynomial.C (y j) ∈ P := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    rw [← hQ] at hpP
    have hpN : eval₂Hom MvPolynomial.C F (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ N := hpP
    rw [hNx] at hpN
    have hpval := hpN x (Set.mem_singleton x)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution,
      map_sub, eval_X, eval_C, sub_eq_zero] at hpval
    exact hpval

lemma finite_dominant_component_surjective {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (X : Set (Affine K n)) (hX : IrreducibleAffine X)
    (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ)
    (L : Set (Affine K m)) (hL : IrreducibleAffine L)
    (W : Set (Affine K n)) (hW : AffineComponent {x | x ∈ X ∧ evaluate F x ∈ L} W) :
    evaluate F '' W = L := by
  classical
  letI : (vanishingIdeal K X).IsPrime := irreducibleAffine_ideal_prime hX
  letI : (vanishingIdeal K W).IsPrime := irreducibleAffine_ideal_prime hW.1
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  letI : Module.Finite (Polynomials K m) (CoordinateRing X) := finiteMorphism_module_finite X F hfinite
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  letI : FaithfulSMul (Polynomials K m) (CoordinateRing X) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (coordinatePullback_injective_of_dominant X F hdom)
  have hWX : W ⊆ X := fun x hx => (hW.2.1 hx).1
  let psi : CoordinateRing X →+* CoordinateRing W :=
    Ideal.Quotient.factor (vanishingIdeal_anti_mono hWX)
  let Q : Ideal (CoordinateRing X) := RingHom.ker psi
  letI : Q.IsPrime := RingHom.ker_isPrime psi
  have hraw : Q.comap (Ideal.Quotient.mk (vanishingIdeal K X)) = vanishingIdeal K W := by
    ext p
    simp [Q, psi, Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  let P : Ideal (Polynomials K m) := vanishingIdeal K L
  letI : P.IsPrime := irreducibleAffine_ideal_prime hL
  have hP : P ≤ Q.under (Polynomials K m) := by
    intro p hp
    change (coordinatePullback X F) p ∈ Q
    have hs : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K W := by
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using
        hp (evaluate F x) (hW.2.1 hx).2
    rw [← hraw] at hs
    exact hs
  let q : Ideal (Polynomials K m) := Q.under (Polynomials K m)
  letI : Q.LiesOver q := ⟨rfl⟩
  obtain ⟨Q0, hQ0Q, hQ0prime, hQ0over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := P) (q := q) Q hP
  letI : Q0.IsPrime := hQ0prime
  letI : Q0.LiesOver P := hQ0over
  have hQ0base : Q0.comap (coordinatePullback X F) = P := (Q0.over_def P).symm
  let J : Ideal (Polynomials K n) := Q0.comap (Ideal.Quotient.mk (vanishingIdeal K X))
  letI : J.IsPrime := Ideal.comap_isPrime _ Q0
  have hJW : J ≤ vanishingIdeal K W := (Ideal.comap_mono hQ0Q).trans_eq hraw
  have hWJ : W ⊆ zeroLocus K J := by
    rw [isAlgSet_eq_zeroLocus hW.1.2.1]
    exact zeroLocus_anti_mono hJW
  have hJC : zeroLocus K J ⊆ {x | x ∈ X ∧ evaluate F x ∈ L} := by
    intro x hx
    constructor
    · rw [isAlgSet_eq_zeroLocus hX.2.1]
      intro p hp
      have hpJ : p ∈ J := by
        change Ideal.Quotient.mk (vanishingIdeal K X) p ∈ Q0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact Q0.zero_mem
      exact hx p hpJ
    · rw [isAlgSet_eq_zeroLocus hL.2.1]
      intro p hp
      have hp0 : (coordinatePullback X F) p ∈ Q0 := by
        change p ∈ Q0.comap (coordinatePullback X F)
        rw [hQ0base]
        exact hp
      have hpJ : eval₂Hom MvPolynomial.C F p ∈ J := hp0
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hx _ hpJ
  have hWeq := hW.2.2 (zeroLocus K J) (irreducibleAffine_zeroLocus_prime J inferInstance) hWJ hJC
  have hIW : vanishingIdeal K W = J := by
    rw [← hWeq, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  have hker : RingHom.ker (coordinatePullback W F) = P := by
    ext p
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (vanishingIdeal K W) (eval₂Hom MvPolynomial.C F p) = 0 ↔ p ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem, hIW]
    change p ∈ Q0.comap (coordinatePullback X F) ↔ p ∈ P
    rw [hQ0base]
  rw [finiteMorphism_image W hW.1.2.1 F (finiteMorphism_restrict F hfinite hWX), hker]
  exact (isAlgSet_eq_zeroLocus hL.2.1).symm

end APSCounting893.Main

end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial
namespace APSCounting893.Main

lemma top_homogeneousComponent_ne_zero {K : Type} [Field K] {n : ℕ}
    (p : Polynomials K n) (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun e => e.sum (fun _ a => a))
  have hd : e.degree = p.totalDegree := by simpa [Finsupp.degree, Finsupp.sum, totalDegree] using hmax.symm
  intro h
  have hc := congrArg (MvPolynomial.coeff e) h
  rw [coeff_homogeneousComponent, if_pos hd, coeff_zero] at hc
  exact (mem_support_iff.mp he) hc

lemma homogeneous_eval_scale {K : Type} [Field K] {n D : ℕ}
    (p : Polynomials K n) (hp : p.IsHomogeneous D) (a : K) (x : Affine K n) :
    eval (fun i => a * x i) p = a ^ D * eval x p := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd : ∑ i : Fin n, e i = D := by
    have hs : (∑ i ∈ e.support, e i) = ∑ i : Fin n, e i := by
      exact e.sum_fintype (fun _ b => b) (fun _ => rfl)
    exact hs.symm.trans (hp.degree_eq_sum_deg_support he).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

noncomputable def normalizationParameter {K : Type} [Field K] {n : ℕ}
    (p : Polynomials K (n + 1)) : Polynomials K n :=
  eval₂Hom MvPolynomial.C (Fin.lastCases 1 MvPolynomial.X) (homogeneousComponent p.totalDegree p)

lemma normalizationParameter_ne_zero {K : Type} [Field K] [Infinite K] {n : ℕ}
    (p : Polynomials K (n + 1)) (hp : p ≠ 0) : normalizationParameter p ≠ 0 := by
  classical
  let H := homogeneousComponent p.totalDegree p
  have hH : H ≠ 0 := top_homogeneousComponent_ne_zero p hp
  have hprod : H * MvPolynomial.X (Fin.last n) ≠ 0 := mul_ne_zero hH (X_ne_zero _)
  obtain ⟨w, hw⟩ : ∃ w : Affine K (n + 1), eval w (H * MvPolynomial.X (Fin.last n)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hprod
    apply MvPolynomial.funext
    intro w
    simpa only [map_zero] using h w
  rw [map_mul, eval_X] at hw
  have hwH := left_ne_zero_of_mul hw
  have hwl := right_ne_zero_of_mul hw
  let c : Affine K n := fun i => w i.castSucc / w (Fin.last n)
  have hv : evaluate (Fin.lastCases (1 : Polynomials K n) MvPolynomial.X) c =
      fun i => (w (Fin.last n))⁻¹ * w i := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evaluate, hwl]
    · simp [evaluate, c, div_eq_mul_inv, mul_comm]
  have hval : eval c (normalizationParameter p) ≠ 0 := by
    unfold normalizationParameter
    rw [evaluation_substitution, hv, homogeneous_eval_scale _ (homogeneousComponent_isHomogeneous _ _)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hwl)) hwH
  intro h
  exact hval (by rw [h, map_zero])

lemma coeff_prod_sum_of_natDegree_le {A ι : Type} [CommRing A]
    (s : Finset ι) (f : ι → Polynomial A) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hd i (Finset.mem_insert_self _ _))]
    · rw [ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))]
    · exact (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum (fun j hj => hd j (Finset.mem_insert_of_mem hj)))

lemma natDegree_eval₂_of_linear {K A : Type} [CommRing K] [CommRing A] {N : ℕ}
    (f : K →+* A) (g : Fin N → Polynomial A) (hg : ∀ i, (g i).natDegree ≤ 1)
    (p : Polynomials K N) :
    (eval₂Hom (Polynomial.C.comp f) g p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [eval₂Hom_monomial, Finsupp.prod_pow]
  apply Polynomial.natDegree_mul_le.trans
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))))
  have he' : e.degree ≤ p.totalDegree := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using (le_totalDegree he)
  simpa only [mul_one, ← Finsupp.degree_eq_sum] using he' 

lemma coeff_eval₂_monomial_of_linear {K A : Type} [CommRing K] [CommRing A] {N D : ℕ}
    (f : K →+* A) (g : Fin N → Polynomial A) (hg : ∀ i, (g i).natDegree ≤ 1)
    (e : Fin N →₀ ℕ) (c : K) (he : e.degree ≤ D) :
    (eval₂Hom (Polynomial.C.comp f) g (MvPolynomial.monomial e c)).coeff D =
      if e.degree = D then f c * ∏ i : Fin N, (g i).coeff 1 ^ e i else 0 := by
  classical
  rw [eval₂Hom_monomial, Finsupp.prod_pow]
  simp only [RingHom.comp_apply, Polynomial.coeff_C_mul]
  have hbound : (∏ i : Fin N, g i ^ e i).natDegree ≤ e.degree := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply le_trans (Finset.sum_le_sum (fun i _ =>
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i))))
    simp [Finsupp.degree_eq_sum]
  split_ifs with heq
  · have hcoeff := coeff_prod_sum_of_natDegree_le Finset.univ (fun i : Fin N => g i ^ e i)
      (fun i => e i) (fun i _ => Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e i) (hg i)))
    have hpows (i : Fin N) : (g i ^ e i).coeff (e i) = (g i).coeff 1 ^ e i := by
      simpa using (Polynomial.coeff_pow_of_natDegree_le (m := e i) (hg i))
    rw [← heq, Finsupp.degree_eq_sum, hcoeff]
    simp only [hpows]
  · have hlt : (∏ i : Fin N, g i ^ e i).natDegree < D := hbound.trans_lt (lt_of_le_of_ne he heq)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

lemma coeff_eval₂_linear_top {K A : Type} [CommRing K] [CommRing A] {N D : ℕ}
    (f : K →+* A) (g : Fin N → Polynomial A) (hg : ∀ i, (g i).natDegree ≤ 1)
    (p : Polynomials K N) (hp : p.totalDegree ≤ D) :
    (eval₂Hom (Polynomial.C.comp f) g p).coeff D =
      eval₂Hom f (fun i => (g i).coeff 1) (homogeneousComponent D p) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hd0 : e.degree ≤ p.totalDegree := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using le_totalDegree he
  have hd : e.degree ≤ D := hd0.trans hp
  rw [coeff_eval₂_monomial_of_linear f g hg e _ hd]
  split_ifs
  · rw [eval₂Hom_monomial, Finsupp.prod_pow]
  · rfl

noncomputable def normalizationLinearForms {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) : Fin (n + 1) → Polynomial (Polynomials K n) :=
  Fin.lastCases Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i) +
    Polynomial.C (MvPolynomial.C (c i)) * Polynomial.X)

lemma normalizationLinearForms_degree {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) (i : Fin (n + 1)) : (normalizationLinearForms c i).natDegree ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [normalizationLinearForms]
  · simp only [normalizationLinearForms, Fin.lastCases_castSucc]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact Polynomial.natDegree_mul_le.trans (by simp)

noncomputable def normalizationShear {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) (p : Polynomials K (n + 1)) : Polynomial (Polynomials K n) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (normalizationLinearForms c) p

lemma normalizationShear_top_coeff {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) (p : Polynomials K (n + 1)) :
    (normalizationShear c p).coeff p.totalDegree = MvPolynomial.C (eval c (normalizationParameter p)) := by
  rw [normalizationShear, coeff_eval₂_linear_top MvPolynomial.C _ (normalizationLinearForms_degree c) _ le_rfl]
  have heq : eval₂Hom MvPolynomial.C (fun i => (normalizationLinearForms c i).coeff 1) =
      MvPolynomial.C.comp (eval (Fin.lastCases 1 c)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [normalizationLinearForms]
      · simp [normalizationLinearForms]
  rw [heq, RingHom.comp_apply]
  have hv : evaluate (Fin.lastCases (1 : Polynomials K n) MvPolynomial.X) c = Fin.lastCases 1 c := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [evaluate]
  rw [normalizationParameter, evaluation_substitution, hv]

lemma normalizationShear_unit_leadingCoeff {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) (p : Polynomials K (n + 1))
    (hc : eval c (normalizationParameter p) ≠ 0) :
    IsUnit (normalizationShear c p).leadingCoeff := by
  have hcoef : (normalizationShear c p).coeff p.totalDegree ≠ 0 := by
    rw [normalizationShear_top_coeff]
    simpa only [map_zero] using (MvPolynomial.C_injective (Fin n) K).ne hc
  have hdegree : (normalizationShear c p).natDegree = p.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_eval₂_of_linear MvPolynomial.C _ (normalizationLinearForms_degree c) p) hcoef
  rw [Polynomial.leadingCoeff, hdegree, normalizationShear_top_coeff]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

lemma normalizationShear_eval {n : ℕ} (Y : Set (Affine ℂ (n + 1)))
    (c : Affine ℂ n) (p : Polynomials ℂ (n + 1)) :
    (normalizationShear c p).eval₂ (coordinatePullback Y (normalizationPolynomials c))
      (coordinate Y (Fin.last n)) = Ideal.Quotient.mk (vanishingIdeal ℂ Y) p := by
  let phi := Polynomial.eval₂RingHom (coordinatePullback Y (normalizationPolynomials c))
    (coordinate Y (Fin.last n))
  have heq : phi.comp (eval₂Hom (Polynomial.C.comp MvPolynomial.C) (normalizationLinearForms c)) =
      Ideal.Quotient.mk (vanishingIdeal ℂ Y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [phi, coordinatePullback]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [phi, normalizationLinearForms, coordinate]
      · simp [phi, normalizationLinearForms, coordinatePullback, normalizationPolynomials, coordinate]
  exact RingHom.congr_fun heq p

lemma normalization_last_integral {n : ℕ} (Y : Set (Affine ℂ (n + 1)))
    (c : Affine ℂ n) (p : Polynomials ℂ (n + 1)) (hp : p ∈ vanishingIdeal ℂ Y)
    (hc : eval c (normalizationParameter p) ≠ 0) :
    letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
    IsIntegral (Polynomials ℂ n) (coordinate Y (Fin.last n)) := by
  classical
  letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
  let q := normalizationShear c p
  have hu : IsUnit q.leadingCoeff := normalizationShear_unit_leadingCoeff c p hc
  have hzero : q.eval₂ (coordinatePullback Y (normalizationPolynomials c))
      (coordinate Y (Fin.last n)) = 0 :=
    (normalizationShear_eval Y c p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  refine ⟨hu.unit⁻¹.val • q, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.eval₂ (coordinatePullback Y (normalizationPolynomials c))
    (coordinate Y (Fin.last n)) (hu.unit⁻¹.val • q) = 0
  rw [Polynomial.eval₂_smul, hzero, mul_zero]

lemma normalization_adjoin_last_eq_top {n : ℕ} (Y : Set (Affine ℂ (n + 1))) (c : Affine ℂ n) :
    letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
    Algebra.adjoin (Polynomials ℂ n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y)) = ⊤ := by
  classical
  letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
  have halg : algebraMap (Polynomials ℂ n) (CoordinateRing Y) = coordinatePullback Y (normalizationPolynomials c) := rfl
  let S := Algebra.adjoin (Polynomials ℂ n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y))
  have hz : coordinate Y (Fin.last n) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hvar (i : Fin (n + 1)) : coordinate Y i ∈ S := by
    refine Fin.lastCases hz (fun j => ?_) i
    have h := S.add_mem (S.algebraMap_mem (MvPolynomial.X j))
      (S.mul_mem (S.algebraMap_mem (MvPolynomial.C (c j))) hz)
    simpa [halg, coordinatePullback, coordinate, normalizationPolynomials] using h
  apply top_unique
  intro b hb
  clear hb
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [halg, coordinatePullback] using S.algebraMap_mem (MvPolynomial.C a)
  | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul, coordinate, S] using S.mul_mem hp (hvar i)

lemma normalization_module_finite {n : ℕ} (Y : Set (Affine ℂ (n + 1)))
    (c : Affine ℂ n) (p : Polynomials ℂ (n + 1)) (hp : p ∈ vanishingIdeal ℂ Y)
    (hc : eval c (normalizationParameter p) ≠ 0) :
    letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
    Module.Finite (Polynomials ℂ n) (CoordinateRing Y) := by
  classical
  letI : Algebra (Polynomials ℂ n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (normalizationPolynomials c)
  let S := Algebra.adjoin (Polynomials ℂ n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y))
  letI : Module.Finite (Polynomials ℂ n) S :=
    Algebra.finite_adjoin_simple_of_isIntegral (normalization_last_integral Y c p hp hc)
  apply Module.Finite.of_surjective S.val.toLinearMap
  intro b
  have hS : S = ⊤ := normalization_adjoin_last_eq_top Y c
  have hb : b ∈ S := by rw [hS]; trivial
  exact ⟨⟨b, hb⟩, rfl⟩

lemma module_finite_finiteMorphism {K : Type} [Field K] {n m : ℕ}
    (Y : Set (Affine K n)) (F : PolynomialMap K n m) :
    letI : Algebra (Polynomials K m) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
    Module.Finite (Polynomials K m) (CoordinateRing Y) → FiniteMorphism Y F := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
  intro hfinite
  letI := hfinite
  have halg : algebraMap (Polynomials K m) (CoordinateRing Y) = coordinatePullback Y F := rfl
  obtain ⟨s, g, hgen⟩ := Module.Finite.exists_fin (R := Polynomials K m) (M := CoordinateRing Y)
  choose representatives hrep using fun i => Ideal.Quotient.mk_surjective (g i)
  refine ⟨s, representatives, ?_⟩
  intro p
  have hp : Ideal.Quotient.mk (vanishingIdeal K Y) p ∈ Submodule.span (Polynomials K m) (Set.range g) := by
    rw [hgen]; trivial
  obtain ⟨coefficients, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomials K m)).mp hp
  refine ⟨coefficients, ?_⟩
  have hz : p - ∑ i : Fin s, eval₂Hom MvPolynomial.C F (coefficients i) * representatives i ∈
      vanishingIdeal K Y := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_sum]
    apply sub_eq_zero.mpr
    have h := hcoeff.symm
    simpa only [Algebra.smul_def, halg, coordinatePullback, RingHom.comp_apply, map_mul, hrep] using h
  intro x hx
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
    evaluation_substitution, sub_eq_zero] using hz x hx

lemma coordinatePullback_injective_of_finite_dimension {K : Type} [Field K] {a n : ℕ}
    (Y : Set (Affine K a)) (F : PolynomialMap K a n)
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞))
    (hfinite : letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
      Module.Finite (Polynomials K n) (CoordinateRing Y)) :
    Function.Injective (coordinatePullback Y F) := by
  classical
  letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
  letI : Module.Finite (Polynomials K n) (CoordinateRing Y) := hfinite
  let f : Polynomials K n →+* CoordinateRing Y := algebraMap (Polynomials K n) (CoordinateRing Y)
  have hf : f.IsIntegral := Algebra.IsIntegral.isIntegral
  have hdimBound := ringKrullDim_le_of_ringHom_isIntegral f.kerLift hf.kerLift
  have hdimBase : ringKrullDim (Polynomials K n) = ((n : ℕ∞) : WithBot ℕ∞) := by simp [Polynomials]
  change ringKrullDim (CoordinateRing Y) = ((n : ℕ∞) : WithBot ℕ∞) at hdim
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker
  obtain ⟨r, hr, hrne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hquot := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker f))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hrne)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  have hbad := (add_le_add hdimBound le_rfl).trans hquot
  rw [hdim, hdimBase] at hbad
  have hn : n + 1 ≤ n := by exact_mod_cast hbad
  omega

lemma vanishingIdeal_ne_bot_of_codimension_one {K : Type} [Field K] {n : ℕ}
    (Y : Set (Affine K (n + 1)))
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞)) : vanishingIdeal K Y ≠ ⊥ := by
  intro h
  change ringKrullDim (Polynomials K (n + 1) ⧸ vanishingIdeal K Y) = ((n : ℕ∞) : WithBot ℕ∞) at hdim
  rw [h, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)] at hdim
  have hn : n + 1 = n := by exact_mod_cast (by simpa [Polynomials] using hdim :
    (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞))
  omega

lemma module_finite_coordinatesIntegral {K : Type} [Field K] {a n : ℕ}
    (Y : Set (Affine K a)) (hY : IrreducibleAffine Y) (F : PolynomialMap K a n)
    (hfinite : letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
      Module.Finite (Polynomials K n) (CoordinateRing Y)) : CoordinatesIntegral Y F := by
  classical
  letI : (vanishingIdeal K Y).IsPrime := irreducibleAffine_ideal_prime hY
  letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y F
  letI : Module.Finite (Polynomials K n) (CoordinateRing Y) := hfinite
  have halg : algebraMap (Polynomials K n) (CoordinateRing Y) = coordinatePullback Y F := rfl
  intro j
  obtain ⟨p, hp, hroot⟩ := Algebra.IsIntegral.isIntegral (R := Polynomials K n) (coordinate Y j)
  have hd : 0 < p.natDegree := by
    by_contra h
    have hp1 := Polynomial.eq_one_of_monic_natDegree_zero hp (Nat.eq_zero_of_not_pos h)
    simpa [hp1] using hroot
  refine ⟨p.natDegree, hd, fun i => p.coeff i.val, ?_⟩
  intro x hx
  let ex : CoordinateRing Y →+* K := Ideal.Quotient.lift (vanishingIdeal K Y)
    (MvPolynomial.eval x) (fun q hq => by
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hq x hx)
  have hcomp : ex.comp (algebraMap (Polynomials K n) (CoordinateRing Y)) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ex, halg, coordinatePullback]
    · intro i; simp [ex, halg, coordinatePullback, evaluate]
  have hz : ex (coordinate Y j) = x j := by simp [ex, coordinate]
  have hpoint : Polynomial.eval₂ (eval (evaluate F x)) (x j) p = 0 := by
    have h := congrArg ex hroot
    rw [Polynomial.hom_eval₂, hcomp, hz, map_zero] at h
    exact h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hpoint
  rw [← Fin.sum_univ_eq_sum_range] at hpoint
  simpa only [add_comm] using hpoint

end APSCounting893.Main

open APSCounting893.Main

theorem legacy_complex_normalization_solution (n : ℕ) (hn : 0 < n) (Y : Set (Affine ℂ (n + 1)))
    (hirr : IrreducibleAffine Y)
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞)) :
    ∃ O : Set (Affine ℂ n), O.Nonempty ∧ RelativeOpen Set.univ O ∧
      ∀ c ∈ O, IsNormalization Y c := by
  classical
  obtain ⟨p, hp, hpne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (vanishingIdeal_ne_bot_of_codimension_one Y hdim)
  let P := normalizationParameter p
  have hP : P ≠ 0 := normalizationParameter_ne_zero p hpne
  let O : Set (Affine ℂ n) := {c | eval c P ≠ 0}
  have hO : O.Nonempty := by
    by_contra h
    apply hP
    apply MvPolynomial.funext
    intro c
    have hc : eval c P = 0 := by
      by_contra hc
      exact h ⟨c, hc⟩
    simpa only [map_zero] using hc
  refine ⟨O, hO, ?_, ?_⟩
  · refine ⟨Set.subset_univ _, ⟨{P}, ?_⟩⟩
    ext c
    simp [O, RSCapacity.zeroSet]
  · intro c hc
    have hc' : eval c (normalizationParameter p) ≠ 0 := hc
    have hmodule := normalization_module_finite Y c p hp hc'
    have hfin := module_finite_finiteMorphism Y (normalizationPolynomials c) hmodule
    have hinj := coordinatePullback_injective_of_finite_dimension Y (normalizationPolynomials c) hdim hmodule
    have hsurj : normalization c '' Y = Set.univ := by
      change evaluate (normalizationPolynomials c) '' Y = Set.univ
      rw [finiteMorphism_image Y hirr.2.1 _ hfin,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj, zeroLocus_bot]
      rfl
    refine ⟨hfin, hsurj, ?_, module_finite_coordinatesIntegral Y hirr (normalizationPolynomials c) hmodule⟩
    intro f hf y hy
    obtain ⟨x, hx, hxy⟩ := (Set.ext_iff.mp hsurj y).mpr (Set.mem_univ y)
    exact hxy ▸ hf x hx
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientFunctional {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) : MvPolynomial σ K :=
  AddMonoidAlgebra.map φ.toAddMonoidHom p

lemma coefficientFunctional_coeff {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (e : σ →₀ ℕ) :
    (coefficientFunctional φ p).coeff e = φ (p.coeff e) := rfl

lemma coefficientFunctional_degree_le {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    (coefficientFunctional φ p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  apply MvPolynomial.le_totalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro h
  have hq := MvPolynomial.mem_support_iff.mp he
  rw [coefficientFunctional_coeff,h,map_zero] at hq
  exact hq rfl

lemma coefficientFunctional_sum_monomials {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    coefficientFunctional φ p = ∑ e ∈ p.support, MvPolynomial.monomial e (φ (p.coeff e)) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coefficientFunctional_coeff,MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · simp [MvPolynomial.coeff_monomial,he]
  · have hzero := MvPolynomial.notMem_support_iff.mp he
    simp [MvPolynomial.coeff_monomial,he,hzero]

lemma coefficientFunctional_eval {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (x : σ → K) :
    MvPolynomial.eval x (coefficientFunctional φ p) =
      φ (MvPolynomial.eval (fun j => algebraMap K E (x j)) p) := by
  classical
  rw [coefficientFunctional_sum_monomials]
  conv_rhs => rw [MvPolynomial.eval_eq]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hmul : p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k) =
      (e.prod (fun j k => x j^k)) • p.coeff e := by
    rw [Algebra.smul_def,map_finsuppProd]
    simp only [map_pow]
    exact mul_comm _ _
  change φ (p.coeff e) * e.prod (fun j k => x j^k) =
    φ (p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k))
  rw [hmul,map_smul,smul_eq_mul,mul_comm]

lemma exists_base_coefficient_certificate {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
        MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  have hex : ∃ e, p.coeff e ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hp
    ext e
    exact hh e
  obtain ⟨e,he⟩ := hex
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K he
  refine ⟨coefficientFunctional φ p,?_,coefficientFunctional_degree_le φ p,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.coeff e) h
    rw [coefficientFunctional_coeff,hφ,MvPolynomial.coeff_zero] at hh
    exact one_ne_zero hh
  · intro x hx hpx
    rw [coefficientFunctional_eval,hpx,map_zero] at hx
    exact hx rfl

lemma exists_base_point_eval_ne_zero {K E σ : Type} [Field K] [Infinite K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  obtain ⟨q,hq,hdegree,hgood⟩ := exists_base_coefficient_certificate (K := K) p hp
  have hex : ∃ x : σ → K, MvPolynomial.eval x q ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hq
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := hex
  exact ⟨x,hgood x hx⟩

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.GenericLinearNormalization

noncomputable def linearProjectionPolynomials {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) : PolynomialMap K (n+1) n :=
  fun i => MvPolynomial.X i.castSucc - MvPolynomial.C (c i) * MvPolynomial.X (Fin.last n)

lemma normalizationShear_eval {K : Type} [Field K] {n : ℕ} (Y : Set (Affine K (n + 1)))
    (c : Affine K n) (p : Polynomials K (n + 1)) :
    (normalizationShear c p).eval₂ (coordinatePullback Y (linearProjectionPolynomials c))
      (coordinate Y (Fin.last n)) = Ideal.Quotient.mk (vanishingIdeal K Y) p := by
  let phi := Polynomial.eval₂RingHom (coordinatePullback Y (linearProjectionPolynomials c))
    (coordinate Y (Fin.last n))
  have heq : phi.comp (eval₂Hom (Polynomial.C.comp MvPolynomial.C) (normalizationLinearForms c)) =
      Ideal.Quotient.mk (vanishingIdeal K Y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [phi, coordinatePullback]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [phi, normalizationLinearForms, coordinate]
      · simp [phi, normalizationLinearForms, coordinatePullback, linearProjectionPolynomials, coordinate]
  exact RingHom.congr_fun heq p

lemma normalization_last_integral {K : Type} [Field K] {n : ℕ} (Y : Set (Affine K (n + 1)))
    (c : Affine K n) (p : Polynomials K (n + 1)) (hp : p ∈ vanishingIdeal K Y)
    (hc : eval c (normalizationParameter p) ≠ 0) :
    letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
    IsIntegral (Polynomials K n) (coordinate Y (Fin.last n)) := by
  classical
  letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
  let q := normalizationShear c p
  have hu : IsUnit q.leadingCoeff := normalizationShear_unit_leadingCoeff c p hc
  have hzero : q.eval₂ (coordinatePullback Y (linearProjectionPolynomials c))
      (coordinate Y (Fin.last n)) = 0 :=
    (normalizationShear_eval Y c p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  refine ⟨hu.unit⁻¹.val • q, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.eval₂ (coordinatePullback Y (linearProjectionPolynomials c))
    (coordinate Y (Fin.last n)) (hu.unit⁻¹.val • q) = 0
  rw [Polynomial.eval₂_smul, hzero, mul_zero]

lemma normalization_adjoin_last_eq_top {K : Type} [Field K] {n : ℕ} (Y : Set (Affine K (n + 1))) (c : Affine K n) :
    letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
    Algebra.adjoin (Polynomials K n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y)) = ⊤ := by
  classical
  letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
  have halg : algebraMap (Polynomials K n) (CoordinateRing Y) = coordinatePullback Y (linearProjectionPolynomials c) := rfl
  let S := Algebra.adjoin (Polynomials K n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y))
  have hz : coordinate Y (Fin.last n) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hvar (i : Fin (n + 1)) : coordinate Y i ∈ S := by
    refine Fin.lastCases hz (fun j => ?_) i
    have h := S.add_mem (S.algebraMap_mem (MvPolynomial.X j))
      (S.mul_mem (S.algebraMap_mem (MvPolynomial.C (c j))) hz)
    simpa [halg, coordinatePullback, coordinate, linearProjectionPolynomials] using h
  apply top_unique
  intro b hb
  clear hb
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [halg, coordinatePullback] using S.algebraMap_mem (MvPolynomial.C a)
  | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul, coordinate, S] using S.mul_mem hp (hvar i)

lemma normalization_module_finite {K : Type} [Field K] {n : ℕ} (Y : Set (Affine K (n + 1)))
    (c : Affine K n) (p : Polynomials K (n + 1)) (hp : p ∈ vanishingIdeal K Y)
    (hc : eval c (normalizationParameter p) ≠ 0) :
    letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
    Module.Finite (Polynomials K n) (CoordinateRing Y) := by
  classical
  letI : Algebra (Polynomials K n) (CoordinateRing Y) := coordinatePullbackAlgebra Y (linearProjectionPolynomials c)
  let S := Algebra.adjoin (Polynomials K n) ({coordinate Y (Fin.last n)} : Set (CoordinateRing Y))
  letI : Module.Finite (Polynomials K n) S :=
    Algebra.finite_adjoin_simple_of_isIntegral (normalization_last_integral Y c p hp hc)
  apply Module.Finite.of_surjective S.val.toLinearMap
  intro b
  have hS : S = ⊤ := normalization_adjoin_last_eq_top Y c
  have hb : b ∈ S := by rw [hS]; trivial
  exact ⟨⟨b, hb⟩, rfl⟩


lemma exists_rational_direction {K : Type} [Field K] [CharZero K] {n : ℕ}
    (p : Polynomials K (n+1)) (hp : p ≠ 0) :
    ∃ c : Affine ℚ n, eval (fun j => (c j : K)) (normalizationParameter p) ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_base_point_eval_ne_zero (K := ℚ) (normalizationParameter p)
    (normalizationParameter_ne_zero p hp)
  exact ⟨c,by simpa only [eq_ratCast] using hc⟩

end APSCounting893.Main.GenericLinearNormalization
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma field_generic_linear_noether_normalization_proof
    (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n)
    (Y : Set (Affine K (n+1))) (hirr : IrreducibleAffine Y)
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞)) :
    ∃ O : Set (Affine K n), O.Nonempty ∧ RelativeOpen Set.univ O ∧
      ∀ c ∈ O, FieldGeometry.IsNormalization Y c := by
  classical
  obtain ⟨p, hp, hpne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (vanishingIdeal_ne_bot_of_codimension_one Y hdim)
  let P := normalizationParameter p
  have hP : P ≠ 0 := normalizationParameter_ne_zero p hpne
  let O : Set (Affine K n) := {c | eval c P ≠ 0}
  have hO : O.Nonempty := by
    by_contra h
    apply hP
    apply MvPolynomial.funext
    intro c
    have hc : eval c P = 0 := by
      by_contra hc
      exact h ⟨c, hc⟩
    simpa only [map_zero] using hc
  refine ⟨O, hO, ?_, ?_⟩
  · refine ⟨Set.subset_univ _, ⟨{P}, ?_⟩⟩
    ext c
    simp [O, RSCapacity.zeroSet]
  · intro c hc
    have hc' : eval c (normalizationParameter p) ≠ 0 := hc
    letI : Algebra (Polynomials K n) (CoordinateRing Y) :=
      coordinatePullbackAlgebra Y (FieldGeometry.normalizationPolynomials c)
    letI : Module (Polynomials K n) (CoordinateRing Y) := Algebra.toModule
    have hmodule : Module.Finite (Polynomials K n) (CoordinateRing Y) :=
      GenericLinearNormalization.normalization_module_finite Y c p hp hc'
    have hfin := module_finite_finiteMorphism Y (FieldGeometry.normalizationPolynomials c) hmodule
    have hinj := coordinatePullback_injective_of_finite_dimension Y
      (FieldGeometry.normalizationPolynomials c) hdim hmodule
    have hsurj : FieldGeometry.normalization c '' Y = Set.univ := by
      change evaluate (FieldGeometry.normalizationPolynomials c) '' Y = Set.univ
      rw [finiteMorphism_image Y hirr.2.1 _ hfin,
        (RingHom.injective_iff_ker_eq_bot _).mp hinj, zeroLocus_bot]
      rfl
    refine ⟨hfin, hsurj, ?_,
      module_finite_coordinatesIntegral Y hirr (FieldGeometry.normalizationPolynomials c) hmodule⟩
    intro f hf y hy
    obtain ⟨x, hx, hxy⟩ := (Set.ext_iff.mp hsurj y).mpr (Set.mem_univ y)
    exact hxy ▸ hf x hx
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma mv_prime_height_one_of_quotient_dimension
    (K : Type) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin (n+1)) K)) [I.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin (n+1)) K ⧸ I) = ((n : ℕ∞) : WithBot ℕ∞)) :
    I.height = 1 := by
  have h := Algebra.FiniteType.prime_quotient_dimension_formula K
    (MvPolynomial (Fin (n+1)) K) I inferInstance
  have hR : ringKrullDim (MvPolynomial (Fin (n+1)) K) = ((n+1 : ℕ∞) : WithBot ℕ∞) := by simp
  rw [hdim, hR] at h
  have he : (n : ℕ∞) + I.height = (n+1 : ℕ∞) := by exact_mod_cast h
  have hAdd : (n+1 : ℕ∞) = (n : ℕ∞) + 1 := by norm_cast
  rw [hAdd] at he
  exact ENat.add_right_injective_of_ne_top (by simp : (n : ℕ∞) ≠ ⊤) he

lemma mv_prime_hypersurface_generator
    (K : Type) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin (n+1)) K)) [I.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin (n+1)) K ⧸ I) = ((n : ℕ∞) : WithBot ℕ∞)) :
    ∃ p : MvPolynomial (Fin (n+1)) K, p ≠ 0 ∧ 0 < p.totalDegree ∧ I = Ideal.span {p} := by
  classical
  have hH := mv_prime_height_one_of_quotient_dimension K n I hdim
  obtain ⟨p, hp⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hH
  have hp0 : p ≠ 0 := by
    intro hz
    apply I.ne_bot_of_height_eq_one hH
    rw [hp, hz]
    exact Submodule.span_eq_bot.mpr (by simp)
  have hMem : p ∈ I := by rw [hp]; exact Ideal.subset_span (Set.mem_singleton p)
  have hD : 0 < p.totalDegree := by
    by_contra h
    have hDegree : p.totalDegree = 0 := by omega
    have he : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hDegree
    have hc : p.coeff 0 ≠ 0 := by
      intro hc
      simp [hc] at he
      exact hp0 he
    have hu : IsUnit p := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hc, hDegree⟩
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem I hMem hu)
  exact ⟨p, hp0, hD, hp⟩
end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def affineEvaluation {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    Polynomials K n →ₗ[K] (X → K) where
  toFun p := fun x => MvPolynomial.eval x.val p
  map_add' p q := by funext x; exact map_add (MvPolynomial.eval x.val) p q
  map_smul' c p := by
    funext x
    simp [MvPolynomial.smul_eq_C_mul]

lemma affineFilteredPiece_eq_map {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (d : ℕ) :
    affineFilteredPiece X d = (MvPolynomial.restrictTotalDegree (Fin n) K d).map (affineEvaluation X) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨p, hp, rfl⟩
    exact Submodule.mem_map.mpr ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mpr hp, rfl⟩
  · rintro f ⟨p, hp, rfl⟩
    apply Submodule.subset_span
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mp hp, rfl⟩

instance affineFilteredPiece_finite {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (d : ℕ) : Module.Finite K (affineFilteredPiece X d) := by
  rw [affineFilteredPiece_eq_map]
  exact Module.Finite.map (MvPolynomial.restrictTotalDegree (Fin n) K d) (affineEvaluation X)

lemma mem_affineFilteredPiece {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (d : ℕ) (f : X → K) :
    f ∈ affineFilteredPiece X d ↔ ∃ p : Polynomials K n, p.totalDegree ≤ d ∧
      f = fun x => MvPolynomial.eval x.val p := by
  rw [affineFilteredPiece_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin n) d p).mpr hp, rfl⟩

lemma totalDegree_eval₂_bounded {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finsupp_nat_sum_eq {n : ℕ} (e : Fin n →₀ ℕ) :
    e.sum (fun _ v => v) = ∑ i, e i := Finsupp.sum_fintype _ _ (fun _ => rfl)

noncomputable def boundedExponentEquivSum (n d : ℕ) :
    {e : Fin n →₀ ℕ // e.sum (fun _ v => v) ≤ d} ≃
      {f : Fin (n + 1) → ℕ // ∑ i, f i = d} where
  toFun e := ⟨Fin.cons (d - e.val.sum (fun _ v => v)) e.val, by
    rw [Fin.sum_univ_succ]
    have he := e.property
    rw [finsupp_nat_sum_eq] at he
    simp only [Fin.cons_zero, Fin.cons_succ, finsupp_nat_sum_eq]
    omega⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => f.val i.succ), by
    have hf := f.property
    rw [Fin.sum_univ_succ] at hf
    rw [Finsupp.equivFunOnFinite_symm_sum]
    omega⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    simp
  right_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hf := f.property
      rw [Fin.sum_univ_succ] at hf
      change d - (Finsupp.equivFunOnFinite.symm (fun j : Fin n => f.val j.succ)).sum (fun _ v => v) = f.val 0
      rw [Finsupp.equivFunOnFinite_symm_sum]
      omega
    · simp

noncomputable def boundedExponentEquivSym (n d : ℕ) :
    {e : Fin n →₀ ℕ // e.sum (fun _ v => v) ≤ d} ≃ Sym (Fin (n + 1)) d :=
  (boundedExponentEquivSum n d).trans (Sym.equivNatSumOfFintype (Fin (n + 1)) d).symm

lemma restrictTotalDegree_finrank (K : Type) [Field K] (n d : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K d) = (n + d).choose n := by
  classical
  let E := {e : Fin n →₀ ℕ // e.sum (fun _ v => v) ≤ d}
  let eqv : E ≃ Sym (Fin (n + 1)) d := boundedExponentEquivSym n d
  letI : Fintype E := Fintype.ofEquiv _ eqv.symm
  calc
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K d) = Fintype.card E :=
      Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K _)
    _ = Fintype.card (Sym (Fin (n + 1)) d) := Fintype.card_congr eqv
    _ = (n + d).choose n := by
      rw [Sym.card_sym_eq_choose]
      simp only [Fintype.card_fin]
      rw [show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]

lemma affineEvaluation_univ_injective {K : Type} [Field K] [Infinite K] {n : ℕ} :
    Function.Injective (affineEvaluation (Set.univ : Set (Affine K n))) := by
  intro p q h
  apply MvPolynomial.funext
  intro x
  exact congrFun h ⟨x, Set.mem_univ x⟩

lemma univ_affineHilbertFunction {K : Type} [Field K] [Infinite K] (n d : ℕ) :
    affineHilbertFunction (Set.univ : Set (Affine K n)) d = (n + d).choose n := by
  unfold affineHilbertFunction
  rw [affineFilteredPiece_eq_map]
  rw [← (Submodule.equivMapOfInjective (affineEvaluation (Set.univ : Set (Affine K n)))
    affineEvaluation_univ_injective (MvPolynomial.restrictTotalDegree (Fin n) K d)).finrank_eq]
  exact restrictTotalDegree_finrank K n d

end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def filteredEvaluation {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (t : ℕ) :
    restrictTotalDegree (Fin n) K t →ₗ[K] (X → K) :=
  (affineEvaluation X).comp (restrictTotalDegree (Fin n) K t).subtype

lemma filteredEvaluation_range {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (t : ℕ) :
    LinearMap.range (filteredEvaluation X t) = affineFilteredPiece X t := by
  rw [affineFilteredPiece_eq_map]
  ext f
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨p.val, p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩

noncomputable def filteredPrincipalMultiple {K : Type} [Field K] {n : ℕ}
    (p : Polynomials K n) (t : ℕ) (ht : p.totalDegree ≤ t) :
    restrictTotalDegree (Fin n) K (t - p.totalDegree) →ₗ[K]
      restrictTotalDegree (Fin n) K t where
  toFun q := ⟨p * q.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have hq := (mem_restrictTotalDegree _ _ _).mp q.property
    exact (totalDegree_mul p q.val).trans (by omega)⟩
  map_add' q r := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' c q := by apply Subtype.ext; exact mul_smul_comm _ _ _

lemma filteredPrincipalMultiple_injective {K : Type} [Field K] {n : ℕ}
    (p : Polynomials K n) (hp : p ≠ 0) (t : ℕ) (ht : p.totalDegree ≤ t) :
    Function.Injective (filteredPrincipalMultiple p t ht) := by
  intro q r h
  apply Subtype.ext
  exact mul_left_cancel₀ hp (congrArg Subtype.val h)

lemma filteredPrincipalMultiple_range {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (p : Polynomials K n) (hp : p ≠ 0)
    (hX : vanishingIdeal K X = Ideal.span {p}) (t : ℕ) (ht : p.totalDegree ≤ t) :
    LinearMap.range (filteredPrincipalMultiple p t ht) = LinearMap.ker (filteredEvaluation X t) := by
  ext q
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨r, rfl⟩
    funext x
    have hpX : p ∈ vanishingIdeal K X := by rw [hX]; exact Ideal.subset_span (Set.mem_singleton p)
    change eval x.val (p * r.val) = 0
    have hz : eval x.val p = 0 := by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hpX x.val x.property
    rw [map_mul, hz, zero_mul]
  · intro hq
    have hqX : q.val ∈ vanishingIdeal K X := by
      intro x hx
      exact congrFun hq ⟨x, hx⟩
    rw [hX, Ideal.mem_span_singleton] at hqX
    obtain ⟨r, hr⟩ := hqX
    have hrdeg : r.totalDegree ≤ t - p.totalDegree := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hqdeg := (mem_restrictTotalDegree _ _ _).mp q.property
        rw [hr, totalDegree_mul_of_isDomain hp hr0] at hqdeg
        omega
    exact ⟨⟨r, (mem_restrictTotalDegree _ _ _).mpr hrdeg⟩, Subtype.ext hr.symm⟩

lemma principal_affineHilbertFunction {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K n)) (p : Polynomials K n) (hp : p ≠ 0)
    (hX : vanishingIdeal K X = Ideal.span {p}) (t : ℕ) (ht : p.totalDegree ≤ t) :
    affineHilbertFunction X t + (n + (t - p.totalDegree)).choose n = (n + t).choose n := by
  have hh := (filteredEvaluation X t).finrank_range_add_finrank_ker
  rw [filteredEvaluation_range, ← filteredPrincipalMultiple_range X p hp hX t ht,
    LinearMap.finrank_range_of_inj (filteredPrincipalMultiple_injective p hp t ht),
    restrictTotalDegree_finrank, restrictTotalDegree_finrank] at hh
  exact hh

end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def filteredImagePullback {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (D t : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) :
    affineFilteredPiece (imageClosure F) t →ₗ[K]
      affineFilteredPiece (Set.univ : Set (Affine K n)) (D * t) where
  toFun f :=
    ⟨fun x => f.val ⟨evaluate F x.val, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self _)⟩, by
      obtain ⟨p, hp, hrepr⟩ := (mem_affineFilteredPiece _ _ f.val).mp f.property
      apply (mem_affineFilteredPiece _ _ _).mpr
      refine ⟨eval₂Hom MvPolynomial.C F p, ?_, ?_⟩
      · have hd := totalDegree_eval₂_bounded (RingHom.id K) F D hD p
        have hd' : (eval₂Hom MvPolynomial.C F p).totalDegree ≤ D * p.totalDegree := by simpa using hd
        exact hd'.trans (Nat.mul_le_mul_left D hp)
      · funext x
        rw [hrepr]
        exact (evaluation_substitution F p x.val).symm⟩
  map_add' f g := by apply Subtype.ext; funext x; rfl
  map_smul' c f := by apply Subtype.ext; funext x; rfl

lemma filteredImagePullback_injective {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (D t : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) :
    Function.Injective (filteredImagePullback F D t hD) := by
  intro f g h
  obtain ⟨p, hp, hfp⟩ := (mem_affineFilteredPiece _ _ f.val).mp f.property
  obtain ⟨q, hq, hgq⟩ := (mem_affineFilteredPiece _ _ g.val).mp g.property
  have hI : p - q ∈ vanishingIdeal K (Set.range (evaluate F)) := by
    rintro y ⟨x, rfl⟩
    have hh := congrArg (fun z : affineFilteredPiece (Set.univ : Set (Affine K n)) (D * t) =>
      z.val ⟨x, Set.mem_univ x⟩) h
    change f.val ⟨evaluate F x, _⟩ = g.val ⟨evaluate F x, _⟩ at hh
    rw [hfp, hgq] at hh
    change eval (evaluate F x) (p - q) = 0
    rw [map_sub, sub_eq_zero]
    exact hh
  have hIc : p - q ∈ vanishingIdeal K (imageClosure F) := by
    simpa only [imageClosure, vanishingIdeal_zClosure] using hI
  apply Subtype.ext
  funext y
  rw [hfp, hgq]
  have hh := hIc y.val y.property
  change eval y.val (p - q) = 0 at hh
  rwa [map_sub, sub_eq_zero] at hh

lemma image_affineHilbertFunction_le {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (D t : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) :
    affineHilbertFunction (imageClosure F) t ≤ affineHilbertFunction (Set.univ : Set (Affine K n)) (D * t) := by
  exact LinearMap.finrank_le_finrank_of_injective (filteredImagePullback_injective F D t hD)

end APSCounting893.Main
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 4000000
open Filter Polynomial
namespace APSCounting893.Main

lemma coefficient_le_of_eventual_nat_eval_le (p q : Polynomial ℚ) (n : ℕ)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (heval : ∃ N : ℕ, ∀ m ≥ N, p.eval (m : ℚ) ≤ q.eval (m : ℚ)) :
    p.coeff n ≤ q.coeff n := by
  by_contra h
  have hcoeff : (q - p).coeff n < 0 := by rw [coeff_sub]; linarith
  have hne : q - p ≠ 0 := by intro hz; simp [hz] at hcoeff
  have hdeg : (q - p).natDegree = n :=
    le_antisymm ((natDegree_sub_le q p).trans (max_le hq hp))
      (le_natDegree_of_ne_zero (ne_of_lt hcoeff))
  have hlc : (q - p).leadingCoeff < 0 := by simpa only [leadingCoeff, hdeg] using hcoeff
  obtain ⟨N, hN⟩ := heval
  by_cases hn : n = 0
  · have hz : q - p = C ((q - p).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg.trans hn)
    have hval := hN N le_rfl
    have hr : 0 ≤ (q - p).eval (N : ℚ) := by rw [eval_sub]; linarith
    rw [hz, eval_C] at hr
    rw [hn] at hcoeff
    linarith
  · have hdpos : 0 < (q - p).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have hlim := ((q - p).tendsto_atBot_of_leadingCoeff_nonpos hdpos hlc.le).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℚ)) atTop atTop)
    obtain ⟨m, hm, hneg⟩ := ((eventually_ge_atTop N).and (hlim.eventually_lt_atBot 0)).exists
    change (q - p).eval (m : ℚ) < 0 at hneg
    have hval := hN m hm
    have hr : 0 ≤ (q - p).eval (m : ℚ) := by rw [eval_sub]; linarith
    linarith

end APSCounting893.Main
end Component_11

section Component_12

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial Polynomial
namespace APSCounting893.Main

lemma imageHilbert_le_choose {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (D t : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D) :
    affineHilbertFunction (imageClosure F) t ≤ (n + D * t).choose n := by
  simpa only [univ_affineHilbertFunction] using image_affineHilbertFunction_le F D t hD

lemma imageHilbert_leading_bound {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (D : ℕ) (hDpos : 0 < D) (hD : ∀ i, (F i).totalDegree ≤ D)
    (p : Polynomial ℚ) (hpdeg : p.natDegree = n)
    (hp : ∃ N : ℕ, ∀ t ≥ N, p.eval (t : ℚ) = (affineHilbertFunction (imageClosure F) t : ℚ)) :
    p.leadingCoeff * (n.factorial : ℚ) ≤ (D : ℚ) ^ n := by
  classical
  let H := Polynomial.preHilbertPoly ℚ n 0
  let Q := H.comp (Polynomial.C (D : ℚ) * Polynomial.X)
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hlin : (Polynomial.C (D : ℚ) * Polynomial.X).natDegree = 1 := natDegree_C_mul_X (D : ℚ) hDne
  have hQdeg : Q.natDegree = n := by
    simp only [Q, Polynomial.natDegree_comp, H, Polynomial.natDegree_preHilbertPoly, hlin, mul_one]
  have hQc : Q.coeff n = (n.factorial : ℚ)⁻¹ * (D : ℚ) ^ n := by
    have hh := Polynomial.coeff_comp_degree_mul_degree
      (p := H) (q := Polynomial.C (D : ℚ) * Polynomial.X) (by rw [hlin]; decide)
    simpa only [Q, H, Polynomial.natDegree_preHilbertPoly, hlin, mul_one,
      Polynomial.leadingCoeff_preHilbertPoly, Polynomial.leadingCoeff_C_mul_X] using hh
  have hQeval (t : ℕ) : Q.eval (t : ℚ) = ((n + D * t).choose n : ℚ) := by
    rw [Polynomial.eval_comp]
    have hv : (Polynomial.C (D : ℚ) * Polynomial.X).eval (t : ℚ) = ((D * t : ℕ) : ℚ) := by simp
    rw [hv]
    have hh := Polynomial.preHilbertPoly_eq_choose_sub_add (F := ℚ) n (k := 0) (n := D * t) (Nat.zero_le _)
    simpa only [H, Nat.sub_zero, Nat.add_comm] using hh
  have heval : ∃ N : ℕ, ∀ t ≥ N, p.eval (t : ℚ) ≤ Q.eval (t : ℚ) := by
    obtain ⟨N, hN⟩ := hp
    refine ⟨N, ?_⟩
    intro t ht
    rw [hN t ht, hQeval t]
    exact_mod_cast imageHilbert_le_choose F D t hD
  have hc := coefficient_le_of_eventual_nat_eval_le p Q n hpdeg.le hQdeg.le heval
  rw [← hpdeg, Polynomial.coeff_natDegree] at hc
  rw [hpdeg, hQc] at hc
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n.factorial : ℚ) by positivity)
  have hr : (n.factorial : ℚ)⁻¹ * (D : ℚ) ^ n * (n.factorial : ℚ) = (D : ℚ) ^ n := by field_simp
  rwa [hr] at hm

end APSCounting893.Main
end Component_12

section Component_13

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators
open Polynomial
namespace APSCounting893.Main

lemma choose_hypersurface_sum (n D t : ℕ) (ht : D ≤ t) :
    (∑ i ∈ Finset.range D, (n + (t - i)).choose n) +
      (n + 1 + (t - D)).choose (n + 1) = (n + 1 + t).choose (n + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have hD : D ≤ t := by omega
    have hpas : (n + (t - D)).choose n +
        (n + 1 + (t - (D + 1))).choose (n + 1) =
        (n + 1 + (t - D)).choose (n + 1) := by
      have hh := Nat.choose_succ_succ (n + 1 + (t - (D + 1))) n
      simp only [Nat.succ_eq_add_one] at hh
      have ha : n + 1 + (t - (D + 1)) = n + (t - D) := by omega
      have hb : n + 1 + (t - (D + 1)) + 1 = n + 1 + (t - D) := by omega
      rw [hb] at hh
      rw [ha] at hh
      simpa only [ha] using hh.symm
    rw [add_assoc, hpas]
    exact ih hD

noncomputable def principalHilbertPoly (n D : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range D, preHilbertPoly ℚ n i

lemma principalHilbertPoly_coeff (n D : ℕ) :
    (principalHilbertPoly n D).coeff n = (D : ℚ) * (n.factorial : ℚ)⁻¹ := by
  simp [principalHilbertPoly, Polynomial.coeff_sum, coeff_preHilbertPoly_self]

lemma principalHilbertPoly_degree (n D : ℕ) (hD : 0 < D) :
    (principalHilbertPoly n D).natDegree = n := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_preHilbertPoly ℚ n i).le
  · apply le_natDegree_of_ne_zero
    rw [principalHilbertPoly_coeff]
    positivity

lemma principalHilbertPoly_eventual {K : Type} [Field K] {n : ℕ}
    (X : Set (Affine K (n + 1))) (p : Polynomials K (n + 1)) (hp : p ≠ 0)
    (hX : MvPolynomial.vanishingIdeal K X = Ideal.span {p}) :
    ∃ N : ℕ, ∀ t ≥ N, (principalHilbertPoly n p.totalDegree).eval (t : ℚ) =
      (affineHilbertFunction X t : ℚ) := by
  refine ⟨p.totalDegree, ?_⟩
  intro t ht
  have hf := principal_affineHilbertFunction X p hp hX t ht
  have hs := choose_hypersurface_sum n p.totalDegree t ht
  have heval : (principalHilbertPoly n p.totalDegree).eval (t : ℚ) =
      ((∑ i ∈ Finset.range p.totalDegree, (n + (t - i)).choose n : ℕ) : ℚ) := by
    simp only [principalHilbertPoly, eval_finsetSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ t := (Finset.mem_range.mp hi).le.trans ht
    simpa only [Nat.add_comm] using preHilbertPoly_eq_choose_sub_add (F := ℚ) n hi'
  rw [heval]
  congr 1
  omega

lemma principal_image_relation_degree {K : Type} [Field K] [Infinite K] {n : ℕ}
    (F : PolynomialMap K n (n + 1)) (d : ℕ) (hd : 0 < d)
    (hF : ∀ i, (F i).totalDegree ≤ d)
    (p : Polynomials K (n + 1)) (hp : p ≠ 0) (hpD : 0 < p.totalDegree)
    (hI : MvPolynomial.vanishingIdeal K (imageClosure F) = Ideal.span {p}) :
    p.totalDegree ≤ d ^ n := by
  let H := principalHilbertPoly n p.totalDegree
  have hH := principalHilbertPoly_degree n p.totalDegree hpD
  have hbound := imageHilbert_leading_bound F d hd hF H hH
    (principalHilbertPoly_eventual (imageClosure F) p hp hI)
  have hcoeff : H.leadingCoeff = (p.totalDegree : ℚ) * (n.factorial : ℚ)⁻¹ := by
    rw [Polynomial.leadingCoeff, show H.natDegree = n from hH]
    exact principalHilbertPoly_coeff n p.totalDegree
  rw [hcoeff] at hbound
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh : (p.totalDegree : ℚ) * (n.factorial : ℚ)⁻¹ * (n.factorial : ℚ) = p.totalDegree := by field_simp
  rw [hh] at hbound
  exact_mod_cast hbound

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma field_image_hypersurface_relation_proof
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) :
    ∃ p : Polynomials K (F.n+1), p ≠ 0 ∧ 0 < p.totalDegree ∧
      p.totalDegree ≤ F.d ^ F.n ∧
      eval₂Hom MvPolynomial.C F.F p = 0 ∧
      vanishingIdeal K (imageClosure F.F) = Ideal.span {p} := by
  classical
  let I := vanishingIdeal K (imageClosure F.F)
  letI : I.IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure F.F)
  have hdim : ringKrullDim (Polynomials K (F.n+1) ⧸ I) =
      ((F.n : ℕ∞) : WithBot ℕ∞) := F.dimension
  obtain ⟨p, hp, hpD, hI⟩ := mv_prime_hypersurface_generator K F.n I hdim
  have hDegree : p.totalDegree ≤ F.d ^ F.n :=
    principal_image_relation_degree F.F F.d (by have := F.degree_ge_two; omega)
      F.degree_bound p hp hpD hI
  have hRelation : eval₂Hom MvPolynomial.C F.F p = 0 := by
    have hMem : p ∈ vanishingIdeal K (imageClosure F.F) := by
      change p ∈ I
      rw [hI]
      exact Ideal.subset_span (Set.mem_singleton p)
    change p ∈ RingHom.ker (eval₂Hom MvPolynomial.C F.F)
    rw [← image_vanishingIdeal_eq_kernel]
    change p ∈ vanishingIdeal K (Set.range (evaluate F.F))
    rw [← vanishingIdeal_zClosure]
    exact hMem
  exact ⟨p, hp, hpD, hDegree, hRelation, hI⟩
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Classical
lemma normalizationParameter_degree_le {K : Type} [Field K] {n : ℕ}
    (p : Polynomials K (n+1)) :
    (normalizationParameter p).totalDegree ≤ p.totalDegree := by
  classical
  have hsub : ∀ i : Fin (n+1),
      ((Fin.lastCases (1 : Polynomials K n) MvPolynomial.X : Fin (n+1) → Polynomials K n) i).totalDegree ≤ 1 := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  have h := totalDegree_eval₂_bounded (RingHom.id K)
    (Fin.lastCases (1 : Polynomials K n) MvPolynomial.X) 1 hsub
    (homogeneousComponent p.totalDegree p)
  have hH : (homogeneousComponent p.totalDegree p).totalDegree ≤ p.totalDegree := by
    apply totalDegree_le_of_support_subset
    rw [support_homogeneousComponent]
    exact Finset.filter_subset _ _
  have hEval : (normalizationParameter p).totalDegree ≤
      (homogeneousComponent p.totalDegree p).totalDegree := by
    simpa only [normalizationParameter, RingHom.comp_id, one_mul] using h
  exact hEval.trans hH

lemma field_normalization_of_parameter_nonzero
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (Y : Set (Affine K (n+1))) (hirr : IrreducibleAffine Y)
    (hdim : RSCapacity.algDim Y = ((n : ℕ∞) : WithBot ℕ∞))
    (p : Polynomials K (n+1)) (hp : p ∈ vanishingIdeal K Y)
    (c : Affine K n) (hc : eval c (normalizationParameter p) ≠ 0) :
    FieldGeometry.IsNormalization Y c := by
  classical
  letI : Algebra (Polynomials K n) (CoordinateRing Y) :=
    coordinatePullbackAlgebra Y (FieldGeometry.normalizationPolynomials c)
  letI : Module (Polynomials K n) (CoordinateRing Y) := Algebra.toModule
  have hmodule : Module.Finite (Polynomials K n) (CoordinateRing Y) :=
    GenericLinearNormalization.normalization_module_finite Y c p hp hc
  have hfin := module_finite_finiteMorphism Y (FieldGeometry.normalizationPolynomials c) hmodule
  have hinj := coordinatePullback_injective_of_finite_dimension Y
    (FieldGeometry.normalizationPolynomials c) hdim hmodule
  have hsurj : FieldGeometry.normalization c '' Y = Set.univ := by
    change evaluate (FieldGeometry.normalizationPolynomials c) '' Y = Set.univ
    rw [finiteMorphism_image Y hirr.2.1 _ hfin,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj, zeroLocus_bot]
    rfl
  refine ⟨hfin, hsurj, ?_,
    module_finite_coordinatesIntegral Y hirr (FieldGeometry.normalizationPolynomials c) hmodule⟩
  intro f hf y hy
  obtain ⟨x, hx, hxy⟩ := (Set.ext_iff.mp hsurj y).mpr (Set.mem_univ y)
  exact hxy ▸ hf x hx

lemma field_normalization_bad_polynomial_proof
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) :
    ∃ q : Polynomials K F.n, q ≠ 0 ∧ q.totalDegree ≤ F.d ^ F.n ∧
      (∀ c, eval c q ≠ 0 → FieldGeometry.IsNormalization (imageClosure F.F) c) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin F.n => B).filter
          (fun c => ¬ FieldGeometry.IsNormalization (imageClosure F.F) c)).card /
            ((B.card : ℚ≥0) ^ F.n) ≤ (F.d ^ F.n : ℚ≥0) / B.card) := by
  classical
  obtain ⟨p, hp, hpD, hDegree, hRel, hI⟩ := field_image_hypersurface_relation_proof K F
  have hpI : p ∈ vanishingIdeal K (imageClosure F.F) := by
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton p)
  let q := normalizationParameter p
  have hq : q ≠ 0 := normalizationParameter_ne_zero p hp
  have hqDegree : q.totalDegree ≤ F.d ^ F.n :=
    (normalizationParameter_degree_le p).trans hDegree
  have hGood : ∀ c, eval c q ≠ 0 → FieldGeometry.IsNormalization (imageClosure F.F) c :=
    fun c hc => field_normalization_of_parameter_nonzero _ (irreducibleAffine_imageClosure F.F)
      F.dimension p hpI c hc
  refine ⟨q, hq, hqDegree, hGood, ?_⟩
  intro B hB
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hq B
  have hCard :
      ((Fintype.piFinset fun _ : Fin F.n => B).filter
        (fun c => ¬ FieldGeometry.IsNormalization (imageClosure F.F) c)).card ≤
      ((Fintype.piFinset fun _ : Fin F.n => B).filter (fun c => eval c q = 0)).card := by
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hcB, hcBad⟩ := Finset.mem_filter.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨hcB, ?_⟩
    by_contra hz
    exact hcBad (hGood c hz)
  calc
    _ ≤ ((Fintype.piFinset fun _ : Fin F.n => B).filter (fun c => eval c q = 0)).card /
        ((B.card : ℚ≥0) ^ F.n) := by gcongr
    _ ≤ (q.totalDegree : ℚ≥0) / B.card := by exact hSZ
    _ ≤ (F.d ^ F.n : ℚ≥0) / B.card := by gcongr; exact_mod_cast hqDegree
end APSCounting893.Main
end Component_15

open APSCounting893.Main
open MvPolynomial Classical
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) :
    ∃ q : Polynomials K F.n, q ≠ 0 ∧ q.totalDegree ≤ F.d ^ F.n ∧
      (∀ c, eval c q ≠ 0 → FieldGeometry.IsNormalization (imageClosure F.F) c) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin F.n => B).filter
          (fun c => ¬ FieldGeometry.IsNormalization (imageClosure F.F) c)).card /
            ((B.card : ℚ≥0) ^ F.n) ≤ (F.d ^ F.n : ℚ≥0) / B.card) := by
  exact field_normalization_bad_polynomial_proof K F
