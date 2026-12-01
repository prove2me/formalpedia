-- Prove2me | solution 1 for APSCounting893.Main.field_normalized_perron_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:16:19.943952+00:00
-- url     : https://prove2.me/submissions/2362d133-2d53-4937-9751-853e46237d77

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib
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
end Component_0

section Component_1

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
end Component_1

section Component_2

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
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def filteredLinearPullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (pi : PolynomialMap K n m) (t : ℕ)
    (hpi : ∀ i, (pi i).totalDegree ≤ 1) :
    affineFilteredPiece (Set.univ : Set (Affine K m)) t →ₗ[K] affineFilteredPiece X t where
  toFun f := ⟨fun x => f.val ⟨evaluate pi x.val, Set.mem_univ _⟩, by
    obtain ⟨p, hp, hrepr⟩ := (mem_affineFilteredPiece _ _ f.val).mp f.property
    apply (mem_affineFilteredPiece _ _ _).mpr
    refine ⟨eval₂Hom MvPolynomial.C pi p, ?_, ?_⟩
    · have hh := totalDegree_eval₂_bounded (RingHom.id K) pi 1 hpi p
      have hh' : (eval₂Hom MvPolynomial.C pi p).totalDegree ≤ p.totalDegree := by simpa using hh
      exact hh'.trans hp
    · funext x
      rw [hrepr]
      exact (evaluation_substitution pi p x.val).symm⟩
  map_add' f g := by apply Subtype.ext; funext x; rfl
  map_smul' c f := by apply Subtype.ext; funext x; rfl

lemma filteredLinearPullback_injective {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (pi : PolynomialMap K n m) (t : ℕ)
    (hpi : ∀ i, (pi i).totalDegree ≤ 1)
    (hsurj : ∀ y : Affine K m, ∃ x ∈ X, evaluate pi x = y) :
    Function.Injective (filteredLinearPullback X pi t hpi) := by
  intro f g h
  apply Subtype.ext
  funext y
  obtain ⟨x, hx, hxy⟩ := hsurj y.val
  have hh := congrArg (fun z : affineFilteredPiece X t => z.val ⟨x, hx⟩) h
  change f.val ⟨evaluate pi x, _⟩ = g.val ⟨evaluate pi x, _⟩ at hh
  simpa only [hxy] using hh

lemma affineHilbert_lower_of_linear_surjection {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (pi : PolynomialMap K n m) (t : ℕ)
    (hpi : ∀ i, (pi i).totalDegree ≤ 1)
    (hsurj : ∀ y : Affine K m, ∃ x ∈ X, evaluate pi x = y) :
    (m + t).choose m ≤ affineHilbertFunction X t := by
  have hh := LinearMap.finrank_le_finrank_of_injective (filteredLinearPullback_injective X pi t hpi hsurj)
  change affineHilbertFunction (Set.univ : Set (Affine K m)) t ≤ affineHilbertFunction X t at hh
  simpa only [univ_affineHilbertFunction] using hh

lemma normalizationPolynomials_degree_le {n : ℕ} (c : Affine ℂ n) (i : Fin n) :
    (normalizationPolynomials c i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp

lemma normalization_affineHilbert_lower {n : ℕ} (Y : Set (Affine ℂ (n + 1)))
    (c : Affine ℂ n) (hc : IsNormalization Y c) (t : ℕ) :
    (n + t).choose n ≤ affineHilbertFunction Y t := by
  apply affineHilbert_lower_of_linear_surjection Y (normalizationPolynomials c) t
    (normalizationPolynomials_degree_le c)
  intro y
  obtain ⟨x, hx, hxy⟩ := (Set.mem_image _ _ _).mp (show y ∈ normalization c '' Y by rw [hc.2.1]; trivial)
  exact ⟨x, hx, hxy⟩

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open Polynomial
namespace APSCounting893.Main

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

lemma polynomial_prime_height_one_of_contract_zero {R : Type} [CommRing R] [IsDomain R]
    (P : Ideal R[X]) [P.IsPrime] (hP : P ≠ ⊥)
    (hcontract : Ideal.comap Polynomial.C P = ⊥) : P.height = 1 := by
  let K := FractionRing R
  let M : Submonoid R[X] := (nonZeroDivisors R).map Polynomial.C
  let Q : Ideal K[X] := P.map (algebraMap R[X] K[X])
  have hd : Disjoint (M : Set R[X]) (P : Set R[X]) := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨r, hr, rfl⟩ hq
    have hr0 : r = 0 := by
      have hh : r ∈ Ideal.comap Polynomial.C P := hq
      rw [hcontract, Ideal.mem_bot] at hh
      exact hh
    exact (nonZeroDivisors.ne_zero hr) hr0
  haveI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M K[X] P inferInstance hd
  have hinj : Function.Injective (algebraMap R[X] K[X]) :=
    Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hQ : Q ≠ ⊥ := by
    intro h
    exact hP ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
  haveI : Q.IsMaximal := IsPrime.to_maximal_ideal hQ
  have hh := IsPrincipalIdealRing.height_eq_one_of_isMaximal Q (Polynomial.not_isField K)
  have he := IsLocalization.height_map_of_disjoint (S := K[X]) M P hd
  exact he.symm.trans hh

lemma polynomial_prime_principal_of_contract_zero {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    (P : Ideal R[X]) [P.IsPrime] (hcontract : Ideal.comap Polynomial.C P = ⊥) :
    P.IsPrincipal := by
  by_cases hP : P = ⊥
  · rw [hP]; infer_instance
  · exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
      (polynomial_prime_height_one_of_contract_zero P hP hcontract)

end APSCounting893.Main
end Component_4

section Component_5

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finSuccEquiv_rename_succ {K : Type} [Field K] (n : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.finSuccEquiv K n (rename Fin.succ p) = Polynomial.C p := by
  have h : (MvPolynomial.finSuccEquiv K n).toRingEquiv.toRingHom.comp (rename Fin.succ).toRingHom =
      (Polynomial.C : MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.finSuccEquiv_apply]
    · intro i; simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun h p

lemma mv_prime_principal_of_contract_succ_zero {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) [I.IsPrime]
    (hcontract : I.comap (rename Fin.succ) = ⊥) : I.IsPrincipal := by
  let e := MvPolynomial.finSuccEquiv K n
  let P : Ideal (Polynomial (MvPolynomial (Fin n) K)) := I.comap e.symm.toRingEquiv.toRingHom
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hP : P.comap Polynomial.C = ⊥ := by
    ext p
    change e.symm (Polynomial.C p) ∈ I ↔ p ∈ (⊥ : Ideal _)
    have he : e.symm (Polynomial.C p) = rename Fin.succ p := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply, finSuccEquiv_rename_succ]
    rw [he]
    exact SetLike.ext_iff.mp hcontract p
  have hp := polynomial_prime_principal_of_contract_zero P hP
  obtain ⟨p, hgen⟩ := hp
  refine ⟨e.symm p, ?_⟩
  have hmap := congrArg (Ideal.map e.symm.toRingEquiv.toRingHom) hgen
  rw [Ideal.map_span, Set.image_singleton] at hmap
  have hPI : P.map e.symm.toRingEquiv.toRingHom = I :=
    Ideal.map_comap_of_surjective _ e.symm.surjective _
  rwa [hPI] at hmap

lemma polynomial_map_kernel_ne_bot {K : Type} [Field K] (n : ℕ)
    (F : Fin (n + 1) → MvPolynomial (Fin n) K) :
    RingHom.ker (MvPolynomial.aeval (R := K) F).toRingHom ≠ ⊥ := by
  intro h
  have hind : AlgebraicIndependent K F :=
    (RingHom.injective_iff_ker_eq_bot _).mpr h
  have hh := AlgebraicIndependent.cardinalMk_le_trdeg (R := K) (A := MvPolynomial (Fin n) K) hind
  rw [MvPolynomial.trdeg_of_isDomain] at hh
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast] at hh
  have hh' : n + 1 ≤ n := by exact_mod_cast hh
  omega

end APSCounting893.Main
end Component_5

section Component_6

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
end Component_6

section Component_7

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
end Component_7

section Component_8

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
end Component_8

section Component_9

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
end Component_9

section Component_10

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
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma perron_relation_of_independent {K : Type} [Field K] [Infinite K] {n : ℕ}
    (g : Fin n → Polynomials K n) (hg : AlgebraicIndependent K g)
    (f : Polynomials K n) (d : ℕ) (hd : 0 < d)
    (hf : f.totalDegree ≤ d) (hgD : ∀ i, (g i).totalDegree ≤ d) :
    ∃ q : Polynomials K (n + 1), q ≠ 0 ∧ 0 < q.totalDegree ∧
      q.totalDegree ≤ d ^ n ∧ aeval (Fin.cons f g) q = 0 ∧
      vanishingIdeal K (imageClosure (Fin.cons f g)) = Ideal.span {q} := by
  classical
  let F : PolynomialMap K n (n + 1) := Fin.cons f g
  let I := RingHom.ker (aeval (R := K) F).toRingHom
  haveI : I.IsPrime := RingHom.ker_isPrime _
  have hI : I ≠ ⊥ := polynomial_map_kernel_ne_bot n F
  have hcontract : I.comap (rename Fin.succ) = ⊥ := by
    ext p
    change aeval F (rename Fin.succ p) = 0 ↔ p = 0
    rw [aeval_rename]
    have hcomp : F ∘ Fin.succ = g := by funext i; simp [F]
    rw [hcomp]
    constructor
    · exact hg.eq_zero_of_aeval_eq_zero p
    · rintro rfl; exact map_zero _
  obtain ⟨q, hq⟩ := mv_prime_principal_of_contract_succ_zero I hcontract
  have hq0 : q ≠ 0 := by
    intro h0
    apply hI
    rw [hq, h0]
    exact Submodule.span_eq_bot.mpr (by simp)
  have hqmem : q ∈ I := by rw [hq]; exact Ideal.subset_span (Set.mem_singleton q)
  have hqD : 0 < q.totalDegree := by
    by_contra h
    have hD : q.totalDegree = 0 := by omega
    have he : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hD
    have hc : q.coeff 0 ≠ 0 := by intro hc; simp [hc] at he; exact hq0 he
    have hu : IsUnit q := isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hc, hD⟩
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem I hqmem hu)
  have hvan : vanishingIdeal K (imageClosure F) = Ideal.span {q} := by
    rw [imageClosure, vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact hq
  have hFD : ∀ i, (F i).totalDegree ≤ d := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hf
    · exact hgD j
  exact ⟨q, hq0, hqD, principal_image_relation_degree F d hd hFD q hq0 hqD hvan, hqmem, hvan⟩

end APSCounting893.Main
end Component_11

section Component_12

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.FieldGeometry


lemma normalizationPolynomials_degree_le {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) (i : Fin n) : (normalizationPolynomials c i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp

lemma betaPolynomials_algebraicIndependent {K : Type} [Field K] [IsAlgClosed K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) :
    AlgebraicIndependent K (betaPolynomials F c) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let q : Polynomials K (F.n + 1) := aeval (normalizationPolynomials c) p
  have hsub : aeval F.F q = aeval (betaPolynomials F c) p := by
    dsimp only [q]
    rw [comp_aeval_apply]
    rfl
  have hqimage : q ∈ vanishingIdeal K (imageClosure F.F) := by
    rw [imageClosure, vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact hsub.trans hp
  have hqzero : ∀ y ∈ imageClosure F.F, eval (normalization c y) p = 0 := by
    intro y hy
    have h := hqimage y hy
    change aeval y q = 0 at h
    have he : eval y q = eval (normalization c y) p :=
      evaluation_substitution (normalizationPolynomials c) p y
    exact he ▸ h
  apply MvPolynomial.funext
  intro y
  exact hc.2.2.1 p hqzero y (Set.mem_univ y)

lemma betaPolynomials_degree_bound {K : Type} [Field K] [IsAlgClosed K] (F : ReducedMap K) (c : Affine K F.n) (i : Fin F.n) :
    (betaPolynomials F c i).totalDegree ≤ F.d := by
  apply (totalDegree_eval₂_bounded (RingHom.id K) F.F F.d F.degree_bound
    (normalizationPolynomials c i)).trans
  exact (Nat.mul_le_mul_left F.d (normalizationPolynomials_degree_le c i)).trans_eq (Nat.mul_one _)

lemma normalized_coordinate_perron {K : Type} [Field K] [IsAlgClosed K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) (i : Fin F.n) :
    ∃ q : Polynomials K (F.n + 1), q ≠ 0 ∧ 0 < q.totalDegree ∧
      q.totalDegree ≤ F.d ^ F.n ∧ aeval (Fin.cons (X i) (betaPolynomials F c)) q = 0 := by
  obtain ⟨q, hq0, hqD, hqbound, hq, _⟩ := perron_relation_of_independent
    (betaPolynomials F c) (betaPolynomials_algebraicIndependent F c hc)
    (X i) F.d (by have := F.degree_ge_two; omega)
    (by simpa only [totalDegree_X] using F.degree_ge_two.trans' (by omega : 1 ≤ 2))
    (betaPolynomials_degree_bound F c)
  exact ⟨q, hq0, hqD, hqbound, hq⟩

end APSCounting893.Main.FieldGeometry
end Component_12

section Component_13

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.FieldGeometry

lemma normalized_coordinate_relation_coefficients {K : Type} [Field K] [IsAlgClosed K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) (i : Fin F.n) :
    ∃ p : Polynomial (Polynomials K F.n), 0 < p.natDegree ∧
      p.leadingCoeff ≠ 0 ∧ p.leadingCoeff.totalDegree ≤ F.d ^ F.n ∧
      ∀ x : Affine K F.n,
        Polynomial.eval (x i) (p.map (eval (evaluate (betaPolynomials F c) x))) = 0 := by
  classical
  obtain ⟨q, hq0, hqD, hqbound, hq⟩ := normalized_coordinate_perron F c hc i
  let e := MvPolynomial.finSuccEquiv K F.n
  let p := e q
  have hp0 : p ≠ 0 := e.injective.ne (by simpa using hq0)
  have hpdeg : 0 < p.natDegree := by
    by_contra h
    have hd : p.natDegree = 0 := by omega
    have he : q = rename Fin.succ (p.coeff 0) := by
      apply e.injective
      rw [finSuccEquiv_rename_succ]
      exact Polynomial.eq_C_of_natDegree_eq_zero hd
    have hroot : aeval (betaPolynomials F c) (p.coeff 0) = 0 := by
      rw [he, aeval_rename] at hq
      simpa only [Function.comp_def, Fin.cons_succ] using hq
    have hz := (betaPolynomials_algebraicIndependent F c hc).eq_zero_of_aeval_eq_zero _ hroot
    apply hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hz, Polynomial.C_0]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le q p.natDegree
    (show (e q).coeff p.natDegree ≠ 0 from hlc)
  refine ⟨p, hpdeg, hlc, (Nat.le_add_right _ _).trans (hdeg.trans hqbound), ?_⟩
  intro x
  have hzero : eval x (aeval (Fin.cons (X i) (betaPolynomials F c)) q) = 0 := by rw [hq, map_zero]
  have heval : eval x (aeval (Fin.cons (X i) (betaPolynomials F c)) q) =
      eval (Fin.cons (x i) (evaluate (betaPolynomials F c) x)) q := by
    change eval x (eval₂Hom C (Fin.cons (X i) (betaPolynomials F c)) q) = _
    rw [evaluation_substitution]
    congr 2
    funext j
    refine Fin.cases ?_ (fun l => ?_) j <;> simp [evaluate]
  rw [heval, eval_eq_eval_mv_eval'] at hzero
  exact hzero

lemma normalized_perron_product {K : Type} [Field K] [IsAlgClosed K] (F : ReducedMap K) (c : Affine K F.n)
    (hc : IsNormalization (imageClosure F.F) c) :
    ∃ (p : Fin F.n → Polynomial (Polynomials K F.n)) (b : Polynomials K F.n),
      b = ∏ i, (p i).leadingCoeff ∧ b ≠ 0 ∧ b.totalDegree ≤ F.n * F.d ^ F.n ∧
      (∀ i, 0 < (p i).natDegree) ∧
      (∀ i x, Polynomial.eval (x i) ((p i).map (eval (evaluate (betaPolynomials F c) x))) = 0) := by
  classical
  choose p hpdeg hp0 hpbound hproot using normalized_coordinate_relation_coefficients F c hc
  refine ⟨p, ∏ i, (p i).leadingCoeff, rfl, Finset.prod_ne_zero_iff.mpr (fun i _ => hp0 i), ?_, hpdeg, hproot⟩
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    ∑ i : Fin F.n, ((p i).leadingCoeff).totalDegree ≤ ∑ _i : Fin F.n, F.d ^ F.n :=
      Finset.sum_le_sum (fun i _ => hpbound i)
    _ = F.n * F.d ^ F.n := by simp

end APSCounting893.Main.FieldGeometry
end Component_13

open APSCounting893.Main
open MvPolynomial
theorem solution (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ (p : Fin F.n → Polynomial (Polynomials K F.n)) (b : Polynomials K F.n),
      b = ∏ i, (p i).leadingCoeff ∧ b ≠ 0 ∧ b.totalDegree ≤ F.n * F.d ^ F.n ∧
      (∀ i, 0 < (p i).natDegree) ∧
      (∀ i x, Polynomial.eval (x i) ((p i).map (eval (evaluate (FieldGeometry.betaPolynomials F c) x))) = 0) := by
  exact FieldGeometry.normalized_perron_product F c hc
