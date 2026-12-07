-- Prove2me | Definitions.hex_69.hex_63.Def_AffBraidLang_special
-- name    : AffBraidLang_special
-- status  : Definition
-- author  : @LG
-- created : 2026-12-07T03:31:34.036993+00:00
-- url     : https://prove2.me/theorems/6963fdba-81f8-50a7-8b2f-989c08d8b456
-- title:
--   The Iwahori specialization of the affine Hecke algebra at $v = 1$
-- statement:
--   The specialization layer connecting the affine Hecke algebra to the group algebra of the affine Weyl group:
--
--   1. `AffBraidLang.specEval : HBase \to+* \mathbb{Z}` is the evaluation homomorphism of the Laurent polynomial ring at $q = 1$; it sends every Laurent monomial $q^m$ to $1$ and is surjective.
--   2. `AffBraidLang.specHom' n : MonoidAlgebra HBase (AffBraid n) \to+* MonoidAlgebra \mathbb{Z} (AffWeyl n)` is the **Iwahori specialization homomorphism**: coefficient evaluation at $q = 1$ followed by the natural surjection from the affine braid group to the affine Weyl group.
--
--   Proved along the way: `specHom'` sends each group-algebra generator attached to a braid generator $\sigma_i$ to the group-algebra generator attached to the Coxeter generator, sends the parameters $v$ and $v^{-1}$ to $1$, kills every quadratic Hecke relator (using $\sigma_i^2 = 1$ in the Weyl group), is surjective, and kills the entire defining ideal of the affine Hecke algebra — so it descends to the affine Hecke algebra (the descent is used in Milestone 4).
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — the specialization of the affine Hecke ring at the parameter value $v = 1$, yielding the group algebra of the affine Weyl group.

/-
Iwahori specialization of the affine Hecke algebra of type `Ã_{n-1}` at the
parameter value `v = 1`: the specialization homomorphism to the group algebra
of the affine Weyl group, its effect on the standard generators, vanishing of
the quadratic Hecke relators, and surjectivity.
-/
import Definitions.hex_0e.hex_e9.Def_AffBraidLang_hecke

namespace AffBraidLang

/-- The evaluation homomorphism `ℤ[q, q⁻¹] → ℤ` at `q = 1`. -/
noncomputable def specEval : HBase →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

lemma specEval_T (m : ℤ) : specEval (LaurentPolynomial.T m) = 1 := by
  rw [specEval, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]

lemma specEval_surjective : Function.Surjective specEval := by
  intro y
  exact ⟨LaurentPolynomial.C y, by
    rw [specEval, LaurentPolynomial.eval₂_C, RingHom.id_apply]⟩

lemma specEval_coe (r : HBase) : (specEval : HBase →+ ℤ) r = specEval r :=
  rfl

lemma algebraMap_single (n : ℕ) [NeZero n] (r : HBase) :
    algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) r = MonoidAlgebra.single 1 r :=
  rfl

lemma mdrh_single (n : ℕ) [NeZero n] (m : AffBraid n) (r : ℤ) :
    MonoidAlgebra.mapDomainRingHom ℤ (affBraidToWeyl n) (MonoidAlgebra.single m r)
      = MonoidAlgebra.single (affBraidToWeyl n m) r := by
  show MonoidAlgebra.mapDomain (affBraidToWeyl n) (MonoidAlgebra.single m r) = _
  rw [MonoidAlgebra.mapDomain_single]

lemma mrmh_single (n : ℕ) [NeZero n] (m : AffBraid n) (r : HBase) :
    MonoidAlgebra.mapRingHom (AffBraid n) specEval (MonoidAlgebra.single m r)
      = MonoidAlgebra.single m (specEval r) := by
  show MonoidAlgebra.map (specEval : HBase →+ ℤ) (MonoidAlgebra.single m r) = _
  rw [MonoidAlgebra.map_single, specEval_coe]

/-- The Iwahori specialization homomorphism: coefficient evaluation at `q = 1`
followed by the natural surjection from the affine braid group to the affine
Weyl group. -/
noncomputable def specHom' (n : ℕ) [NeZero n] :
    MonoidAlgebra HBase (AffBraid n) →+* MonoidAlgebra ℤ (AffWeyl n) :=
  (MonoidAlgebra.mapDomainRingHom ℤ (affBraidToWeyl n)).comp
    (MonoidAlgebra.mapRingHom (AffBraid n) specEval)

lemma specHom'_def (n : ℕ) [NeZero n] (x : MonoidAlgebra HBase (AffBraid n)) :
    specHom' n x = MonoidAlgebra.mapDomainRingHom ℤ (affBraidToWeyl n)
      (MonoidAlgebra.mapRingHom (AffBraid n) specEval x) :=
  rfl

lemma specHom'_of (n : ℕ) [NeZero n] (i : Fin n) :
    specHom' n (MonoidAlgebra.of HBase (AffBraid n) (gen n i))
      = MonoidAlgebra.of ℤ (AffWeyl n) (genW n i) := by
  rw [specHom'_def, MonoidAlgebra.of_apply, mrmh_single, map_one specEval,
    mdrh_single, MonoidAlgebra.of_apply, affBraidToWeyl_gen]

lemma specHom'_unit (n : ℕ) [NeZero n] :
    specHom' n (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit) = 1 := by
  rw [specHom'_def, algebraMap_single, mrmh_single, vUnit, specEval_T,
    mdrh_single, map_one (affBraidToWeyl n), MonoidAlgebra.one_def]

lemma specHom'_unitInv (n : ℕ) [NeZero n] :
    specHom' n (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv) = 1 := by
  rw [specHom'_def, algebraMap_single, mrmh_single, vUnitInv, specEval_T,
    mdrh_single, map_one (affBraidToWeyl n), MonoidAlgebra.one_def]

/-- The quadratic Hecke relator vanishes under the Iwahori specialization. -/
lemma specHom'_rel (n : ℕ) [NeZero n] (i : Fin n) :
    specHom' n (heckeRel n i) = 0 := by
  rw [heckeRel, map_mul, map_sub, map_add, specHom'_of, specHom'_unit, specHom'_unitInv]
  have hx : MonoidAlgebra.of ℤ (AffWeyl n) (genW n i) *
      MonoidAlgebra.of ℤ (AffWeyl n) (genW n i) = 1 := by
    rw [← map_mul (MonoidAlgebra.of ℤ (AffWeyl n)), genW_mul_genW, map_one]
  rw [sub_mul, mul_add, mul_add, mul_one, one_mul, mul_one, hx]
  abel

lemma specHom'_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (specHom' n) := by
  have h1 : Function.Surjective ⇑(MonoidAlgebra.mapRingHom (AffBraid n) specEval) :=
    MonoidAlgebra.map_surjective (specEval : HBase →+ ℤ) specEval_surjective
  have h2 : Function.Surjective ⇑(MonoidAlgebra.mapDomainRingHom ℤ (affBraidToWeyl n)) := by
    intro y
    obtain ⟨z, hz⟩ := Finsupp.mapDomain_surjective (affBraidToWeyl_surjective n) y.coeff
    refine ⟨MonoidAlgebra.ofCoeff z, ?_⟩
    show MonoidAlgebra.ofCoeff (Finsupp.mapDomain (affBraidToWeyl n)
      (MonoidAlgebra.ofCoeff z).coeff) = MonoidAlgebra.ofCoeff y.coeff
    rw [MonoidAlgebra.coeff_ofCoeff, hz, MonoidAlgebra.ofCoeff_coeff]
  intro y
  obtain ⟨z, hz⟩ := h2 y
  obtain ⟨w, hw⟩ := h1 z
  refine ⟨w, ?_⟩
  rw [specHom'_def, hw, hz]

lemma specHom'_mem_ideal (n : ℕ) [NeZero n] (x : MonoidAlgebra HBase (AffBraid n))
    (hx : x ∈ affHeckeIdeal n) : specHom' n x = 0 := by
  have hle : affHeckeIdeal n ≤ RingHom.ker (specHom' n) := by
    rw [affHeckeIdeal, Ideal.span_le]
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    obtain ⟨i, w, rfl⟩ := hy
    show heckeRel n i * w ∈ RingHom.ker (specHom' n)
    rw [RingHom.mem_ker, map_mul, specHom'_rel, zero_mul]
  exact RingHom.mem_ker.mp (hle hx)

end AffBraidLang


