-- Prove2me | Definitions.hex_0e.hex_e9.Def_AffBraidLang_hecke
-- name    : AffBraidLang_hecke
-- status  : Definition
-- author  : @LG
-- created : 2026-12-07T03:30:54.977227+00:00
-- url     : https://prove2.me/theorems/0ee94d0d-44ce-52d6-ac28-10fa339a974a
-- title:
--   The affine Hecke algebra of type $\widetilde A_{n-1}$ and its rotation automorphism
-- statement:
--   The algebraic layer attached to the affine braid group:
--
--   1. `AffBraidLang.HBase` is the coefficient ring $\mathbb{Z}[q, q^{-1}]$ (Laurent polynomials over $\mathbb{Z}$), with `AffBraidLang.vUnit` the parameter $v = q$ (the monomial $T 1$) and `AffBraidLang.vUnitInv` its inverse $q^{-1}$ (the monomial $T (-1)$).
--   2. `AffBraidLang.heckeRel n i` is the **quadratic Hecke relator** attached to generator $\sigma_i$: the element $(T_i - v)(T_i + v^{-1})$ of the group algebra `MonoidAlgebra HBase (AffBraid n)`, where $T_i$ is the image of the braid generator.
--   3. `AffBraidLang.affHeckeIdeal n` is the two-sided ideal of the group algebra spanned by all right multiples `heckeRel n i * w` (two-sidedness is proved); `AffBraidLang.AffHecke n` is the **affine Hecke algebra of type $\widetilde A_{n-1}$**, the quotient of the group algebra by this ideal; `AffBraidLang.T n i` is the standard Bernstein–Zelevinsky generator, the image of the braid generator $\sigma_i$.
--   4. `AffBraidLang.IsRingAction rho` is the additivity condition on an action by multiplicative automorphisms: $\rho_g(x + y) = \rho_g x + \rho_g y$ for all $g, x, y$ — together with the automatic multiplicativity of `MulAut`, this says the action is by ring automorphisms.
--   5. `AffBraidLang.rotHecke n : AffHecke n \simeq+* AffHecke n` is the **rotation automorphism** of the affine Hecke algebra, induced by the cyclic rotation of the braid presentation; it cycles the standard generators: `rotHecke n (T n i) = T n (i+1)`.
--
--   Proved along the way: each standard generator $T_i$ is a unit in the affine Hecke algebra (via the relation $T_i^2 = (v - v^{-1}) T_i + 1$), the rotation maps the relator generating set of the ideal onto itself, and the induced quotient automorphism cycles the $T_i$. No theorem about representations is proved.
-- source:
--   N. Iwahori and H. Matsumoto, "On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups", Publications Mathematiques de l'IHES 25 (1965), 5-48, http://www.numdam.org/item/PMIHES_1965__25__5_0/ — the affine Hecke ring as the quotient of the group algebra of the affine braid group by the quadratic relations; the rotation is the diagram symmetry of the affine type Ã presentation. D. Kazhdan and G. Lusztig, "Proof of the Deligne-Langlands conjecture for Hecke algebras of arbitrary type", Inventiones Mathematicae 100 (1990), 263-309, https://doi.org/10.1007/BF01214439.

/-
Affine Hecke algebra of type `Ã_{n-1}` attached to the affine braid group, and the
rotation symmetry of the presentation.
-/
import Definitions.hex_aa.hex_25.Def_AffBraidLang_core

namespace AffBraidLang

/-- Base coefficient ring for the affine Hecke algebra: the Laurent polynomial ring
`ℤ[q, q⁻¹]`. -/
abbrev HBase : Type := LaurentPolynomial ℤ

/-- The parameter `v = q` (the image of `T 1`). -/
noncomputable def vUnit : HBase := LaurentPolynomial.T 1

/-- The parameter `v⁻¹ = q⁻¹` (the image of `T (-1)`). -/
noncomputable def vUnitInv : HBase := LaurentPolynomial.T (-1)

/-- The quadratic Hecke relation `(T_i - v)(T_i + v⁻¹) = 0` attached to the generator
`σ_i` of the affine braid group. -/
noncomputable def heckeRel (n : ℕ) [NeZero n] (i : Fin n) : MonoidAlgebra HBase (AffBraid n) :=
  (MonoidAlgebra.of HBase (AffBraid n) (gen n i) -
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit) *
    (MonoidAlgebra.of HBase (AffBraid n) (gen n i) +
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv)

/-- The defining ideal of the affine Hecke algebra: the two-sided ideal spanned by all
relators `(T_i - v)(T_i + v⁻¹)` multiplied by arbitrary algebra elements. -/
noncomputable def affHeckeIdeal (n : ℕ) [NeZero n] :
    Ideal (MonoidAlgebra HBase (AffBraid n)) :=
  Ideal.span {p | ∃ (i : Fin n) (w : MonoidAlgebra HBase (AffBraid n)),
    p = heckeRel n i * w}

instance affHeckeIdeal_isTwoSided (n : ℕ) [NeZero n] : (affHeckeIdeal n).IsTwoSided := by
  have hgen : ∀ r : MonoidAlgebra HBase (AffBraid n),
      ∀ a ∈ affHeckeIdeal n, a * r ∈ affHeckeIdeal n := by
    intro r a ha
    have key : ∀ b : MonoidAlgebra HBase (AffBraid n), b ∈ affHeckeIdeal n →
        ∀ s : MonoidAlgebra HBase (AffBraid n), b * s ∈ affHeckeIdeal n := by
      intro b hb s
      let J : Ideal (MonoidAlgebra HBase (AffBraid n)) :=
        { carrier := {c | ∀ t : MonoidAlgebra HBase (AffBraid n), c * t ∈ affHeckeIdeal n}
          add_mem' := by
            intro x y hx hy t
            rw [add_mul]
            exact add_mem (hx t) (hy t)
          zero_mem' := by
            intro t
            rw [zero_mul]
            exact Submodule.zero_mem (affHeckeIdeal n)
          smul_mem' := by
            intro c x hx t
            rw [smul_eq_mul, mul_assoc]
            exact Submodule.smul_mem (affHeckeIdeal n) c (hx t) }
      have hle : affHeckeIdeal n ≤ J := by
        rw [affHeckeIdeal, Ideal.span_le]
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        obtain ⟨i, w, rfl⟩ := hx
        show ∀ t : MonoidAlgebra HBase (AffBraid n),
          heckeRel n i * w * t ∈ affHeckeIdeal n
        intro t
        rw [mul_assoc]
        exact Ideal.subset_span ⟨i, w * t, rfl⟩
      have hmemJ : ∀ t : MonoidAlgebra HBase (AffBraid n), b * t ∈ affHeckeIdeal n :=
        hle hb
      exact hmemJ s
    exact key a ha r
  exact ⟨fun b ha => hgen b _ ha⟩

/-- The affine Hecke algebra of type `Ã_{n-1}`: the group algebra of the affine braid
group modulo the two-sided ideal generated by the quadratic Hecke relations. -/
@[reducible] def AffHecke (n : ℕ) [NeZero n] : Type :=
  MonoidAlgebra HBase (AffBraid n) ⧸ affHeckeIdeal n

/-- The standard Bernstein–Zelevinsky generators `T_i` of the affine Hecke algebra. -/
noncomputable def T (n : ℕ) [NeZero n] (i : Fin n) : AffHecke n :=
  Ideal.Quotient.mk (affHeckeIdeal n) (MonoidAlgebra.of HBase (AffBraid n) (gen n i))

lemma fin_sub_succ (n : ℕ) [NeZero n] (i : Fin n) :
    ((i - 1 : Fin n) + 1 : Fin n) = i :=
  Fin.val_injective (by rw [val_bwd_fwd])

lemma rotAffEquiv_gen (n : ℕ) [NeZero n] (i : Fin n) :
    rotAffEquiv n (gen n i) = gen n (i + 1) := rotAff_gen n i

lemma rotHecke_of (n : ℕ) [NeZero n] (i : Fin n) :
    MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)
      (MonoidAlgebra.of HBase (AffBraid n) (gen n i)) =
      MonoidAlgebra.of HBase (AffBraid n) (gen n (i + 1)) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingEquiv_single,
    MonoidAlgebra.of_apply, rotAffEquiv_gen]

lemma rotHeckeRel (n : ℕ) [NeZero n] (i : Fin n) :
    MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n) (heckeRel n i)
      = heckeRel n (i + 1) := by
  have hscal1 : MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)
      (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit) =
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit :=
    MonoidAlgebra.mapDomain_algebraMap HBase (rotAffEquiv n) vUnit
  have hscal2 : MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)
      (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv) =
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv :=
    MonoidAlgebra.mapDomain_algebraMap HBase (rotAffEquiv n) vUnitInv
  simp only [heckeRel, map_mul, map_sub, map_add, rotHecke_of, hscal1, hscal2]

lemma heckeRel_mem (n : ℕ) [NeZero n] (i : Fin n) :
    heckeRel n i ∈ affHeckeIdeal n :=
  Ideal.subset_span ⟨i, 1, (mul_one (heckeRel n i)).symm⟩

lemma T_rel_zero (n : ℕ) [NeZero n] (i : Fin n) :
    Ideal.Quotient.mk (affHeckeIdeal n) (heckeRel n i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (heckeRel_mem n i)

/-- Nondegenerate ring action of a monoid on an additive group. -/
def IsRingAction {G : Type*} [Monoid G] {A : Type*} [Ring A]
    (rho : G →* MulAut A) : Prop :=
  ∀ g : G, ∀ x y : A, rho g (x + y) = rho g x + rho g y

/-- The unit relation: in the affine Hecke algebra each generator satisfies
`T_i² = (v - v⁻¹) T_i + 1`, hence `T_i` is invertible. -/
lemma hecke_unit_lemma {A : Type*} [Ring A] {a b x : A}
    (hxa : a * x = x * a) (hbb : b * x = x * b) (hab : a * b = 1) :
    x * (x - (a - b)) = (x - a) * (x + b) + a * b ∧
    (x - (a - b)) * x = (x - a) * (x + b) + a * b := by
  constructor
  · have h1 : x * (x - (a - b)) = x * x - x * a + x * b := by
      rw [mul_sub, mul_sub]
      abel
    have h2 : (x - a) * (x + b) + a * b = x * x - x * a + x * b := by
      rw [sub_mul, mul_add, mul_add, hxa, hab]
      abel
    rw [h1, h2]
  · have h1 : (x - (a - b)) * x = x * x - x * a + x * b := by
      rw [sub_mul, sub_mul, hxa, hbb]
      abel
    have h2 : (x - a) * (x + b) + a * b = x * x - x * a + x * b := by
      rw [sub_mul, mul_add, mul_add, hxa, hab]
      abel
    rw [h1, h2]

/-- Every standard generator `T_i` is a unit in the affine Hecke algebra. -/
lemma T_invertible (n : ℕ) [NeZero n] (i : Fin n) : IsUnit (T n i) := by
  have hVV : vUnit * vUnitInv = 1 := by
    have hz0 : ((1 : ℤ) + (-1 : ℤ)) = 0 := by norm_num
    rw [vUnit, vUnitInv, ← LaurentPolynomial.T_add, hz0, LaurentPolynomial.T_zero]
  have hxa : algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit *
      MonoidAlgebra.of HBase (AffBraid n) (gen n i) =
      MonoidAlgebra.of HBase (AffBraid n) (gen n i) *
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit :=
    Algebra.commutes vUnit (MonoidAlgebra.of HBase (AffBraid n) (gen n i))
  have hbb : algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv *
      MonoidAlgebra.of HBase (AffBraid n) (gen n i) =
      MonoidAlgebra.of HBase (AffBraid n) (gen n i) *
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv :=
    Algebra.commutes vUnitInv (MonoidAlgebra.of HBase (AffBraid n) (gen n i))
  have hab : algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit *
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv = 1 := by
    rw [← map_mul (algebraMap HBase (MonoidAlgebra HBase (AffBraid n))), hVV,
      map_one (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)))]
  obtain ⟨e1, e2⟩ := hecke_unit_lemma hxa hbb hab
  have hz : Ideal.Quotient.mk (affHeckeIdeal n)
      ((MonoidAlgebra.of HBase (AffBraid n) (gen n i) -
        algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit) *
      (MonoidAlgebra.of HBase (AffBraid n) (gen n i) +
        algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv)) = 0 :=
    T_rel_zero n i
  have h1 : Ideal.Quotient.mk (affHeckeIdeal n) (MonoidAlgebra.of HBase (AffBraid n) (gen n i)) *
      Ideal.Quotient.mk (affHeckeIdeal n) (MonoidAlgebra.of HBase (AffBraid n) (gen n i) -
        (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit -
        algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv)) = 1 := by
    rw [← map_mul (Ideal.Quotient.mk (affHeckeIdeal n)), e1,
      map_add (Ideal.Quotient.mk (affHeckeIdeal n)), hz, hab,
      map_one (Ideal.Quotient.mk (affHeckeIdeal n)), zero_add]
  have h2 : Ideal.Quotient.mk (affHeckeIdeal n) (MonoidAlgebra.of HBase (AffBraid n) (gen n i) -
      (algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnit -
      algebraMap HBase (MonoidAlgebra HBase (AffBraid n)) vUnitInv)) *
      Ideal.Quotient.mk (affHeckeIdeal n) (MonoidAlgebra.of HBase (AffBraid n) (gen n i)) = 1 := by
    rw [← map_mul (Ideal.Quotient.mk (affHeckeIdeal n)), e2,
      map_add (Ideal.Quotient.mk (affHeckeIdeal n)), hz, hab,
      map_one (Ideal.Quotient.mk (affHeckeIdeal n)), zero_add]
  exact isUnit_iff_exists.mpr ⟨_, h1, h2⟩

lemma affHeckeIdeal_image (n : ℕ) [NeZero n] :
    MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n) '' {p |
      ∃ (i : Fin n) (w : MonoidAlgebra HBase (AffBraid n)), p = heckeRel n i * w}
      = {p | ∃ (i : Fin n) (w : MonoidAlgebra HBase (AffBraid n)), p = heckeRel n i * w} := by
  ext p
  constructor
  · rintro ⟨x, ⟨i, w, rfl⟩, rfl⟩
    rw [map_mul, rotHeckeRel]
    exact ⟨i + 1, MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n) w, rfl⟩
  · rintro ⟨i, w, rfl⟩
    refine ⟨heckeRel n (i - 1) *
      (MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)).symm w,
      ⟨i - 1, (MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)).symm w, rfl⟩, ?_⟩
    rw [map_mul, rotHeckeRel, fin_sub_succ, RingEquiv.apply_symm_apply]

lemma affHeckeIdeal_image_coe (n : ℕ) [NeZero n] :
    ((MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n) :
        MonoidAlgebra HBase (AffBraid n) →+* MonoidAlgebra HBase (AffBraid n)) '' {p |
      ∃ (i : Fin n) (w : MonoidAlgebra HBase (AffBraid n)), p = heckeRel n i * w})
      = {p | ∃ (i : Fin n) (w : MonoidAlgebra HBase (AffBraid n)), p = heckeRel n i * w} := by
  rw [RingEquiv.coe_toRingHom]
  exact affHeckeIdeal_image n

lemma affHeckeIdeal_map (n : ℕ) [NeZero n] :
    affHeckeIdeal n =
      Ideal.map ((MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n) :
        MonoidAlgebra HBase (AffBraid n) →+* MonoidAlgebra HBase (AffBraid n)))
        (affHeckeIdeal n) := by
  rw [affHeckeIdeal, Ideal.map_span, affHeckeIdeal_image_coe]

/-- The rotation symmetry `σ_i ↦ σ_{i+1}` of the affine braid presentation induces a
ring automorphism of the affine Hecke algebra. -/
noncomputable def rotHecke (n : ℕ) [NeZero n] : AffHecke n ≃+* AffHecke n :=
  Ideal.quotientEquiv (affHeckeIdeal n) (affHeckeIdeal n)
    (MonoidAlgebra.mapDomainRingEquiv HBase (rotAffEquiv n)) (affHeckeIdeal_map n)

lemma rotHecke_T (n : ℕ) [NeZero n] (i : Fin n) :
    rotHecke n (T n i) = T n (i + 1) := by
  rw [T, rotHecke, Ideal.quotientEquiv_mk, rotHecke_of, T]

end AffBraidLang


